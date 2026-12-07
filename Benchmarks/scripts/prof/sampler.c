/*
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* A sampling profiler for programs that may not use `perf` (perf_event_paranoid > 2):
   LD_PRELOAD=sampler.so PROF_OUT=/path/prefix ./program
   Every PROF_US microseconds of CPU time (default 200) the SIGPROF handler records the interrupted
   program counter; at exit the samples go to PROF_OUT.samples (one hex address per line) and the
   memory map to PROF_OUT.maps. `symbolize.py` turns them into a flat profile. */
#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <ucontext.h>

#define MAXS (1 << 24)
static unsigned long *samples;
static volatile long nsamples;

static void handler(int sig, siginfo_t *si, void *uc_) {
  (void)sig; (void)si;
  ucontext_t *uc = (ucontext_t *)uc_;
  long n = nsamples;
  if (n < MAXS) { samples[n] = (unsigned long)uc->uc_mcontext.gregs[REG_RIP]; nsamples = n + 1; }
}

__attribute__((constructor)) static void start(void) {
  if (!getenv("PROF_OUT")) return;
  samples = malloc(sizeof(unsigned long) * MAXS);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = handler;
  sa.sa_flags = SA_SIGINFO | SA_RESTART;
  sigaction(SIGPROF, &sa, 0);
  long us = getenv("PROF_US") ? atol(getenv("PROF_US")) : 200;
  struct itimerval t = {{0, us}, {0, us}};
  setitimer(ITIMER_PROF, &t, 0);
}

__attribute__((destructor)) static void stop(void) {
  const char *out = getenv("PROF_OUT");
  if (!out || !samples) return;
  struct itimerval t = {{0, 0}, {0, 0}};
  setitimer(ITIMER_PROF, &t, 0);
  char path[4096];
  snprintf(path, sizeof path, "%s.samples", out);
  FILE *f = fopen(path, "w");
  for (long i = 0; i < nsamples; i++) fprintf(f, "%lx\n", samples[i]);
  fclose(f);
  snprintf(path, sizeof path, "%s.maps", out);
  FILE *m = fopen("/proc/self/maps", "r"), *o = fopen(path, "w");
  char buf[8192];
  size_t k;
  while ((k = fread(buf, 1, sizeof buf, m)) > 0) fwrite(buf, 1, k, o);
  fclose(m); fclose(o);
}
