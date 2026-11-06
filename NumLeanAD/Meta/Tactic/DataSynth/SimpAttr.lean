module

public meta import Lean

/-!
# `@[data_synth_simp]`, `@[data_synth_disch]`: the attributes

Registered apart from `Simp.lean` and `Discharge.lean` because an attribute declared by
`initialize` is available only to the modules that import this one.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta

initialize dataSynthSimpExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `data_synth_simp
    "Sym.simp theorem of the data_synth simplification tier"

syntax (name := Parser.Attr.data_synth_simp) "data_synth_simp" : attr

initialize dataSynthDischExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `data_synth_disch
    "Sym.simp theorem of the data_synth side-condition discharger"

syntax (name := Parser.Attr.data_synth_disch) "data_synth_disch" : attr

end NumLeanAD.DataSynth
