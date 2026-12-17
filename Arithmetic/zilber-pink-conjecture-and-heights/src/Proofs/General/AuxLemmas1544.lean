import Proofs.Matrix.MatrixFinrankSubmodule45

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2902
theorem aux_lem_32538 (k : K) (m0 : aux_sym_67) : F.aux_sym_6164 := fun D C σ y y' u U U' m c => by
  obtain ⟨u', w, -⟩ := (m0 D (auxDef_13783 C) σ y y' u m).1
  have a := k D u u' w U U' c
  exact ⟨a.1, fun V c' => by simpa using (a.2.1 U V c').1, a.2.2.1, fun r => (k D u' u w.symm U' U (a.2.2.2.2 r).1).2.2.2.1⟩
end aux_sym_6671.aux_sym_2902
