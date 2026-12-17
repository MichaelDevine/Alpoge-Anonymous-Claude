import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.General.ComapMem
set_option autoImplicit false

open aux_sym_3085.P.ComapNs in
theorem aux_sym_3085.P.aux_sym_9207 : aux_sym_3085.auxDef_5270 := by
  rintro K A S S' N n0 h ⟨n, n1, d⟩
  refine ⟨N * n, mul_ne_zero n0 n1, fun O o => (d O o).imp fun Q q => ⟨?_, q.2⟩⟩
  rw [mul_nsmul']
  refine mul ?_ q.1
  rintro _ ⟨P, m, f, hf, rfl⟩
  obtain ⟨φ, e⟩ : ∃ φ : aux_sym_3085.AuxNs243 A →+ aux_sym_3085.AuxNs243 A, ∀ P, φ P = Additive.ofMul (CategoryTheory.CategoryStruct.comp (Additive.toMul P) f) := hom f hf
  have k : ∀ P' ∈ S', φ P' ∈ aux_sym_3085.module S' := fun P' m' => AddSubgroup.subset_closure ⟨P', m', f, hf, e P'⟩
  exact (congrArg (N • · ∈ aux_sym_3085.module S') (e P)).mp (aux_sym_4418 φ k (h P m))
