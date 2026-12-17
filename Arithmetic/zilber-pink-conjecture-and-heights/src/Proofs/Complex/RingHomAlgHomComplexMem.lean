import Proofs.Derivation.DerivationMvpolyMatrixDefs4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.AuxNs6831
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_4014)
variable {T : aux_sym_6157} {D : AuxStruct54}

theorem aux_lem_11204 (m : T.aux_sym_6412) {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ aux_sym_4014) (f : T.R) : T.ev x f ∈ aux_sym_4014 := by
  have hA : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ aux_sym_4014 := fun a ha =>
    m.aux_sym_4136 (S := aux_sym_4014.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x (algebraMap aux_sym_4014 T.R c) ∈ aux_sym_4014 from by rw [AlgHom.commutes]; exact c.2) h ha
  let φ : m.A ⊤ ⊤ →+* aux_sym_4014 := ((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict aux_sym_4014 fun a => hA a a.2
  have i : IsIntegral aux_sym_4014 (T.ev x f) := (m.aux_lem_5776 f).map_of_comp_eq φ (T.ev x : T.R →+* ℂ) (by ext; rfl)
  have : Algebra.IsIntegral ℚ aux_sym_4014 := Algebra.IsAlgebraic.isIntegral
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ i)

theorem aux_decl_411 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) {o : AuxNs895 T D} {C : D.AuxNs171} {M : ℕ} {m : T.aux_sym_6412} (p : 0 < M) (d : 3 ∣ M)
    (hm : Is o 1 C M m) (x : T.X) (h : D.aux_sym_3590 (o.pr x)) : aux_sym_9507 x := by
  obtain ⟨a, e, hz, -⟩ := hm.aux_sym_7313
  obtain ⟨s, hs⟩ := hz x
  obtain ⟨I, hI, -⟩ := m.aux_sym_8220 x
  have h0 : T.ev x (m.z (I 0)) ≠ 0 := by rw [map_mul] at hI; exact left_ne_zero_of_mul hI
  have t : AuxNs6498.aux_sym_79 (D := D) (D' := D) 1 (o.pr x) = o.pr x := by simp [AuxNs6498.aux_sym_79]
  rw [t] at hs
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, u.1 = (T.ev x (m.z (I 0)))⁻¹ := ⟨.mk0 _ (inv_ne_zero h0), rfl⟩
  have hq : ∀ i, T.ev (u • x) (m.z i) ∈ aux_sym_4014 := fun i => by
    have : T.ev (u • x) (m.z i) = ∏ j, (C.θ M (o.pr x) (e i j) / C.θ M (o.pr x) (e (I 0) j)) := by
      rw [show T.ev (u • x) (m.z i) = u.1 ^ 1 * T.ev x (m.z i) from m.aux_sym_7014 i u x, Finset.prod_div_distrib, hu, hs, hs]
      rw [hs] at h0
      have := left_ne_zero_of_mul h0
      have := right_ne_zero_of_mul h0
      field_simp
    rw [this]
    exact prod_mem fun j _ => aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C p d h _ _
  rintro a c ⟨j, f, -, g, -, hf, hg, n, -, k⟩
  have : c = T.ev (u • x) f / T.ev (u • x) g := by
    rw [show T.ev (u • x) f = u.1 ^ j * T.ev x f from hf u x, show T.ev (u • x) g = u.1 ^ j * T.ev x g from hg u x, ← k]
    have := u.ne_zero
    field_simp
  rw [this]
  exact mem_algebraicClosure_iff.1 (div_mem (aux_lem_11204 m hq f) (aux_lem_11204 m hq g))

end aux_sym_6671.aux_sym_7961.AuxNs6831
