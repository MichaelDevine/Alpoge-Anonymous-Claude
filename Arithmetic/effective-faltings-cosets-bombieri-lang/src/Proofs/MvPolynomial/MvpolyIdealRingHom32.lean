module
public import Proofs.MvPolynomial.MvpolyAevalNeZero2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs5725
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)

def mvpolyIdealDef_10 (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b b' : Fin (r + 1)) :
    Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Ideal.span ({X (Sum.inl b) - 1, X (Sum.inr b') - 1} ∪ Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun i => rename Sum.inr (ρ i)))

theorem ideal_aeval_of_mvpoly_lem (I : Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)) (q) :
    aeval (fun v => Ideal.Quotient.mk I (X v)) q = Ideal.Quotient.mk I q :=
  (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k I)) q).symm

theorem mvpoly_ideal_exists_lem {b b' : Fin (r + 1)} (hb : T.AuxStruct170 b) :
    ∃ P : T.aux_sym_3628 (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ mvpolyIdealDef_10 ρ b b'),
      T.aux_sym_6738 P b fun l => Ideal.Quotient.mk _ (X (Sum.inl l)) := by
  refine T.aux_sym_4273 hb ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (mvpolyIdealDef_10 ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (mvpolyIdealDef_10 ρ b b') (X (Sum.inl l))) =
      (fun v => Ideal.Quotient.mk (mvpolyIdealDef_10 ρ b b') (X v)) ∘ Sum.inl from rfl, ← aeval_rename, ideal_aeval_of_mvpoly_lem,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mvpoly_ideal_exists_lem_4 {b b' : Fin (r + 1)} (hb' : T.AuxStruct170 b') :
    ∃ Q : T.aux_sym_3628 (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ mvpolyIdealDef_10 ρ b b'),
      T.aux_sym_6738 Q b' fun l => Ideal.Quotient.mk _ (X (Sum.inr l)) := by
  refine T.aux_sym_4273 hb' ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (mvpolyIdealDef_10 ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (mvpolyIdealDef_10 ρ b b') (X (Sum.inr l))) =
      (fun v => Ideal.Quotient.mk (mvpolyIdealDef_10 ρ b b') (X v)) ∘ Sum.inr from rfl, ← aeval_rename, ideal_aeval_of_mvpoly_lem,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

def auxDef_8561 (b b' : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) (hx : x b = 1)
    (hy : y b' = 1) (h_step_55826 : ∀ i, aeval x (ρ i) = 0) (h_step_2562 : ∀ i, aeval y (ρ i) = 0) :
    (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ mvpolyIdealDef_10 ρ b b') →ₐ[k] L :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x y)) fun a ha => by
    have hle : mvpolyIdealDef_10 ρ b b' ≤ RingHom.ker (aeval (Sum.elim x y) : _ →ₐ[k] L) := by
      refine Ideal.span_le.mpr ?_
      rintro t (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · simp [hx]
      · simp [hy]
      · simp [aeval_rename, h_step_55826]
      · simp [aeval_rename, h_step_2562]
    exact hle ha

theorem aux_lem_9597 {L : Type} [Field L] [Algebra k L] {P : T.aux_sym_3628 L} {x : Fin (r + 1) → L} (h : T.AuxNs346 P x)
    {b : Fin (r + 1)} (hb : T.AuxStruct170 b) (hxb : x b ≠ 0) : T.aux_sym_6738 P b ((x b)⁻¹ • x) := by
  obtain ⟨j, hj, hP⟩ := h
  have h' := T.smul (u := x j / x b) hb hP (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
  convert h' using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem aux_lem_9099 {L : Type} [Field L] [Algebra k L] {P : T.aux_sym_3628 L} {j : Fin (r + 1)} {v : Fin (r + 1) → L}
    (h : T.aux_sym_6738 P j v) {u : L} (hu : u ≠ 0) : T.AuxNs346 P (u • v) := by
  have aux_sym_6589 : v j = 1 := (T.aux_sym_4737 h).1
  refine ⟨j, by simp [aux_sym_6589, hu], ?_⟩
  convert h using 1
  ext l
  simp [aux_sym_6589, hu]

end AuxNs5725
end AuxNs3019.AuxNs3294
