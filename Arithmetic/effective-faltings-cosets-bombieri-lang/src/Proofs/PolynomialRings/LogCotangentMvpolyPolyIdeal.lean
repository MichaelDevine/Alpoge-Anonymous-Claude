module
public import Proofs.PolynomialRings.PolynomialRingsNs1918MvpolyPolyNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs1918
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)

def mvpolyPolyIdealDef_46 (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b b' : Fin (r + 1)) :
    Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Ideal.span ({X (Sum.inl b) - 1, X (Sum.inr b') - 1} ∪ Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun i => rename Sum.inr (ρ i)))

theorem ideal_eq_of_mvpoly_poly_lem_4 (I : Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)) (q) :
    aeval (fun v => Ideal.Quotient.mk I (X v)) q = Ideal.Quotient.mk I q :=
  (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k I)) q).symm

theorem mvpoly_poly_ideal_eq_lem_8 {b b' : Fin (r + 1)} (hb : T.IsChart b) :
    ∃ P : T.ArtinGaloisNs1088 (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ mvpolyPolyIdealDef_46 ρ b b'),
      T.ArtinGaloisNs1958 P b fun l => Ideal.Quotient.mk _ (X (Sum.inl l)) := by
  refine T.schemes_curves_exists_lem_120 hb ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (mvpolyPolyIdealDef_46 ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (mvpolyPolyIdealDef_46 ρ b b') (X (Sum.inl l))) =
      (fun v => Ideal.Quotient.mk (mvpolyPolyIdealDef_46 ρ b b') (X v)) ∘ Sum.inl from rfl, ← aeval_rename, ideal_eq_of_mvpoly_poly_lem_4,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mvpoly_poly_ideal_eq_lem_110 {b b' : Fin (r + 1)} (hb' : T.IsChart b') :
    ∃ Q : T.ArtinGaloisNs1088 (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ mvpolyPolyIdealDef_46 ρ b b'),
      T.ArtinGaloisNs1958 Q b' fun l => Ideal.Quotient.mk _ (X (Sum.inr l)) := by
  refine T.schemes_curves_exists_lem_120 hb' ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (mvpolyPolyIdealDef_46 ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (mvpolyPolyIdealDef_46 ρ b b') (X (Sum.inr l))) =
      (fun v => Ideal.Quotient.mk (mvpolyPolyIdealDef_46 ρ b b') (X v)) ∘ Sum.inr from rfl, ← aeval_rename, ideal_eq_of_mvpoly_poly_lem_4,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

def mvpolyPolyMvpolyDef_266 (b b' : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) (hx : x b = 1)
    (hy : y b' = 1) (h_step_hyp_63056 : ∀ i, aeval x (ρ i) = 0) (h_mem_hyp_240 : ∀ i, aeval y (ρ i) = 0) :
    (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ mvpolyPolyIdealDef_46 ρ b b') →ₐ[k] L :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x y)) fun a ha => by
    have hle : mvpolyPolyIdealDef_46 ρ b b' ≤ RingHom.ker (aeval (Sum.elim x y) : _ →ₐ[k] L) := by
      refine Ideal.span_le.mpr ?_
      rintro t (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · simp [hx]
      · simp [hy]
      · simp [aeval_rename, h_step_hyp_63056]
      · simp [aeval_rename, h_mem_hyp_240]
    exact hle ha

theorem polynomial_rings_prop_lem_590 {L : Type} [Field L] [Algebra k L] {P : T.ArtinGaloisNs1088 L} {x : Fin (r + 1) → L} (h : T.ConvexMeasureNs74 P x)
    {b : Fin (r + 1)} (hb : T.IsChart b) (hxb : x b ≠ 0) : T.ArtinGaloisNs1958 P b ((x b)⁻¹ • x) := by
  obtain ⟨j, hj, hP⟩ := h
  have h' := T.smul (u := x j / x b) hb hP (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
  convert h' using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem polynomial_rings_prop_lem_562 {L : Type} [Field L] [Algebra k L] {P : T.ArtinGaloisNs1088 L} {j : Fin (r + 1)} {v : Fin (r + 1) → L}
    (h : T.ArtinGaloisNs1958 P j v) {u : L} (hu : u ≠ 0) : T.ConvexMeasureNs74 P (u • v) := by
  have core_arithmetic_eq_lem_15176 : v j = 1 := (T.matrix_linear_iff_lem_538 h).1
  refine ⟨j, by simp [core_arithmetic_eq_lem_15176, hu], ?_⟩
  convert h using 1
  ext l
  simp [core_arithmetic_eq_lem_15176, hu]

end PolynomialRingsNs1918
end Corollaries.LogCotangent
