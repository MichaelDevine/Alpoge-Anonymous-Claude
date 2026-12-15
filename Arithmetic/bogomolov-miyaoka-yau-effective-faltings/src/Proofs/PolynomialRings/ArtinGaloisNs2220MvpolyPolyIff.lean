import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace PolynomialRingsNs2144

theorem mvpoly_poly_iff_lem_8 {R : Type} [CommRing R] {g : ℕ} (C : CoreArithmeticNs2430 R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk card_le_of_prime_lem_16 f =>
    simp only [CoreArithmeticNs2430.map, CoreArithmeticNs2430.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem polynomial_rings_eq_lem_2776 {R R' : Type} [CommRing R] [CommRing R'] {g N : ℕ} (C : CoreArithmeticNs2430 R g)
    (ρ : R →+* R') (co : Fin N → ℕ × ℤ) : (C.map ρ).combinatorics_graph_eq_of_finrank_lem co = ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co :=
  rfl

theorem matrix_linear_prop_lem_74 (cells : ConvexMeasureNs20) {K R' : Type} [Field K] [CommRing R'] {g : ℕ} {S₀ : Finset ℕ}
    (C : CoreArithmeticNs2430 K g) (hC : C.IsForm S₀) (ρ : K →+* R') : (C.map ρ).IsForm S₀ := by
  have hm := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem val_eq_lem_350 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem matrix_linear_prop_lem_1214 (cells : ConvexMeasureNs20) {K : Type} [Field K] {g : ℕ} (C D : CoreArithmeticNs2430 K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.MatrixLinearNs62 D 1 Φ) : D.MatrixLinearNs62 C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.core_arithmetic_eq_lem_24118.val_fld_4804 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

end PolynomialRingsNs2144

theorem PolynomialRingsNs2144 : IsMatrixLinearEqPred1590 := by
  intro cells h_step_hyp_50746 g S₀ Q co cell hg h_step_hyp_9402 K _ _ r C C' formHeight hP h_step_hyp_18126
  have hsK : IsUnit (small g : K) := PolynomialRingsNs2144.val_eq_lem_350 g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    rw [← PolynomialRingsNs2144.polynomial_rings_eq_lem_2776] at hz
    obtain ⟨b, D, hS, hD⟩ :=
      (h_step_hyp_9402.forms L' (C.map ρ) (PolynomialRingsNs2144.matrix_linear_prop_lem_74 cells C formHeight ρ) z).1 hz
    obtain ⟨a, ha⟩ := h_step_hyp_18126.2 L' ρ (cell z.1) b D hS
    obtain ⟨b', hb'⟩ := h_step_hyp_18126.1 a
    have val_fld_2332 : (C' a).card_le_of_prime_lem_16 = cell z.1 := by
      rw [← hS.1.2.2.1, ha]
      rfl
    refine ⟨(z.1, (C' a).combinatorics_graph_eq_of_finrank_lem co), ?_, ?_⟩
    · refine (h_step_hyp_9402.forms K C formHeight _).2 ⟨b', C' a, ?_, rfl⟩
      show C.CoreArithmeticNs3540 (cell z.1) b' (C' a)
      rw [← val_fld_2332]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ (C' a).combinatorics_graph_eq_of_finrank_lem co
      rw [← hD, ha]
      rfl
  · obtain ⟨b, D, hD, -⟩ := (cells.normalForm K g C hg hsK formHeight.1 formHeight.2.1).2.1
    obtain ⟨a, -⟩ := h_step_hyp_18126.2 K (RingHom.id K) C.card_le_of_prime_lem_16 b D (by rw [PolynomialRingsNs2144.mvpoly_poly_iff_lem_8]; exact hD)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (h_step_hyp_9402.forms K C formHeight z).1 hz
      obtain ⟨a, ha⟩ := h_step_hyp_18126.2 K (RingHom.id K) (cell z.1) b D (by rw [PolynomialRingsNs2144.mvpoly_poly_iff_lem_8]; exact hS)
      exact ⟨a, by rw [← hD, ha, PolynomialRingsNs2144.mvpoly_poly_iff_lem_8]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h_step_hyp_18126.1 a
      have hcell : IsCardLePred18 g (C' a).card_le_of_prime_lem_16 := ⟨hb.1.2.1.card, hb.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (C' a).card_le_of_prime_lem_16 ∈ Set.range cell := by
        rw [h_step_hyp_9402.cells.2.2]
        exact hcell
      refine ⟨(S, (C' a).combinatorics_graph_eq_of_finrank_lem co), (h_step_hyp_9402.forms K C formHeight _).2 ⟨b, C' a, ?_, rfl⟩, rfl⟩
      show C.CoreArithmeticNs3540 (cell S) b (C' a)
      rw [hS]
      exact hb
  · intro a
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨b, hSt, hN, -⟩ := h_step_hyp_18126.1 a
    obtain ⟨-, hV', -, Φ, h_step_hyp_42678, -⟩ := hSt
    have h_eq_hyp_6278 : (C' a).ArtinGaloisNs2700 := (cells.val_fld_4366 K g (C' a) hg hV').2.1 hsK.ne_zero hN coeff_ne_zero_of_val_lem
    have h_step_hyp_61488 : C.ArtinGaloisNs2700 := (cells.val_fld_4366 K g (C' a) hg hV').2.2.1 C _ _
      (PolynomialRingsNs2144.matrix_linear_prop_lem_1214 cells C (C' a) Φ h_step_hyp_42678) h_eq_hyp_6278
    let ι := algebraMap K (AlgebraicClosure K)
    have h_eq_hyp_6844 : (C.map ι).ArtinGaloisNs2700 := (cells.val_fld_4366 K g C hg formHeight.1).2.2.2 _ ι h_step_hyp_61488
    have h_eq_hyp_8996 := PolynomialRingsNs2144.matrix_linear_prop_lem_74 cells C formHeight ι
    have hnot := (cells.val_fld_4366 _ g (C.map ι) hg h_eq_hyp_8996.1).1 h_eq_hyp_6844
    have h_step_hyp_30238 : (C.map ι).card_le_of_prime_lem_16 = cell Q.base := by
      rw [h_step_hyp_9402.cells.1]
      exact h_eq_hyp_8996.2.2.2
    have hdisc := h_step_hyp_9402.discr (AlgebraicClosure K) (C.map ι) Q.base
      (PolynomialRingsNs2144.val_eq_lem_350 g) h_eq_hyp_8996.1 h_eq_hyp_8996.2.2.1 h_step_hyp_30238
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Q.δ Q.base l) ≠ 0
      rw [MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [PolynomialRingsNs2144.mvpoly_poly_iff_lem_8] at hic
    exact hnot hic

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
