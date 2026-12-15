import Proofs.PolynomialRings.MatrixLinearNs896PolyCoeffNat
import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRingsMvpoly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs896
open Hyperbolic (Space2 matrixNormSumDef)

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem mvpoly_poly_sum_exists_lem_42 [Nontrivial R] (m : ℕ) (w : Fin m → R) : ∃ (k : ℕ) (v : Fin k → R),
    (∀ j, v j ∈ Submodule.span ℂ (range w)) ∧ AlgebraicIndependent ℂ v ∧
      ∀ i, IsIntegral (Algebra.adjoin ℂ (range v)) (w i) := by
  induction m with
  | zero => exact ⟨0, w, fun j => j.elim0, algebraicIndependent_empty_type, fun i => i.elim0⟩
  | succ m ih =>
    by_cases hw : AlgebraicIndependent ℂ w
    · exact ⟨m + 1, w, fun j => Submodule.subset_span (mem_range_self j), hw, fun i =>
        isIntegral_algebraMap (x := (⟨w i, Algebra.subset_adjoin (mem_range_self i)⟩ : Algebra.adjoin ℂ (range w)))⟩
    rw [algebraicIndependent_iff] at hw
    push Not at hw
    obtain ⟨P, hP, hP₀⟩ := hw
    obtain ⟨z, hz₀, hz⟩ := mvpoly_poly_tot_deg_ne_zero_lem_8 hP₀ 0
    obtain ⟨k, v, core_arithmetic_eq_lem_15176, hi, hint⟩ := ih fun i => w i.succ - z i.succ • (z 0)⁻¹ • w 0
    refine ⟨k, v, fun j => Submodule.span_le.2 ?_ (core_arithmetic_eq_lem_15176 j), hi, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact sub_mem (Submodule.subset_span (mem_range_self _))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))))
    let c : Fin (m + 1) → integralClosure (Algebra.adjoin ℂ (range v)) R :=
      Fin.cons 0 fun i => ⟨w i.succ - z i.succ • (z 0)⁻¹ • w 0, hint i⟩
    have hc : ∀ i, algebraMap _ R (c i) + z i • (z 0)⁻¹ • w 0 = w i := by
      refine Fin.cases ?_ fun i => ?_
      · simp [c, smul_smul, hz₀]
      · simp [c]
    have hu : IsIntegral (Algebra.adjoin ℂ (range v)) ((z 0)⁻¹ • w 0) :=
      isIntegral_trans _ (matrix_linear_eq_of_mvpoly_poly_lem_446 (c := c) hz (by simpa only [hc] using hP))
    intro i
    rw [← hc i]
    exact (c i).2.add (hu.smul _)

theorem card_le_lem_946 [IsDomain R] {ι : Type} {w : ι → R} (hw : Algebra.adjoin ℂ (range w) = ⊤) {k m : ℕ}
    {v : Fin k → R} (core_arithmetic_eq_lem_15176 : ∀ i, IsIntegral (Algebra.adjoin ℂ (range v)) (w i)) {y : Fin m → R}
    (hy : AlgebraicIndependent ℂ y) : m ≤ k := by
  have core_arithmetic_eq_lem_7230 : ∀ x : R, IsIntegral (Algebra.adjoin ℂ (range v)) x := fun x => by
    have hx : x ∈ Algebra.adjoin ℂ (range w) := hw ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact core_arithmetic_eq_lem_15176 i
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply ℂ (Algebra.adjoin ℂ (range v)) R]
      exact isIntegral_algebraMap
    | add _ _ _ _ h h' => exact h.add h'
    | mul _ _ _ _ h h' => exact h.mul h'
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (range v)) R := ⟨fun x => (core_arithmetic_eq_lem_7230 x).isAlgebraic⟩
  have h := (hy.cardinalMk_le_trdeg.trans (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (range v))).trans
    Cardinal.mk_range_le
  simpa using h

private theorem norm_le_lem_1106 {k : ℕ} {v : Fin k → R} {a : R} (ha : a ∈ Algebra.adjoin ℂ (range v)) :
    ∃ C : ℝ, ∀ φ : R →ₐ[ℂ] ℂ, (∀ j, ‖φ (v j)‖ ≤ 1) → ‖φ a‖ ≤ C := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ⟨1, fun _ h => h j⟩
  | algebraMap r => exact ⟨‖r‖, fun φ _ => by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨C, h⟩ := h
    obtain ⟨C', h'⟩ := h'
    exact ⟨C + C', fun φ hφ => by rw [map_add]; exact norm_add_le_of_le (h φ hφ) (h' φ hφ)⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨C, h⟩ := h
    obtain ⟨C', h'⟩ := h'
    exact ⟨C * C', fun φ hφ => by rw [map_mul]; exact norm_mul_le_of_le (h φ hφ) (h' φ hφ)⟩

theorem norm_le_lem_66 {k : ℕ} {v : Fin k → R} {u : R} (hu : IsIntegral (Algebra.adjoin ℂ (range v)) u) :
    ∃ C : ℝ, ∀ φ : R →ₐ[ℂ] ℂ, (∀ j, ‖φ (v j)‖ ≤ 1) → ‖φ u‖ ≤ C := by
  obtain ⟨p, hp, hu⟩ := hu
  choose C hC using fun i => norm_le_lem_1106 (p.coeff i).2
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), C i, fun φ hφ => ?_⟩
  have h := congrArg φ hu
  rw [Polynomial.eval₂_eq_sum_range, map_sum, map_zero] at h
  simp only [map_mul, map_pow] at h
  have h' := norm_sum_le_lem_68 (c := fun i => φ (algebraMap _ R (p.coeff i))) h
  rw [hp.coeff_natDegree, map_one, map_one, norm_one, one_mul] at h'
  exact h'.trans (Finset.sum_le_sum fun i _ => hC i φ hφ)

end Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs896
