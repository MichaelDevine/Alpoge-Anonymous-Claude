import Proofs.CoreArithmetic.SchemesCurvesNs324CoreArithmeticMem
import Proofs.ArtinGalois.CombinatoricsGraphNs624ArtinGaloisMem
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights.P.CoreArithmeticNs3236
open Matrix PolynomialRingsNs410 CoreArithmeticNs1168.K TorsionPoints.P.CoreArithmeticNs2228 CanonicalHeights.P.CombinatoricsGraphNs624
open TorsionPoints (IsAbsPropPred2)

theorem core_arithmetic_le_lem_5490 (d w k a c e e' : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (hb : 1 ≤ a) (he : 9 * (1 + w) * (a + c) ≤ e) (complexAnalyticDef_42 : e ≤ e')
    (t : ℝ) (h : 1 ≤ (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0)) :
    (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0) ≤ (2 * (d : ℝ)) ^ e' * t := by
  simpa using SchemesCurvesNs324.core_arithmetic_le_lem_4378 0 d w k a a c e' hd hk le_rfl hb (he.trans complexAnalyticDef_42) t (by simpa using h)

theorem abelian_heights_le_lem_112 (m g : ℕ) (hm : 5 ≤ m) : 2 * (8 * g) ≤ ack m g := by
  have h := ack_add_one_sq_lt_ack_add_three 2 g
  rw [ack_two] at h
  exact le_trans (by nlinarith) (h.trans (ack_le_ack hm le_rfl))

theorem artin_galois_exists_of_submodule_lem {E G : Type} [AddCommGroup E] [AddCommGroup G] {Λ : AddSubgroup E} {u : AddSubgroup (E × G)}
    (ker : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (N : E →+ E) (hN : ∀ l ∈ Λ, N l ∈ Λ) {S : Set G}
    (h : ∀ a ∈ S, ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u) (z : E) (a : G)
    (ha : a ∈ AddSubgroup.closure S) (hz : (z, a) ∈ u) : ∃ a' ∈ AddSubgroup.closure S, (N z, a') ∈ u := by
  obtain ⟨w, a', h1, h2, h3⟩ : ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u := by
    clear hz
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by rw [map_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      obtain ⟨w, b', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hb
      exact ⟨z + w, a' + b', add_mem h1 linear_recurrence_eq_lem_486, add_mem h2 linear_recurrence_eq_lem_500, by rw [map_add]; exact add_mem h3 linear_recurrence_eq_lem_320⟩
    | neg a _ ha =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      exact ⟨-z, -a', neg_mem h1, neg_mem h2, by rw [map_neg]; exact neg_mem h3⟩
  have := add_mem ((ker _).2 (hN _ ((ker (z - w)).1 (by simpa using sub_mem hz h2)))) h3
  exact ⟨a', h1, by simpa using this⟩

theorem polynomial_rings_exists_lem_118 {h : ℕ} {W N : MatrixLinearNs2372.ArtinGaloisNs1088 h} (hN : ∀ a ∈ SchemesCurvesNs286.T.CoreArithmeticNs1946 h, ∃ a' ∈ SchemesCurvesNs286.T.CoreArithmeticNs1946 h, convex_measure_exists_lem_240 W a' = N *ᵥ convex_measure_exists_lem_240 W a) :
    ∃ y : PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h), (∀ a, convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem (y a)) = N *ᵥ convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem a)) ∧ ∀ l ∈ MatrixLinearNs2444 (Fin h), y l ∈ MatrixLinearNs2444 (Fin h) := by
  have key : ∀ k : MatrixLinearNs2372.artinGaloisDef_1040 h, ∃ m : MatrixLinearNs2372.artinGaloisDef_1040 h → ℤ, (MatrixLinearNs2372.matrixDef_792 W *ᵥ fun i => (m i : ℂ)) = (N * MatrixLinearNs2372.matrixDef_792 W) *ᵥ Pi.single k 1 := fun k => by
    obtain ⟨_, m, e⟩ := hN _ (SchemesCurvesNs286.T.SchemesCurvesNs448.schemes_curves_iff_lem_202.2 (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 (abs_lt_lem_346.2 ⟨Pi.single k 1, rfl⟩)))
    obtain ⟨l, rfl⟩ := SchemesCurvesNs286.T.SchemesCurvesNs448.schemes_curves_iff_lem_202.1 m
    have e1 : polynomial_rings_ne_zero_of_matrix_abs_lem l = sumDef fun i => ((Sum.elim l.2 (-l.1) i : ℤ) : ℝ) := by ext <;> simp [sumDef, polynomial_rings_ne_zero_of_matrix_abs_lem]
    rw [e1, artin_galois_eq_lem_7184, core_arithmetic_eq_lem_3100, mulVec_mulVec] at e
    refine ⟨Sum.elim l.2 (-l.1), Eq.trans ?_ (e.trans ?_)⟩
    · simp only [Complex.ofReal_intCast]
    · congr 1
      ext i
      by_cases q : i = k <;> simp [Pi.single_apply, q]
  choose m hm using key
  have e : MatrixLinearNs2372.matrixDef_792 W * IsAbsPropPred2 ℂ (of m)ᵀ = N * MatrixLinearNs2372.matrixDef_792 W := by
    ext i k
    have := congrFun (hm k) i
    rw [mulVec_single_one] at this
    exact this
  refine ⟨artinGaloisDef_58 (of m)ᵀ, fun a => ?_, artin_galois_mem_lem_1376 _⟩
  obtain ⟨y, rfl⟩ := co.surjective a
  rw [artin_galois_eq_lem_9192, core_arithmetic_eq_lem_3100, core_arithmetic_eq_lem_3100, mulVec_mulVec, ← e, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

end CanonicalHeights.P.CoreArithmeticNs3236
