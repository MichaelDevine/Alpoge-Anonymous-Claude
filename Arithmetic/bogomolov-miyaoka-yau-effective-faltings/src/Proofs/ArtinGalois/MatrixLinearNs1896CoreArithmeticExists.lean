import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem core_arithmetic_exists_of_abs_lem {Ω K F : Type} [Field Ω] [Field K] [Field F] [Algebra Ω F] [Algebra F K] {l : List F}
    (h : PolynomialRingsNs910 Ω l) (m : ℕ) : ∃ z : List F, PolynomialRingsNs910 Ω z ∧ artinGaloisDef_1180 K z = (m : ℚ) • artinGaloisDef_1180 K l ∧ z.length = m * l.length := by
  induction m with
  | zero => exact ⟨[], by simp [PolynomialRingsNs910], by simp [artin_galois_eq_zero_lem_518], by simp⟩
  | succ m ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    refine ⟨z ++ l, fun u hu => (List.mem_append.mp hu).elim (h1 u) (h u), ?_, by rw [List.length_append, h3]; ring⟩
    rw [artin_galois_eq_lem_8302, h2]; push_cast; module

theorem norm_prod_le_of_sum_lem {K σ : Type} [Field K] [Fintype σ] (f : ArtinGaloisNs28 K →ₗ[ℚ] ℝ) (M : σ → ArtinGaloisNs28 K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ α : σ →₀ ℕ, |f (mono M α)| ≤ c * (∑ i, α i : ℕ) := by
  refine ⟨∑ i, |f (M i)|, by positivity, fun α => ?_⟩
  rw [mono, map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, Rat.smul_def, abs_mul, mul_comm, Rat.cast_natCast, Nat.abs_cast]
  gcongr
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem polynomial_rings_eq_lem_3270 : IsWittSubspaceEqPred344 := by
  intro ⟨hC, hA⟩ h_step_hyp_34422 h_step_hyp_7180 h_step_hyp_58680 h_eq_hyp_6304 h_step_hyp_22306 hTop h_step_hyp_16018 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc hσ X
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, artin_galois_le_lem_818, hH, -, hd⟩ := h_step_hyp_58680 L Ω K t x ht hx B hB W σ o G e M hc o M hc X
  obtain ⟨S₀, hW⟩ := h_eq_hyp_6304 Ω F σ _ fun i => ⟨(hH i).2.1, (hd i).1⟩
  have n0 := (hW hσ.some).1
  obtain ⟨l₀, R, h_step_hyp_27674, nR, zmodDef_400⟩ := h_step_hyp_7180 L Ω K t x ht hx F y hy S₀ n0
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ hW
  obtain ⟨D, hD⟩ : ∃ D, D = core_arithmetic_eq_lem_154 K S₀ - artinGaloisDef_1180 K l₀ := ⟨_, rfl⟩
  obtain ⟨c, c0, hc'⟩ := norm_prod_le_of_sum_lem (B D) fun i => M i + X
  have d1 := matrix_linear_lt_lem_2 hC hx hy
  refine ⟨2 * genus Ω F + |B (convex_measure_eq_lem_120 K t) D| + (2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length)),
    fun m I hI h1 h2 => ?_⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := core_arithmetic_exists_of_abs_lem (K := K) artin_galois_le_lem_818 m
  have coreArithmeticDef_782 : ∀ α : I, mono M α + ((m : ℚ) • X + D) = mono (fun i => M i + X) α + D := fun α => by
    rw [sum_eq_lem_2134, (hI α α.2).1, add_assoc]
  have coreArithmeticDef_430 : (m : ℚ) • X + D + artinGaloisDef_1180 K (l₀ ++ z) = core_arithmetic_eq_lem_154 K S₀ + (m : ℚ) • (X + artinGaloisDef_1180 K l) := by
    rw [artin_galois_eq_lem_8302, matrix_linear_ne_zero_lem_38, hD]; module
  obtain ⟨ν, U, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320⟩ := h_step_hyp_16018 L Ω K t x ht hx B hB F y hy _ I _ _
    (h_step_hyp_22306 L Ω K t x ht hx F W σ o G e M hc m I).1 (l₀ ++ z) ((m : ℚ) • X + D) _ trivial
    (fun u hu => (List.mem_append.mp hu).elim (h_step_hyp_27674 u) (matrix_linear_mem_lem_1776 u)) (fun α => by
      rw [coreArithmeticDef_782]
      refine ⟨(PolynomialRingsNs30.mono (fun i => ((artin_galois_eq_lem_7160 (hH i).2.1).core_arithmetic_prop_lem_12 (artin_galois_eq_lem_4300 l)).congr fun V hV => ?_) _).add
        (hD ▸ (artin_galois_eq_lem_7160 n0).core_arithmetic_prop_lem_12 (artin_galois_eq_lem_4300 l₀)), ?_⟩
      · rw [artin_galois_eq_lem_2674, (hH i).2.2 V hV, ← artin_galois_eq_lem_2674]; congr 1; abel
      · have a1 := h1 α α.2
        have a2 := neg_abs_le (B (convex_measure_eq_lem_120 K t) D)
        have a3 : 0 ≤ 2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length) := by positivity
        have polynomial_rings_le_lem_1128 : (0 : ℝ) ≤ genus Ω F := by positivity
        rw [sum_eq_lem_42, map_add]
        nlinarith) (by rw [coreArithmeticDef_430]; exact hT m I hI)
  have IsCoreArithmeticLePred400 : (1 : ℝ) ≤ I.card := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · simp at h2
    · exact_mod_cast h.card_pos
  have linear_recurrence_eq_lem_844 : ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) - (2 * c * m + |B D D|) * I.card ≤
      ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) := by
    have : (2 * c * m + |B D D|) * I.card = ∑ _α : I, (2 * c * m + |B D D|) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_coe_sort I, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have a1 := (abs_le.mp (hc' α)).1
    rw [(hI α α.2).1] at a1
    rw [coreArithmeticDef_782]
    generalize mono (fun i => M i + X) α = N at a1 ⊢
    simp only [map_add, LinearMap.add_apply, hB.symm N D]
    linarith [neg_abs_le (B D D)]
  obtain ⟨φ, h0, hφ⟩ := h_step_hyp_34422 L Ω K t x ht hx _ _ ν U linear_recurrence_eq_lem_486 (by
    refine lt_of_lt_of_le ?_ linear_recurrence_eq_lem_320
    simp only [sum_eq_lem_42]
    rw [← Finset.sum_div, ← Finset.mul_sum, List.length_append, matrix_linear_mem_lem_616]
    push_cast
    generalize ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) = Q at linear_recurrence_eq_lem_844 ⊢
    have m0 : (0 : ℝ) ≤ m := by positivity
    have a0 : 0 ≤ (2 * genus Ω F + |B (convex_measure_eq_lem_120 K t) D|) * (m + 1) * I.card := by positivity
    have a1 : 0 ≤ (2 * c + |B D D| * m) * I.card := by positivity
    have a2 : 2 * (|C₁| + l₀.length + l.length) * (m + 1) * I.card < Q := by linarith
    have a3 : C₁ * (m + 1) * I.card ≤ |C₁| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    have polynomial_rings_le_lem_1128 : ((l₀.length : ℝ) + l.length) * (m + 1) * 1 ≤ (l₀.length + l.length) * (m + 1) * I.card := by gcongr
    have polynomial_rings_le_lem_1056 : 0 ≤ Q := le_trans (by positivity) a2.le
    have polynomial_rings_exists_lem_148 : (0 : ℝ) ≤ l₀.length * m + l.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right d1 polynomial_rings_le_lem_1056])
  obtain ⟨r, hr, abelianHeightsDef_526⟩ := id nR
  refine ⟨algebraMap F K r • map (algebraMap F K) φ, smul_ne_zero (by simpa using abelianHeightsDef_526)
    (fun h => h0 (map_injective _ (algebraMap F K).injective (by rw [h, map_zero]))), fun V hV => ?_⟩
  refine witt_subspace_iff_lem_2 _ ?_ (hφ V hV).2
  rw [core_arithmetic_le_lem_6606, hD, artin_galois_eq_lem_2674, zmodDef_400 V hV, core_arithmetic_le_lem_6606, div_mul_cancel_left₀ (artin_galois_ne_zero_lem_692 _ V), mul_left_comm]
  exact mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (val_le_lem_96 nR V hr) zero_le)

end Arithmetic2.Parshin.MatrixLinearNs1896
