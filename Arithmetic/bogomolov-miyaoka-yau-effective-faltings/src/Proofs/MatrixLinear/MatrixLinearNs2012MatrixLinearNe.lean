import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing WithZero
open scoped Classical LaurentSeries
namespace MatrixLinearNs526
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem matrix_linear_ne_zero_lem_308 {P : CoreArithmeticNs226 K L} {u : L} (h : P.nat_deg_exists_lem u = 1) : P.1 u = exp (-1) := by
  have u0 : u ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at h
  rw [P.sum_eq_zero_lem_206 u0, h]

theorem matrix_linear_le_lem_42 {P x : CoreArithmeticNs226 K L} {k : ℕ} {z : L} (hz : z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 x)) (h : P ≠ x) : P.1 z ≤ 1 := by
  simpa [Finsupp.single_eq_of_ne h] using artin_galois_iff_lem_392.1 hz P

theorem exp_le_lem_420 {x : CoreArithmeticNs226 K L} {k : ℕ} {z : L} (hz : z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 x)) : x.1 z ≤ exp (k : ℤ) := by
  simpa using artin_galois_iff_lem_392.1 hz x

theorem coeff_eq_zero_lem (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (l : ℤ) : (J (a • z)).coeff l = a * (J z).coeff l := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

variable [IsAlgClosed K] [CoreArithmeticNs2252 K L]

theorem polynomial_rings_eq_zero_lem_8 {y : L} (h : ∀ P : CoreArithmeticNs226 K L, P.1 y ≤ 1) {P : CoreArithmeticNs226 K L} (hP : P.1 y < 1) : y = 0 := by
  have : y ∈ matrixDef_200 (-IsConvexMeasureExistsPred2 P) := artin_galois_iff_lem_392.2 fun R => by
    rcases eq_or_ne R P with rfl | c
    · simpa using MatrixLinearNs398.val_lt_of_irred_lem.1 hP
    · simpa [Finsupp.single_eq_of_ne c] using h R
  rwa [matrix_linear_eq_of_deg_lem_10 (by simp), Submodule.mem_bot] at this

variable [CharZero K] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} {ν : ArtinGaloisNs3152 W f Q} {i : Fin m}
  {k : ℕ} {z : L} (h : WittSubspaceStruct36) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem matrix_linear_mem_lem_2654 (ht : ν.ConvexMeasureAlgebraNs) (hz : z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 (Q i))) (hV : z ∈ (ν.core_arithmetic_eq_lem_14220 i).1.V) :
    z * convexMeasureDef_242 (Q i) f ^ k ∈ wittSubspaceDef_1042 ν i := by
  obtain ⟨⟨o, u, -⟩, -, p, -⟩ := h.val_fld_1552 K L W hW f m Q ν ht i
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := (p _).1 u
  refine (p _).2 ⟨mul_mem hV (pow_mem u1 k), fun P hP => ?_⟩
  rw [map_mul, map_pow]
  rcases eq_or_ne P (Q i) with rfl | c
  · rw [matrix_linear_ne_zero_lem_308 o]
    refine (mul_le_mul_left (exp_le_lem_420 hz) _).trans_eq ?_
    rw [← exp_nsmul, ← exp_add]; simp
  · exact mul_le_one' (matrix_linear_le_lem_42 hz c) (pow_le_one' (core_arithmetic_eq_lem_20322 P hP) k)

theorem val_iff_lem_444 (hz : z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 (Q i))) (hV : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, z ∈ V.V) {U : ValuationSubring L}
    (hU : WittSubspaceWeightNs2 W U) (hf : ¬ ConvexMeasureNs1152 K U f) (c : core_arithmetic_eq_lem_236 W f U ≠ wittSubspaceDef_1042 ν i) : z ∈ core_arithmetic_eq_lem_236 W f U :=
  h.locality K L W hW f ν.tr U hU hf z (fun b hb _ => hV _ hb) fun P hP => matrix_linear_le_lem_42 hz fun e =>
    c (by rw [← hP, e]; exact (ν.centre i).symm)

theorem coeff_iff_lem_18 (ht : ν.ConvexMeasureAlgebraNs) {J : L →ₐ[K] K⸨X⸩} (matrix_eq_zero_lem_168 : ArtinGaloisNs134 (Q i) (convexMeasureDef_242 (Q i) f) J)
    (hz : z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 (Q i))) (hV : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, z ∈ V.V) (hc : ∀ l ≤ 0, W.valuation ((J z).coeff l) < 1) :
    ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef z = 0 := by
  obtain ⟨⟨-, u, o⟩, one, p, -⟩ := h.val_fld_1552 K L W hW f m Q ν ht i
  obtain ⟨_, _, bV, matrix_det_ne_zero_of_lin_indep_lem_4, -⟩ := h.basic K L W hW
  have z0 := hV _ (ν.prop_fld_576 i)
  have a0 : (ν.core_arithmetic_eq_lem_14220 i).2.1 ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z) < 1 := by
    have := ((h.val_fld_6208 K L W hW f m Q ν ht i J matrix_eq_zero_lem_168 _ (matrix_linear_mem_lem_2654 h hW ht hz z0)).2 (k + 1)).1 fun l hl => by
      have := ((h.val_fld_4066 K L _ _).2 J matrix_eq_zero_lem_168 z).2.2 k (l - k)
      rw [zpow_natCast, sub_add_cancel] at this
      rw [this]
      exact hc _ (by omega)
    have u1 := ((p _).1 u).1
    rw [Comp2.zmod_le_lem_74 _ z0 (pow_mem u1 k), Comp2.abs_sum_le_lem_66 _ u1, map_mul, map_pow, matrix_linear_ne_zero_lem_308 o, ← exp_nsmul,
      ← le_div_iff₀ exp_pos, ← exp_sub] at this
    refine MatrixLinearNs398.val_lt_of_irred_lem.2 (this.trans_eq ?_)
    congr 1; simp
  have artin_galois_mem_of_mvpoly_poly_lem_12 : ∀ b : MatrixLinearNs118 L W, b.core_arithmetic_eq_lem_236 f ≠ wittSubspaceDef_1042 ν i → z ∈ b.core_arithmetic_eq_lem_236 f := fun b c =>
    val_iff_lem_444 h hW hz hV (matrix_det_ne_zero_of_lin_indep_lem_4 b).1 ((matrix_det_ne_zero_of_lin_indep_lem_4 b).2 f).1 c
  have reg : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.2.1 (b.1.zmodZmodDef z) ≤ 1 := fun b hb => by
    by_cases c : b.core_arithmetic_eq_lem_236 f = wittSubspaceDef_1042 ν i
    · rw [one b hb c]; exact a0.le
    · exact (((matrix_det_ne_zero_of_lin_indep_lem_4 b).2 z).2.1.1 ((h.val_fld_5898 K L W hW f ν.tr _ (matrix_det_ne_zero_of_lin_indep_lem_4 b).1).2.2.1 (artin_galois_mem_of_mvpoly_poly_lem_12 b c))).2
  have zero : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.2.1 (b.1.zmodZmodDef z) < 1 → b.1.zmodZmodDef z = 0 := fun b hb hl => by
    have := (bV b.1).1
    exact polynomial_rings_eq_zero_lem_8 (fun P => reg ⟨b.1, P⟩ hb) hl
  have := h.connected K L W hW f ν.tr {V ∈ tot_deg_sum_prod_exists_lem W f | V.zmodZmodDef z = 0} (fun _ a => a.1)
    ⟨_, ν.prop_fld_576 i, zero _ (ν.prop_fld_576 i) a0⟩ fun b b' hb hb' e => by
      by_cases c : b.core_arithmetic_eq_lem_236 f = wittSubspaceDef_1042 ν i
      · rw [one b' hb' (e ▸ c), ← one b hb.1 c]; exact hb
      · have := ((h.val_fld_5898 K L W hW f ν.tr _ (matrix_det_ne_zero_of_lin_indep_lem_4 b).1).2.2.2.2.2.2.2.1 _ (matrix_det_ne_zero_of_lin_indep_lem_4 b').1).1 e z (artin_galois_mem_of_mvpoly_poly_lem_12 b c)
        exact ⟨hb', zero b' hb' (((matrix_det_ne_zero_of_lin_indep_lem_4 b').2 z).2.2.1 (this.2 (((matrix_det_ne_zero_of_lin_indep_lem_4 b).2 z).2.2.2 ⟨hV _ hb.1, by
          rw [hb.2]; simp⟩))).2⟩
  exact fun V a => (this.ge a).2

theorem matrix_linear_mem_of_coeff_lem_10 (ht : ν.ConvexMeasureAlgebraNs) {J : L →ₐ[K] K⸨X⸩} (matrix_eq_zero_lem_168 : ArtinGaloisNs134 (Q i) (convexMeasureDef_242 (Q i) f) J)
    (hz : z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 (Q i))) (hc : ∀ l ≤ 0, (J z).coeff l ∈ W) : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, z ∈ V.V := by
  obtain ⟨-, -, bV, -⟩ := h.basic K L W hW
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  choose a ha using fun V => (bV V).2.1 z
  obtain ⟨V₀, h₀, IsMatrixLinearLePred76⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  have key : ∀ (c : K) V, c * a V ∈ W → c • z ∈ V.V := fun c V e => by
    rw [← V.V.valuation_le_one_iff, Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, V.V.valuation_le_one_iff]
    exact (V.above _).2 e
  rcases le_or_gt (W.valuation (a V₀)) 1 with c | c
  · intro V hV
    simpa using key 1 V (by rw [one_mul, ← W.valuation_le_one_iff]; exact (IsMatrixLinearLePred76 V hV).trans c)
  have p := zero_lt_one.trans c
  have a0 : a V₀ ≠ 0 := fun e => by simp [e] at p
  refine absurd (coeff_iff_lem_18 h hW ht matrix_eq_zero_lem_168 (Submodule.smul_mem _ (a V₀)⁻¹ hz) (fun V hV => key _ V ?_)
    (fun l hl => ?_) V₀ h₀) (V₀.val_iff_lem_198.2 ?_)
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ p]; exact IsMatrixLinearLePred76 V hV
  · rw [coeff_eq_zero_lem, map_mul, map_inv₀, inv_mul_lt_one₀ p]
    exact ((W.valuation_le_one_iff _).2 (hc l hl)).trans_lt c
  · rw [Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one]

end MatrixLinearNs526
open MatrixLinearNs526

theorem matrix_linear_eq_lem_10870 (h : WittSubspaceStruct36) : MatrixLinearNs2012.MatrixLinearNs1024 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J matrix_eq_zero_lem_168 k z hz hc
  have hV := matrix_linear_mem_of_coeff_lem_10 h hW ht matrix_eq_zero_lem_168 hz hc
  refine ⟨matrix_linear_mem_lem_2654 h hW ht hz (hV _ (ν.prop_fld_576 i)), fun j => ?_⟩
  rcases eq_or_ne j i with rfl | c
  · rcases le_or_gt ((Q j).1 z) 1 with e | e
    · have := ((h.val_fld_4066 K L _ _).2 J matrix_eq_zero_lem_168 z).2.1 0 e
      rw [zpow_zero, mul_one] at this
      exact this ▸ hc _ (by simp)
    · rw [CoreArithmeticNs226.artin_galois_iff_lem_592 _ e]; exact zero_mem _
  · obtain ⟨a, b⟩ := (h.basic K L W hW).2.2.2.2 (Q j)
    refine ((b z).2.1.1 ((h.val_fld_5898 K L W hW f ν.tr _ a).2.2.1 (val_iff_lem_444 (ν := ν) h hW hz hV a (b f).1 fun e =>
      c (ν.inj ?_)))).2
    exact (h.val_fld_1552 K L W hW f m Q ν ht i).2.1 _ (ν.prop_fld_576 j) ((ν.centre j).trans e)

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
