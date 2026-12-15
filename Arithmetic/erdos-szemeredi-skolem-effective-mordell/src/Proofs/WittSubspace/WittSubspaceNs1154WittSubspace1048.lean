import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEqPart4
import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520
import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128
import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1154

open Complex Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522 MvPolynomial

variable {g : ℕ}

def wittSubspaceDef_1048 (M : ℕ) (c : CoreArithmeticNs3768 g M) : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / M

def matrixDef_66 (M : ℕ) (c : CoreArithmeticNs3768 g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

theorem witt_subspace_eq_of_matrix_lem_36 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) :
    matrixDef_362 M τ w c = ex (wittSubspaceDef_1048 M c ⬝ᵥ τ *ᵥ wittSubspaceDef_1048 M c +
      2 * (wittSubspaceDef_1048 M c ⬝ᵥ (w + matrixDef_66 M c))) *
      matrixLinearDef_20 τ (w + τ *ᵥ wittSubspaceDef_1048 M c + matrixDef_66 M c) := by
  unfold matrixDef_362 matrixLinearDef_20
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← matrix_linear_eq_lem_4958]
  unfold ex
  set a := wittSubspaceDef_1048 M c with ha
  set b := matrixDef_66 M c with hb
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (fun i => (n i : ℂ)) + a := rfl
  have hz : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + b := rfl
  simp only [hu, hz, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add]
  rw [matrix_linear_eq_lem_12170 hτ a (fun i => (n i : ℂ))]
  ring_nf

end Arithmetic2.AbelianHeights.WittSubspaceNs1154


noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1154

open Complex Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522 MvPolynomial

variable {g : ℕ}

theorem witt_subspace_eq_lem_1734 {M : ℕ} (c : CoreArithmeticNs3768 g M) : artinGaloisDef_132 (IsConvexMeasureExistsPred2 (n := Fin g) c).1 = wittSubspaceDef_1048 M c := by
  funext j; simp [artinGaloisDef_132, IsConvexMeasureExistsPred2, wittSubspaceDef_1048]

theorem matrix_eq_lem_1762 {M : ℕ} (c : CoreArithmeticNs3768 g M) : artinGaloisDef_132 (IsConvexMeasureExistsPred2 (n := Fin g) c).2 = matrixDef_66 M c := by
  funext j; simp [artinGaloisDef_132, IsConvexMeasureExistsPred2, matrixDef_66]

theorem witt_subspace_eq_of_matrix_lem_62 {M : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) :
    convex_measure_exists_lem_240 Ω (IsConvexMeasureExistsPred2 c) = Ω *ᵥ wittSubspaceDef_1048 M c + matrixDef_66 M c := by
  rw [convex_measure_exists_lem_240, witt_subspace_eq_lem_1734, matrix_eq_lem_1762]

theorem witt_subspace_eq_of_matrix_lem_138 {m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : Ω.IsSymm) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g m) :
    abelianHeightsDef_556 m Ω z c = ex (-(wittSubspaceDef_1048 m c ⬝ᵥ matrixDef_66 m c)) *
      matrixDef_362 m Ω ((m : ℂ) • z) c := by
  rw [witt_subspace_eq_of_matrix_lem_36 h_step_hyp_61992, ← mul_assoc, ← matrix_linear_eq_lem_4958, abelianHeightsDef_556, witt_subspace_eq_lem_1734, witt_subspace_eq_of_matrix_lem_62]
  congr 2
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring_nf
  · abel

theorem matrix_linear_eq_lem_9638 {N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) (c : CoreArithmeticNs3768 g N) :
    core_arithmetic_nonempty_lem N Ω a c = ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a - wittSubspaceDef_1048 N c ⬝ᵥ matrixDef_66 N c) *
      matrixDef_362 N Ω (convex_measure_exists_lem_240 Ω a) c := by
  rw [witt_subspace_ne_zero_lem_248 h, witt_subspace_eq_of_matrix_lem_36 h.1, ← mul_assoc, ← matrix_linear_eq_lem_4958, mvpoly_poly_eq_lem_4, CoreArithmeticNs1748, ← mul_assoc, ← matrix_linear_eq_lem_4958]
  have hper : convex_measure_exists_lem_240 Ω (a + IsConvexMeasureExistsPred2 c) = convex_measure_exists_lem_240 Ω a + Ω *ᵥ wittSubspaceDef_1048 N c + matrixDef_66 N c := by
    simp only [convex_measure_exists_lem_240, Prod.fst_add, Prod.snd_add, analytic_eq_lem_52, mulVec_add, witt_subspace_eq_lem_1734, matrix_eq_lem_1762]; abel
  have hs : ((sym (IsConvexMeasureExistsPred2 c) a : ℝ) : ℂ) = artinGaloisDef_132 (IsConvexMeasureExistsPred2 (n := Fin g) c).1 ⬝ᵥ artinGaloisDef_132 a.2 - artinGaloisDef_132 (IsConvexMeasureExistsPred2 (n := Fin g) c).2 ⬝ᵥ artinGaloisDef_132 a.1 := by
    simp [sym, artinGaloisDef_132, dotProduct]
  rw [hper]
  congr 1
  rw [Complex.ofReal_one, one_mul, hs, Prod.fst_add, analytic_eq_lem_52, witt_subspace_eq_lem_1734, matrix_eq_lem_1762]
  set x := wittSubspaceDef_1048 N c
  set y := matrixDef_66 N c
  simp only [convex_measure_exists_lem_240, add_dotProduct, dotProduct_add]
  rw [matrix_linear_eq_lem_12170 h.1 (artinGaloisDef_132 a.1) x, dotProduct_comm (artinGaloisDef_132 a.1) y]
  ring_nf

end Arithmetic2.AbelianHeights.WittSubspaceNs1154


noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1154

open Complex Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522 MvPolynomial

variable {g : ℕ}

theorem polynomial_rings_exists_lem_716 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (z : Fin g → ℂ) : ∃ a : V (Fin g), convex_measure_exists_lem_240 Ω a = z := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  exact ⟨P.symm z, by rw [← hP]; simp⟩

theorem witt_subspace_eq_lem_2032 : IsMatrixNeZeroPred4 := by
  intro g N τ z hN hN2 hτ
  have h : MatrixLinearNs1282 τ := hτ
  obtain ⟨a, rfl⟩ := polynomial_rings_exists_lem_716 h z
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h (even_iff_two_dvd.2 hN2) hN.ne' a)
  intro e
  apply hc
  have e' := congrFun e c
  simp only [matrixMatrixDef_128, Pi.zero_apply] at e'
  rw [matrix_linear_eq_lem_9638 h, e', mul_zero, Pi.zero_apply]

theorem witt_subspace_lt_lem_50 : IsMatrixExistsPred122 := by
  intro g τ hτ z
  exact Function.ne_iff.1 (witt_subspace_eq_lem_2032 g 2 τ z two_pos dvd_rfl hτ)

def IsMatrixLtPred20 {N : ℕ} (hN : 0 < N) (c : CoreArithmeticNs3768 g 2) : CoreArithmeticNs3768 g N :=
  (fun j => ⟨N / 2 * (c.1 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.1 j).isLt))
      (by omega)⟩,
    fun j => ⟨N / 2 * (c.2 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.2 j).isLt))
      (by omega)⟩)

theorem witt_subspace_eq_of_matrix_lem_100 {N : ℕ} (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g 2) : matrixDef_362 N τ w (IsMatrixLtPred20 hN c) = matrixDef_362 2 τ w c := by
  have key : ∀ x : ℕ, ((N / 2 * x : ℕ) : ℂ) / N = (x : ℂ) / 2 := by
    intro x
    obtain ⟨k, rfl⟩ := hN2
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    field_simp
  simp only [matrixDef_362, IsMatrixLtPred20, key]
  norm_num

end Arithmetic2.AbelianHeights.WittSubspaceNs1154


noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1154

open Complex Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522 MvPolynomial

variable {g : ℕ}

theorem witt_subspace_eq_lem_2102 : IsLinIndepMatrixDerivLtPred := by
  intro g N τ z hN hN2 hτ
  have h : MatrixLinearNs1282 τ := hτ
  have val_iff_lem_160 : Differentiable ℂ (abelianHeightsDef_556 2 τ) := differentiableOn_univ.1
    (analytic_eq_of_diff_on_diff_lem_10 (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => τ) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  have e2 : ∀ (c : CoreArithmeticNs3768 g 2) (w : Fin g → ℂ), matrixDef_362 2 τ w c =
      ex (wittSubspaceDef_1048 2 c ⬝ᵥ matrixDef_66 2 c) * abelianHeightsDef_556 2 τ ((2 : ℂ)⁻¹ • w) c := by
    intro c w
    rw [witt_subspace_eq_of_matrix_lem_138 h.1, ← mul_assoc, ← matrix_linear_eq_lem_4958, smul_smul]
    norm_num [ex]
  set D := fderiv ℂ (abelianHeightsDef_556 2 τ) ((2 : ℂ)⁻¹ • z) with h_step_hyp_8568
  have hd : ∀ (c : CoreArithmeticNs3768 g 2) (v : Fin g → ℂ),
      fderiv ℂ (fun w => matrixDef_362 N τ w (IsMatrixLtPred20 hN c)) z v =
        ex (wittSubspaceDef_1048 2 c ⬝ᵥ matrixDef_66 2 c) * D ((2 : ℂ)⁻¹ • v) c := by
    intro c v
    have hf : (fun w => matrixDef_362 N τ w (IsMatrixLtPred20 hN c)) = fun w =>
        ex (wittSubspaceDef_1048 2 c ⬝ᵥ matrixDef_66 2 c) * abelianHeightsDef_556 2 τ ((2 : ℂ)⁻¹ • w) c := by
      funext w; rw [witt_subspace_eq_of_matrix_lem_100 hN hN2, e2]
    have hi : HasFDerivAt (fun w : Fin g → ℂ => (2 : ℂ)⁻¹ • w) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _) z :=
      ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ)).hasFDerivAt
    have hD : HasFDerivAt (fun w => abelianHeightsDef_556 2 τ ((2 : ℂ)⁻¹ • w)) (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)) z :=
      (val_iff_lem_160 _).hasFDerivAt.comp z hi
    have hc : HasFDerivAt (fun w => ex (wittSubspaceDef_1048 2 c ⬝ᵥ matrixDef_66 2 c) *
        abelianHeightsDef_556 2 τ ((2 : ℂ)⁻¹ • w) c) (ex (wittSubspaceDef_1048 2 c ⬝ᵥ matrixDef_66 2 c) •
          ((ContinuousLinearMap.proj c).comp (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)))) z :=
      ((ContinuousLinearMap.proj c).hasFDerivAt.comp z hD).const_mul _
    rw [hf, hc.fderiv]
    simp
  rw [Fintype.linearIndependent_iff]
  intro l hl
  set t : Fin g → ℂ := (2 : ℂ)⁻¹ • fun j => l (some j) with ht
  have h_step_hyp_24056 : ∀ c : CoreArithmeticNs3768 g 2, D t c = ∑ j, l (some j) * D ((2 : ℂ)⁻¹ • Pi.single j 1) c := by
    intro c
    have : t = ∑ j, l (some j) • ((2 : ℂ)⁻¹ • (Pi.single j 1 : Fin g → ℂ)) := by
      rw [ht]; funext i; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this, map_sum]
    simp [Finset.sum_apply]
  have key : ∀ c : CoreArithmeticNs3768 g 2, l none * abelianHeightsDef_556 2 τ ((2 : ℂ)⁻¹ • z) c + D t c = 0 := by
    intro c
    have e := congrFun hl (IsMatrixLtPred20 hN c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      matrixMatrixDef_128, Pi.zero_apply] at e
    rw [witt_subspace_eq_of_matrix_lem_100 hN hN2, e2] at e
    simp only [hd] at e
    rw [h_step_hyp_24056]
    have coeff_ne_zero_of_val_lem := matrix_linear_ne_zero_lem_362 (wittSubspaceDef_1048 2 c ⬝ᵥ matrixDef_66 2 c)
    apply mul_left_cancel₀ coeff_ne_zero_of_val_lem
    rw [mul_zero, ← e, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have h_step_hyp_54178 : D t = (-l none) • abelianHeightsDef_556 2 τ ((2 : ℂ)⁻¹ • z) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination key c
  have t0 : t = 0 := h.complex_analytic_eq_zero_of_deriv_lem h_step_hyp_54178
  have hs : ∀ j, l (some j) = 0 := by
    intro j
    have := congrFun t0 j
    simpa [ht] using this
  have hnone : l none = 0 := by
    have e := hl
    simp only [Fintype.sum_option, Option.elim, hs, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (witt_subspace_eq_lem_2032 g N τ z hN hN2 hτ)
  intro s
  cases s with
  | none => exact hnone
  | some j => exact hs j

end Arithmetic2.AbelianHeights.WittSubspaceNs1154


noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1154

open Complex Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522 MvPolynomial

variable {g : ℕ}

theorem mvpoly_poly_eq_lem_864 {ι : Type} {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) (r : ℂ)
    (x : ι → ℂ) : eval (r • x) G = r ^ k * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem witt_subspace_eq_of_matrix_lem_144 (Ω : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    convex_measure_exists_lem_240 Ω (core_arithmetic_eq_lem_118 M l) = polynomialRingsDef_88 Ω M l.1 l.2 := by
  funext i
  simp [convex_measure_exists_lem_240, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, artinGaloisDef_132, polynomialRingsDef_88, matrixMatrixDef_236, mulVec, dotProduct, Finset.mul_sum, mul_add]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem witt_subspace_eq_lem_3498 : IsMvpolyPolyMatrixExistsPred148 := by
  intro g N k hN hN2 hk
  refine ⟨N * k.factorial, Nat.mul_pos hN (Nat.factorial_pos k), fun τ G hτ hG h_mem_hyp_1406 z => ?_⟩
  have h : MatrixLinearNs1282 τ := hτ
  by_contra hz
  set G' : MvPolynomial (CoreArithmeticNs3768 g N) ℂ :=
    bind₁ (fun c => C (ex (wittSubspaceDef_1048 N c ⬝ᵥ matrixDef_66 N c)) * X c) G with h_step_hyp_26486
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (wittSubspaceDef_1048 N c ⬝ᵥ matrixDef_66 N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (core_arithmetic_nonempty_lem N τ a) G' =
      ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 τ a) ^ k * eval (matrixMatrixDef_128 N τ (convex_measure_exists_lem_240 τ a)) G := by
    intro a
    rw [← mvpoly_poly_eq_lem_864 hG, h_step_hyp_26486]
    change eval₂Hom (RingHom.id ℂ) (core_arithmetic_nonempty_lem N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (core_arithmetic_nonempty_lem N τ a)
      (C (ex (wittSubspaceDef_1048 N c ⬝ᵥ matrixDef_66 N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, matrixMatrixDef_128, matrix_linear_eq_lem_9638 h,
      ← mul_assoc, ← matrix_linear_eq_lem_4958]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := polynomial_rings_exists_lem_716 h z
  set H : MvPolynomial (Fin 1 × MatrixLinearNs1568 (Fin g) N) ℂ := rename (fun c : CoreArithmeticNs3768 g N => ((0 : Fin 1), c)) G'
    with h_step_hyp_47006
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × MatrixLinearNs1568 (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := witt_subspace_exists_lem_28 g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' h_lt_hyp_1960
      rw [Finset.mem_singleton] at h_lt_hyp_1960
      subst h_lt_hyp_1960
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [h_step_hyp_47006, eval_rename]
      change eval (core_arithmetic_nonempty_lem N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (matrix_linear_ne_zero_lem_362 _)) hz)
  have h_ne_zero_hyp_608 := hl H (Finset.mem_singleton_self _)
  rw [h_step_hyp_47006, eval_rename] at h_ne_zero_hyp_608
  change eval (core_arithmetic_nonempty_lem N τ (core_arithmetic_eq_lem_118 (N * k.factorial) (l 0))) G' ≠ 0 at h_ne_zero_hyp_608
  rw [ev, witt_subspace_eq_of_matrix_lem_144, h_mem_hyp_1406, mul_zero] at h_ne_zero_hyp_608
  exact h_ne_zero_hyp_608 rfl

end Arithmetic2.AbelianHeights.WittSubspaceNs1154

