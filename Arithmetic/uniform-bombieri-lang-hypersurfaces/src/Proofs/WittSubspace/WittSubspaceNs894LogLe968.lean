import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308
import Proofs.PolynomialRings.WittSubspaceNs894CoreArithmeticNs156

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module

namespace Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

private theorem log_le_lem_968 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K} (Δ : PolynomialRingsNs1372 Y) (P : AbcStatement.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

private theorem witt_subspace_le_of_fin_place_lem_76 {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (w : FinitePlace F)
    (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : coreArithmeticDef_68 Δ P ι m f u y i ∈ z.A) (polynomial_rings_eq_lem_774 : w (z.val (coreArithmeticDef_68 Δ P ι m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (matrix_eq_zero_lem_168 : ι (P.matrixDetDef_90 u) ∈ z.A) (h_lt_hyp_1466 : ι (P.matrixDetDef_90 u) ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (ι (P.matrixDetDef_90 u))) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = coreArithmeticDef_68 Δ P ι m f u y i * y ^ m * ι (P.matrixDetDef_90 u) ^ (m * Δ.level) := by
    simp only [coreArithmeticDef_68, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← artin_galois_eq_zero_lem_8 z hfi, key, artin_galois_mem_lem_24 z (mul_mem hq (pow_mem hy m)) (pow_mem matrix_eq_zero_lem_168 _),
    artin_galois_mem_lem_24 z hq (pow_mem hy m), artin_galois_eq_zero_lem_8 z hy, artin_galois_eq_zero_lem_8 z matrix_eq_zero_lem_168, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (ι (P.matrixDetDef_90 u))) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (coreArithmeticDef_68 Δ P ι m f u y i)) *
        (w (z.val y) ^ m * w (z.val (ι (P.matrixDetDef_90 u))) ^ (m * Δ.level)) := by ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (ι (P.matrixDetDef_90 u))) ^ (m * Δ.level)) :=
        mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_774 h0
    _ = _ := by ring

open Classical in
theorem artin_galois_prop_of_galois_matrix_lem {F : Type} [Field F] [NumberField F] [Algebra k F] (z : CoreArithmeticNs62 K F) (w : FinitePlace F)
    (c : ArtinGaloisNs2698 Δ P) (u : Fin P.n → P.K) (hc : CoreArithmeticModelNs Δ P c) (hu : matrixDef_10 Δ P c = some u)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (hA : ∀ a ∈ wittSubspaceDef_550 Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ IsNormAbsSumExistsPred Δ P c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (core_arithmetic_eq_zero_lem_46 : z.val (f 0) ≠ 0)
    (matrix_eq_zero_lem_168 : ι (P.matrixDetDef_90 u) ∈ z.A) (hJ' : (ι (P.matrixDetDef_90 u))⁻¹ ∈ z.A)
    (hx : ∀ i, Y.x i ∈ z.A) (hx' : ∀ i, (Y.x i)⁻¹ ∈ z.A) (hE : ∀ j l, wittSubspaceDef_988 Δ j l ∈ z.A) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.matrixDetDef_90 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.IsIdealNormIdealFinPlaceExistsPred (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := ideal_norm_ideal_ne_of_fin_place_lem w
  have h_log_le_hyp_632 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have h_le_hyp_1950 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have h_lt_hyp_1466 : ι (P.matrixDetDef_90 u) ≠ 0 := (map_ne_zero ι).2 (polynomial_rings_ne_zero_lem_134 Δ P hc hu)
  have h_ideal_hyp_148 : 0 < w (z.val (ι (P.matrixDetDef_90 u))) := FinitePlace.pos_iff.2 (polynomial_rings_ne_zero_lem_4 z matrix_eq_zero_lem_168 hJ' h_lt_hyp_1466)
  have hL : Δ.level ≠ 0 := Δ.witt_subspace_le_lem_176.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_hyp_2076 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (ι (P.matrixDetDef_90 u))) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.matrixDetDef_90 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.IsIdealNormIdealFinPlaceExistsPred (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_le_lem_968 w (fun i => z.val (f i)) hL core_arithmetic_eq_zero_lem_46 (mul_pos (pow_pos h_ideal_hyp_148 m) (pow_pos h_le_hyp_1950 m)).le h
    rw [Real.log_mul (pow_pos h_ideal_hyp_148 m).ne' (pow_pos h_le_hyp_1950 m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have h_finrank_eq_hyp_34 : (∀ i, w (z.val (f i)) ^ Δ.level ≤ (w (z.val (ι (P.matrixDetDef_90 u))) ^ m) ^ Δ.level) →
      ((if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        if Δ.IsIdealNormIdealFinPlaceExistsPred (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.matrixDetDef_90 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.IsIdealNormIdealFinPlaceExistsPred (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h hle
    have hS := log_le_lem_968 w (fun i => z.val (f i)) hL core_arithmetic_eq_zero_lem_46 (pow_pos h_ideal_hyp_148 m).le h
    rw [Real.log_pow] at hS
    nlinarith [mul_le_mul_of_nonneg_left hle hm]
  have hA' : ∀ a ∈ absDef_276 Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [wittSubspaceDef_550, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ absDef_82 Δ P c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [IsNormAbsSumExistsPred, hc, ↓reduceIte] using hb)
  cases c with
  | integer n => simp [matrixDef_10] at hu
  | unit u' =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply (show P.matrixDetDef_90 u' ≠ 0 from hc)
      rw [AbcStatement.Pair.matrixDetDef_90]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hw1 : ∀ i, w (z.val (ι (u' i))) = 1 := by
      intro i
      obtain ⟨ha, polynomial_rings_lt_lem_106⟩ := hA' (ι (u' i)) (by simp [absDef_276])
      obtain ⟨hb, hb1⟩ := hA' (ι (u' i))⁻¹ (by simp [absDef_276])
      have coeff_ne_zero_of_val_lem : z.val (ι (u' i)) ≠ 0 := polynomial_rings_ne_zero_lem_4 z ha hb ((map_ne_zero ι).2 (hu0 i))
      rw [abs_ne_zero_lem z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 coeff_ne_zero_of_val_lem)] at hb1
      exact le_antisymm polynomial_rings_lt_lem_106 hb1
    refine h_finrank_eq_hyp_34 (fun i => ?_) ?_
    · have hq := hA' (coreArithmeticDef_68 Δ P ι m f u' 1 i) (by simp [absDef_276])
      refine (witt_subspace_le_of_fin_place_lem_76 Δ P ι m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) matrix_eq_zero_lem_168 h_lt_hyp_1466).trans ?_
      rw [tensor_liouville_eq_zero_lem_2, map_one, one_pow, mul_one, pow_mul]
    · have hno : ¬ ∃ i, w (z.val (ι (u' i))) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
      simp only [hno, ↓reduceIte]
      split_ifs <;> linarith
  | small u' x =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [absDef_82])
    have h_le_hyp_15230 := ideal_norm_ideal_le_of_fin_place_lem_18 w hx1
    refine h_le_hyp_2076 fun i => ?_
    have hq := hA' (coreArithmeticDef_68 Δ P ι m f u' (x ^ Δ.level) i) (by simp [absDef_276])
    refine (witt_subspace_le_of_fin_place_lem_76 Δ P ι m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2) hq.1 hq.2 (hf i)
      matrix_eq_zero_lem_168 h_lt_hyp_1466).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) h_le_hyp_15230 _
    rw [artin_galois_eq_zero_lem_8 z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg h_ideal_hyp_148.le _) _)
  | eqn u' x j b l =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, hx0, h_eq_hyp_6628⟩ := hc
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [absDef_82])
    have polynomial_rings_eq_lem_496 : Y.x b ≠ 0 := Y.x_ne b
    have hyb : z.val (Y.x b) ≠ 0 := polynomial_rings_ne_zero_lem_4 z (hx b) (hx' b) polynomial_rings_eq_lem_496
    have h_lt_hyp_482 : 0 < w (z.val (Y.x b)) := FinitePlace.pos_iff.2 hyb
    have h_step_hyp_61088 : ∀ l', z.val (wittSubspaceDef_988 Δ j l') = aeval (fun i => z.val (Y.x i)) (Δ.eqn j l') := fun l' =>
      (polynomial_rings_mem_of_mvpoly_poly_lem_140 z hk Y.x hx (Δ.eqn j l')).2
    have h_step_hyp_5696 : ∀ i, w (z.val (Y.x i)) ≤ w (z.val (Y.x b)) := by
      intro i
      have h := (hA' (Y.x i / Y.x b) (by simp [absDef_276])).2
      rwa [polynomial_rings_mem_lem_6 z (hx i) (hx b) (hx' b), map_div₀, div_le_one h_lt_hyp_482] at h
    have h_step_hyp_13602 : ∀ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l')) ≤
        w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l)) := by
      intro l'
      rw [← h_step_hyp_61088, ← h_step_hyp_61088]
      have hq := hA' (wittSubspaceDef_988 Δ j l' / wittSubspaceDef_988 Δ j l) (by simp [absDef_276])
      have e : wittSubspaceDef_988 Δ j l' = wittSubspaceDef_988 Δ j l' / wittSubspaceDef_988 Δ j l * wittSubspaceDef_988 Δ j l := (div_mul_cancel₀ _ h_eq_hyp_6628).symm
      calc w (z.val (wittSubspaceDef_988 Δ j l')) = w (z.val (wittSubspaceDef_988 Δ j l' / wittSubspaceDef_988 Δ j l * wittSubspaceDef_988 Δ j l)) := by rw [← e]
        _ = w (z.val (wittSubspaceDef_988 Δ j l' / wittSubspaceDef_988 Δ j l)) * w (z.val (wittSubspaceDef_988 Δ j l)) := by
          rw [artin_galois_mem_lem_24 z hq.1 (hE j l), map_mul]
        _ ≤ w (z.val (wittSubspaceDef_988 Δ j l)) := mul_le_of_le_one_left (apply_nonneg w _) hq.2
    have hX : w (z.val x) * w (z.val (Y.x b)) ^ Δ.deg j = w (z.val (wittSubspaceDef_988 Δ j l)) := by
      have ha := hA' (x * Y.x b ^ Δ.deg j / wittSubspaceDef_988 Δ j l) (by simp [absDef_276])
      have ha' := hA' (wittSubspaceDef_988 Δ j l / (x * Y.x b ^ Δ.deg j)) (by simp [absDef_276])
      have mvpoly_poly_tot_deg_le_lem_206 : x * Y.x b ^ Δ.deg j / wittSubspaceDef_988 Δ j l * (wittSubspaceDef_988 Δ j l / (x * Y.x b ^ Δ.deg j)) = 1 := by
        rw [div_mul_div_comm, mul_comm (x * Y.x b ^ Δ.deg j) (wittSubspaceDef_988 Δ j l)]
        exact div_self (mul_ne_zero h_eq_hyp_6628 (mul_ne_zero hx0 (pow_ne_zero _ polynomial_rings_eq_lem_496)))
      have hw := congrArg w (congrArg z.val mvpoly_poly_tot_deg_le_lem_206)
      rw [artin_galois_mem_lem_24 z ha.1 ha'.1, map_mul, tensor_liouville_eq_zero_lem_2, map_one] at hw
      have h0 := apply_nonneg w (z.val (x * Y.x b ^ Δ.deg j / wittSubspaceDef_988 Δ j l))
      have h1 : w (z.val (x * Y.x b ^ Δ.deg j / wittSubspaceDef_988 Δ j l)) = 1 := le_antisymm ha.2 (by nlinarith [ha'.2])
      have e : x * Y.x b ^ Δ.deg j = x * Y.x b ^ Δ.deg j / wittSubspaceDef_988 Δ j l * wittSubspaceDef_988 Δ j l :=
        (div_mul_cancel₀ _ h_eq_hyp_6628).symm
      have he := congrArg w (congrArg z.val e)
      rw [artin_galois_mem_lem_24 z hxA (pow_mem (hx b) _), artin_galois_eq_zero_lem_8 z (hx b), artin_galois_mem_lem_24 z ha.1 (hE j l), map_mul, map_mul,
        map_pow, h1, one_mul] at he
      exact he
    have h_eq_hyp_4880 : (⨆ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l'))) /
        (⨆ i, w (z.val (Y.x i))) ^ Δ.deg j = w (z.val x) := by
      rw [witt_subspace_eq_of_fin_place_lem_36 Δ (fun i => z.val (Y.x i)) w j b l h_step_hyp_5696 h_step_hyp_13602, ← h_step_hyp_61088, ← hX,
        mul_div_assoc, div_self (pow_pos h_lt_hyp_482 _).ne', mul_one]
    have hbound : ∀ i, w (z.val (f i)) ^ Δ.level ≤
        (w (z.val (ι (P.matrixDetDef_90 u'))) ^ m) ^ Δ.level * (w (z.val x) ^ Δ.weight j) ^ m := by
      intro i
      have hq := hA' (coreArithmeticDef_68 Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [absDef_276])
      have h := witt_subspace_le_of_fin_place_lem_76 Δ P ι m f z w u' (x ^ Δ.weight j) i (pow_mem hxA _) (pow_ne_zero _ hx0) hq.1 hq.2
        (hf i) matrix_eq_zero_lem_168 h_lt_hyp_1466
      rwa [artin_galois_eq_zero_lem_8 z hxA, map_pow, pow_mul] at h
    by_cases h_step_hyp_23802 : Δ.IsIdealNormIdealFinPlaceExistsPred (fun i => z.val (Y.x i)) w
    · refine h_finrank_eq_hyp_34 (fun i => (hbound i).trans ?_) ?_
      · exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg h_ideal_hyp_148.le _) _)
          (pow_le_one₀ (pow_nonneg (apply_nonneg w _) _) (pow_le_one₀ (apply_nonneg w _) hx1.le))
      · simp only [h_step_hyp_23802, ↓reduceIte]
        split_ifs <;> linarith
    · have h_eq_hyp_6708 := ideal_norm_ideal_le_of_fin_place_lem_6 Δ (fun i => z.val (Y.x i)) w j h_step_hyp_23802 (h_eq_hyp_4880 ▸ hx1)
      rw [h_eq_hyp_4880] at h_eq_hyp_6708
      refine h_le_hyp_2076 fun i => (hbound i).trans ?_
      calc _ ≤ (w (z.val (ι (P.matrixDetDef_90 u'))) ^ m) ^ Δ.level *
            ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) h_eq_hyp_6708 m)
            (pow_nonneg (pow_nonneg h_ideal_hyp_148.le _) _)
        _ = _ := by ring

end Arithmetic2.WittSubspaceNs904.WittSubspaceNs894
