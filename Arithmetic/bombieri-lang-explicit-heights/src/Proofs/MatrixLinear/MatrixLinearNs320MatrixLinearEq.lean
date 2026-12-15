import Proofs.PolynomialRings.MatrixLinearNs320CoreArithmeticNs2350
import Proofs.MatrixLinear.MatrixLinearNs326MatrixLinearMvpoly

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial Module
open AmpleCotangent.MatrixLinearNs326 (primeDef_102 mvpolyPolyMvpolyDef_72 mvpolyPolyDef_306 matrix_linear_prop_of_mvpoly_poly_lem_288 matrix_linear_eq_of_mvpoly_poly_lem_442)

namespace MatrixLinearNs1480

theorem matrix_linear_eq_of_mvpoly_poly_lem_184 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : mvpolyPolySuppDef_64 v (C c * p) = v c * mvpolyPolySuppDef_64 v p := by
  classical
  unfold mvpolyPolySuppDef_64
  rw [C_mul', support_smul_eq hc, Finset.mul_sum]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem matrix_linear_eq_of_mvpoly_poly_lem_464 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : suppCoeffMvpolyDef v (C c * p) = v c * suppCoeffMvpolyDef v p := by
  classical
  unfold suppCoeffMvpolyDef
  rw [C_mul', support_smul_eq hc, Real.mul_iSup_of_nonneg (v.nonneg c)]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem card_prod_le_lem_36 {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, f i * c ≤ B) : (∏ i ∈ s, f i) * c ^ s.card ≤ B ^ s.card := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hf i) hc) fun i _ => h i

theorem matrix_linear_le_of_mvpoly_poly_lem_12 {K : Type} [Field K] {q a N₀ : ℕ} {α π : Type} (f : MvPolynomial (Fin q) K → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hmul : ∀ (β : Type) (s : Finset β) (g : β → MvPolynomial (Fin q) K),
      f (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f (g i))
    (ω : α → MvPolynomial (Fin q) K) (l : π → MvPolynomial (Fin q) K) (A : Fin a → α) (B : Fin N₀ → π)
    {c h_step_hyp_22434 IsCoreArithmeticEqPred2670 : ℝ} (hc : 0 ≤ c) (hω : ∀ i, f (ω i) * c ≤ h_step_hyp_22434) (hl : ∀ p, f (l p) ≤ IsCoreArithmeticEqPred2670) :
    f (AmpleCotangent.MatrixLinearNs326.mvpolyPolyMvpolyDef_72 ω l A B) * c ^ a ≤ h_step_hyp_22434 ^ a * IsCoreArithmeticEqPred2670 ^ N₀ := by
  have h2 := hmul Bool Finset.univ fun t => if t then ∏ i, ω (A i) else ∏ j, l (B j)
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h2
  have hA := card_prod_le_lem_36 Finset.univ (fun i => f (ω (A i))) (fun i => hf _) hc fun i => hω (A i)
  have hB : ∏ j, f (l (B j)) ≤ IsCoreArithmeticEqPred2670 ^ N₀ := by
    calc ∏ j, f (l (B j)) ≤ ∏ _j : Fin N₀, IsCoreArithmeticEqPred2670 :=
          Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hl (B j)
      _ = IsCoreArithmeticEqPred2670 ^ N₀ := by simp
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have h1 := hmul (Fin a) Finset.univ fun i => ω (A i)
  have h3 := hmul (Fin N₀) Finset.univ fun j => l (B j)
  have hP1 : 0 ≤ ∏ i, f (ω (A i)) := Finset.prod_nonneg fun i _ => hf _
  have h_le_hyp_7700 : 0 ≤ h_step_hyp_22434 ^ a := le_trans (mul_nonneg hP1 (pow_nonneg hc a)) hA
  unfold AmpleCotangent.MatrixLinearNs326.mvpolyPolyMvpolyDef_72
  calc f ((∏ i, ω (A i)) * ∏ j, l (B j)) * c ^ a
      ≤ (f (∏ i, ω (A i)) * f (∏ j, l (B j))) * c ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hc a)
    _ = (f (∏ i, ω (A i)) * c ^ a) * f (∏ j, l (B j)) := by ring
    _ ≤ ((∏ i, f (ω (A i))) * c ^ a) * (∏ j, f (l (B j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hc a)) h3 (hf _)
          (mul_nonneg hP1 (pow_nonneg hc a))
    _ ≤ h_step_hyp_22434 ^ a * IsCoreArithmeticEqPred2670 ^ N₀ := mul_le_mul hA hB (Finset.prod_nonneg fun j _ => hf _) h_le_hyp_7700

theorem schemes_curves_prop_lem_8 {V V'' D M Z B : ℝ} (q e N R : ℕ) (hV : 0 ≤ V) (h_le_hyp_372 : 0 ≤ V'') (prop_fld_1538 : 0 ≤ M)
    (IsConvexMeasureExistsPred82 : 0 ≤ Z)
    (deriv_coeff_nat_deg_le_lem_6 : V'' ^ q = D ^ (N * R) * V ^ q) (h_mem_hyp_158 : Z ^ (q + 1) ≤ D * M) (hB : V'' * Z ^ (e * R) ≤ B ^ R) :
    V ^ q * Z ^ (q * e * R + N * R * (q + 1)) ≤ B ^ (R * q) * M ^ (N * R) := by
  have hB' : V'' ^ q * Z ^ (q * e * R) ≤ B ^ (R * q) := by
    calc V'' ^ q * Z ^ (q * e * R) = (V'' * Z ^ (e * R)) ^ q := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ (B ^ R) ^ q := pow_le_pow_left₀ (mul_nonneg h_le_hyp_372 (pow_nonneg IsConvexMeasureExistsPred82 _)) hB q
      _ = B ^ (R * q) := by rw [pow_mul]
  have hM : (Z ^ (q + 1)) ^ (N * R) ≤ (D * M) ^ (N * R) := pow_le_pow_left₀ (pow_nonneg IsConvexMeasureExistsPred82 _) h_mem_hyp_158 _
  calc V ^ q * Z ^ (q * e * R + N * R * (q + 1))
      = V ^ q * Z ^ (q * e * R) * (Z ^ (q + 1)) ^ (N * R) := by rw [← pow_mul, pow_add]; ring_nf
    _ ≤ V ^ q * Z ^ (q * e * R) * (D * M) ^ (N * R) := mul_le_mul_of_nonneg_left hM (mul_nonneg (pow_nonneg hV _) (pow_nonneg IsConvexMeasureExistsPred82 _))
    _ = V'' ^ q * Z ^ (q * e * R) * M ^ (N * R) := by rw [deriv_coeff_nat_deg_le_lem_6, mul_pow]; ring
    _ ≤ B ^ (R * q) * M ^ (N * R) := mul_le_mul_of_nonneg_right hB' (pow_nonneg prop_fld_1538 _)

end MatrixLinearNs1480

theorem matrix_linear_eq_lem_1816 : MatrixLinearNs1480 := by
  intro h_step_hyp_46282 h_step_hyp_31562 h_step_hyp_45626 h_step_hyp_46506 h_step_hyp_48164 h_step_hyp_44092 h_step_hyp_14098 h_step_hyp_22306 h_step_hyp_42954 h_step_hyp_38192 h_step_hyp_58122 h_eq_hyp_8652 F ι τ _ _ _ v n Λ ρ s z q y b₀ a N₀ IsCoreArithmeticExistsPred526 hq hτ hm hW hΛ h_step_hyp_61262 htan hind hb₀
  classical
  intro Δ R N S M Z
  have : Nonempty τ := ⟨b₀⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => v (z l)) ⟨b₀, Finset.mem_univ _⟩
  have hmax : ∀ l, v (z l) ≤ v (z b) := fun l => hb l (Finset.mem_univ _)
  have IsConvexMeasureExistsPred82 : Z = v (z b) := le_antisymm (ciSup_le hmax) (le_ciSup (f := fun l => v (z l)) (Finite.bddAbove_range _) b)
  have h_lt_hyp_458 : 0 < v (z b) := lt_of_lt_of_le (v.pos hb₀) (hmax b₀)
  have hzb : z b ≠ 0 := fun h => by simp [h] at h_lt_hyp_458
  have hμ : ∀ l, (fun l => if l ∈ Λ then z l else z b) l ≠ 0 := fun l => by
    simp only []; split_ifs with h
    exacts [hΛ l h, hzb]
  have h_step_hyp_38966 : (fun l => if l ∈ Λ then z l else z b) b = z b := by simp only []; split_ifs <;> rfl
  obtain ⟨G, c, h_step_hyp_47216, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_48164 F v τ q z y _ b hind hμ h_step_hyp_38966
  have prop_fld_1538 : 0 ≤ M := Real.iSup_nonneg fun _ => v.nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ⨆ I : Fin (q + 1) → τ,
      v (AmpleCotangent.matrixDetDef_16 z y I) / ∏ t, v (if I t ∈ Λ then z (I t) else z b) := ⟨_, rfl⟩
  rw [← hP] at diff_det_eq_of_matrix_lem_6
  have h_mem_hyp_158 : Z ^ (q + 1) ≤ v G.det * M := by
    have hsup : P * Z ^ (q + 1) ≤ M := by
      rw [hP, Real.iSup_mul_of_nonneg (pow_nonneg (IsConvexMeasureExistsPred82 ▸ h_lt_hyp_458.le) _)]
      exact ciSup_le fun I => IsConvexMeasureExistsPred82 ▸ h_step_hyp_44092 F v τ Λ z q y b hmax hΛ I
    calc Z ^ (q + 1) = 1 * Z ^ (q + 1) := (one_mul _).symm
      _ ≤ (v G.det * P) * Z ^ (q + 1) := mul_le_mul_of_nonneg_right diff_det_eq_of_matrix_lem_6 (pow_nonneg (IsConvexMeasureExistsPred82 ▸ h_lt_hyp_458.le) _)
      _ = v G.det * (P * Z ^ (q + 1)) := mul_assoc _ _ _
      _ ≤ v G.det * M := mul_le_mul_of_nonneg_left hsup (v.nonneg _)
  obtain ⟨y'', h_step_hyp_26576⟩ : ∃ y'' : Fin q → τ → F, y'' = fun j => ∑ k, G j k • y k + c j • z := ⟨_, rfl⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ j l, v (y'' j l) ≤ v (if l ∈ Λ then z l else z b) := fun j l => by
    have h := h_step_hyp_47216 j l
    subst h_step_hyp_26576
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have h_step_hyp_4190 : ∀ j l, v (y'' j l) ≤ v (z b) := fun j l =>
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 j l).trans (by split_ifs; exacts [hmax l, le_rfl])
  obtain ⟨h_ne_zero_hyp_1736, h_step_hyp_2158⟩ := h_step_hyp_45626 F ι τ Λ ρ s z q y G c b₀ h_step_hyp_61262 htan
  have h_step_hyp_28932 := (h_step_hyp_45626 F ι τ Λ ρ s z q y G c b h_step_hyp_61262 htan).1
  rw [← h_step_hyp_26576] at h_ne_zero_hyp_1736 h_step_hyp_2158 h_step_hyp_28932
  have h_step_hyp_4224 : ∀ i, C (z b) ^ (s.W + s.k) * sumDef_378 s z y'' b₀ i =
      C (z b₀) ^ (s.W + s.k) * sumDef_378 s z y'' b i := by
    intro i
    have h := congrArg (AmpleCotangent.MatrixLinearNs326.subst G.transpose) (h_step_hyp_46506 F ι τ Λ ρ s z q y h_step_hyp_61262 htan b₀ b i)
    rw [h_ne_zero_hyp_1736 i, h_step_hyp_28932 i]
    simpa only [AmpleCotangent.MatrixLinearNs326.subst, map_mul, map_pow, aeval_C, algebraMap_eq] using h
  have h_le_hyp_776 : Z = v (z b) := IsConvexMeasureExistsPred82
  have h_diff_hyp : 0 ≤ Z := IsConvexMeasureExistsPred82 ▸ h_lt_hyp_458.le
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ (f : MvPolynomial (Fin q) F → ℝ), (∀ {x : F} (p : MvPolynomial (Fin q) F), x ≠ 0 →
      f (C x * p) = v x * f p) → ∀ i, v (z b) ^ (s.W + s.k) * f (sumDef_378 s z y'' b₀ i) =
        v (z b₀) ^ (s.W + s.k) * f (sumDef_378 s z y'' b i) := by
    intro f hf i
    have h := congrArg f (h_step_hyp_4224 i)
    rwa [← map_pow, ← map_pow, hf _ (pow_ne_zero _ hzb), hf _ (pow_ne_zero _ hb₀), map_pow, map_pow] at h
  have h_step_hyp_41612 : ∀ {x y' B : ℝ}, v (z b) ^ (s.W + s.k) * x = v (z b₀) ^ (s.W + s.k) * y' →
      y' ≤ B * v (z b) ^ s.W → x * Z ^ s.k ≤ B * v (z b₀) ^ (s.W + s.k) := by
    intro x y' B h1 h2
    rw [h_le_hyp_776]
    refine le_of_mul_le_mul_left ?_ (pow_pos h_lt_hyp_458 s.W)
    calc v (z b) ^ s.W * (x * v (z b) ^ s.k) = v (z b) ^ (s.W + s.k) * x := by ring
      _ = v (z b₀) ^ (s.W + s.k) * y' := h1
      _ ≤ v (z b₀) ^ (s.W + s.k) * (B * v (z b) ^ s.W) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (v.nonneg _) _)
      _ = v (z b) ^ s.W * (B * v (z b₀) ^ (s.W + s.k)) := by ring
  have h_log_height_hyp_6 : ∀ i, mvpolyPolySuppDef_64 v (sumDef_378 s z y'' b₀ i) * Z ^ s.k ≤
      ((2 * n + 1) ^ (2 * n) * q ^ s.m * S) * v (z b₀) ^ (s.W + s.k) := fun i =>
    h_step_hyp_41612 (nat_deg_eq_of_mvpoly_poly_lem_12 (mvpolyPolySuppDef_64 v) (fun p hx => MatrixLinearNs1480.matrix_linear_eq_of_mvpoly_poly_lem_184 v hx p) i)
      (h_step_hyp_58122 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ polynomial_rings_eq_of_mvpoly_poly_lem_560).1
  have h_step_hyp_22996 : IsNonarchimedean v → ∀ i, suppCoeffMvpolyDef v (sumDef_378 s z y'' b₀ i) * Z ^ s.k ≤
      S * v (z b₀) ^ (s.W + s.k) := fun hna i =>
    h_step_hyp_41612 (nat_deg_eq_of_mvpoly_poly_lem_12 (suppCoeffMvpolyDef v) (fun p hx => MatrixLinearNs1480.matrix_linear_eq_of_mvpoly_poly_lem_464 v hx p) i)
      ((h_step_hyp_58122 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ polynomial_rings_eq_of_mvpoly_poly_lem_560).2 hna)
  have h_mem_hyp_2646 : ∀ p, mvpolyPolySuppDef_64 v (primeDef_102 z y'' p) ≤ 2 * q * Z ^ 2 := fun p =>
    h_le_hyp_776 ▸ (h_eq_hyp_8652 F v τ q z y'' b hmax h_step_hyp_4190 p).1
  have h_log_height_hyp_4 : IsNonarchimedean v → ∀ p, suppCoeffMvpolyDef v (primeDef_102 z y'' p) ≤ Z ^ 2 := fun hna p =>
    h_le_hyp_776 ▸ (h_eq_hyp_8652 F v τ q z y'' b hmax h_step_hyp_4190 p).2 hna
  have h_step_hyp_62354 : ∀ k, (mvpolyPolyMvpolyDef_72 (sumDef_378 s z y b₀) (primeDef_102 z y) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).IsHomogeneous N :=
    fun k => matrix_linear_prop_of_mvpoly_poly_lem_288 _ _ (h_step_hyp_46282 F τ Λ s z q y b₀) (h_step_hyp_31562 F τ q z y).1 _ _
  have he'' : (fun k => mvpolyPolyMvpolyDef_72 (sumDef_378 s z y'' b₀) (primeDef_102 z y'') (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2) =
      fun k => AmpleCotangent.MatrixLinearNs326.subst G.transpose
        (mvpolyPolyMvpolyDef_72 (sumDef_378 s z y b₀) (primeDef_102 z y) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2) := by
    funext k
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_442]
    congr 1
    · funext x; exact h_ne_zero_hyp_1736 x
    · funext x; exact h_step_hyp_2158 x
  obtain ⟨hrank, hconj⟩ := h_step_hyp_14098 F q N
  have hV : v (IsMatrixCoeffMatrixLePred fun k => mvpolyPolyMvpolyDef_72 (sumDef_378 s z y'' b₀) (primeDef_102 z y'') (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det ^ q =
      v G.det ^ (N * R) * v Δ ^ q := by
    rw [he'', hconj _ _ h_step_hyp_62354, map_mul, mul_pow, ← map_pow, h_step_hyp_22306 F q N G.transpose, hrank,
      Matrix.det_transpose, map_pow]
  have hcard : (Finset.univ : Finset (PolynomialRingsNs1082 q N)).card = R := Finset.card_univ
  have hbound : ∀ (f : MvPolynomial (Fin q) F → ℝ) (h_step_hyp_22434 IsCoreArithmeticEqPred2670 : ℝ), (∀ p, 0 ≤ f p) →
      (∀ (β : Type) (t : Finset β) (g : β → MvPolynomial (Fin q) F), f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i)) →
      v (IsMatrixCoeffMatrixLePred fun k => mvpolyPolyMvpolyDef_72 (sumDef_378 s z y'' b₀) (primeDef_102 z y'') (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det ≤
        ∏ k, f (mvpolyPolyMvpolyDef_72 (sumDef_378 s z y'' b₀) (primeDef_102 z y'') (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2) →
      (∀ i, f (sumDef_378 s z y'' b₀ i) * Z ^ s.k ≤ h_step_hyp_22434) → (∀ p, f (primeDef_102 z y'' p) ≤ IsCoreArithmeticEqPred2670) →
      v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤ (h_step_hyp_22434 ^ a * IsCoreArithmeticEqPred2670 ^ N₀) ^ (R * q) * M ^ (N * R) := by
    intro f h_step_hyp_22434 IsCoreArithmeticEqPred2670 core_arithmetic_eq_zero_lem_46 hmul h_det_hyp_14 hω hl
    have hfac := fun k => MatrixLinearNs1480.matrix_linear_le_of_mvpoly_poly_lem_12 f core_arithmetic_eq_zero_lem_46 hmul (sumDef_378 s z y'' b₀) (primeDef_102 z y'')
      (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2 (pow_nonneg h_diff_hyp s.k) hω hl
    have core_arithmetic_eq_lem_7230 := MatrixLinearNs1480.card_prod_le_lem_36 Finset.univ _ (fun k => core_arithmetic_eq_zero_lem_46 _)
      (pow_nonneg (pow_nonneg h_diff_hyp s.k) a) hfac
    rw [hcard] at core_arithmetic_eq_lem_7230
    have hB : v (IsMatrixCoeffMatrixLePred fun k => mvpolyPolyMvpolyDef_72 (sumDef_378 s z y'' b₀) (primeDef_102 z y'') (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det *
        Z ^ (s.k * a * R) ≤ (h_step_hyp_22434 ^ a * IsCoreArithmeticEqPred2670 ^ N₀) ^ R := by
      rw [pow_mul, pow_mul]
      exact (mul_le_mul_of_nonneg_right h_det_hyp_14 (pow_nonneg (pow_nonneg (pow_nonneg h_diff_hyp _) _) _)).trans core_arithmetic_eq_lem_7230
    rw [show q * a * R * s.k + N * R * (q + 1) = q * (s.k * a) * R + N * R * (q + 1) by ring]
    exact MatrixLinearNs1480.schemes_curves_prop_lem_8 q (s.k * a) N R (v.nonneg _) (v.nonneg _) prop_fld_1538 h_diff_hyp hV h_mem_hyp_158 hB
  have h_step_hyp_1454 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ mvpolyPolySuppDef_64 v p := fun p =>
    Finset.sum_nonneg fun _ _ => v.nonneg _
  have h_norm_le_hyp_82 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ suppCoeffMvpolyDef v p := fun p => Real.iSup_nonneg fun _ => v.nonneg _
  refine ⟨(hbound (mvpolyPolySuppDef_64 v) _ _ h_step_hyp_1454 (fun β t g => (h_step_hyp_38192 F v (Fin q) β t g).1) (h_step_hyp_42954 F v q N _).1
      h_log_height_hyp_6 h_mem_hyp_2646).trans (le_of_eq ?_), fun hna => (hbound (suppCoeffMvpolyDef v) _ _ h_norm_le_hyp_82
      (fun β t g => (h_step_hyp_38192 F v (Fin q) β t g).2 hna) ((h_step_hyp_42954 F v q N _).2 hna) (h_step_hyp_22996 hna) (h_log_height_hyp_4 hna)).trans
      (le_of_eq ?_)⟩
  · push_cast
    ring
  · ring
