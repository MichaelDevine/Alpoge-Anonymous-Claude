import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2726Iff160

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2726

open Set

namespace CoreArithmeticNs24

theorem mvpoly_poly_deriv_exists_lem_18 {φ ψ : ℝ → ℝ} {l M t : ℝ} (h : ∀ t ∈ Icc (-l) l, HasDerivAt φ (ψ t) t) (hM : ∀ t ∈ Ioo (-l) l, |ψ t| ≤ M)
    (ht : |t| ≤ l) : |φ 0 - φ t| ≤ M * |t| := by
  have key : ∀ a b, -l ≤ a → a < b → b ≤ l → |φ b - φ a| ≤ M * |b - a| := fun a b h1 h2 h3 => by
    obtain ⟨c, c1, c2⟩ := exists_hasDerivAt_eq_slope φ ψ h2 (fun x hx => (h x (Icc_subset_Icc h1 h3
      hx)).continuousAt.continuousWithinAt) fun x hx => h x (Icc_subset_Icc h1 h3 (Ioo_subset_Icc_self hx))
    rw [← div_le_iff₀ (abs_pos.2 (sub_pos.2 h2).ne'), ← abs_div, ← c2]
    exact hM c (Ioo_subset_Ioo h1 h3 c1)
  have convexMeasureDef_642 := (abs_nonneg t).trans ht
  rcases lt_trichotomy t 0 with a | rfl | a
  · simpa using key t 0 (abs_le.1 ht).1 a convexMeasureDef_642
  · simp
  · simpa [abs_sub_comm] using key 0 t (by linarith) a (abs_le.1 ht).2

theorem core_arithmetic_eq_lem_236 (hL : IsHasDerivAbsSumLePred) {κ : ℕ} {φ : ℕ → ℝ → ℝ} {l convexMeasureDef_642 t ρ : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) (r2 : ρ ≤ 1 / 2)
    (hd : ∀ i, ∀ t ∈ Icc (-l) l, HasDerivAt (φ i) (φ (i + 1) t) t) (matrix_linear_eq_lem_4104 : ∀ t ∈ Ioo (-l) l, |φ 0 t| ≤ 1)
    (mvpoly_poly_eq_lem_1986 : ∀ t ∈ Ioo (-l) l, |φ 1 t| ≤ 2)
    (polynomial_rings_eq_lem_4406 : (∀ t ∈ Ioo (-l) l, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-l) l, φ (κ + 2) t ≤ 1) (ht : |t| = l - convexMeasureDef_642)
    (hl : convexMeasureDef_642 = 0 ∧ l ≤ ρ ^ (κ + 1) ∨ 0 < convexMeasureDef_642 ∧ l ≤ convexMeasureDef_642 * (1 + ρ)) :
    (∀ i ≤ κ, |φ i t| * convexMeasureDef_642 ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧ |φ 0 0 - ∑ i ∈ Finset.range (κ + 1),
      φ i t * (-t / convexMeasureDef_642 * convexMeasureDef_642) ^ i / i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1) := by
  have c : (2 : ℝ) ^ 2 ≤ 2 ^ (κ + 5) ^ 2 := pow_le_pow_right₀ one_le_two
    (le_trans (by omega) (Nat.le_self_pow two_ne_zero _))
  have t0 := abs_nonneg t
  rcases hl with ⟨rfl, hl⟩ | ⟨a, hl⟩
  · have h2 := mvpoly_poly_deriv_exists_lem_18 (hd 0) mvpoly_poly_eq_lem_1986 (ht.trans (sub_zero l)).le
    have h3 := matrix_linear_eq_lem_4104 0 ⟨by linarith, h0⟩
    refine ⟨fun i _ => ?_, ?_⟩
    · rcases i with _ | i
      · rw [abs_sub_comm] at h2
        linarith [abs_sub_abs_le_abs_sub (φ 0 t) (φ 0 0)]
      · simp
    · simpa [Finset.sum_range_succ'] using h2.trans (mul_le_mul (le_trans (by norm_num) c) (by linarith) t0
        (by positivity) : _ ≤ _ * ρ ^ (κ + 1))
  · obtain ⟨h2, h3⟩ := hL κ φ l h0 h1 (fun i t h => hd i t (Ioo_subset_Icc_self h)) matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_4406 t (by nlinarith)
    rw [div_mul_cancel₀ _ a.ne']
    refine ⟨fun i hi => le_trans (by gcongr; linarith) (h2 i (by omega)), h3.trans ?_⟩
    gcongr
    rw [div_le_iff₀ h0]
    nlinarith [le_of_mul_le_mul_left (show convexMeasureDef_642 * 0 ≤ convexMeasureDef_642 * ρ by linarith) a]

theorem measurableDef_6 {ρ : ℝ} (r1 : 0 < ρ) (r2 : ρ ≤ 1) {n : ℕ} (hn : 1 ≤ n) : ∃ Λ : Finset ℝ, (Λ.card : ℝ) ≤ 3 * n / ρ ^ 2 ∧
    ∀ l ≤ 1, ∃ convexMeasureDef_642 ∈ Λ, convexMeasureDef_642 = 0 ∧ l ≤ ρ ^ n ∨ (0 < convexMeasureDef_642 ∧ l ≤ convexMeasureDef_642 * (1 + ρ)) ∧ convexMeasureDef_642 ≤ l := by
  have a1 : 1 ≤ (ρ ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ r1.le r2)
  have a2 := Nat.le_ceil (ρ ^ 2)⁻¹
  have a3 := Nat.ceil_lt_add_one (zero_le_one.trans a1)
  have polynomial_rings_le_lem_1128 : (1 + ρ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  generalize ⌈(ρ ^ 2)⁻¹⌉₊ = m at a2 a3
  refine ⟨insert 0 ((Finset.range (m * n)).image fun e => (1 + ρ)⁻¹ ^ (e + 1)), (Nat.cast_le.2
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))).trans ?_, fun l hl => ?_⟩
  · rw [Finset.card_range, div_eq_mul_inv]; push_cast; nlinarith
  rcases le_or_gt l (ρ ^ n) with h | h
  · exact ⟨0, Finset.mem_insert_self _ _, .inl ⟨rfl, h⟩⟩
  obtain ⟨e, e1, e2⟩ := exists_nat_pow_near_of_lt_one ((pow_pos r1 n).trans h) hl (by positivity) polynomial_rings_le_lem_1128
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 ?_)), .inr ⟨⟨by positivity,
    by rwa [pow_succ, inv_mul_cancel_right₀ (by positivity)]⟩, e1.le⟩⟩
  refine (pow_lt_pow_iff_right_of_lt_one₀ (by positivity) polynomial_rings_le_lem_1128).1 (lt_of_le_of_lt ?_ (h.trans_le e2))
  rw [pow_mul, inv_pow]
  refine pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ r1 (le_trans ?_ (one_add_mul_le_pow (by linarith) m))) n
  rw [show ρ⁻¹ = (ρ ^ 2)⁻¹ * ρ by field_simp]
  nlinarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (CoreArithmeticNs2252 ι)} {D E : ℕ} {f g s : CoreArithmeticNs2252 ι} {v : ι → CoreArithmeticNs2252 ι}

omit [Fintype ι] [DecidableEq ι] in
theorem mul (h : f ∈ W L ^ D) (h' : g ∈ W L ^ E) : f * g ∈ W L ^ (D + E) := pow_add (W L) D E ▸ Submodule.mul_mem_mul h h'

omit [Fintype ι] [DecidableEq ι] in
theorem tensorPower (h : f ∈ W L ^ D) (n : ℕ) : f ^ n ∈ W L ^ (D * n) := pow_mul (W L) D n ▸ Submodule.pow_mem_pow _ h n

theorem mono (hA : ArtinGaloisStruct436) (h : f ∈ W L ^ D) (l : D ≤ E) : f ∈ W L ^ E := (hA.1 ι L 0 D).1 E l h

theorem IsAbelianHeightsLePred24 (hA : ArtinGaloisStruct436) (c : ℝ) : (fun _ => c) ∈ W L ^ D := by
  simpa using (hA.1 ι L 0 D).2.2.2.2.1 (MvPolynomial.C c) (by simp)

theorem mvpolyPolySuppDef_10 (hA : ArtinGaloisStruct436) (i : ι) : (fun x => x i) ∈ W L ^ 1 := by
  simpa using (hA.1 ι L 0 1).2.2.2.2.1 (MvPolynomial.X i) (by simp)

theorem mvpolyPolyDerivDef_50 (hA : ArtinGaloisStruct436) {γ : ℝ → ι → ℝ} {t : ℝ} (h : HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t) (hg : CoreArithmeticNs3798 g) :
    HasDerivAt (fun t => g (γ t)) (val_iff_lem_160 v g (γ t) / s (γ t)) t := by
  refine (((hg 1).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t h).congr_deriv (Eq.symm ?_)
  rw [(hA.1 ι [] 0 0).2.2.2.2.2.1, div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
  exact congrArg _ (funext fun j => (div_eq_inv_mul _ _).symm)

omit [DecidableEq ι] in
theorem deriv_eq_lem_270 {κ : Type} [Fintype κ] (e : ι → κ) (hg : CoreArithmeticNs3798 g) (x : κ → ℝ) : HasFDerivAt (pull e g)
    ((fderiv ℝ g (x ∘ e)).comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i))) x :=
  ((hg 1).differentiable (by simp) (x ∘ e)).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (e i)).hasFDerivAt

noncomputable def abelian_heights_le_lem_14 (v : ι → CoreArithmeticNs2252 ι) (s g : CoreArithmeticNs2252 ι) : ℕ → CoreArithmeticNs2252 ι
  | 0 => g
  | i + 1 => s * val_iff_lem_160 v (abelian_heights_le_lem_14 v s g i) - (2 * i : ℝ) • (abelian_heights_le_lem_14 v s g i * val_iff_lem_160 v s)

noncomputable def IsPolynomialRingsExistsPred102 {μ : Type} (v : ι → CoreArithmeticNs2252 ι) (s : CoreArithmeticNs2252 ι) (G : μ → CoreArithmeticNs2252 ι) (ε : μ → Bool) (R : ℝ) (n : ℕ) :
    Option (Fin 3 × μ) → CoreArithmeticNs2252 ι
  | none => (fun _ => R : CoreArithmeticNs2252 ι) - ∑ i, (fun x => x i : CoreArithmeticNs2252 ι) ^ 2
  | some (k, l) => ![(fun _ => 1 : CoreArithmeticNs2252 ι) - G l ^ 2, (4 : ℝ) • s ^ 2 - val_iff_lem_160 v (G l) ^ 2,
      (if ε l then 1 else -1 : ℝ) • abelian_heights_le_lem_14 v s (G l) n + s ^ (2 * n)] k

theorem core_arithmetic_nonempty_lem (hA : ArtinGaloisStruct436) (hL : IsHasDerivAbsSumLePred) {μ : Type} {G : μ → CoreArithmeticNs2252 ι} {ε : μ → Bool} {R ρ η a b : ℝ} {κ : ℕ} {j : μ}
    (hs : s = val_iff_lem_160 v (G j)) (matrix_linear_le_lem_2338 : CoreArithmeticNs3798 s) (hN : ∀ l i, CoreArithmeticNs3798 (abelian_heights_le_lem_14 v s (G l) i)) (r2 : ρ ≤ 1 / 2) {Λ : Finset ℝ}
    (hΛ : ∀ l ≤ 1, ∃ convexMeasureDef_642 ∈ Λ, convexMeasureDef_642 = 0 ∧ l ≤ ρ ^ (κ + 1) ∨ (0 < convexMeasureDef_642 ∧ l ≤ convexMeasureDef_642 * (1 + ρ)) ∧ convexMeasureDef_642 ≤ l) {γ : ℝ → ι → ℝ}
    (ha : a < 0) (hb : 0 < b) (tr : SchemesCurvesNs116 v s γ a b) (hη : 0 < η)
    (h1 : ∀ t ∈ Ioo a b, ∀ k, η < IsPolynomialRingsExistsPred102 v s G ε R (κ + 2) k (γ t)) :
    ∃ σ ∈ ({1, -1} : Finset ℝ), ∃ convexMeasureDef_642 ∈ Λ, ∃ (u t θ : ℝ), (u = a ∨ u = b) ∧ 0 ≤ convexMeasureDef_642 ∧ |θ| ≤ 1 ∧ s (γ t) ≠ 0 ∧
      G j (γ t) - G j (γ u) + σ * convexMeasureDef_642 = 0 ∧ (∀ g, CoreArithmeticNs3798 g → val_iff_lem_160 v g = 0 → g (γ u) = g (γ 0) ∧ g (γ t) = g (γ 0)) ∧
      ∀ l, (∀ i ≤ κ, |abelian_heights_le_lem_14 v s (G l) i (γ t) / s (γ t) ^ (2 * i)| * convexMeasureDef_642 ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧
        |G l (γ 0) - ∑ i ∈ Finset.range (κ + 1), abelian_heights_le_lem_14 v s (G l) i (γ t) / s (γ t) ^ (2 * i) * (θ * convexMeasureDef_642) ^ i /
          i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1) := by
  obtain ⟨σ, l, s1, s2, witt_subspace_eq_lem_2272, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ : ∃ σ l : ℝ, σ ∈ ({1, -1} : Finset ℝ) ∧ |σ| = 1 ∧ (σ * l = a ∨ σ * l = b) ∧
      0 < l ∧ a ≤ -l ∧ l ≤ b := (le_total b (-a)).elim (fun h => ⟨1, b, by simp, by simp, by simp, hb, by linarith,
        le_rfl⟩) fun h => ⟨-1, -a, by simp, by simp, by simp, by linarith, by simp, h⟩
  have tr := fun t ht => tr t (Icc_subset_Icc sqrtNormIntegralDef core_arithmetic_le_lem_1308 ht)
  have h1 := fun t ht k => hη.trans (h1 t (Ioo_subset_Ioo sqrtNormIntegralDef core_arithmetic_le_lem_1308 ht) k)
  have matrix_linear_eq_lem_4104 : ∀ m, ∀ t ∈ Ioo (-l) l, |G m (γ t)| < 1 := fun m t ht => by simpa [IsPolynomialRingsExistsPred102] using h1 t ht (some (0, m))
  have lin : ∀ t, |t| ≤ l → G j (γ t) = G j (γ 0) + t := fun t ht => by
    have := mvpoly_poly_deriv_exists_lem_18 (M := 0) (fun t ht => (mvpolyPolyDerivDef_50 hA (tr t ht).2 (hN j 0)).sub (hasDerivAt_id t)) (fun t ht => by
      simp [abelian_heights_le_lem_14, ← hs, (tr t (Ioo_subset_Icc_self ht)).1]) ht
    simp only [zero_mul, abs_nonpos_iff, Pi.sub_apply, abelian_heights_le_lem_14, id] at this
    linarith
  have core_arithmetic_le_lem_2090 : l ≤ 1 := not_lt.1 fun h => by
    linarith [lin 1 (by simpa using h.le), lin (-1) (by simpa using h.le), abs_lt.1 (matrix_linear_eq_lem_4104 j 1 ⟨by linarith, h⟩),
      abs_lt.1 (matrix_linear_eq_lem_4104 j (-1) ⟨by linarith, by linarith⟩)]
  obtain ⟨convexMeasureDef_642, m1, log_sum_prod_exists_lem⟩ := hΛ l core_arithmetic_le_lem_2090
  have abelian_heights_eq_lem_2914 : 0 ≤ convexMeasureDef_642 ∧ convexMeasureDef_642 ≤ l := log_sum_prod_exists_lem.elim (fun h => ⟨h.1.ge, h.1.trans_le l1.le⟩) fun h => ⟨h.1.1.le, h.2⟩
  have t1 : |σ * (l - convexMeasureDef_642)| = l - convexMeasureDef_642 := by rw [abs_mul, s2, one_mul, abs_of_nonneg (sub_nonneg.2 abelian_heights_eq_lem_2914.2)]
  have t2 : |σ * (l - convexMeasureDef_642)| ≤ l := by linarith
  have matrix_linear_le_lem_2088 : |σ * l| ≤ l := by rw [abs_mul, s2, one_mul, abs_of_pos l1]
  refine ⟨σ, s1, convexMeasureDef_642, m1, σ * l, σ * (l - convexMeasureDef_642), -(σ * (l - convexMeasureDef_642)) / convexMeasureDef_642, witt_subspace_eq_lem_2272, abelian_heights_eq_lem_2914.1, ?_, (tr _ (abs_le.1 t2)).1,
    by rw [lin _ t2, lin _ matrix_linear_le_lem_2088]; ring, fun g g1 g2 => ?_, fun m => ?_⟩
  · rcases log_sum_prod_exists_lem with ⟨rfl, -⟩ | ⟨⟨h, h'⟩, -⟩
    · simp
    · rw [abs_div, abs_neg, t1, abs_of_pos h, div_le_one h]; nlinarith
  · have := fun t => mvpoly_poly_deriv_exists_lem_18 (t := t) (M := 0) (fun t ht => mvpolyPolyDerivDef_50 hA (tr t ht).2 g1) fun t _ => by simp [g2]
    simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at this
    exact ⟨(this _ matrix_linear_le_lem_2088).symm, (this _ t2).symm⟩
  have sp := fun t (ht : t ∈ Ioo (-l) l) => (tr t (Ioo_subset_Icc_self ht)).1
  have := core_arithmetic_eq_lem_236 hL (φ := fun i t => abelian_heights_le_lem_14 v s (G m) i (γ t) / s (γ t) ^ (2 * i)) l1 core_arithmetic_le_lem_2090 r2 (fun i t ht => by
      have s0 := (tr t ht).1
      refine ((mvpolyPolyDerivDef_50 hA (tr t ht).2 (hN m i)).div ((mvpolyPolyDerivDef_50 hA (tr t ht).2 matrix_linear_le_lem_2338).pow (2 * i))
        (pow_ne_zero _ s0)).congr_deriv ?_
      rcases i with _ | i <;> simp [abelian_heights_le_lem_14.eq_2 v s (G m) (_ + 1), abelian_heights_le_lem_14.eq_2 v s (G m) 0, mul_add] <;> field_simp
      ring)
    (fun t ht => by simpa [abelian_heights_le_lem_14] using (matrix_linear_eq_lem_4104 m t ht).le) (fun t ht => by
      have h2 : val_iff_lem_160 v (G m) (γ t) ^ 2 < 4 * s (γ t) ^ 2 := by simpa [IsPolynomialRingsExistsPred102] using h1 t ht (some (1, m))
      have h3 := sp t ht
      rw [show abelian_heights_le_lem_14 v s (G m) 1 (γ t) / s (γ t) ^ (2 * 1) = val_iff_lem_160 v (G m) (γ t) / s (γ t) by simp [abelian_heights_le_lem_14]; field_simp]
      exact abs_le_of_sq_le_sq (by rw [div_pow, div_le_iff₀ (by positivity)]; linarith) zero_le_two) (by
      have h2 := fun t ht => h1 t ht (some (2, m))
      have h3 := fun t ht => (even_two_mul (κ + 2)).pow_pos (sp t ht)
      cases e : ε m <;> simp only [IsPolynomialRingsExistsPred102, e] at h2
      · exact .inr fun t ht => (div_le_one (h3 t ht)).2 (by simpa using (h2 t ht).le)
      · exact .inl fun t ht => (le_div_iff₀ (h3 t ht)).2 (by simpa [neg_le_iff_add_nonneg] using (h2 t ht).le))
    t1 (log_sum_prod_exists_lem.imp_right And.left)
  simpa only [abelian_heights_le_lem_14, mul_zero, pow_zero, div_one] using this

theorem core_arithmetic_le_lem_104 (hA : ArtinGaloisStruct436) {S : ℕ} (hS : 16 ≤ S) {m κ : ℕ} (hm : m ≤ S) (hκ : κ < S) :
    (m + 1) * 2 ^ (m + 1) * (2 * ((3 * (m + 1) + 1) * (3 * (κ + 1)))) ≤ absDef_436 2 S ∧
      (κ + 1) * (2 * 2 ^ (κ + 5) ^ 2) ≤ absDef_436 2 S ∧ 16 * S ^ 3 ≤ 2 ^ S := by
  have h1 := (hA.2.2 0 0 S 0).2.2 hS
  have h2 : S < 2 ^ S := Nat.lt_two_pow_self
  have h3 : 16 * S ^ 3 ≤ 2 ^ S := ((Nat.mul_le_mul_right _ hS).trans_eq (by ring)).trans h1
  have h4 : 16 * S ^ 2 ≤ S ^ 3 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  refine ⟨le_trans ?_ ((hA.2.2 0 0 (2 ^ S) 0).2.2 (by omega)), ?_, h3⟩
  · calc _ ≤ 2 ^ S * 2 ^ (S + S) * 2 ^ S := by
          gcongr
          exacts [by omega, by omega, le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (show _ ≤ 4 * S by omega) (show _ ≤ 3 * S by omega))) (by nlinarith)]
      _ = _ := by ring
  · refine (Nat.mul_le_mul_right _ (show κ + 1 ≤ 2 ^ S by omega)).trans ?_
    rw [← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ S by nlinarith)

end CoreArithmeticNs24

open CoreArithmeticNs24 in
theorem MatrixLinearNs164 : ArtinGaloisStruct436 → AbsStruct26 → IsHasDerivAbsSumLePred → IsArtinGaloisEqPred1606 := by
  classical
  intro hA hE hL c K ι A μ _ _ _ S κ ρ L H ConvexMeasureNs1122 F pt P ⟨ok, hH, hP⟩ ⟨m1, hF, log_sum_prod_exists_lem⟩ ⟨a, ha⟩ hκ r1 r2 ne
  obtain ⟨hS, hι, core_arithmetic_eq_lem_22208, -, h_step_hyp_58988, -⟩ := K.out ok
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := core_arithmetic_le_lem_104 hA hS m1 hκ
  have polynomialRingsDef_754 : 16 * S ^ 2 ≤ S ^ 3 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  have h_step_hyp_15942 : 16 * S ≤ S ^ 2 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  have h_norm_hyp_106 : ∀ i ≤ κ + 2, (i + 1) * (7 * S ^ 2) ≤ 8 * S ^ 3 := fun i hi =>
    (Nat.mul_le_mul_right _ (show i + 1 ≤ S + 2 by omega)).trans (by nlinarith)
  have matrix_linear_le_lem_2338 := fun D => ((hA.1 ι L S D).2.2.2.2.2.2.2 core_arithmetic_eq_lem_22208).1
  have dq := (hA.1 ι L 0 0).2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3⟩ := ((hA.1 ι L S S).2.2.2.2.2.2.2 core_arithmetic_eq_lem_22208).2 H a fun i _ => hH i
  have matrixLinearDef_510 : ∀ {D f}, f ∈ W L ^ D → val_iff_lem_160 v f ∈ W L ^ (D + 3 * S ^ 2) := fun h => sum_mem fun j _ =>
    mono hA (mul (v1 j) ((matrix_linear_le_lem_2338 _ _ h).2 j)) (by nlinarith)
  obtain ⟨M, hM⟩ := (P.image fun p => |H a (pt p)|).bddAbove
  obtain ⟨R, hR⟩ := (P.image fun p => ∑ i, pt p i ^ 2).bddAbove
  obtain ⟨G, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ : ∃ G : Option μ → CoreArithmeticNs2252 ι, (∀ l, G (some l) = F l) ∧ (∀ l, G l ∈ W L ^ S) ∧
      (∀ p ∈ P, ∀ l, |G l (pt p)| < 1) ∧ ∀ p ∈ P, val_iff_lem_160 v (G none) (pt p) ≠ 0 := by
    have M0 : 0 < |M| + 1 := by positivity
    refine ⟨fun o => o.elim ((|M| + 1)⁻¹ • H a) F, fun _ => rfl, Option.forall.2 ⟨Submodule.smul_mem _ _ (hH a), hF⟩,
      fun p hp => Option.forall.2 ⟨?_, log_sum_prod_exists_lem p hp⟩, fun p hp => ?_⟩
    · show |(_ * _ : ℝ)| < 1
      rw [abs_mul, abs_of_pos (inv_pos.2 M0), inv_mul_lt_one₀ M0]
      linarith [hM (Finset.mem_image_of_mem _ hp), le_abs_self M]
    · have := (v3 (H a) _).1 ((Function.update_eq_self a H).symm ▸ (hP p hp).2)
      rw [dq] at this ⊢
      simpa [fderiv_const_smul_field, M0.ne'] using this
  obtain ⟨⟨j, ε⟩, -, PolynomialRingsNs244, ⟨p1, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := hA.2.1 A (Option μ × (Option μ → Bool)) P Finset.univ (fun p b => ∀ l,
    |val_iff_lem_160 v (G l) (pt p)| ≤ |val_iff_lem_160 v (G b.1) (pt p)| ∧ 0 ≤ (if b.2 l then 1 else -1 : ℝ) * abelian_heights_le_lem_14 v (val_iff_lem_160 v (G b.1)) (G l) (κ + 2)
      (pt p)) (fun p _ => (Finite.exists_max fun l => |val_iff_lem_160 v (G l) (pt p)|).elim fun j hj => ⟨(j, fun l => decide
        (0 ≤ abelian_heights_le_lem_14 v (val_iff_lem_160 v (G j)) (G l) (κ + 2) (pt p))), Finset.mem_univ _, fun l => ⟨hj l, by
          split_ifs with h <;> simp only [decide_eq_true_eq, not_le] at h <;> linarith⟩⟩) ne
  obtain ⟨s, hs⟩ : ∃ s, s = val_iff_lem_160 v (G j) := ⟨_, rfl⟩
  simp only [← hs] at core_arithmetic_ne_zero_lem_70
  have s1 : s ∈ W L ^ (S + 3 * S ^ 2) := hs ▸ matrixLinearDef_510 (g2 j)
  have n1 : ∀ l i, abelian_heights_le_lem_14 v s (G l) i ∈ W L ^ ((i + 1) * (7 * S ^ 2)) := fun l i => by
    induction i with
    | zero => exact mono hA (g2 l) (by omega)
    | succ i ih =>
      exact sub_mem (mono hA (mul s1 (matrixLinearDef_510 ih)) (by rw [add_one_mul (i + 1)]; omega))
        (Submodule.smul_mem _ _ (mono hA (mul ih (matrixLinearDef_510 s1)) (by rw [add_one_mul (i + 1)]; omega)))
  have mvpoly_poly_eq_lem_1986 : ∀ k, IsPolynomialRingsExistsPred102 v s G ε (R + 1) (κ + 2) k ∈ W L ^ 2 ^ S := by
    rintro (_ | ⟨k, l⟩)
    · exact sub_mem (IsAbelianHeightsLePred24 hA _) (sum_mem fun i _ => mono hA (tensorPower (mvpolyPolySuppDef_10 hA i) 2) (by omega))
    fin_cases k
    exacts [sub_mem (IsAbelianHeightsLePred24 hA _) (mono hA (tensorPower (g2 l) 2) (by omega)), sub_mem (Submodule.smul_mem _ _ (mono hA (tensorPower s1 2)
      (by omega))) (mono hA (tensorPower (matrixLinearDef_510 (g2 l)) 2) (by omega)), add_mem (Submodule.smul_mem _ _ (mono hA (n1 l _)
        ((h_norm_hyp_106 _ le_rfl).trans (by omega)))) (mono hA (tensorPower s1 _) ((Nat.mul_le_mul (show _ ≤ 4 * S ^ 2 by omega)
          (show _ ≤ 4 * S by omega)).trans (le_trans (le_of_eq (by ring)) matrix_linear_mem_lem_616)))]
  obtain ⟨η, e0, e1⟩ := (hE ι v fun j => (matrix_linear_le_lem_2338 _ _ (v1 j)).1).2 _ _ (G j) (PolynomialRingsNs244.image pt) (fun k => (matrix_linear_le_lem_2338 _ _ (mvpoly_poly_eq_lem_1986 k)).1)
    (matrix_linear_le_lem_2338 _ _ (g2 j)).1 (isBounded_iff_forall_norm_le.2 ⟨|R| + 2, fun x hx => (pi_norm_le_iff_of_nonneg
      (by positivity)).2 fun i => by
        have h1 : ∑ i, x i ^ 2 < R + 1 := by simpa [IsPolynomialRingsExistsPred102] using hx none
        have h2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i)
        exact abs_le.2 ⟨by nlinarith [le_abs_self R], by nlinarith [le_abs_self R]⟩⟩)
    (fun x hx e => by simpa [IsPolynomialRingsExistsPred102, hs, e] using hx (some (1, j))) (Finset.forall_mem_image.2 fun p hp => by
      have h1 := abs_pos.1 ((abs_pos.2 (artin_galois_eq_lem_10278 p (p1 hp))).trans_le (core_arithmetic_ne_zero_lem_70 p hp none).1)
      rintro (_ | ⟨k, l⟩)
      · simpa [IsPolynomialRingsExistsPred102] using (hR (Finset.mem_image_of_mem _ (p1 hp))).trans_lt (lt_add_one R)
      fin_cases k
      · simpa [IsPolynomialRingsExistsPred102] using coreArithmeticDef_2204 p (p1 hp) l
      · have := sq_le_sq.2 (core_arithmetic_ne_zero_lem_70 p hp l).1
        show 0 < 4 * s (pt p) ^ 2 - val_iff_lem_160 v (G l) (pt p) ^ 2
        linarith [sq_pos_of_ne_zero h1]
      · exact add_pos_of_nonneg_of_pos (core_arithmetic_ne_zero_lem_70 p hp l).2 ((even_two_mul _).pow_pos h1))
  obtain ⟨Λ, l1, sqrtNormIntegralDef⟩ := measurableDef_6 r1 (by linarith) κ.succ_pos
  obtain ⟨⟨σ, k, convexMeasureDef_642⟩, -, BinaryPolynomial, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334⟩ := hA.2.1 A (ℝ × Option (Fin 3 × Option μ) × ℝ) PolynomialRingsNs244
    ({1, -1} ×ˢ Finset.univ ×ˢ Λ) (fun p b => ∃ (x y : ι → ℝ) (θ : ℝ), IsPolynomialRingsExistsPred102 v s G ε (R + 1) (κ + 2) b.2.1 x = η ∧
      val_iff_lem_160 v (IsPolynomialRingsExistsPred102 v s G ε (R + 1) (κ + 2) b.2.1) x ≠ 0 ∧ 0 ≤ b.2.2 ∧ |θ| ≤ 1 ∧ s y ≠ 0 ∧
      G j y - G j x + b.1 * b.2.2 = 0 ∧ (∀ g, CoreArithmeticNs3798 g → val_iff_lem_160 v g = 0 → g x = g (pt p) ∧ g y = g (pt p)) ∧
      ∀ l, (∀ i ≤ κ, |abelian_heights_le_lem_14 v s (G l) i y / s y ^ (2 * i)| * b.2.2 ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧
        |G l (pt p) - ∑ i ∈ Finset.range (κ + 1), abelian_heights_le_lem_14 v s (G l) i y / s y ^ (2 * i) * (θ * b.2.2) ^ i /
          i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1)) (fun p hp => by
      obtain ⟨γ, a, b, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := e1 _ (Finset.mem_image_of_mem _ hp)
      obtain ⟨σ, d1, convexMeasureDef_642, d2, u, t, θ, d3, core_arithmetic_le_lem_3474⟩ := core_arithmetic_nonempty_lem hA hL hs (matrix_linear_le_lem_2338 _ _ s1).1 (fun l i => (matrix_linear_le_lem_2338 _ _ (n1 l i)).1) r2 sqrtNormIntegralDef
        c1 c2 (hs ▸ combinatoricsGraphDef_634) e0 combinatoricsGraphDef_290
      obtain ⟨k, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ := polynomial_rings_prop_lem_1164 u d3
      exact ⟨(σ, k, convexMeasureDef_642), by simpa [d2] using d1, γ u, γ t, θ, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198, matrix_linear_eq_lem_12938 ▸ core_arithmetic_le_lem_3474⟩) (Finset.nonempty_iff_ne_empty.2
        fun e => by simp [e, ne.ne_empty] at p2)
  choose! x y θ x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 core_arithmetic_le_lem_2118 core_arithmetic_le_lem_1870 core_arithmetic_le_lem_5120 using matrix_linear_ne_zero_lem_334
  have polynomial_rings_eq_lem_4406 := sub_mem (mvpoly_poly_eq_lem_1986 k) (IsAbelianHeightsLePred24 hA η)
  dsimp only at x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_2118 core_arithmetic_le_lem_5120
  generalize IsPolynomialRingsExistsPred102 v s G ε (R + 1) (κ + 2) k = h at x1 core_arithmetic_le_lem_5742 polynomial_rings_eq_lem_4406
  have up : ∀ f ∈ W L ^ 2 ^ S, ∀ i, Function.update H a f i ∈ W L ^ 2 ^ S := fun f hf =>
    (Function.forall_update_iff H fun _ g => g ∈ W L ^ 2 ^ S).2 ⟨hf, fun i _ => mono hA (hH i) (by omega)⟩
  have u0 := up _ polynomial_rings_eq_lem_4406
  have u1 := up _ (mono hA (g2 j) (by omega))
  have w := fun D => (hA.1 (Option (ι ⊕ ι)) (L.map (pull (some ∘ .inl))) 0 D).2.1 (L.map (pull (some ∘ .inr)))
  have polynomial_rings_lt_lem_158 := fun D f hf => (w D).1 ((hA.1 ι L 0 D).2.2.1 _ _ f hf)
  have abelianHeightsDef_260 := fun D f hf => (w D).2 ((hA.1 ι L 0 D).2.2.1 _ _ f hf)
  have C0 : (0 : ℝ) < 2 ^ (κ + 5) ^ 2 := by positivity
  have C1 : (κ + 1 : ℝ) * (2 * 2 ^ (κ + 5) ^ 2) ≤ absDef_436 2 S := by exact_mod_cast matrix_linear_ne_zero_lem_38
  generalize (2 : ℝ) ^ (κ + 5) ^ 2 = C at core_arithmetic_le_lem_5120 C0 C1
  refine ⟨_, fun o => o.elim ((fun z => z none) * pull (some ∘ .inr) s - fun _ => 1) (Sum.elim
      (fun i => pull (some ∘ .inl) (Function.update H a (h - fun _ => η) i)) fun i => pull (some ∘ .inr)
        (Function.update H a (G j) i) - pull (some ∘ .inl) (Function.update H a (G j) i) +
          fun _ => if i = a then σ * convexMeasureDef_642 else 0), (ConvexMeasureNs1122.erase a).image (some ∘ .inl),
    fun q => (convexMeasureDef_642 ^ (q.1 : ℕ) / (2 * C)) • (pull (some ∘ .inr) (abelian_heights_le_lem_14 v s (F q.2) q.1) * (fun z => z none) ^ (2 * (q.1 : ℕ))),
    fun p o => o.elim (s (y p))⁻¹ (Sum.elim (x p) (y p)), BinaryPolynomial, ⟨witt_subspace_eq_lem_336.trans p1, p2.trans ((mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_182
      (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))⟩,
    ⟨(K.out h_step_hyp_58988).2.2.2.1 _ (by omega), ?_, fun p hp => ⟨?_, fun ξ hξ => ?_⟩⟩, ⟨?_, fun q => Submodule.smul_mem _ _
      (mono hA (mul (abelianHeightsDef_260 _ _ (g1 q.2 ▸ n1 _ _)) (tensorPower (mvpolyPolySuppDef_10 hA none) _)) (by have := h_norm_hyp_106 q.1 (by omega); omega)),
      fun p hp q => ?_⟩, ?_, fun p hp => ⟨fun i => 2 * C * θ p ^ (i : ℕ) / (i : ℕ).factorial, ?_, fun l => ?_⟩⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 matrix_linear_mem_lem_1776) (by positivity))
    have : (({1, -1} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    simp only [Finset.card_univ, Finset.card_product, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, mul_div_assoc, Nat.cast_ofNat] at l1 ⊢
    gcongr
  · rintro (_ | i | i)
    exacts [sub_mem (mono hA (mul (mvpolyPolySuppDef_10 hA none) (abelianHeightsDef_260 _ _ s1)) (by omega)) (IsAbelianHeightsLePred24 hA _), polynomial_rings_lt_lem_158 _ _ (u0 i),
      add_mem (sub_mem (abelianHeightsDef_260 _ _ (u1 i)) (polynomial_rings_lt_lem_158 _ _ (u1 i))) (IsAbelianHeightsLePred24 hA _)]
  · rintro (_ | i | i) hi
    · exact sub_eq_zero.2 (inv_mul_cancel₀ (core_arithmetic_le_lem_2382 p hp))
    · show Function.update H a _ i (x p) = 0
      by_cases e : i = a
      · simp [e, x1 p hp]
      · rw [Function.update_of_ne e, (core_arithmetic_le_lem_1870 p hp _ (matrix_linear_le_lem_2338 _ _ (hH i)).1 (v2 i e)).1]
        exact (hP p (p1 (witt_subspace_eq_lem_336 hp))).1 i fun m => hi (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨e, m⟩))
    · show Function.update H a _ i (y p) - Function.update H a _ i (x p) + _ = 0
      by_cases e : i = a
      · simpa [e] using core_arithmetic_le_lem_2118 p hp
      · simp [e, core_arithmetic_le_lem_1870 p hp _ (matrix_linear_le_lem_2338 _ _ (hH i)).1 (v2 i e)]
  · have linear_recurrence_eq_lem_96 : (fun i => ξ (some (.inl i))) = 0 := (v3 (h - fun _ => η) (x p)).2 (by
      have := core_arithmetic_le_lem_5742 p hp
      rwa [dq, ← fderiv_sub_const η, ← dq] at this) _ fun i =>
        (congrArg (· ξ) (deriv_eq_lem_270 _ (matrix_linear_le_lem_2338 _ _ (u0 i)).1 _).fderiv).symm.trans (hξ (some (.inl i)))
    have f1 : (fun i => ξ (some (.inr i))) = 0 := (v3 (G j) (y p)).2 (hs ▸ core_arithmetic_le_lem_2382 p hp) _ fun i => by
      have : fderiv ℝ _ (y p) (fun i => ξ (some (.inr i))) - fderiv ℝ _ (x p) (fun i => ξ (some (.inl i))) = (0 : ℝ) :=
        (congrArg (· ξ) (((deriv_eq_lem_270 _ (matrix_linear_le_lem_2338 _ _ (u1 i)).1 _).sub (deriv_eq_lem_270 _ (matrix_linear_le_lem_2338 _ _ (u1 i)).1 _)).add_const
          _).fderiv).symm.trans (hξ (some (.inr i)))
      rwa [linear_recurrence_eq_lem_96, map_zero, sub_zero] at this
    have f2 : (s (y p))⁻¹ * fderiv ℝ s (y p) (fun i => ξ (some (.inr i))) + s (y p) * ξ none = 0 :=
      (congrArg (· ξ) (((hasFDerivAt_apply none _).mul (deriv_eq_lem_270 _ (matrix_linear_le_lem_2338 _ _ s1).1 _)).sub_const (1 : ℝ)).fderiv).symm.trans
        (hξ none)
    funext o
    rcases o with _ | i | i
    exacts [by simpa [f1, core_arithmetic_le_lem_2382 p hp] using f2, congrFun linear_recurrence_eq_lem_96 i, congrFun f1 i]
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul hκ m1).trans (by nlinarith)
  · have := (core_arithmetic_le_lem_5120 p hp (some q.2)).1 q.1 (by omega)
    show |_ * (abelian_heights_le_lem_14 v s (F q.2) q.1 (y p) * (s (y p))⁻¹ ^ _)| < 1
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (core_arithmetic_le_lem_5916 p hp) _) (by positivity)), inv_pow, ← div_eq_mul_inv,
      ← g1, div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  · rw [Finset.card_image_of_injective _ ((Option.some_injective _).comp Sum.inl_injective),
      Finset.card_erase_add_one ha]
  · refine (Finset.sum_le_card_nsmul _ _ (2 * C) fun i _ => ?_).trans (by simpa using C1)
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity), Nat.abs_cast]
    exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (core_arithmetic_le_lem_306 p hp)))
  · refine le_trans (le_of_eq ?_) ((core_arithmetic_le_lem_5120 p hp (some l)).2.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [κ.cast_nonneg (α := ℝ)]) (by positivity)))
    rw [Finset.sum_range, g1]
    refine congrArg (|_ - ·|) (Finset.sum_congr rfl fun i _ => ?_)
    show _ * (_ * (abelian_heights_le_lem_14 v s (F l) i (y p) * (s (y p))⁻¹ ^ _)) = _
    rw [inv_pow, ← div_eq_mul_inv, mul_pow]
    field_simp

end MatrixLinearNs2726
