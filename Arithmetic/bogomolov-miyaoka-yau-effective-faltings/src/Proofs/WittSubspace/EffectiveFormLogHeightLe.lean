module
public import Proofs.WittSubspace.EffectiveFormDegreesWittSubspaceDegrees
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

public section

namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville NumberField Module AbcStatement Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 Arithmetic2.V.WittSubspaceNs60 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (PolynomialRingsNs54)
open WittSubspaceDegreesNs WittSubspaceDegreesNs14
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

private lemma log_height_le_lem_150 {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement.ht (x / y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  have h := Height.logHeight₁_mul_le x y⁻¹
  rw [Height.logHeight₁_inv, ← div_eq_mul_inv] at h
  unfold AbcStatement.ht
  rw [← add_div]
  gcongr

private lemma log_exp_le_lem_46 {x : ℝ} (hx : 1 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ 2 * x := by
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le (Nat.le_ceil _)
  rw [Real.log_le_iff_le_exp hpos]
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hlt := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private lemma witt_subspace_le_lem_148 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g a b c : ℕ} (h : c + b + a ≤ g) :
    13 * a + 4 * a * b + c + 5 ≤ G (5 * g + 2) + 2 ∧ 2 * g + 2 * a + 6 ≤ G (5 * g + 2) + 2 ∧
      G (G (5 * g + 2) + 2) ≤ G^[99] g ∧
      2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) ≤ G^[99] g := by
  have deriv_coeff_nat_deg_le_lem_6 := hG.2 (5 * g + 2)
  have hsq : (5 * g + 2 + 2) ^ 2 ≤ (5 * g + 2 + 2) ^ (5 * g + 2 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hab : a * b ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, h_eq_hyp_32, -⟩ := core_arithmetic_eq_lem_4820 G hG
  have up : ∀ {i j x}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij =>
    hx.trans (hmono _ _ g g hij le_rfl)
  have hg : ∀ i, g ≤ G^[i] g := fun i => up (i := 0) le_rfl (Nat.zero_le i)
  have hc : ∀ {m}, m ≤ 10 ^ 9 → ∀ i, 3 ≤ i → m ≤ G^[i] g := fun hm i hi => up (hm.trans (h_eq_hyp_32 g)) hi
  have h_le_hyp_7640 : 5 * g ≤ G^[4] g := (h_step_hyp_16020 3 g 5 g (hc (by norm_num) 3 le_rfl) (hg 3)).2.1
  have hgm : 5 * g + 2 ≤ G^[5] g := (h_step_hyp_16020 4 g _ 2 h_le_hyp_7640 (hc (by norm_num) 4 (by norm_num))).1
  have hX : G (5 * g + 2) ≤ G^[6] g := (h_step_hyp_16020 5 g _ _ hgm hgm).2.2.2.2.2
  have hg₁ : G (5 * g + 2) + 2 ≤ G^[7] g := (h_step_hyp_16020 6 g _ 2 hX (hc (by norm_num) 6 (by norm_num))).1
  have h_step_hyp_39806 : G (G (5 * g + 2) + 2) ≤ G^[8] g := (h_step_hyp_16020 7 g _ _ hg₁ hg₁).2.2.2.2.2
  have hg1 : g + 1 ≤ G^[7] g := (h_step_hyp_16020 6 g g 1 (hg 6) (hc (by norm_num) 6 (by norm_num))).1
  have h1 : (g + 1) * G (5 * g + 2) ≤ G^[8] g := (h_step_hyp_16020 7 g _ _ hg1 (up hX (by norm_num))).2.1
  have h4 : 4 * g ≤ G^[7] g := (h_step_hyp_16020 6 g 4 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1
  have h_le_hyp_3072 : 4 * g * g ≤ G^[8] g := (h_step_hyp_16020 7 g _ _ h4 (hg 7)).2.1
  have hs : (g + 1) * G (5 * g + 2) + 4 * g * g ≤ G^[9] g := (h_step_hyp_16020 8 g _ _ h1 h_le_hyp_3072).1
  have h2 : 2 * g ≤ G^[9] g :=
    up ((h_step_hyp_16020 6 g 2 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1) (by norm_num)
  exact ⟨by nlinarith, by nlinarith, up h_step_hyp_39806 (by norm_num),
    up (h_step_hyp_16020 9 g _ _ h2 hs).2.1 (by norm_num)⟩

private lemma witt_subspace_prop_of_inf_place_fin_place_lem_30 {G : ℕ → ℕ} (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (merge : InfPlaceFinPlaceStruct8 G) {ζ φ : Type}
    [Fintype ζ] [Fintype φ] {g : ℕ} (hcard : card ζ + card φ ≤ g) {F : Type} [Field F]
    [NumberField F] (hd : finrank ℚ F ≤ g) {J r : ℝ} {z : φ → ζ → F} {β : φ → F}
    {a : InfinitePlace F → φ} {b : FinitePlace F → φ} (hr : discrLogAbsDef_6 F ≤ r) (h_mem_hyp_1882 : r ≤ J)
    (hz : ∀ f i, AbcStatement.ht (z f i) ≤ g * J) (hβ : ∀ f, β f ≠ 0 ∧ AbcStatement.ht (β f) ≤ g * J)
    (hfin : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ Real.exp r) :
    ∃ N ≤ G (5 * g + 2), ∃ (n : φ × Bool → Bool → 𝓞 F) (w : φ × Bool → Bool → ζ → 𝓞 F)
      (y c : φ × Bool → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHeightFinrankDef_2 (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f.1 i ∧ logHeightFinrankDef_2 (w f s i) ≤ ν + 2 * r) ∧
      (∀ f, logHeightFinrankDef_2 (y f) ≤ ν' ∧ logHeightFinrankDef_2 (c f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ logHeightFinrankDef_2 U ≤ N * J ∧
      M ≠ 0 ∧ logHeightFinrankDef_2 M ≤ N * discrLogAbsDef_6 F ∧ logHeightFinrankDef_2 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 =
        U * (∑ f, (c f : F) * n f false ^ (2 * g) / β f.1 +
          μ * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1) ∧
      finrank ℚ F * (ν' + 2 * g * ν) + infPlaceFinPlaceDef_2 β a b ≤ artinGaloisDef (Algebra.norm ℤ U) + N * discrLogAbsDef_6 F := by
  obtain ⟨hD1, hlh⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 F
  have hr1 : 1 ≤ r := hD1.trans hr
  set q : ℕ := ⌈Real.exp r⌉₊
  have hq : Real.exp r ≤ q := Nat.le_ceil _
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq
  have h_step_hyp_19108 : logHeightFinrankDef_2 (q : 𝓞 F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := hlh 0 0
    have h := hint q
    rw [Int.cast_natCast] at h
    rw [h, Arithmetic2.artinGaloisDef, Int.cast_natCast, abs_of_nonneg polynomial_rings_eq_lem_1442.le, max_eq_right (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))]
    exact log_exp_le_lem_46 hr1
  have h_step_hyp_20782 : AbcStatement.ht (q : F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, h_eq_hyp_7622, -⟩ := hlh (q : 𝓞 F) 0
    simpa using h_eq_hyp_7622.trans h_step_hyp_19108
  let z' : φ × Bool → ζ → F := fun f i => if f.2 then z f.1 i / q else z f.1 i
  have hz' : ∀ f i, AbcStatement.ht (z' f i) ≤ ((g : ℝ) + 2) * J := by
    rintro ⟨f, _ | _⟩ i
    · simp only [z', Bool.false_eq_true, ↓reduceIte]
      nlinarith [hz f i]
    · simp only [z', ↓reduceIte]
      nlinarith [log_height_le_lem_150 (z f i) q, hz f i]
  have ha' : ∀ (v : InfinitePlace F) i, v (z' (a v, true) i) ≤ 1 := by
    intro v i
    simp only [z', ↓reduceIte, map_div₀, InfinitePlace.map_natCast]
    exact (div_le_one polynomial_rings_eq_lem_1442).mpr ((hinf v i).trans hq)
  have hb' : ∀ (w : FinitePlace F) i, w (z' (b w, false) i) ≤ 1 := by
    simpa [z'] using hfin
  have h_step_hyp_41814 : card ζ + card (φ × Bool) + finrank ℚ F + 2 * g ≤ 5 * g + 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  have h_step_hyp_39844 : (g : ℝ) + 2 ≤ ((5 * g + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨N, h_abs_le_hyp_192, hN⟩ := merge ζ (φ × Bool) _ (2 * g) _ _ h_step_hyp_41814 h_step_hyp_39844
  obtain ⟨n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', -, h_le_hyp_14004, hM, h_log_le_hyp_124, h_step_hyp_36690, hΘ, hrel, h_step_hyp_30152⟩ :=
    hN F rfl J z' (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false))
      (hr.trans h_mem_hyp_1882) hz' (fun f => ⟨(hβ f.1).1, (hβ f.1).2.trans (by nlinarith)⟩) hb' ha'
  let w' : φ × Bool → Bool → ζ → 𝓞 F := fun f s i => if f.2 then (q : 𝓞 F) * w f s i else w f s i
  have hw' : ∀ f s i, (w' f s i : F) = n f s * z f.1 i ∧ logHeightFinrankDef_2 (w' f s i) ≤ ν + 2 * r := by
    rintro ⟨f, _ | _⟩ s i
    · refine ⟨by simpa [w', z'] using ((hn (f, false) s).2.2 i).1, ?_⟩
      simp only [w', Bool.false_eq_true, ↓reduceIte]
      linarith [((hn (f, false) s).2.2 i).2]
    · have h : (w (f, true) s i : F) = n (f, true) s * (z f i / q) := ((hn (f, true) s).2.2 i).1
      have hq' : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast polynomial_rings_eq_lem_1442.ne')
      refine ⟨?_, ?_⟩
      · calc ((w' (f, true) s i : 𝓞 F) : F) = (q : F) * (w (f, true) s i : F) := by
              simp only [w', ↓reduceIte]
              push_cast
              ring
          _ = _ := by rw [h]; field_simp
      · simp only [w', ↓reduceIte]
        linarith [(hlh (q : 𝓞 F) (w (f, true) s i)).1, ((hn (f, true) s).2.2 i).2]
  refine ⟨N, h_abs_le_hyp_192, n, w', y, c, U, M, μ, ν, ν', fun f s => ⟨(hn f s).1, (hn f s).2.1,
    fun i => hw' f s i⟩, hyc, hν, hν', h_le_hyp_14004, hM, h_log_le_hyp_124, h_step_hyp_36690, hΘ, hrel, ?_⟩
  have horder : Arithmetic2.V.infPlaceFinPlaceDef_2 (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false)) =
      infPlaceFinPlaceDef_2 β a b := rfl
  rw [horder] at h_step_hyp_30152
  push_cast at h_step_hyp_30152
  exact h_step_hyp_30152

private lemma witt_subspace_lt_lem_156 {g d N X E J r L O P γ ν ν' g₁ : ℝ} (hg : 0 ≤ g) (hd : d ≤ g)
    (val_fld_4070 : 0 ≤ N) (hNX : N ≤ X) (val_fld_5668 : 1 ≤ L) (hLr : L ≤ r) (h_step_hyp_59776 : E * r = J)
    (hT : 2 * g * ((g + 1) * X + 4 * g * g) ≤ E) (hg₁ : 2 * g ≤ g₁) (h_lt_hyp_1466 : 0 < J)
    (h_step_hyp_54882 : γ * J = N * L + ν' + 2 * g * (ν + 2 * r)) (hP : P < d * γ * J + J / g₁)
    (h_step_hyp_30152 : d * (ν' + 2 * g * ν) + O ≤ P + N * L) : g * O < J := by
  have h_ne_hyp_162 : d * γ * J = d * (N * L + ν' + 2 * g * (ν + 2 * r)) := by rw [mul_assoc, h_step_hyp_54882]
  have hO : O < (d + 1) * N * L + 4 * d * g * r + J / g₁ := by linarith
  rcases hg.eq_or_lt with hg0 | h_lt_hyp_1018
  · rw [← hg0, zero_mul]
    exact h_lt_hyp_1466
  have h_lt_hyp_1140 : 0 < g₁ := by linarith
  have h1 : (d + 1) * N * L ≤ (g + 1) * X * r :=
    mul_le_mul (mul_le_mul (by linarith) hNX val_fld_4070 (by linarith)) hLr (by linarith) (by nlinarith)
  have h2 : 4 * d * g * r ≤ 4 * g * g * r := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h3 : g * (J / g₁) ≤ J / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h_lt_hyp_1140 two_pos]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ r)
  rw [h_step_hyp_59776] at h4
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h_lt_hyp_1018.le
  calc g * O < g * ((d + 1) * N * L + 4 * d * g * r + J / g₁) := mul_lt_mul_of_pos_left hO h_lt_hyp_1018
    _ ≤ J := by linarith

theorem witt_subspace_eq_lem_3250 : IsWittSubspaceEqPred202 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_lem_14920 G G' hL merge integralDef_34 ι ζ φ _ _ _ S z β g hcard hS h_step_hyp_44314 F _ _ hd J t a b matrix_eq_zero_lem_168
    witt_subspace_eq_zero_lem_174 hz hβ hfin hinf
  obtain ⟨hsize, hnum, h_step_hyp_39806, h_step_hyp_22378⟩ := witt_subspace_le_lem_148 hL.1 (a := card φ) (b := card ζ)
    (c := card ι) (by omega)
  obtain ⟨hD1, hlh⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 F
  have val_fld_2826 : (1 : ℝ) ≤ G' g := by
    obtain ⟨hlt, -, -, hmono, -⟩ := core_arithmetic_eq_lem_4820 G hL.1
    have h1 : G^[1] g ≤ G^[99] g := hmono 1 99 g g (by norm_num) le_rfl
    have h2 := hlt g
    simp only [Function.iterate_one] at h1
    exact_mod_cast (show 1 ≤ G' g by have := hL.2 g; omega)
  have h_step_hyp_4904 : (0 : ℝ) < G' g := by linarith
  have h_lt_hyp_1466 : 0 < J := by nlinarith
  obtain ⟨r, h_step_hyp_7974⟩ : ∃ r : ℝ, r = J / G' g := ⟨_, rfl⟩
  have h_step_hyp_59776 : (G' g : ℝ) * r = J := by rw [h_step_hyp_7974, mul_div_cancel₀ _ h_step_hyp_4904.ne']
  have hr : discrLogAbsDef_6 F ≤ r := by rw [h_step_hyp_7974, le_div_iff₀ h_step_hyp_4904]; linarith
  have h_mem_hyp_1882 : r ≤ J := by nlinarith
  have h_step_hyp_57044 : ∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp r := by
    intro v i
    by_cases h0 : v (t (z (a v) i)) = 0
    · rw [h0]
      exact (Real.exp_pos r).le
    · have diff_on_diff_exists_lem_8 : Real.log (v (t (z (a v) i))) ≤ r := by
        rw [h_step_hyp_7974, le_div_iff₀ h_step_hyp_4904]
        linarith [hinf v i]
      calc _ ≤ |v (t (z (a v) i))| := le_abs_self _
        _ = Real.exp (Real.log _) := (Real.exp_log_eq_abs h0).symm
        _ ≤ Real.exp r := Real.exp_le_exp.2 diff_on_diff_exists_lem_8
  obtain ⟨N, h_abs_le_hyp_192, n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', h_le_hyp_14004, hM, h_log_le_hyp_124, h_step_hyp_36690, hΘ, hrel,
    h_step_hyp_30152⟩ := witt_subspace_prop_of_inf_place_fin_place_lem_30 witt_subspace_eq_of_mvpoly_poly_lem_350 merge (by omega) hd hr h_mem_hyp_1882 hz hβ hfin h_step_hyp_57044
  let x : WittSubspaceDegreesNs ζ φ → 𝓞 F := Sum.elim (fun q => n q.1 q.2) <|
    Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]
  have hzero' := witt_subspace_prop_of_mvpoly_poly_lem_22 (S := S) (z := z) (A := 2 * g) witt_subspace_eq_zero_lem_174 (fun f => (hβ f).1)
    (fun f s => (hn f s).1) (fun f s i => ((hn f s).2.2 i).1) hM rfl hΘ hrel
  have hNX : (N : ℝ) ≤ G (5 * g + 2) := by exact_mod_cast h_abs_le_hyp_192
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hxs : ∀ l, logHeightFinrankDef_2 (x l) ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
    have h_le_hyp_5224 : (N : ℝ) * discrLogAbsDef_6 F ≤ N * J := mul_le_mul_of_nonneg_left (hr.trans h_mem_hyp_1882) val_fld_4070
    have h_eq_hyp_6070 : (N : ℝ) * J + 2 * J ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith
    rintro (⟨f, s⟩ | ⟨f, s, i⟩ | f | f | j)
    · exact ((hn f s).2.1.trans hν).trans (by linarith)
    · exact ((hn f s).2.2 i).2.trans (by linarith)
    · exact ((hyc f).1.trans hν').trans (by linarith)
    · exact (hyc f).2.trans (by linarith)
    · fin_cases j
      · exact h_le_hyp_14004.trans (by linarith)
      · exact h_log_le_hyp_124.trans (by linarith)
      · exact h_step_hyp_36690.trans (by linarith)
  let τ : WittSubspaceDegreesNs ζ φ → ℝ := fun l => logHeightFinrankDef_2 (x l) / J
  set γ : ℝ := (N * discrLogAbsDef_6 F + ν' + 2 * g * (ν + 2 * r)) / J with hγ
  have h_step_hyp_6248 := ideal_prop_of_mvpoly_poly_lem_4 (S := S) (z := z) (β := β) (k' := G (5 * g + 2) + 2)
    (τ := τ) (s := (ν + 2 * r) / J) (γ := γ) core_arithmetic_eq_lem_14920 h_step_hyp_44314 (by omega) (fun f => ⟨?_, fun i => ?_⟩)
    (fun f => ?_)
  rotate_left
  · exact div_le_div_of_nonneg_right ((hn f true).2.1.trans (by linarith)) h_lt_hyp_1466.le
  · exact div_le_div_of_nonneg_right ((hn f true).2.2 i).2 h_lt_hyp_1466.le
  · have key : logHeightFinrankDef_2 M + logHeightFinrankDef_2 (y f) + 2 * g * (ν + 2 * r) ≤ N * discrLogAbsDef_6 F + ν' + 2 * g * (ν + 2 * r) := by
      linarith [(hyc f).1]
    calc logHeightFinrankDef_2 M / J + logHeightFinrankDef_2 (y f) / J + 2 * (g : ℕ) * ((ν + 2 * r) / J)
        = (logHeightFinrankDef_2 M + logHeightFinrankDef_2 (y f) + 2 * g * (ν + 2 * r)) / J := by ring
      _ ≤ γ := div_le_div_of_nonneg_right key h_lt_hyp_1466.le
  obtain ⟨f₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΘ
  have h_lt_hyp_468 : 0 ≤ ν := (hlh _ 0).2.2.2.1.trans (hn f₀ true).2.1
  have h_le_hyp_13360 : 0 ≤ ν' := (hlh _ 0).2.2.2.1.trans (hyc f₀).1
  have h_le_hyp_8336 : 0 ≤ γ := by
    have : 0 ≤ (N : ℝ) * discrLogAbsDef_6 F := mul_nonneg val_fld_4070 (by linarith)
    exact div_nonneg (add_nonneg (add_nonneg this h_le_hyp_13360) (mul_nonneg (by positivity)
      (by linarith))) h_lt_hyp_1466.le
  have h_step_hyp_54284 : ((G (G (5 * g + 2) + 2) : ℕ) : ℝ) * discrLogAbsDef_6 F ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_39806.trans (hL.2 g)) (by linarith)).trans matrix_eq_zero_lem_168
  have hU : artinGaloisDef (Algebra.norm ℤ U) < _ := integralDef_34 (WittSubspaceDegreesNs ζ φ) (WittSubspaceDegreesNs14 ι φ)
    (mvpolyPolyMvpolyDef_188 S z β (2 * g)) wittSubspaceDef_766 (G (5 * g + 2) + 2) (by rw [card_eq_lem_470]; exact hsize)
    (witt_subspace_prop_of_mvpoly_poly_lem_222 hS (by omega) (by rw [Fintype.card_prod, Fintype.card_bool]; omega))
    F (by omega) J γ x _ τ h_step_hyp_54284 hzero'
    (fun l => ⟨by rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne'], by rw [div_le_iff₀ h_lt_hyp_1466]; exact hxs l⟩) h_le_hyp_8336 h_step_hyp_6248
  have hT : ((2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast h_step_hyp_22378.trans (hL.2 g)
  push_cast at hT
  refine witt_subspace_lt_lem_156 (Nat.cast_nonneg g) (by exact_mod_cast hd) val_fld_4070 hNX hD1 hr h_step_hyp_59776 hT
    (g₁ := ((G (5 * g + 2) + 2 : ℕ) : ℝ)) (γ := γ) (P := artinGaloisDef (Algebra.norm ℤ U))
    (by exact_mod_cast (show 2 * g ≤ G (5 * g + 2) + 2 by omega)) h_lt_hyp_1466
    (by rw [hγ, div_mul_cancel₀ _ h_lt_hyp_1466.ne']) (by rw [add_mul, one_div_mul_eq_div] at hU; exact hU)
    h_step_hyp_30152

end Arithmetic2.CurveReduction.EffectiveForm
