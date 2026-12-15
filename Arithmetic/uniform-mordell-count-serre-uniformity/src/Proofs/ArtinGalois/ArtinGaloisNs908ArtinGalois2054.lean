module
public import Proofs.CombinatoricsGraph.ArtinGaloisNs908CombinatoricsGraphDeg

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs908
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma artin_galois_prop_lem_2054 {t y : K} {g g' : ℕ} {H H' : ℝ} {f : K} (hf : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

lemma log_card_sum_le_lem_46 : ht (0 : F) ≤ 0 := by
  simpa using log_card_sum_le_lem_64 (∅ : Finset ℕ) (fun _ => (0 : F))

lemma log_card_sum_le_lem_56 {ι : Type*} (s : Finset ι) (x : ι → F) {M : ℝ}
    (hx : ∀ i ∈ s, ht (x i) ≤ M) : ht (∑ i ∈ s, x i) ≤ Real.log s.card + s.card * M := by
  refine (log_card_sum_le_lem_64 s x).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => ht (x i)) M hx
  simp only [nsmul_eq_mul] at this
  linarith

lemma artin_galois_le_lem_3004 (g : ℕ) :
    2 * (2 * g + 1) ^ 2 ≤ (g + 2) ^ (g + 2) ∧ 4 * (2 * g + 1) ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    have h_norm_lt_hyp_22 : 16 ≤ (g + 2) ^ 2 := by nlinarith
    constructor <;> nlinarith

lemma log_le_lem_1098 (g : ℕ) :
    0 ≤ Real.log (2 * g + 1) ∧ Real.log (2 * g + 1) ≤ 2 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 1 by positivity)
  linarith

lemma log_coeff_le_of_nat_deg_lem_2 {p q : F[X]} {d : ℕ} {h k : ℝ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hph : ∀ j, ht (p.coeff j) ≤ h) (h_le_hyp_5456 : ∀ j, ht (q.coeff j) ≤ k)
    (h0 : 0 ≤ h) (linear_recurrence_eq_lem_476 : 0 ≤ k) (j : ℕ) :
    ht ((p * q).coeff j) ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by
  obtain ⟨h_le_hyp_4022, -⟩ := log_le_lem_1098 d
  have hR : 0 ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by positivity
  by_cases hj : j ≤ 2 * d
  · rw [coeff_mul]
    refine (log_card_sum_le_lem_56 _ _ (M := h + k) fun x _ =>
      (log_height_eq_zero_lem_2 _ _).trans (add_le_add (hph _) (h_le_hyp_5456 _))).trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((j + 1 : ℕ) : ℝ) ≤ 2 * d + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * d + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc)
      (mul_le_mul_of_nonneg_right hc (by linarith))
  · rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hq)) (by omega))]
    exact log_card_sum_le_lem_46.trans hR

lemma artin_galois_eventually_lem_68 (hG : CoreArithmeticNs3170 G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : CoreArithmeticNs42 F t y g H a) (hb : CoreArithmeticNs42 F t y g H b) : CoreArithmeticNs42 F t y (G g) (G g * (1 + H)) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, h_step_hyp_52622, h_step_hyp_21640, h_step_hyp_49626, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, h_step_hyp_37334, h_step_hyp_18570, h_step_hyp_51348, he₂⟩ := hb
  obtain ⟨h_le_hyp_4022, hL⟩ := log_le_lem_1098 g
  obtain ⟨s1, s2⟩ := artin_galois_le_lem_3004 g
  have h_le_hyp_724 := hG.2 g
  have IsPolyCoeffNatDegLePred6 : 2 * g ≤ G g := by nlinarith
  have hβ : (4 * (2 * g + 1) : ℝ) ≤ G g := by exact_mod_cast s2.trans h_le_hyp_724
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨A₁ * C B₂ + A₂ * C B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₁.1.trans (by omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_mul_C, coeff_mul_C]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
    refine (log_le_lem_886 _ _).trans ?_
    have h1 := log_coeff_le_of_nat_deg_lem_2 (hA₁.2 i) h_step_hyp_37334 (h_step_hyp_21640 i) h_step_hyp_51348 hH hH j
    have h2 := log_coeff_le_of_nat_deg_lem_2 (hA₂.2 i) h_step_hyp_52622 (h_step_hyp_18570 i) h_step_hyp_49626 hH hH j
    nlinarith
  · have h1 := log_coeff_le_of_nat_deg_lem_2 h_step_hyp_52622 h_step_hyp_37334 h_step_hyp_49626 h_step_hyp_51348 hH hH j
    nlinarith
  · rw [eval₂_add, eval₂_mul, eval₂_mul, ← he₁, ← he₂, eval₂_C, eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

lemma log_coeff_le_lem {A₁ A₂ : F[X][X]} {g : ℕ} {H : ℝ} (hA₁ : DegreeLe A₁ g)
    (hA₂ : DegreeLe A₂ g) (h_step_hyp_21640 : ∀ i j, ht ((A₁.coeff i).coeff j) ≤ H)
    (h_step_hyp_18570 : ∀ i j, ht ((A₂.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (i j : ℕ) :
    ht (((A₁ * A₂).coeff i).coeff j) ≤
      Real.log (2 * g + 1) + (2 * g + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) := by
  obtain ⟨h_le_hyp_4022, -⟩ := log_le_lem_1098 g
  have hR : 0 ≤ Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := by positivity
  by_cases hi : i ≤ 2 * g
  · have h_abs_hyp_36 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
        ht ((A₁.coeff x.1 * A₂.coeff x.2).coeff j) ≤
          Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := fun x _ =>
      log_coeff_le_of_nat_deg_lem_2 (hA₁.2 x.1) (hA₂.2 x.2) (h_step_hyp_21640 x.1) (h_step_hyp_18570 x.2) hH hH j
    have hs := log_card_sum_le_lem_56 _ _ h_abs_hyp_36
    rw [coeff_mul, finsetSum_coeff]
    refine hs.trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast (by omega : i + 1 ≤ 2 * g + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc) (mul_le_mul_of_nonneg_right hc hR)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add hA₁.1 hA₂.1)) (by omega)), coeff_zero]
    refine log_card_sum_le_lem_46.trans ?_
    positivity

lemma combinatorics_graph_eventually_lem_20 (hG : CoreArithmeticNs3170 G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : CoreArithmeticNs42 F t y g H a) (hb : CoreArithmeticNs42 F t y g H b) : CoreArithmeticNs42 F t y (G g) (G g * (1 + H)) (a * b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, h_step_hyp_52622, h_step_hyp_21640, h_step_hyp_49626, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, h_step_hyp_37334, h_step_hyp_18570, h_step_hyp_51348, he₂⟩ := hb
  obtain ⟨h_le_hyp_4022, hL⟩ := log_le_lem_1098 g
  obtain ⟨s1, s2⟩ := artin_galois_le_lem_3004 g
  have h_le_hyp_724 := hG.2 g
  have IsPolyCoeffNatDegLePred6 : 2 * g ≤ G g := by nlinarith
  have hβ : (2 * (2 * g + 1) ^ 2 : ℝ) ≤ G g := by exact_mod_cast s1.trans h_le_hyp_724
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have p1 := mul_le_mul_of_nonneg_right hβ hH
  have p2 : (2 * g + 1) * Real.log (2 * g + 1) ≤ (2 * g + 1) * (2 * g) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_mul_le.trans (by have := hA₁.1; have := hA₂.1; omega)
  · rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans ?_
    have := hA₁.2 x.1; have := hA₂.2 x.2; omega
  · exact natDegree_mul_le.trans (by omega)
  · refine (log_coeff_le_lem hA₁ hA₂ h_step_hyp_21640 h_step_hyp_18570 hH i j).trans ?_
    have e : (2 * (g : ℝ) + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) =
        (2 * g + 1) * Real.log (2 * g + 1) + 2 * (2 * g + 1) ^ 2 * H := by ring
    rw [e]
    nlinarith
  · have h1 := log_coeff_le_of_nat_deg_lem_2 h_step_hyp_52622 h_step_hyp_37334 h_step_hyp_49626 h_step_hyp_51348 hH hH j
    have witt_subspace_eq_lem_336 : (2 * g + 1 : ℝ) ≤ (2 * g + 1) ^ 2 := by nlinarith
    have core_arithmetic_exists_lem_182 : (2 * g + 1 : ℝ) * (H + H) ≤ 2 * (2 * g + 1) ^ 2 * H := by nlinarith
    nlinarith
  · rw [eval₂_mul, ← he₁, ← he₂]
    simp only [map_mul]
    ring

lemma artin_galois_prop_of_coeff_nat_deg_lem_10 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {B : F[X]} {V : F[X][X]}
    {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (matrix_linear_mem_lem_2216 : g ≤ c) (h_step_hyp_16512 : B.natDegree ≤ g)
    (h_mvpoly_poly_ne_zero_hyp : ∀ j, ht (B.coeff j) ≤ H) (hV : CoreArithmeticNs3446 V c (c * (1 + H))) :
    CoreArithmeticNs3446 (C B * V) (G c) (G c * (1 + H)) := by
  have deriv_coeff_nat_deg_le_lem_6 : (2 * c + 1) * (c + 2) ≤ G c := by
    refine le_trans ?_ (hG.2 c)
    have h1 : 2 * c + 1 ≤ (c + 2) ^ (c + 1) := by
      rcases c with _ | c
      · simp
      · have : (c + 1 + 2) ^ 2 ≤ (c + 1 + 2) ^ (c + 1 + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    calc (2 * c + 1) * (c + 2) ≤ (c + 2) ^ (c + 1) * (c + 2) := Nat.mul_le_mul_right _ h1
      _ = (c + 2) ^ (c + 2) := by ring
  have polyCoeffSumDef_2 : 2 * c ≤ G c := le_trans (by nlinarith) deriv_coeff_nat_deg_le_lem_6
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hV.1.1.trans (by omega))
  · rw [coeff_C_mul]
    exact (natDegree_mul_le).trans (by have := hV.1.2 i; omega)
  · rw [coeff_C_mul]
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G c * (1 + H) := by positivity
    by_cases hj : g + c < j
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le) (by have := hV.1.2 i; omega))]
      have := log_height_log_abs_le_lem_2 (F := F) 0
      simp only [Nat.cast_zero, Real.log_zero] at this
      linarith
    · replace hj := not_lt.mp hj
      rw [coeff_mul]
      refine (log_card_sum_le_lem_64 _ _).trans ?_
      have h_abs_hyp_36 : ∀ x : ℕ × ℕ,
          ht (B.coeff x.1 * (V.coeff i).coeff x.2) ≤ H + c * (1 + H) := fun x =>
        (log_height_eq_zero_lem_2 _ _).trans (add_le_add (h_mvpoly_poly_ne_zero_hyp _) (hV.2 _ _))
      refine (add_le_add le_rfl (Finset.sum_le_sum fun x _ => h_abs_hyp_36 x)).trans ?_
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * c + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * c + 1)
      have diff_on_diff_exists_lem_8 : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
        have := Real.log_le_sub_one_of_pos (x := ((j + 1 : ℕ) : ℝ)) (by positivity)
        linarith
      have h_le_hyp_13304 : ((2 * c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) ≤ G c := by exact_mod_cast deriv_coeff_nat_deg_le_lem_6
      push_cast at h_le_hyp_13304 hj1 diff_on_diff_exists_lem_8 ⊢
      have hc : (0 : ℝ) ≤ c := by positivity
      have e1 : Real.log (↑j + 1) + (↑j + 1) * (H + ↑c * (1 + H)) ≤
          (↑j + 1) * ((1 + c) * (1 + H)) := by nlinarith
      have e2 : (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * (c + 2) * (1 + H) := by
        have : (1 + (c : ℝ)) ≤ c + 2 := by linarith
        have h_mem_hyp_1742 : (0 : ℝ) ≤ 1 + H := by linarith
        calc (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * ((c + 2) * (1 + H)) := by
              apply mul_le_mul hj1 (mul_le_mul_of_nonneg_right this h_mem_hyp_1742) (by positivity)
                (by positivity)
          _ = (2 * c + 1) * (c + 2) * (1 + H) := by ring
      have matrix_linear_eq_lem_9940 : (2 * (c : ℝ) + 1) * (c + 2) * (1 + H) ≤ G c * (1 + H) :=
        mul_le_mul_of_nonneg_right h_le_hyp_13304 (by linarith)
      linarith

lemma artin_galois_eventually_lem_58 (hG : CoreArithmeticNs3170 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : IsModel P t y)
    (hP : DegreeLe P g) (h_step_hyp_35220 : height_2 P ≤ H) {a : K} (ha : CoreArithmeticNs42 F t y g H a) :
    CoreArithmeticNs42 F t y (G^[4] g) (G^[4] g * (1 + H)) a⁻¹ := by
  have hH : 0 ≤ H := (coeff_le_lem_48 P 0 0).1.trans h_step_hyp_35220
  have hc0 : (0 : ℝ) ≤ G^[4] g * (1 + H) := by positivity
  have hz : ht (0 : F) ≤ 0 := by
    have := log_height_log_abs_le_lem_2 (F := F) 0
    simpa using this
  have ho : ht (1 : F) ≤ 0 := by
    have := log_height_log_abs_le_lem_2 (F := F) 1
    simpa using this
  have mono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    (core_arithmetic_eq_lem_4820 G hG).2.2.2.1 i j g g hij le_rfl
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, fun i j => ?_, fun j => ?_,
      by simp⟩
    · simpa using hz.trans hc0
    · rw [coeff_one]
      split_ifs
      · exact ho.trans hc0
      · exact hz.trans hc0
  · have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
    have h_ne_zero_hyp_1368 : mvpolyPolyMvpolyDef_266 t y A ≠ 0 := by
      rw [mvpolyPolyMvpolyDef_266, ← he]
      exact mul_ne_zero hBt ha0
    have hPs : CoreArithmeticNs3446 P g H := ⟨hP, fun i j => (coeff_le_lem_48 P i j).2.trans h_step_hyp_35220⟩
    have hAs : CoreArithmeticNs3446 A g H := ⟨hA, h_step_hyp_20170⟩
    obtain ⟨V, R, hR, hV, zmodDef_324, h_le_hyp_4984⟩ := MatrixLinearNs66 hG hM hPs hAs hH h_ne_zero_hyp_1368
    have complex_analytic_lt_lem_12 : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    have key := artin_galois_prop_of_coeff_nat_deg_lem_10 hG hH (mono 0 3 (by norm_num)) h_step_hyp_16512 h_mvpoly_poly_ne_zero_hyp hV
    rw [← complex_analytic_lt_lem_12] at key
    have h_step_hyp_33862 : R.natDegree ≤ G^[3] g := by simpa using zmodDef_324.1.2 0
    have h_le_hyp_626 : ((G^[3] g : ℕ) : ℝ) * (1 + H) ≤ G^[4] g * (1 + H) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mono 3 4 (by norm_num)) (by linarith)
    refine ⟨C B * V, R, hR, key.1, h_step_hyp_33862.trans (mono 3 4 (by norm_num)), key.2,
      fun j => ?_, ?_⟩
    · have := zmodDef_324.2 0 j
      simp only [coeff_C_zero] at this
      exact this.trans h_le_hyp_626
    · have h_step_hyp_45940 : mvpolyPolyMvpolyDef_266 t y V * (aeval t B * a) = aeval t R := by rw [he]; exact h_le_hyp_4984
      rw [eval₂_mul, eval₂_C]
      change aeval t R * a⁻¹ = aeval t B * mvpolyPolyMvpolyDef_266 t y V
      rw [← h_step_hyp_45940]
      field_simp

def derivDef_56 (A : F[X][X]) : F[X][X] := A.sum fun n c => monomial n (derivative c)

omit [NumberField F] in
lemma artin_galois_eq_lem_2906 (A B : F[X][X]) :
    derivDef_56 (A + B) = derivDef_56 A + derivDef_56 B := by
  unfold derivDef_56
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

omit [NumberField F] in
lemma deriv_eq_lem_282 (n : ℕ) (c : F[X]) :
    derivDef_56 (monomial n c) = monomial n (derivative c) := by
  unfold derivDef_56
  exact Polynomial.sum_monomial_index _ _ (by simp)

omit [NumberField F] in
lemma deriv_coeff_eq_lem_30 (A : F[X][X]) (i : ℕ) :
    (derivDef_56 A).coeff i = derivative (A.coeff i) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [artin_galois_eq_lem_2906, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n c =>
    rw [deriv_eq_lem_282, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

omit [NumberField F] in
lemma deriv_eq_lem_736 {D : Derivation F K K} {t y : K} (hD : D t = 1) (A : F[X][X]) :
    D (mvpolyPolyMvpolyDef_266 t y A) =
      mvpolyPolyMvpolyDef_266 t y (derivDef_56 A) + mvpolyPolyMvpolyDef_266 t y (derivative A) * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mvpolyPolyMvpolyDef_266, eval₂_add, map_add, artin_galois_eq_lem_2906] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n c =>
    simp only [mvpolyPolyMvpolyDef_266, deriv_eq_lem_282, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Derivation.map_aeval, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [NumberField F] in
lemma deriv_eq_lem_760 {P : F[X][X]} {D : Derivation F K K} {t y : K}
    (hM : IsModel P t y) (hD : D t = 1) :
    D y * mvpolyPolyMvpolyDef_266 t y (derivative P) = -mvpolyPolyMvpolyDef_266 t y (derivDef_56 P) := by
  have h0 : mvpolyPolyMvpolyDef_266 t y P = 0 := hM.root
  have := deriv_eq_lem_736 (D := D) (y := y) hD P
  rw [h0, map_zero] at this
  linear_combination -this

lemma log_eq_zero_lem_8 : ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

lemma log_le_lem_1006 {c : F} {i d : ℕ} {h : ℝ} (hc : ht c ≤ h) (h0 : 0 ≤ h)
    (hcz : d < i + 1 → c = 0) : ht (c * ((i : F) + 1)) ≤ Real.log (d + 1) + h := by
  by_cases hi : i + 1 ≤ d
  · have h1 : ht ((i : F) + 1) ≤ Real.log ((i : ℝ) + 1) := by
      have := log_height_log_abs_le_lem_2 (F := F) (i + 1); push_cast at this; exact this
    have hl : Real.log ((i : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ d + 1))
    linarith [log_height_eq_zero_lem_2 c ((i : F) + 1)]
  · rw [hcz (by omega), zero_mul, log_eq_zero_lem_8]
    have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    linarith

lemma deriv_log_prop_lem {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : CoreArithmeticNs3446 X d h) (h0 : 0 ≤ h) :
    CoreArithmeticNs3446 (derivative X) d (Real.log (d + 1) + h) := by
  have e : ∀ i : ℕ, ((i : F[X]) + 1) = C ((i : F) + 1) := fun i => by simp
  refine ⟨⟨(natDegree_derivative_le X).trans (by have := hX.1.1; omega), fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_derivative, e]
    exact (natDegree_mul_C_le _ _).trans (hX.1.2 (i + 1))
  · rw [coeff_derivative, e, coeff_mul_C]
    refine log_le_lem_1006 (hX.2 (i + 1) j) h0 fun hi => ?_
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 hi), coeff_zero]

lemma log_prop_lem_6 {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : CoreArithmeticNs3446 X d h)
    (h0 : 0 ≤ h) : CoreArithmeticNs3446 (derivDef_56 X) d (Real.log (d + 1) + h) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [deriv_coeff_eq_lem_30,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 (by exact_mod_cast hi)), derivative_zero]
  · rw [deriv_coeff_eq_lem_30]
    exact (natDegree_derivative_le _).trans (by have := hX.1.2 i; omega)
  · rw [deriv_coeff_eq_lem_30, coeff_derivative]
    refine log_le_lem_1006 (hX.2 i (j + 1)) h0 fun hj => ?_
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hX.1.2 i) hj)

lemma deriv_log_prop_of_coeff_nat_deg_lem {B : F[X]} {d : ℕ} {h : ℝ} (hB : B.natDegree ≤ d)
    (hh : ∀ j, ht (B.coeff j) ≤ h) (h0 : 0 ≤ h) :
    CoreArithmeticNs3446 (C (derivative B)) d (Real.log (d + 1) + h) := by
  refine combinatorics_graph_prop_of_coeff_nat_deg_lem_4 ((natDegree_derivative_le B).trans (by omega)) (fun j => ?_)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
        linarith)
  rw [coeff_derivative]
  exact log_le_lem_1006 (hh (j + 1)) h0 fun hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hj)

lemma artin_galois_prop_of_log_lem_14 (hG : CoreArithmeticNs3170 G) {X : F[X][X]} {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : CoreArithmeticNs3446 X g (Real.log (g + 1) + H)) : CoreArithmeticNs3446 X (G^[1] g) (G^[1] g * (1 + H)) := by
  have h1 : g + 1 ≤ G^[1] g := by simpa using (core_arithmetic_eq_lem_4820 G hG).1 g
  have h1r : (g : ℝ) + 1 ≤ G^[1] g := by exact_mod_cast h1
  refine hX.mono (by omega) ?_
  have hl : Real.log (g + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity); linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1r) (by linarith : (0 : ℝ) ≤ 1 + H),
    mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) hH]

lemma artin_galois_prop_lem_544 (hG : CoreArithmeticNs3170 G) {X : F[X][X]} {g k k' : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ k') (hX : CoreArithmeticNs3446 X (G^[k] g) (G^[k] g * (1 + H))) :
    CoreArithmeticNs3446 X (G^[k'] g) (G^[k'] g * (1 + H)) := by
  have hm : G^[k] g ≤ G^[k'] g := (core_arithmetic_eq_lem_4820 G hG).2.2.2.1 k k' g g hk le_rfl
  refine hX.mono hm ?_
  have : (G^[k] g : ℝ) ≤ G^[k'] g := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right this (by linarith)

lemma artin_galois_prop_lem_2396 (hG : CoreArithmeticNs3170 G) {X : F[X][X]} {g k j : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hkj : k < j) (hX : CoreArithmeticNs3446 X (G^[j] g) (G^[j] g * (1 + G^[k] g * (1 + H)))) :
    CoreArithmeticNs3446 X (G^[j + 1] g) (G^[j + 1] g * (1 + H)) := by
  have matrixLinearDef_486 := core_arithmetic_eq_lem_4820 G hG
  have hj : G^[j] g ≤ G^[j + 1] g := matrixLinearDef_486.2.2.2.1 j (j + 1) g g (by omega) le_rfl
  have hk : G^[k] g + 1 ≤ G^[j] g := by
    have h1 : G^[k] g < G (G^[k] g) := matrixLinearDef_486.1 _
    have h2 : G (G^[k] g) ≤ G^[j] g := by
      rw [← Function.iterate_succ_apply' G k g]
      exact matrixLinearDef_486.2.2.2.1 (k + 1) j g g hkj le_rfl
    omega
  have hsq : G^[j] g * G^[j] g ≤ G^[j + 1] g := (matrixLinearDef_486.2.2.2.2.1 j g _ _ le_rfl le_rfl).2.1
  refine hX.mono hj ?_
  have h_le_hyp_14672 : (G^[k] g : ℝ) + 1 ≤ G^[j] g := by exact_mod_cast hk
  have h_le_hyp_10182 : (G^[j] g : ℝ) * G^[j] g ≤ G^[j + 1] g := by exact_mod_cast hsq
  have h_le_hyp_4022 : (0 : ℝ) ≤ G^[k] g := Nat.cast_nonneg _
  have h_step_hyp_10350 : (0 : ℝ) ≤ G^[j] g := Nat.cast_nonneg _
  calc (G^[j] g : ℝ) * (1 + G^[k] g * (1 + H))
      ≤ G^[j] g * ((G^[k] g + 1) * (1 + H)) := by gcongr; nlinarith
    _ ≤ G^[j] g * (G^[j] g * (1 + H)) := by gcongr
    _ ≤ G^[j + 1] g * (1 + H) := by rw [← mul_assoc]; gcongr

lemma artin_galois_prop_lem_416 (hG : CoreArithmeticNs3170 G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : CoreArithmeticNs3446 X (G^[k] g) (G^[k] g * (1 + H))) (hY : CoreArithmeticNs3446 Y (G^[k] g) (G^[k] g * (1 + H))) :
    CoreArithmeticNs3446 (X * Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := combinatorics_graph_prop_lem_1238 hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact artin_galois_prop_lem_2396 hG hH (Nat.lt_succ_self k) this

lemma artin_galois_prop_lem_1836 (hG : CoreArithmeticNs3170 G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : CoreArithmeticNs3446 X (G^[k] g) (G^[k] g * (1 + H))) (hY : CoreArithmeticNs3446 Y (G^[k] g) (G^[k] g * (1 + H))) :
    CoreArithmeticNs3446 (X + Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := combinatorics_graph_prop_lem_618 hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact artin_galois_prop_lem_2396 hG hH (Nat.lt_succ_self k) this

lemma artin_galois_prop_lem_1546 (hG : CoreArithmeticNs3170 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : IsModel P t y)
    (hP : DegreeLe P g) (h_step_hyp_35220 : height_2 P ≤ H) {D : Derivation F K K} (hD : D t = 1) {a : K}
    (ha : CoreArithmeticNs42 F t y g H a) : CoreArithmeticNs42 F t y (G^[12] g) (G^[12] g * (1 + H)) (D a) := by
  obtain ⟨A, B, hB, combinatoricsGraphDef_90, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := ha
  have hH : 0 ≤ H := (coeff_le_lem_48 P 0 0).1.trans h_step_hyp_35220
  have hPs : CoreArithmeticNs3446 P g H := ⟨hP, fun i j => (coeff_le_lem_48 P i j).2.trans h_step_hyp_35220⟩
  have hAs : CoreArithmeticNs3446 A g H := ⟨combinatoricsGraphDef_90, h_step_hyp_20170⟩
  have hBs : CoreArithmeticNs3446 (C B) g H := combinatorics_graph_prop_of_coeff_nat_deg_lem_4 h_step_hyp_16512 h_mvpoly_poly_ne_zero_hyp hH
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  have base : ∀ {X : F[X][X]}, CoreArithmeticNs3446 X g H → CoreArithmeticNs3446 X (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => artin_galois_prop_of_log_lem_14 hG hH (hX.mono le_rfl (by linarith))
  have detDef_12 : ∀ {X : F[X][X]}, CoreArithmeticNs3446 X g H →
      CoreArithmeticNs3446 (derivative X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => artin_galois_prop_of_log_lem_14 hG hH (deriv_log_prop_lem hX hH)
  have deriv_coeff_nat_deg_le_lem_2 : ∀ {X : F[X][X]}, CoreArithmeticNs3446 X g H →
      CoreArithmeticNs3446 (derivDef_56 X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => artin_galois_prop_of_log_lem_14 hG hH (log_prop_lem_6 hX hH)
  have hB' : CoreArithmeticNs3446 (C (derivative B)) (G^[1] g) (G^[1] g * (1 + H)) :=
    artin_galois_prop_of_log_lem_14 hG hH (deriv_log_prop_of_coeff_nat_deg_lem h_step_hyp_16512 h_mvpoly_poly_ne_zero_hyp hH)
  have PolynomialRingsNs1846 : CoreArithmeticNs3446 (derivative P * derivDef_56 A) (G^[3] g) (G^[3] g * (1 + H)) :=
    artin_galois_prop_lem_416 hG hH (detDef_12 hPs) (deriv_coeff_nat_deg_le_lem_2 hAs)
  have PolynomialRingsNs1210 : CoreArithmeticNs3446 (derivative A * derivDef_56 P) (G^[3] g) (G^[3] g * (1 + H)) :=
    artin_galois_prop_lem_416 hG hH (detDef_12 hAs) (deriv_coeff_nat_deg_le_lem_2 hPs)
  have PolynomialRingsNs1130 : CoreArithmeticNs3446 (derivative P * derivDef_56 A + -(derivative A * derivDef_56 P))
      (G^[5] g) (G^[5] g * (1 + H)) := artin_galois_prop_lem_1836 hG hH PolynomialRingsNs1846 (coeff_nat_deg_le_lem_30 PolynomialRingsNs1210)
  have PolynomialRingsNs1896 : CoreArithmeticNs3446 (C B * (derivative P * derivDef_56 A +
      -(derivative A * derivDef_56 P))) (G^[7] g) (G^[7] g * (1 + H)) :=
    artin_galois_prop_lem_416 hG hH (artin_galois_prop_lem_544 hG hH (by norm_num) (base hBs)) PolynomialRingsNs1130
  have SchemesCurvesNs568 : CoreArithmeticNs3446 (derivative P * A) (G^[3] g) (G^[3] g * (1 + H)) :=
    artin_galois_prop_lem_416 hG hH (detDef_12 hPs) (base hAs)
  have MatrixLinearNs2568 : CoreArithmeticNs3446 (C (derivative B) * (derivative P * A)) (G^[5] g) (G^[5] g * (1 + H)) :=
    artin_galois_prop_lem_416 hG hH (artin_galois_prop_lem_544 hG hH (by norm_num) hB') SchemesCurvesNs568
  have hN : CoreArithmeticNs3446 (C B * (derivative P * derivDef_56 A +
      -(derivative A * derivDef_56 P)) + -(C (derivative B) * (derivative P * A)))
      (G^[9] g) (G^[9] g * (1 + H)) :=
    artin_galois_prop_lem_1836 hG hH PolynomialRingsNs1896 (coeff_nat_deg_le_lem_30 (artin_galois_prop_lem_544 hG hH (by norm_num) MatrixLinearNs2568))
  have M0 : CoreArithmeticNs3446 (C B * C B) (G^[1] g) (G^[1] g * (1 + H)) := by
    simpa using combinatorics_graph_prop_lem_1238 hG hBs hBs hH
  have hMs : CoreArithmeticNs3446 (C B * C B * derivative P) (G^[3] g) (G^[3] g * (1 + H)) :=
    artin_galois_prop_lem_416 hG hH M0 (detDef_12 hPs)
  have h_eq_hyp_1636 : CoreArithmeticNs3446 P (G^[3] g) (G^[3] g * (1 + H)) :=
    artin_galois_prop_lem_544 hG hH (by norm_num) (base hPs)
  have core_arithmetic_le_lem_5014 : ∀ X Y : F[X][X], mvpolyPolyMvpolyDef_266 t y (X * Y) = mvpolyPolyMvpolyDef_266 t y X * mvpolyPolyMvpolyDef_266 t y Y :=
    fun X Y => eval₂_mul _ _
  have eA : ∀ X Y : F[X][X], mvpolyPolyMvpolyDef_266 t y (X + Y) = mvpolyPolyMvpolyDef_266 t y X + mvpolyPolyMvpolyDef_266 t y Y :=
    fun X Y => eval₂_add _ _
  have coreArithmeticDef_782 : ∀ X : F[X][X], mvpolyPolyMvpolyDef_266 t y (-X) = -mvpolyPolyMvpolyDef_266 t y X := fun X => by simp only [mvpolyPolyMvpolyDef_266, eval₂_neg]
  have polynomialRingsDef_244 : ∀ Z : F[X], mvpolyPolyMvpolyDef_266 t y (C Z) = aeval t Z := fun Z => eval₂_C _ _
  have polynomial_rings_eq_lem_496 : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
  have card_le_fld_18 : mvpolyPolyMvpolyDef_266 t y (derivative P) ≠ 0 := deriv_ne_zero_lem_34 hM
  have prop_fld_1538 : mvpolyPolyMvpolyDef_266 t y (C B * C B * derivative P) ≠ 0 := by
    rw [core_arithmetic_le_lem_5014, core_arithmetic_le_lem_5014, polynomialRingsDef_244]; exact mul_ne_zero (mul_ne_zero polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_496) card_le_fld_18
  obtain ⟨V, R, hR, hVs, hRs, h_diff_on_diff_hyp_40⟩ := MatrixLinearNs66 hG hM h_eq_hyp_1636 hMs (by positivity) prop_fld_1538
  rw [← Function.iterate_add_apply] at hVs hRs
  have h_eq_hyp_5838 := artin_galois_prop_lem_2396 hG hH (by norm_num : 3 < 3 + 3) hVs
  have h_step_hyp_52822 := artin_galois_prop_lem_2396 hG hH (by norm_num : 3 < 3 + 3) hRs
  have h_step_hyp_9848 : CoreArithmeticNs3446 V (G^[9] g) (G^[9] g * (1 + H)) := artin_galois_prop_lem_544 hG hH (by norm_num) h_eq_hyp_5838
  have h_finrank_le_hyp_134 := artin_galois_prop_lem_416 hG hH h_step_hyp_9848 hN
  have h_le_hyp_14690 := artin_galois_prop_lem_544 hG hH (by norm_num : 9 + 2 ≤ 12) h_finrank_le_hyp_134
  have h_step_hyp_47622 : CoreArithmeticNs3446 (C R) (G^[12] g) (G^[12] g * (1 + H)) :=
    artin_galois_prop_lem_544 hG hH (by norm_num) h_step_hyp_52822
  refine ⟨_, R, hR, h_le_hyp_14690.1, by simpa using h_step_hyp_47622.1.2 0, h_le_hyp_14690.2, fun j => by simpa using h_step_hyp_47622.2 0 j, ?_⟩
  change aeval t B * a = mvpolyPolyMvpolyDef_266 t y A at he
  have h2 := congrArg D he
  rw [Derivation.leibniz, Derivation.map_aeval, hD, deriv_eq_lem_736 hD] at h2
  have h3 := deriv_eq_lem_760 (D := D) hM hD
  change aeval t R * D a = mvpolyPolyMvpolyDef_266 t y _
  rw [← h_diff_on_diff_hyp_40]
  simp only [core_arithmetic_le_lem_5014, eA, coreArithmeticDef_782, polynomialRingsDef_244, smul_eq_mul, mul_one] at h2 h3 ⊢
  linear_combination (mvpolyPolyMvpolyDef_266 t y V * aeval t B * mvpolyPolyMvpolyDef_266 t y (derivative P)) * h2
    - (mvpolyPolyMvpolyDef_266 t y V * aeval t (derivative B) * mvpolyPolyMvpolyDef_266 t y (derivative P)) * he
    + (mvpolyPolyMvpolyDef_266 t y V * aeval t B * mvpolyPolyMvpolyDef_266 t y (derivative A)) * h3

end Corollaries.Curves.ArtinGaloisNs908
