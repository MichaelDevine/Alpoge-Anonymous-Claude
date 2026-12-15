module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

namespace AbelianHeightsNs572

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem sum_le_lem_770 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

private theorem abelian_heights_exists_lem_142 {F : Type} [Field F] [NumberField F] {K : Type} [Field K]
    [Algebra F K] (n : ℕ) (h : ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P n) :
    ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P n ∧
      ∀ (P' : F[X][X]) (t' y' : K), IsModel P' t' y' → DegreeLe P' n →
        height_2 P ≤ max 0 (height_2 P' + 1) := by
  classical
  have hP : ∃ k : ℕ, ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P n ∧
      height_2 P ≤ k := by
    obtain ⟨P, t, y, hm, hd⟩ := h
    obtain ⟨k, hk⟩ := exists_nat_ge (height_2 P)
    exact ⟨k, P, t, y, hm, hd, hk⟩
  obtain ⟨P, t, y, hm, hd, hk⟩ := Nat.find_spec hP
  refine ⟨P, t, y, hm, hd, fun P' t' y' hm' hd' => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · rw [h0, Nat.cast_zero] at hk
    exact le_max_of_le_left hk
  · have hlt := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
    have hgt : ¬ height_2 P' ≤ ((Nat.find hP - 1 : ℕ) : ℝ) := fun hle =>
      hlt ⟨P', t', y', hm', hd', hle⟩
    rw [Nat.cast_sub (show 1 ≤ Nat.find hP by omega), Nat.cast_one, not_le] at hgt
    exact le_max_of_le_right (by linarith)

private theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast this
  exact Real.log_nonneg h1

private theorem polynomial_rings_lt_lem_234 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := le_self_pow (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (polynomial_rings_lt_lem_234 hG b).le hij

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (combinatorics_graph_le_lem_1586 hG hij)

private theorem artin_galois_le_lem_3310 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith

private theorem artin_galois_le_lem_1806 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith [Nat.mul_le_mul hx hy]

private theorem artin_galois_le_lem_438 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem abelian_heights_le_lem_680 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g : ℕ} (hg : 2 ≤ g) :
    matrix_linear_eq_lem_1754 g ≤ G g := by
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : 12 * g ^ 3 ≤ (g + 2) ^ 4 := by
    nlinarith [Nat.mul_le_mul hg hg, sq_nonneg (g * g)]
  exact (h.trans h4).trans (hG.2 g)

private theorem abelian_heights_le_lem_382 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {n b : ℕ} (hn : n ≤ G b) :
    G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[99] b := by
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := artin_galois_le_lem_438 hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact artin_galois_le_lem_3310 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := artin_galois_le_lem_3310 hG (core_arithmetic_le_lem_262 hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := artin_galois_le_lem_438 hG h4
  have core_arithmetic_eq_lem_23628 : G (G (n + 2 * G n)) ≤ G^[6] b := artin_galois_le_lem_438 hG h5
  have h7 : n + 2 * G n + G (G (n + 2 * G n)) ≤ G^[7] b :=
    artin_galois_le_lem_3310 hG (core_arithmetic_le_lem_262 hG h4 (by norm_num)) core_arithmetic_eq_lem_23628
  have h_dvd_hyp_98 : G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[8] b := artin_galois_le_lem_438 hG h7
  have h_eq_hyp_9622 : G (G n) ≤ G^[3] b := artin_galois_le_lem_438 hG h2
  have h_eq_hyp_1048 : n + G (G n) ≤ G^[4] b := artin_galois_le_lem_3310 hG (core_arithmetic_le_lem_262 hG h1 (by norm_num)) h_eq_hyp_9622
  have h_step_hyp_6076 : G (n + G (G n)) ≤ G^[5] b := artin_galois_le_lem_438 hG h_eq_hyp_1048
  exact core_arithmetic_le_lem_262 hG (artin_galois_le_lem_3310 hG (core_arithmetic_le_lem_262 hG h_step_hyp_6076 (by norm_num)) h_dvd_hyp_98) (by norm_num)

private theorem abelian_heights_le_lem_6 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {n b d : ℕ} (hn : n ≤ G b) (hd : d ≤ b)
    (hb : 2 ≤ b) :
    2 + G (G n + d) + 2 * (G n * G (G (n + 2 * G n) + d)) + 2 * G (n + 2 * G n) ≤
      G^[99] b := by
  have h0 : d ≤ G^[0] b := hd
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := artin_galois_le_lem_438 hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact artin_galois_le_lem_3310 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := artin_galois_le_lem_3310 hG (core_arithmetic_le_lem_262 hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := artin_galois_le_lem_438 hG h4
  have core_arithmetic_eq_lem_23628 : G (n + 2 * G n) + d ≤ G^[6] b :=
    artin_galois_le_lem_3310 hG h5 (core_arithmetic_le_lem_262 hG h0 (by norm_num))
  have h7 : G (G (n + 2 * G n) + d) ≤ G^[7] b := artin_galois_le_lem_438 hG core_arithmetic_eq_lem_23628
  have h_dvd_hyp_98 : G n * G (G (n + 2 * G n) + d) ≤ G^[8] b :=
    artin_galois_le_lem_1806 hG (core_arithmetic_le_lem_262 hG h2 (by norm_num)) h7
  have h_eq_hyp_32 : 2 * (G n * G (G (n + 2 * G n) + d)) ≤ G^[9] b := by
    rw [two_mul]; exact artin_galois_le_lem_3310 hG h_dvd_hyp_98 h_dvd_hyp_98
  have h_eq_hyp_9622 : G n + d ≤ G^[3] b := artin_galois_le_lem_3310 hG h2 (core_arithmetic_le_lem_262 hG h0 (by norm_num))
  have h_eq_hyp_1048 : G (G n + d) ≤ G^[4] b := artin_galois_le_lem_438 hG h_eq_hyp_9622
  have h_step_hyp_6076 : 2 + G (G n + d) ≤ G^[5] b :=
    artin_galois_le_lem_3310 hG (core_arithmetic_le_lem_262 hG (show 2 ≤ G^[0] b from hb) (by norm_num)) h_eq_hyp_1048
  have h_ne_zero_hyp_922 : 2 * G (n + 2 * G n) ≤ G^[6] b := by rw [two_mul]; exact artin_galois_le_lem_3310 hG h5 h5
  have h_step_hyp_48100 := artin_galois_le_lem_3310 hG (core_arithmetic_le_lem_262 hG h_step_hyp_6076 (by norm_num)) h_eq_hyp_32
  exact core_arithmetic_le_lem_262 hG (artin_galois_le_lem_3310 hG h_step_hyp_48100 (core_arithmetic_le_lem_262 hG h_ne_zero_hyp_922 (by norm_num))) (by norm_num)

end AbelianHeightsNs572

open AbelianHeightsNs572 in
theorem abelian_heights_eq_lem_2702 : AbelianHeightsNs572 := by
  intro h_le_hyp_9524 G G' h_step_hyp_58680 hL hK hF F _ _ K _ _ h_mem_hyp_2010 hg2 hN
  obtain ⟨hG, hGG'⟩ := h_step_hyp_58680
  have h_le_hyp_4022 := discr_log_abs_le_lem_36 F
  obtain ⟨P₁, t₁, y₁, hm₁, hd₁⟩ := h_le_hyp_9524 F K h_mem_hyp_2010 hg2
  obtain ⟨P, t, y, hm, hdP, artin_galois_exists_of_submodule_matrix_lem⟩ := abelian_heights_exists_lem_142 (K := K) _ ⟨P₁, t₁, y₁, hm₁, hd₁⟩
  have hP0 := sum_le_lem_770 P
  set n := matrix_linear_eq_lem_1754 (genus F K) with hn
  set d := finrank ℚ F with hd
  set L := Real.log |(discr F : ℝ)| with h_log_abs_hyp_20
  set e₁ : ℝ := max 0 ((G (G n + d) : ℝ) * (1 + L)) with he₁
  have h_step_hyp_23802 := hL G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n
    (G n) h_mem_hyp_2010 hg2 hm hdP le_rfl trivial
  set ArtinGaloisNs3002 : ℝ := (G n : ℝ) * (1 + height_2 P + e₁) with h_step_hyp_7586
  set T : Set (points_2 F K) := {O | ht (value_2 O t) ≤ ArtinGaloisNs3002} with hT
  have h_step_hyp_51620 : G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G' (genus F K) :=
    (abelian_heights_le_lem_382 hG (abelian_heights_le_lem_680 hG hg2)).trans (hGG' _)
  have h_card_hyp_132 : ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) < T.encard := by
    by_contra hle
    rw [not_lt] at hle
    have hsub : (Set.univ : Set (points_2 F K)) ⊆
        T ∪ {O | (G n : ℝ) * (1 + height_2 P + e₁) < ht (value_2 O t) + ht (value_2 O y)} := by
      intro O _
      by_cases hO : ht (value_2 O t) ≤ ArtinGaloisNs3002
      · exact Or.inl hO
      · right
        have := log_height_le_lem_88 (value_2 O y)
        change (G n : ℝ) * (1 + height_2 P + e₁) < ht (value_2 O t) + ht (value_2 O y)
        rw [not_le] at hO
        linarith
    have h1 := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
    have huniv : (Set.univ : Set (points_2 F K)).encard = (points_2 F K).encard := by
      rw [← Subtype.val_injective.encard_image]
      simp
    rw [huniv] at h1
    have hle' : (points_2 F K).encard ≤ (G' (genus F K) : ℕ∞) := by
      calc (points_2 F K).encard ≤ _ := h1
        _ ≤ ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) + ((G (n + G (G n)) : ℕ) : ℕ∞) :=
          add_le_add hle h_step_hyp_23802
        _ ≤ (G' (genus F K) : ℕ∞) := by
          have hsum : G (n + 2 * G n + G (G (n + 2 * G n))) + G (n + G (G n)) ≤
              G' (genus F K) := by omega
          exact_mod_cast hsum
    exact absurd hN (not_lt.mpr hle')
  have h_step_hyp_55716 : (1 : ℝ) ≤ G n := by
    have := polynomial_rings_lt_lem_234 hG n
    exact_mod_cast (show 1 ≤ G n by omega)
  have h_le_hyp_7030 : 0 ≤ e₁ := le_max_left _ _
  have h_le_hyp_11964 : height_2 P ≤ ArtinGaloisNs3002 := by rw [h_step_hyp_7586]; nlinarith
  obtain ⟨⟨P', t', y', hm', hd', hh'⟩, -⟩ := hK G (fun _ _ => True)
    (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (2 * G n) (G (n + 2 * G n)) ArtinGaloisNs3002 _ T
    h_mem_hyp_2010 hg2 hm hdP h_le_hyp_11964 (fun O hO => hO) le_rfl trivial h_card_hyp_132 le_rfl
  have h_poly_hyp_96 := sum_le_lem_770 P'
  have hmn : height_2 P ≤ height_2 P' + 1 :=
    (artin_galois_exists_of_submodule_matrix_lem P' t' y' hm' hd').trans (max_le (by linarith) le_rfl)
  have h_le_hyp_3766 : n ≤ G' (genus F K) :=
    (abelian_heights_le_lem_680 hG hg2).trans ((combinatorics_graph_le_lem_1586 hG (b := genus F K) (i := 1) (j := 99)
      (by norm_num)).trans (hGG' _))
  have hC := (abelian_heights_le_lem_6 hG ((abelian_heights_le_lem_680 hG hg2).trans (hG.1 (Nat.le_add_right _ d)))
    (Nat.le_add_left d (genus F K)) (by omega)).trans (hGG' _)
  have h_mem_hyp_258 : (2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
      2 * (G (n + 2 * G n) : ℝ) ≤ G' (genus F K + d) := by exact_mod_cast hC
  obtain ⟨h_le_hyp_2170, h_step_hyp_58124⟩ := hd'
  refine ⟨P', t', y', hm', ⟨h_le_hyp_2170.trans h_le_hyp_3766, fun i => (h_step_hyp_58124 i).trans h_le_hyp_3766⟩, ?_⟩
  have hB : (0 : ℝ) ≤ G (G (n + 2 * G n) + d) := Nat.cast_nonneg _
  have hg₂ : (0 : ℝ) ≤ G (n + 2 * G n) := Nat.cast_nonneg _
  have h_step_hyp_43504 : e₁ = (G (G n + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  have he₂ : max 0 ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L)) =
      (G (G (n + 2 * G n) + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  rw [he₂] at hh'
  have log_height_le_lem_26 : ArtinGaloisNs3002 / (((2 * G n : ℕ) : ℝ) + 1) ≤ (1 + height_2 P + e₁) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), h_step_hyp_7586]
    push_cast
    nlinarith
  have h_eq_hyp_322 : height_2 P' ≤ 2 + (G (G n + d) : ℝ) * (1 + L) +
      2 * ((G n : ℝ) * ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L))) +
      2 * (G (n + 2 * G n) : ℝ) := by
    rw [h_step_hyp_43504] at log_height_le_lem_26
    linarith
  calc height_2 P' ≤ ((2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
        2 * (G (n + 2 * G n) : ℝ)) * (1 + L) := by
        nlinarith [mul_nonneg hg₂ h_le_hyp_4022, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ G n) hB) h_le_hyp_4022]
    _ ≤ G' (genus F K + d) * (1 + L) := mul_le_mul_of_nonneg_right h_mem_hyp_258 (by linarith)

end Corollaries.Curves
