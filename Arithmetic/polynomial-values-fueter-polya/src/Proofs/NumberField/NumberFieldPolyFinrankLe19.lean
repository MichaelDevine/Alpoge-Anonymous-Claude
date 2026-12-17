module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

namespace AuxNs6791

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem aux_sym_5700 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _

private theorem poly_le_of_number_field_lem_3 {F : Type} [Field F] [NumberField F] {K : Type} [Field K]
    [Algebra F K] (n : ℕ) (h : ∃ (P : F[X][X]) (t y : K), AuxNs6188 P t y ∧ auxDef_682 P n) :
    ∃ (P : F[X][X]) (t y : K), AuxNs6188 P t y ∧ auxDef_682 P n ∧
      ∀ (P' : F[X][X]) (t' y' : K), AuxNs6188 P' t' y' → auxDef_682 P' n →
        aux_decl_136 P ≤ max 0 (aux_decl_136 P' + 1) := by
  classical
  have hP : ∃ k : ℕ, ∃ (P : F[X][X]) (t y : K), AuxNs6188 P t y ∧ auxDef_682 P n ∧
      aux_decl_136 P ≤ k := by
    obtain ⟨P, t, y, hm, hd⟩ := h
    obtain ⟨k, hk⟩ := exists_nat_ge (aux_decl_136 P)
    exact ⟨k, P, t, y, hm, hd, hk⟩
  obtain ⟨P, t, y, hm, hd, hk⟩ := Nat.find_spec hP
  refine ⟨P, t, y, hm, hd, fun P' t' y' hm' hd' => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · rw [h0, Nat.cast_zero] at hk
    exact le_max_of_le_left hk
  · have hlt := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
    have hgt : ¬ aux_decl_136 P' ≤ ((Nat.find hP - 1 : ℕ) : ℝ) := fun hle =>
      hlt ⟨P', t', y', hm', hd', hle⟩
    rw [Nat.cast_sub (show 1 ≤ Nat.find hP by omega), Nat.cast_one, not_le] at hgt
    exact le_max_of_le_right (by linarith)

private theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast this
  exact Real.log_nonneg h1

private theorem aux_lt_lem_1121 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := le_self_pow (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (aux_lt_lem_1121 hG b).le hij

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (aux_le_lem_5421 hG hij)

private theorem aux_le_lem_9459 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith

private theorem aux_le_lem_5201 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith [Nat.mul_le_mul hx hy]

private theorem aux_le_lem_1331 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_le_lem_6300 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g : ℕ} (hg : 2 ≤ g) :
    aux_decl_521 g ≤ G g := by
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : 12 * g ^ 3 ≤ (g + 2) ^ 4 := by
    nlinarith [Nat.mul_le_mul hg hg, sq_nonneg (g * g)]
  exact (h.trans h4).trans (hG.2 g)

private theorem aux_le_lem_3032 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {n b : ℕ} (hn : n ≤ G b) :
    G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[99] b := by
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := aux_le_lem_1331 hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact aux_le_lem_9459 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := aux_le_lem_9459 hG (aux_sym_582 hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := aux_le_lem_1331 hG h4
  have aux_sym_10106 : G (G (n + 2 * G n)) ≤ G^[6] b := aux_le_lem_1331 hG h5
  have h7 : n + 2 * G n + G (G (n + 2 * G n)) ≤ G^[7] b :=
    aux_le_lem_9459 hG (aux_sym_582 hG h4 (by norm_num)) aux_sym_10106
  have h_step_21241 : G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[8] b := aux_le_lem_1331 hG h7
  have h_step_54981 : G (G n) ≤ G^[3] b := aux_le_lem_1331 hG h2
  have h_step_6129 : n + G (G n) ≤ G^[4] b := aux_le_lem_9459 hG (aux_sym_582 hG h1 (by norm_num)) h_step_54981
  have h_step_5302 : G (n + G (G n)) ≤ G^[5] b := aux_le_lem_1331 hG h_step_6129
  exact aux_sym_582 hG (aux_le_lem_9459 hG (aux_sym_582 hG h_step_5302 (by norm_num)) h_step_21241) (by norm_num)

private theorem aux_le_lem_15 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {n b d : ℕ} (hn : n ≤ G b) (hd : d ≤ b)
    (hb : 2 ≤ b) :
    2 + G (G n + d) + 2 * (G n * G (G (n + 2 * G n) + d)) + 2 * G (n + 2 * G n) ≤
      G^[99] b := by
  have h0 : d ≤ G^[0] b := hd
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := aux_le_lem_1331 hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact aux_le_lem_9459 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := aux_le_lem_9459 hG (aux_sym_582 hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := aux_le_lem_1331 hG h4
  have aux_sym_10106 : G (n + 2 * G n) + d ≤ G^[6] b :=
    aux_le_lem_9459 hG h5 (aux_sym_582 hG h0 (by norm_num))
  have h7 : G (G (n + 2 * G n) + d) ≤ G^[7] b := aux_le_lem_1331 hG aux_sym_10106
  have h_step_21241 : G n * G (G (n + 2 * G n) + d) ≤ G^[8] b :=
    aux_le_lem_5201 hG (aux_sym_582 hG h2 (by norm_num)) h7
  have h_step_256 : 2 * (G n * G (G (n + 2 * G n) + d)) ≤ G^[9] b := by
    rw [two_mul]; exact aux_le_lem_9459 hG h_step_21241 h_step_21241
  have h_step_54981 : G n + d ≤ G^[3] b := aux_le_lem_9459 hG h2 (aux_sym_582 hG h0 (by norm_num))
  have h_step_6129 : G (G n + d) ≤ G^[4] b := aux_le_lem_1331 hG h_step_54981
  have h_step_5302 : 2 + G (G n + d) ≤ G^[5] b :=
    aux_le_lem_9459 hG (aux_sym_582 hG (show 2 ≤ G^[0] b from hb) (by norm_num)) h_step_6129
  have h_step_25839 : 2 * G (n + 2 * G n) ≤ G^[6] b := by rw [two_mul]; exact aux_le_lem_9459 hG h5 h5
  have h_step_42554 := aux_le_lem_9459 hG (aux_sym_582 hG h_step_5302 (by norm_num)) h_step_256
  exact aux_sym_582 hG (aux_le_lem_9459 hG h_step_42554 (aux_sym_582 hG h_step_25839 (by norm_num))) (by norm_num)

end AuxNs6791

open AuxNs6791 in
theorem aux_lem_27973 : AuxNs6791 := by
  intro h_step_33883 G G' h_step_51950 hL hK hF F _ _ K _ _ h_step_25907 hg2 hN
  obtain ⟨hG, hGG'⟩ := h_step_51950
  have h_step_14704 := log_le_lem_509 F
  obtain ⟨P₁, t₁, y₁, hm₁, hd₁⟩ := h_step_33883 F K h_step_25907 hg2
  obtain ⟨P, t, y, hm, hdP, aux_sym_2099⟩ := poly_le_of_number_field_lem_3 (K := K) _ ⟨P₁, t₁, y₁, hm₁, hd₁⟩
  have hP0 := aux_sym_5700 P
  set n := aux_decl_521 (aux_sym_2928 F K) with hn
  set d := finrank ℚ F with hd
  set L := Real.log |(discr F : ℝ)| with h_step_47527
  set e₁ : ℝ := max 0 ((G (G n + d) : ℝ) * (1 + L)) with he₁
  have h_step_21078 := hL G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n
    (G n) h_step_25907 hg2 hm hdP le_rfl trivial
  set aux_sym_10430 : ℝ := (G n : ℝ) * (1 + aux_decl_136 P + e₁) with h_step_6652
  set T : Set (aux_decl_252 F K) := {O | ht (aux_sym_42 O t) ≤ aux_sym_10430} with hT
  have h_step_45713 : G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G' (aux_sym_2928 F K) :=
    (aux_le_lem_3032 hG (aux_le_lem_6300 hG hg2)).trans (hGG' _)
  have h_step_40890 : ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) < T.encard := by
    by_contra hle
    rw [not_lt] at hle
    have hsub : (Set.univ : Set (aux_decl_252 F K)) ⊆
        T ∪ {O | (G n : ℝ) * (1 + aux_decl_136 P + e₁) < ht (aux_sym_42 O t) + ht (aux_sym_42 O y)} := by
      intro O _
      by_cases hO : ht (aux_sym_42 O t) ≤ aux_sym_10430
      · exact Or.inl hO
      · right
        have := aux_sym_6339 (aux_sym_42 O y)
        change (G n : ℝ) * (1 + aux_decl_136 P + e₁) < ht (aux_sym_42 O t) + ht (aux_sym_42 O y)
        rw [not_le] at hO
        linarith
    have h1 := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
    have huniv : (Set.univ : Set (aux_decl_252 F K)).encard = (aux_decl_252 F K).encard := by
      rw [← Subtype.val_injective.encard_image]
      simp
    rw [huniv] at h1
    have hle' : (aux_decl_252 F K).encard ≤ (G' (aux_sym_2928 F K) : ℕ∞) := by
      calc (aux_decl_252 F K).encard ≤ _ := h1
        _ ≤ ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) + ((G (n + G (G n)) : ℕ) : ℕ∞) :=
          add_le_add hle h_step_21078
        _ ≤ (G' (aux_sym_2928 F K) : ℕ∞) := by
          have hsum : G (n + 2 * G n + G (G (n + 2 * G n))) + G (n + G (G n)) ≤
              G' (aux_sym_2928 F K) := by omega
          exact_mod_cast hsum
    exact absurd hN (not_lt.mpr hle')
  have h_step_49339 : (1 : ℝ) ≤ G n := by
    have := aux_lt_lem_1121 hG n
    exact_mod_cast (show 1 ≤ G n by omega)
  have h_step_25182 : 0 ≤ e₁ := le_max_left _ _
  have h_step_42952 : aux_decl_136 P ≤ aux_sym_10430 := by rw [h_step_6652]; nlinarith
  obtain ⟨⟨P', t', y', hm', hd', hh'⟩, -⟩ := hK G (fun _ _ => True)
    (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (2 * G n) (G (n + 2 * G n)) aux_sym_10430 _ T
    h_step_25907 hg2 hm hdP h_step_42952 (fun O hO => hO) le_rfl trivial h_step_40890 le_rfl
  have h_step_52263 := aux_sym_5700 P'
  have hmn : aux_decl_136 P ≤ aux_decl_136 P' + 1 :=
    (aux_sym_2099 P' t' y' hm' hd').trans (max_le (by linarith) le_rfl)
  have h_step_13668 : n ≤ G' (aux_sym_2928 F K) :=
    (aux_le_lem_6300 hG hg2).trans ((aux_le_lem_5421 hG (b := aux_sym_2928 F K) (i := 1) (j := 99)
      (by norm_num)).trans (hGG' _))
  have hC := (aux_le_lem_15 hG ((aux_le_lem_6300 hG hg2).trans (hG.1 (Nat.le_add_right _ d)))
    (Nat.le_add_left d (aux_sym_2928 F K)) (by omega)).trans (hGG' _)
  have h_step_2826 : (2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
      2 * (G (n + 2 * G n) : ℝ) ≤ G' (aux_sym_2928 F K + d) := by exact_mod_cast hC
  obtain ⟨h_step_7978, h_step_51426⟩ := hd'
  refine ⟨P', t', y', hm', ⟨h_step_7978.trans h_step_13668, fun i => (h_step_51426 i).trans h_step_13668⟩, ?_⟩
  have hB : (0 : ℝ) ≤ G (G (n + 2 * G n) + d) := Nat.cast_nonneg _
  have hg₂ : (0 : ℝ) ≤ G (n + 2 * G n) := Nat.cast_nonneg _
  have h_step_38418 : e₁ = (G (G n + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  have he₂ : max 0 ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L)) =
      (G (G (n + 2 * G n) + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  rw [he₂] at hh'
  have aux_sym_2075 : aux_sym_10430 / (((2 * G n : ℕ) : ℝ) + 1) ≤ (1 + aux_decl_136 P + e₁) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), h_step_6652]
    push_cast
    nlinarith
  have h_step_2030 : aux_decl_136 P' ≤ 2 + (G (G n + d) : ℝ) * (1 + L) +
      2 * ((G n : ℝ) * ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L))) +
      2 * (G (n + 2 * G n) : ℝ) := by
    rw [h_step_38418] at aux_sym_2075
    linarith
  calc aux_decl_136 P' ≤ ((2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
        2 * (G (n + 2 * G n) : ℝ)) * (1 + L) := by
        nlinarith [mul_nonneg hg₂ h_step_14704, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ G n) hB) h_step_14704]
    _ ≤ G' (aux_sym_2928 F K + d) * (1 + L) := mul_le_mul_of_nonneg_right h_step_2826 (by linarith)

end AuxNs3019.AuxNs6255
