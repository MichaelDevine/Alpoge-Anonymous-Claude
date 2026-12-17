import Proofs.NumberField.NumberFieldPlaceMvpoly22
import Proofs.General.AuxLeLemmas21

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4249 NumberField Module aux_sym_4157 Height aux_sym_5167.V
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.V.aux_sym_286 (aux_sym_371 wittMvpolyIdealDef_13)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 aux_sym_388 AuxNs4843)

private def auxDef_9631 (g D c s m : ℕ) : ℕ := g * ((D + c + s + 3) * m * g + 2)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_lem_33018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : AuxNs400 γ s Φ B}
    {g g' : ℕ} (h : AuxNs4843 g 𝓜) (hg : g ≤ g') : AuxNs4843 g' 𝓜 :=
  ⟨h.1.trans hg, aux_sym_6714 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => aux_sym_6714 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => aux_sym_6714 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => aux_sym_6714 (h.2.2.2.2 β) hg⟩

private theorem aux_le_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b x : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (hG.aux_sym_582 i b)

private theorem aux_le_lem_6621 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (i b : ℕ) : 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := hG.aux_le_lem_2123 (G^[i] b)
  omega

private theorem aux_le_lem_366 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.aux_sym_266 hx (hG.up hy hji)

private theorem aux_le_lem_1627 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[j] b) (hy : y ≤ G^[i] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.aux_sym_266 (hG.up hx hji) hy

private theorem aux_le_lem_244 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g D c s m b : ℕ} (hg : g ≤ b) (h_step_3241 : D + c ≤ G g)
    (hs : s ≤ b) (hm : m ≤ b) : auxDef_9631 g D c s m ≤ G^[7] b := by
  have h1 : D + c ≤ G^[1] b := by
    rw [Function.iterate_one]; exact h_step_3241.trans (hG.1 hg)
  have h2 : D + c + s ≤ G^[2] b := aux_le_lem_366 hG h1 (aux_le_lem_11 hG hs 0) (by norm_num)
  have h3 : D + c + s + 3 ≤ G^[3] b := hG.aux_sym_266 h2 ((by norm_num : 3 ≤ 1000).trans (hG.aux_le_lem_4309 b))
  have h4 : (D + c + s + 3) * m ≤ G^[4] b := hG.aux_sym_351 h3 (aux_le_lem_11 hG hm 3)
  have h5 : (D + c + s + 3) * m * g ≤ G^[5] b := hG.aux_sym_351 h4 (aux_le_lem_11 hG hg 4)
  have aux_sym_10106 : (D + c + s + 3) * m * g + 2 ≤ G^[6] b := hG.aux_sym_266 h5 (aux_le_lem_6621 hG 4 b)
  exact hG.aux_sym_351 (aux_le_lem_11 hG hg 6) aux_sym_10106

private theorem aux_le_lem_1194 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g l b : ℕ} (hg : g ≤ b) (hl : l ≤ G^[7] b) :
    G (g + l) ≤ G^[9] b ∧ g + G (g + l) ≤ G^[10] b ∧ G (g + G (g + l)) ≤ G^[11] b := by
  have h_step_21241 : g + l ≤ G^[8] b := aux_le_lem_1627 hG (aux_le_lem_11 hG hg 0) hl (by norm_num)
  have h_step_256 : G (g + l) ≤ G^[9] b := hG.aux_le_lem_6 h_step_21241
  have h_step_42554 : g + G (g + l) ≤ G^[10] b := aux_le_lem_1627 hG (aux_le_lem_11 hG hg 0) h_step_256 (by norm_num)
  exact ⟨h_step_256, h_step_42554, hG.aux_le_lem_6 h_step_42554⟩

private theorem aux_le_lem_2241 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g m b : ℕ} (hg : g ≤ b) (hm : m ≤ b) :
    3 * m * g + 4 ≤ G^[5] b := by
  have h2 : 3 * m ≤ G^[3] b :=
    hG.aux_sym_351 ((by norm_num : 3 ≤ 1000).trans (hG.aux_le_lem_4309 b)) (aux_le_lem_11 hG hm 2)
  have h3 : 3 * m * g ≤ G^[4] b := hG.aux_sym_351 h2 (aux_le_lem_11 hG hg 3)
  have h4 : 4 ≤ G^[4] b := hG.up ((by norm_num : 4 ≤ 1000).trans (hG.aux_le_lem_4309 b)) (by norm_num)
  exact hG.aux_sym_266 h3 h4

private theorem aux_le_lem_641 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g g' m D l k W A C₁ : ℕ} (hg : g ≤ g') (hm : m ≤ g')
    (hD : D ≤ G g) (hl : l ≤ G^[7] g') (h_step_4176 : k + W ≤ G (g + l)) (hA : A = W + 1) (hC₁ : C₁ = 3 * m * g + 4) :
    G (g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1) ≤ G^[19] g' := by
  obtain ⟨h_step_256, h_step_42554, -⟩ := aux_le_lem_1194 hG hg hl
  have hk : k ≤ G^[9] g' := le_trans (by omega) h_step_256
  have hW : W ≤ G^[9] g' := le_trans (by omega) h_step_256
  have hA' : A ≤ G^[10] g' := by
    rw [hA]
    exact hG.aux_sym_266 hW ((by norm_num : 1 ≤ 2).trans (aux_le_lem_6621 hG 8 g'))
  have hD' : D ≤ G^[1] g' := by rw [Function.iterate_one]; exact hD.trans (hG.1 hg)
  have hC' : C₁ ≤ G^[5] g' := hC₁ ▸ aux_le_lem_2241 hG hg hm
  have s1 : g' + (g + G (g + l)) ≤ G^[11] g' := aux_le_lem_1627 hG (aux_le_lem_11 hG le_rfl 0) h_step_42554 (by norm_num)
  have s2 : g' + (g + G (g + l)) + l ≤ G^[12] g' := aux_le_lem_366 hG s1 hl (by norm_num)
  have aux_sym_7098 : g' + (g + G (g + l)) + l + D ≤ G^[13] g' := aux_le_lem_366 hG s2 hD' (by norm_num)
  have aux_sym_9858 : g' + (g + G (g + l)) + l + D + (k + A) ≤ G^[14] g' :=
    aux_le_lem_366 hG aux_sym_7098 (aux_le_lem_1627 hG hk hA' (by norm_num)) (by norm_num)
  have aux_sym_4813 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ ≤ G^[15] g' := aux_le_lem_366 hG aux_sym_9858 hC' (by norm_num)
  have aux_sym_2697 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W ≤ G^[16] g' := aux_le_lem_366 hG aux_sym_4813 hW (by norm_num)
  have aux_sym_6329 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 ≤ G^[17] g' :=
    hG.aux_sym_266 aux_sym_2697 ((by norm_num : 1 ≤ 2).trans (aux_le_lem_6621 hG 15 g'))
  exact hG.up (hG.aux_le_lem_6 aux_sym_6329) (by norm_num)

private theorem aux_le_lem_1330 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
  exact h2.trans (h1.trans (hG.2 b))

theorem aux_lem_689 : auxDef_9902 := by
  intro h_step_10607 h_step_11711 G G' hG h_step_5138 h_step_50069 γ Φ B _ _ _ s 𝓜 I g δ C hs h_step_752 h_step_45770 aux_sym_9596 hδ hC
  have h_step_43943 : aux_sym_8606 G := hG.1
  obtain ⟨D, c₀, h_step_3241, h_step_4517⟩ := h_step_5138 γ Φ B s 𝓜 g hs aux_sym_9596
  have hsg : s ≤ g := by have := aux_sym_9596.1; omega
  have h_step_27119 : Fintype.card Φ ≤ g := by have := aux_sym_9596.1; omega
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_21196 : max C 0 ≤ g := max_le hC hg0
  obtain ⟨l, h_step_249⟩ : ∃ l, l = auxDef_9631 g D c₀ s (Fintype.card Φ) := ⟨_, rfl⟩
  have hl : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ := by positivity
    have e1 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [h_step_249, auxDef_9631]; push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left h_step_21196 hX
    have h3 : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hδ h3
    rw [mul_one] at h4
    linarith
  obtain ⟨n, W, k, h_step_41918, hn, h_step_35154⟩ := h_step_4517 l
  have h_step_34859 : g ≤ g + G (g + l) := Nat.le_add_right _ _
  obtain ⟨e, he, hF⟩ := h_step_50069 γ Φ B s 𝓜 I n k (g + G (g + l)) C h_step_752 h_step_45770 (aux_lem_33018 aux_sym_9596 h_step_34859) hn
    (by omega) (hC.trans (by exact_mod_cast h_step_34859))
  refine ⟨e, he.trans (hG.le (aux_le_lem_1194 h_step_43943 le_rfl (h_step_249 ▸ aux_le_lem_244 h_step_43943 le_rfl h_step_3241 hsg h_step_27119)).2.2
    (by norm_num)), fun g' r hg' hr => ?_⟩
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.mp h)
    linarith
  have h_step_18928 : l ≤ G^[7] g' := h_step_249 ▸ aux_le_lem_244 h_step_43943 (by omega) h_step_3241 (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = W + 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 3 * Fintype.card Φ * g + 4 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 := ⟨_, rfl⟩
  have hG₂ : G g₂ ≤ G' g' :=
    hG.le (hg₂ ▸ aux_le_lem_641 h_step_43943 (by omega) (by omega) (le_trans (by omega) h_step_3241) h_step_18928 (by omega) hA hC₁)
      (by norm_num)
  have hsize : ∀ κ ∈ {κ : aux_sym_371 Φ B s | κ.AuxNs331 l c₀ W A}, aux_sym_7037.AuxNs207.auxDef_3393 g₂ κ := by
    intro κ hκ
    obtain ⟨h_step_19575, hκ⟩ := hκ
    refine ⟨fun i => (h_step_19575 i).trans (by omega), ?_⟩
    rcases hκ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have := min_le_right (l + c₀ + ∑ i, (κ.e i).natAbs) W
      omega
    · omega
  have hmax : max k A ≤ k + A := max_le (by omega) (by omega)
  have h_step_27010 : (g' : ℝ) ≤ g₂ := by exact_mod_cast (show g' ≤ g₂ by omega)
  obtain ⟨ρ', h_step_39170, h_step_53541⟩ := hF {κ | κ.AuxNs331 l c₀ W A} l D (max k A) g₂ (C₁ : ℝ) r (by omega)
    (by exact_mod_cast (show C₁ ≤ g₂ by omega))
    (by have := mul_le_mul_of_nonneg_right h_step_27010 hr0.le; linarith) hsize (h_step_35154 A I h_step_752)
  have h_step_53667 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.mp h)
    linarith
  have h_step_30767 : (0 : ℝ) < 3 * W + 1 := by positivity
  have h_step_30533 : (3 * W + 1 : ℝ) ≤ G' g' := by
    have := aux_le_lem_1330 h_step_43943 g₂
    exact_mod_cast (show 3 * W + 1 ≤ G' g' by omega)
  have h_step_35702 : (G g₂ : ℝ) ≤ G' g' := by exact_mod_cast hG₂
  have h_step_41258 : 1 ≤ G' g' := by have := h_step_43943.aux_sym_117 g₂; omega
  refine ⟨min ρ' (1 / (3 * W + 1 : ℝ)), ?_, ?_⟩
  · rcases min_cases ρ' (1 / (3 * W + 1 : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := mul_le_mul_of_nonneg_right h_step_35702 h_step_53667.le
      linarith
    · rw [mul_one_div, le_div_iff₀ h_step_30767]; linarith
  intro F _ _ J c t ϑ v h_step_47409 h_step_30207 hc aux_sym_4395 aux_sym_6589 h_step_44293 hW h_step_4305 a b h_step_5812
  have h_step_18378 : IsUnit (aux_sym_636 c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_step_44293
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_step_752 F c t ϑ v h_step_30207 h_step_18378 hW h_step_4305).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_step_12883⟩ :=
    h_step_11711 γ Φ B s 𝓜 l D c₀ W A (by omega) F v a b hInv
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    exact_mod_cast this
  obtain ⟨h_step_43813, h_step_11075⟩ := h_step_10607 F
  have hm0 : 0 < min ρ' (1 / (3 * W + 1 : ℝ)) := lt_min h_step_53667 (by positivity)
  have h_step_11741 : min ρ' (1 / (3 * W + 1 : ℝ)) ≤ 1 / (3 * W + 1 : ℝ) := min_le_right _ _
  have aux_sym_6200 : 1 / (3 * W + 1 : ℝ) ≤ 1 := by
    rw [div_le_one h_step_30767]
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  have h_step_24254 : 1 ≤ min ρ' (1 / (3 * W + 1 : ℝ)) * J := ((h_step_11075 _).1).trans h_step_47409
  have h_step_35628 : 0 < J := by
    rcases le_or_gt J 0 with h_step_35628 | h_step_35628
    · linarith [mul_nonpos_of_nonneg_of_nonpos hm0.le h_step_35628]
    · exact h_step_35628
  have h_step_27107 : (3 * W + 1 : ℝ) ≤ J := by
    have h1 : 1 ≤ 1 / (3 * W + 1 : ℝ) * J := h_step_24254.trans (mul_le_mul_of_nonneg_right h_step_11741 h_step_35628.le)
    rw [one_div_mul_eq_div, le_div_iff₀ h_step_30767, one_mul] at h1
    exact h1
  have h_step_30578 : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ J := by
    have := mul_le_mul_of_nonneg_right (h_step_11741.trans aux_sym_6200) h_step_35628.le
    linarith
  have h_step_51053 : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ ρ' * J := mul_le_mul_of_nonneg_right (min_le_left _ _) h_step_35628.le
  have hFE : aux_sym_7889 F ≤ J := by
    rw [← h_step_43813]
    exact (((h_step_11075 1).2.2 _ h_step_41258).trans h_step_47409).trans h_step_30578
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by linarith
  have h_step_6656 : ∀ f, logHeight₁ (v f) ≤ finrank ℚ F * max C 0 * J := by
    intro f
    have h := aux_sym_6589 f
    simp only [aux_sym_4157.ht] at h
    rw [div_le_iff₀ aux_sym_6653] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg h_step_35628.le aux_sym_6653.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * finrank ℚ F * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (finrank ℚ F : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => h_step_6656 f
      _ = Fintype.card Φ * finrank ℚ F * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_28025 : ∑ f, ht (v f) ≤ Fintype.card Φ * g * J := by
    calc ∑ f, ht (v f) ≤ ∑ _f : Φ, (g : ℝ) * J :=
          Finset.sum_le_sum fun f _ => (aux_sym_6589 f).trans (mul_le_mul_of_nonneg_right hC h_step_35628.le)
      _ = Fintype.card Φ * g * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_25218 : (A : ℝ) = W + 1 := by rw [hA]; push_cast; ring
  have h_step_51935 : (0 : ℝ) < A := by rw [h_step_25218]; positivity
  have aux_sym_2439 : (0 : ℝ) ≤ (W : ℝ) / (A : ℝ) := by positivity
  have aux_sym_1386 : (W : ℝ) / (A : ℝ) ≤ 1 := by
    rw [div_le_one h_step_51935, h_step_25218]; linarith
  have aux_sym_9572 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) ≤
      3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := by
    have e1 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ))
        ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * ((W : ℝ) / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) aux_sym_2439
      _ ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * 1 := mul_le_mul_of_nonneg_left aux_sym_1386 (by positivity)
      _ = 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := mul_one _
  have aux_sym_10464 : (W : ℝ) * (3 * finrank ℚ F) ≤ finrank ℚ F * J := by
    have := mul_le_mul_of_nonneg_left h_step_27107 aux_sym_6653.le
    linarith
  have h_step_11957 : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_step_5812 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl h_step_11957
  have aux_sym_6639 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_step_53541 F J c t ϑ v u a' b' (((h_step_11075 _).2.2 _ hG₂).trans (h_step_47409.trans h_step_51053)) h_step_30207
    (fun g => (hc g).trans h_step_51053) aux_sym_4395 aux_sym_6589 ?_ h_step_44293 hW h_step_4305
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · intro j
    refine (hu j).trans ?_
    have h_step_4534 : (C₁ : ℝ) = 3 * Fintype.card Φ * g + 4 := by rw [hC₁]; push_cast; ring
    rw [h_step_4534]
    linarith
  · have hsplit : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ) + 3 * finrank ℚ F) =
        (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) + (W : ℝ) * (3 * finrank ℚ F) := by ring
    rw [hsplit] at h_step_12883
    linarith

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
