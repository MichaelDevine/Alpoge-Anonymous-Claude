module
public import Proofs.WittVector.WittNumberFieldPlace

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 NumberField Module aux_sym_4157 Height aux_sym_5167.V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

variable {G : ℕ → ℕ}

private theorem aux_sym_5016 (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => aux_sym_5016 hG b) hij b).trans (hG.1.iterate j hb)

private theorem aux_le_lem_11 (hG : aux_sym_8606 G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (aux_le_lem_5421 hG hij hb)

private theorem aux_le_lem_6001 (hG : aux_sym_8606 G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem aux_le_lem_9459 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  have hx' := aux_le_lem_11 hG hx (le_max_left i j) le_rfl
  have hy' := aux_le_lem_11 hG hy (le_max_right i j) le_rfl
  have := aux_le_lem_6001 hG (max i j) b
  nlinarith

private theorem aux_le_lem_5201 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  have hx' := aux_le_lem_11 hG hx (le_max_left i j) le_rfl
  have hy' := aux_le_lem_11 hG hy (le_max_right i j) le_rfl
  have := aux_le_lem_6001 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem aux_le_lem_1331 (hG : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_le_lem_5143 (hG : aux_sym_8606 G) (b : ℕ) : 3 ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (by omega : 3 ≤ 4).trans (h4.trans (aux_sym_5016 hG _))

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 a P) : aux_sym_388 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem of_mvpoly_poly_lem_7 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : AuxNs4315 a q) : AuxNs4315 b q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

private theorem aux_lem_33018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : AuxNs400 γ s Φ B} (hM : AuxNs4843 a 𝓜) : AuxNs4843 b 𝓜 :=
  ⟨hM.1.trans h, aux_sym_6714 h hM.2.1, of_mvpoly_poly_lem_7 h hM.2.2.1,
    fun f => of_mvpoly_poly_lem_7 h (hM.2.2.2.1 f), fun β => aux_sym_6714 h (hM.2.2.2.2 β)⟩

private theorem aux_lem_22299 {Φ B : Type} {s l c W A b : ℕ} {κ : aux_sym_371 Φ B s}
    (hκ : κ.AuxNs331 l c W A) (hA : A ≤ b) (hW : W + 1 ≤ b) : auxDef_3393 b κ := by
  refine ⟨fun i => (hκ.1 i).trans hA, ?_⟩
  obtain ⟨-, ⟨-, hε, hN⟩ | ⟨-, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · omega
  · have := min_le_right (l + c + ∑ i, (κ.e i).natAbs) W
    omega
  · omega

theorem aux_lem_14073 : auxDef_12810 := by
  intro h_step_11711 G G' hGG' h_step_5138 h_step_50069 γ Φ B _ _ _ s 𝓜 I g δ C hs h_step_752 h_step_45770 h_step_55611 h_step_9098 h_step_21196
  have hG := hGG'.1
  obtain ⟨D, c₀, h_step_3241, h_step_41222⟩ := h_step_5138 γ Φ B s 𝓜 g hs h_step_55611
  obtain ⟨l, h_step_249⟩ : ∃ l, l = g * ((D + c₀ + s + 3) * Fintype.card Φ * g + 2) := ⟨_, rfl⟩
  obtain ⟨n, W, k, h_step_41918, hn, h_step_4517⟩ := h_step_41222 l
  obtain ⟨g₁, h_step_22278⟩ : ∃ g₁, g₁ = g + G (g + l) := ⟨_, rfl⟩
  have h_step_5474 : AuxNs4843 g₁ 𝓜 := aux_lem_33018 (by omega) h_step_55611
  have h_step_51855 : C ≤ g₁ := h_step_21196.trans (by rw [h_step_22278]; exact_mod_cast Nat.le_add_right g _)
  obtain ⟨e, he, h_step_26213⟩ := h_step_50069 γ Φ B s 𝓜 I n k g₁ C h_step_752 h_step_45770 h_step_5474 hn (by omega) h_step_51855
  have hsg : s ≤ G^[0] g := by have := h_step_55611.1; simp only [Function.iterate_zero_apply]; omega
  have h_step_27119 : Fintype.card Φ ≤ G^[0] g := by
    have := h_step_55611.1; simp only [Function.iterate_zero_apply]; omega
  have hgg : g ≤ G^[0] g := le_rfl
  have h_step_5815 : D ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hcg : c₀ ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hl : l ≤ G^[8] g := h_step_249 ▸ aux_le_lem_11 hG (aux_le_lem_5201 hG hgg (aux_le_lem_9459 hG
    (aux_le_lem_5201 hG (aux_le_lem_5201 hG (aux_le_lem_9459 hG (aux_le_lem_9459 hG
      (aux_le_lem_9459 hG h_step_5815 hcg) hsg) (aux_le_lem_5143 hG g)) h_step_27119) hgg)
    ((by omega : 2 ≤ 3).trans (aux_le_lem_5143 hG g)))) (by norm_num) le_rfl
  have h_step_46039 : G (g + l) ≤ G^[10] g :=
    aux_le_lem_11 hG (aux_le_lem_1331 hG (aux_le_lem_9459 hG hgg hl)) (by norm_num) le_rfl
  have hg₁ : g₁ ≤ G^[11] g :=
    h_step_22278 ▸ aux_le_lem_11 hG (aux_le_lem_9459 hG hgg h_step_46039) (by norm_num) le_rfl
  refine ⟨e, he.trans ((aux_le_lem_11 hG (aux_le_lem_1331 hG hg₁) (by norm_num)
    le_rfl).trans (hGG'.2 g)), fun d g' r hgd hr => ?_⟩
  have hgg' : g ≤ g' := by omega
  have h_step_13757 : d ≤ G^[0] g' := by simp only [Function.iterate_zero_apply]; omega
  have h_step_18274 : g' ≤ G^[0] g' := le_rfl
  have h_step_12876 : g ≤ G^[0] g' := hgg'
  have h3 := aux_le_lem_5143 hG g'
  have hW' : W ≤ G^[10] g' :=
    aux_le_lem_11 hG (((by omega : W ≤ n + W + k).trans h_step_41918).trans h_step_46039) le_rfl hgg'
  have hk' : k ≤ G^[10] g' :=
    aux_le_lem_11 hG (((by omega : k ≤ n + W + k).trans h_step_41918).trans h_step_46039) le_rfl hgg'
  have hA' : W * d + 1 ≤ G^[12] g' := aux_le_lem_11 hG (aux_le_lem_9459 hG
    (aux_le_lem_5201 hG hW' h_step_13757) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  have hC' : 2 * g * d * g + 1 ≤ G^[6] g' := aux_le_lem_11 hG (aux_le_lem_9459 hG
    (aux_le_lem_5201 hG (aux_le_lem_5201 hG (aux_le_lem_5201 hG ((by omega : 2 ≤ 3).trans h3) h_step_12876)
      h_step_13757) h_step_12876) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  obtain ⟨g₂, h_step_9245⟩ :
      ∃ g₂, g₂ = g₁ + l + D + (k + (W * d + 1)) + d + (W + 1) + (2 * g * d * g + 1) + g' :=
    ⟨_, rfl⟩
  have hg₂ : g₂ ≤ G^[18] g' := h_step_9245 ▸ aux_le_lem_11 hG (aux_le_lem_9459 hG (aux_le_lem_9459 hG
    (aux_le_lem_9459 hG (aux_le_lem_9459 hG (aux_le_lem_9459 hG (aux_le_lem_9459 hG
      (aux_le_lem_9459 hG (aux_le_lem_11 hG hg₁ le_rfl hgg') (aux_le_lem_11 hG hl le_rfl hgg'))
      (aux_le_lem_11 hG h_step_5815 le_rfl hgg')) (aux_le_lem_9459 hG hk' hA')) h_step_13757)
      (aux_le_lem_9459 hG hW' ((by omega : 1 ≤ 3).trans h3))) hC') h_step_18274) (by norm_num) le_rfl
  have h_step_38406 : G g₂ ≤ G' g' :=
    (aux_le_lem_11 hG (aux_le_lem_1331 hG hg₂) (by norm_num) le_rfl).trans (hGG'.2 g')
  have h_step_26352 : W * d + 1 ≤ G' g' :=
    (aux_le_lem_11 hG hA' (by norm_num) le_rfl).trans (hGG'.2 g')
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have h_step_20122 : max C 0 ≤ g := max_le h_step_21196 (Nat.cast_nonneg g)
  have hΦ : (Fintype.card Φ : ℝ) ≤ g := by exact_mod_cast h_step_55611.1.trans' (by omega)
  have hl' : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 ≤
        ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h_step_20122 (by positivity)
    have h_step_25495 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [h_step_249]; push_cast; ring
    rw [h_step_25495]
    exact (by linarith : _ ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2).trans
      (le_mul_of_one_le_right (by positivity) h_step_9098)
  have h_step_23800 : 2 * Fintype.card Φ * d * max C 0 + 1 ≤ ((2 * g * d * g + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (Fintype.card Φ : ℝ) * max C 0 ≤ g * g :=
      mul_le_mul hΦ h_step_20122 (le_max_right C 0) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  obtain ⟨ρ', h_step_39170, h_step_53541⟩ := h_step_26213 {κ | κ.AuxNs331 l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d g₂
    (2 * Fintype.card Φ * d * max C 0 + 1) r (by omega)
    (h_step_23800.trans (by exact_mod_cast (by omega : 2 * g * d * g + 1 ≤ g₂)))
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g' ≤ g₂)) hr0.le))
    (fun κ hκ => aux_lem_22299 hκ (by omega) (by omega)) (h_step_4517 (W * d + 1) I h_step_752)
  have h_step_51935 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  have h_step_20820 : (0 : ℝ) ≤ G' g' := Nat.cast_nonneg _
  have h_step_53667 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.1 h)
    linarith
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ h_step_20820]
    refine le_min ?_ ?_
    · exact h_step_39170.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_38406) h_step_53667.le)
    · rw [mul_one_div, le_div_iff₀ h_step_51935, one_mul]
      exact_mod_cast h_step_26352
  intro F _ _ hd J c t ϑ v h_step_47409 h_step_30207 hc aux_sym_4395 aux_sym_6589 h_step_44293 hW h_step_4305 a b h_step_5812
  have h_step_18378 : IsUnit (aux_sym_636 c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_step_44293
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_step_752 F c t ϑ v h_step_30207 h_step_18378 hW h_step_4305).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_step_12883⟩ :=
    h_step_11711 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at h_step_12883
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min h_step_53667 (by positivity)
  have h_step_52638 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_step_51935]; exact_mod_cast Nat.succ_pos _
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have h_step_24254 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have aux_sym_5952 : 1 ≤ J := by
    by_contra h
    have := mul_lt_of_lt_one_right hm0 (not_le.mp h)
    linarith
  have h_step_6656 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := aux_sym_6589 f
    simp only [aux_sym_4157.ht, hd] at h
    have aux_sym_6653 : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ aux_sym_6653] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ J) aux_sym_6653.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => h_step_6656 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have aux_sym_2439 : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have aux_sym_1386 : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_step_51935]; push_cast; linarith
  have aux_sym_9572 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card Φ * d * max C 0 * J) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) aux_sym_2439
      _ ≤ 3 * (Fintype.card Φ * d * max C 0 * J) := mul_le_of_le_one_right (by positivity) aux_sym_1386
  have aux_sym_10464 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have h_step_2235 : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left h_step_47409 h_step_2235
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right h_step_52638 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 h_step_2235
    have h5 := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ J) aux_sym_1386
    linarith
  have h_step_11957 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_step_5812 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl' h_step_11957
  have aux_sym_6639 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_step_53541 F hd J c t ϑ v u a' b' (h_step_47409.trans ?_) h_step_30207 (fun g => (hc g).trans ?_) aux_sym_4395 aux_sym_6589 ?_
    h_step_44293 hW h_step_4305 (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) =
        (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at h_step_12883
    have h_step_13806 : J ≤ d * J := le_mul_of_one_le_left (by linarith) aux_sym_1538
    linarith

end aux_sym_5167.V.aux_sym_7037.AuxNs207
