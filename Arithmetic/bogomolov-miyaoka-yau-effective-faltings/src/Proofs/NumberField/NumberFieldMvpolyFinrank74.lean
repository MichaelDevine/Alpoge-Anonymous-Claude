module
public import Proofs.NumberField.NumberFieldMvpolyPoly48

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs5666
open aux_sym_4157 NumberField Height MvPolynomial Module

private theorem aux_sym_6714 {σ : Type} {P : MvPolynomial σ ℤ} {a b : ℕ} (h : aux_sym_388 a P)
    (hab : a ≤ b) : aux_sym_388 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {t : σ → F} {a b : ℕ}
    (h : aux_sym_6190 a t) (hab : a ≤ b) : aux_sym_6190 b t :=
  let ⟨H, hH, hb, ht⟩ := h
  ⟨H, hH, aux_sym_6714 hb hab, ht⟩

private theorem aux_sym_3880 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {a b : ℕ}
    (h : AuxNs6360 a w x) (hab : a ≤ b) : AuxNs6360 b w x :=
  let ⟨u, v, hu, aux_sym_6589, aux_sym_8036, he⟩ := h
  ⟨u, v, aux_sym_6714 hu hab, aux_sym_6714 aux_sym_6589 hab, aux_sym_8036, he⟩

private theorem aux_sym_9639 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {a b : ℕ}
    (h : auxDef_4018 a P T) (hab : a ≤ b) : auxDef_4018 b P T :=
  ⟨h.1.trans hab, h.2.1, fun i => aux_lem_7501 (h.2.2.1 i) hab,
    fun j => aux_sym_6714 (h.2.2.2 j) hab⟩

private theorem aux_lem_4734 {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : AuxNs6103.aux_sym_280 P m k f} {a b : ℕ} (h : auxDef_12278 a 𝒞) (hab : a ≤ b) : auxDef_12278 b 𝒞 :=
  ⟨h.1.trans hab, fun t => ⟨aux_sym_6714 (h.2.1 t).1 hab, aux_sym_6714 (h.2.1 t).2 hab⟩,
    fun t i c => aux_sym_6714 (h.2.2.1 t i c) hab,
    fun t c l i => aux_sym_3880 (h.2.2.2 t c l i) hab⟩

private theorem le_of_number_field_lem_43 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.logSumDef_13 y := by
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_)
    (Nat.cast_nonneg _)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem aux_lem_26183 : auxDef_11258 := by
  intro G G' hGG' hS hV g P T m f 𝒞 hP h𝒞 hf hq F _ _ y hy
  have hG := hGG'.1
  obtain ⟨p, q, hp, hH⟩ := hS g P T f hP hf hq
  have hgg : g ≤ 2 * G g + g := Nat.le_add_left g _
  have hV' := hV (2 * G g + g) P T m 0 (P.n + 1) f 𝒞 p q (aux_sym_9639 hP hgg)
    (aux_lem_4734 h𝒞 hgg) (fun i => aux_sym_6714 (hp i).1 (by omega)) (fun i => (hp i).2)
    F y hy
  have h2 : G g + G g ≤ G^[2] g := hG.aux_sym_266 (i := 1) le_rfl le_rfl
  have h3 : 2 * G g + g ≤ G^[3] g := by
    rw [two_mul]; exact hG.aux_sym_266 h2 (hG.aux_sym_582 2 g)
  rcases hH F y hy with hE | h_step_6366
  · exact Or.inl (aux_lem_7501 hE (hGG'.le (i := 1) le_rfl (by norm_num)))
  rcases hV' with hE | h_step_38226
  · exact Or.inl (aux_lem_7501 hE (hGG'.le (hG.aux_le_lem_6 h3) (by norm_num)))
  right
  set d := finrank ℚ F
  set b := g + d
  have hm : m ≤ G^[2] g := hG.up ((h𝒞.1.trans' (by omega)).trans (hG.aux_sym_582 0 g)) (by norm_num)
  have hA : 2 * G g * m ≤ G' g := hGG'.le (hG.aux_sym_351 (by omega) hm) (by norm_num)
  have hb2 : G g + G g ≤ G^[2] b := h2.trans (hG.aux_sym_3857 le_rfl (by omega))
  have hR : G (2 * G g + g + d) ≤ G^[4] b := by
    refine hG.aux_le_lem_6 ?_
    rw [two_mul, add_assoc]; exact hG.aux_sym_266 hb2 (hG.aux_sym_582 2 b)
  have hB : 2 * G g + 2 * G g * G (2 * G g + g + d) ≤ G' b := by
    have h4 : 2 * G g ≤ G^[4] b := hG.up (i := 2) (by omega) (by norm_num)
    have := hG.aux_sym_266 (hG.up h4 (by norm_num : 4 ≤ 5)) (hG.aux_sym_351 h4 hR)
    exact hGG'.le this (by norm_num)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have htc := le_of_number_field_lem_43 P y
  have hA' : (2 * G g * m : ℝ) ≤ G' g := by exact_mod_cast hA
  have hB' : (2 * G g + 2 * G g * G (2 * G g + g + d) : ℝ) ≤ G' b := by exact_mod_cast hB
  simp only [auxDef_4561, Nat.cast_zero, zero_add] at h_step_38226 ⊢
  push_cast at h_step_38226 ⊢
  set h := logHeight y / d
  set L := logHeight (fun i => aeval y (p i)) / d
  set R : ℝ := ↑(G (2 * G g + g + d))
  set D := 1 + Real.log |(discr F : ℝ)|
  have h0 : 0 ≤ h := div_nonneg (logHeight_nonneg _) hd.le
  have h_step_53389 : h ≤ G g * (1 + L) := by
    rw [div_le_iff₀ hd]
    calc logHeight y ≤ G g * (d + logHeight fun i => aeval y (p i)) := h_step_6366
      _ = G g * (1 + L) * d := by simp only [L]; field_simp
  have hε : (G g : ℝ) * (1 / (2 * G g + g + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_step_2695 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hl : h ≤ 2 * G g + 2 * G g * m * P.logSumDef_13 y + 2 * G g * R * D := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_38226 h_step_2695, mul_le_mul_of_nonneg_right hε h0]
  nlinarith [mul_le_mul_of_nonneg_right hA' htc,
    mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ D),
    mul_nonneg h_step_2695 (by linarith : (0 : ℝ) ≤ D - 1)]

end aux_sym_5167.V.aux_sym_7037.AuxNs5666
