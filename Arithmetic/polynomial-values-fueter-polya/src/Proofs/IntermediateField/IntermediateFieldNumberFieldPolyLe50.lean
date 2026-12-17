module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section Bounds
variable {G : ℕ → ℕ}

private theorem aux_le_lem_2949 (hB : auxDef_9374) (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (hB G hG).2.2.2.1 i j b b' hij hb

private theorem aux_le_lem_5246 (hB : auxDef_9374) (hG : aux_sym_8606 G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (aux_le_lem_2949 hB hG hij le_rfl)

private theorem aux_le_lem_7419 (hB : auxDef_9374) (hG : aux_sym_8606 G) (i b : ℕ) : b ≤ G^[i] b :=
  aux_le_lem_2949 hB hG (Nat.zero_le i) le_rfl

private theorem aux_le_lem_972 (hB : auxDef_9374) (hG : aux_sym_8606 G) {c i : ℕ} (b : ℕ) (hc : c ≤ 10 ^ 9)
    (hi : 3 ≤ i) : c ≤ G^[i] b :=
  aux_le_lem_5246 hB hG (hc.trans ((hB G hG).2.2.2.2.2.1 b)) hi

private theorem aux_le_lem_9075 (hB : auxDef_9374) (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).1

private theorem aux_le_lem_10425 (hB : auxDef_9374) (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem aux_le_lem_5091 (hB : auxDef_9374) (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem aux_le_lem_7542 (hB : auxDef_9374) (hG : aux_sym_8606 G) {x i b : ℕ} (k : ℕ)
    (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact aux_le_lem_2949 hB hG le_rfl hx

private theorem aux_le_lem_3551 (hB : auxDef_9374) (hG : aux_sym_8606 G) {x i b : ℕ} (hx : x ≤ G^[i] b)
    (hi : 3 ≤ i) : 1 + x ≤ G^[i + 1] b :=
  aux_le_lem_9075 hB hG (aux_le_lem_972 hB hG b (by norm_num) hi) hx

private theorem aux_le_lem_8832 (hB : auxDef_9374) (hG : aux_sym_8606 G) {i : ℕ} (b : ℕ) (hi : 0 < i) :
    1 ≤ G^[i] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply']
  exact (Nat.zero_le _).trans_lt ((hB G hG).1 _)

end Bounds

private theorem aux_le_lem_7012 {c : ℕ} {X : ℝ} (hX : 0 ≤ X) : 0 ≤ (c : ℝ) * (1 + X) :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem aux_lem_27545 {c : ℕ} {X : ℝ} (hc : 1 ≤ c) (hX : 0 ≤ X) : X ≤ (c : ℝ) * (1 + X) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

private theorem aux_lem_13978 {c c' : ℕ} {X H : ℝ} (hH : 0 ≤ H) (hX : X ≤ (c' : ℝ) * (1 + H)) :
    (c : ℝ) * (1 + X) ≤ ((c * (1 + c') : ℕ) : ℝ) * (1 + H) := by
  have h1 : 1 + X ≤ (1 + (c' : ℝ)) * (1 + H) := by nlinarith
  push_cast
  calc (c : ℝ) * (1 + X) ≤ c * ((1 + c') * (1 + H)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = c * (1 + c') * (1 + H) := by ring

private theorem aux_lem_5204 {c c' : ℕ} {X X' : ℝ} (hc : c ≤ c') (hX : X ≤ X') (h_step_54353 : 0 ≤ X) :
    (c : ℝ) * (1 + X) ≤ (c' : ℝ) * (1 + X') :=
  mul_le_mul (by exact_mod_cast hc) (by linarith) (by linarith) (Nat.cast_nonneg _)

section AuxNs6858
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB0, hA, h_step_14542, h_step_30459, hBc, heq⟩ := h
  exact ⟨A, B, hB0, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_30459 i j).trans hH, fun j => (hBc j).trans hH, heq⟩

private theorem aux_lem_21447 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) : aux_sym_96 F t y g H 1 := by
  refine ⟨1, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [aux_sym_4157.ht, hH]
    · simp [aux_sym_4157.ht, hH]
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp [aux_sym_4157.ht, hH]

end AuxNs6858

private theorem of_poly_lem_206 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : auxDef_682 P g)
    (hg : g ≤ g') : auxDef_682 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem aux_lem_2526 : auxDef_9322 := by
  intro h_step_47409 h_step_46249 h_step_23426 h_step_80 h_step_55733 h_step_53547 h_step_21885 hRS hB hRE aux_sym_812 G hG h_step_18731 F K _ _ _ _ t y P e g H
    hK hM h_step_16576 aux_sym_8921 h_step_43670 he hH hinf hrep
  have hlift : Lift G G^[99] := ⟨hG, fun _ => le_rfl⟩
  have aux_sym_6778 : Transcendental F t := hM.transcendental
  have aux_sym_9449 : t ≠ 0 := fun h => aux_sym_6778 (h ▸ isAlgebraic_zero)
  have hH₁ : (0 : ℝ) ≤ (G^[3] g : ℕ) * (1 + H) := aux_le_lem_7012 hH
  obtain ⟨hΔ, h_step_43949, h_step_20128, r, h_step_25491, h_step_43737, h_step_52902, h_step_49669⟩ :=
    h_step_47409 G G^[99] hlift F K P t y (G^[3] g) _ hM h_step_16576 aux_sym_8921 h_step_43670
  have h_step_16715 : aeval t P.discr ≠ 0 := fun h0 => aux_sym_6778 ⟨P.discr, hΔ, h0⟩
  obtain ⟨h_step_15884, h_step_40664, -, -⟩ := hRE F K hK t aux_sym_6778
  have h_step_21322 : h_step_15884.D t = 1 := h_step_40664 ▸ h_step_15884.fld_969
  have h_step_6363 := h_step_46249 aux_sym_812
  have hInt := h_step_23426 h_step_6363 F K P t y r h_step_15884.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM h_step_16576 h_step_21322 h_step_25491 h_step_52902 le_rfl
  have h_step_8071 := h_step_80 h_step_6363 F K P t y r h_step_15884.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM h_step_16576 h_step_21322 h_step_25491 h_step_52902 le_rfl
  have hn : P.natDegree ≤ G^[3] g := aux_sym_8921.1
  have hδ : P.discr.natDegree ≤ G^[5] g := h_step_43949.trans
    (aux_le_lem_10425 hB hG (aux_le_lem_972 hB hG g (by norm_num) (by norm_num))
      (aux_le_lem_5091 hB hG le_rfl (aux_le_lem_972 hB hG g (by norm_num) le_rfl)))
  have h_step_2858 : P.natDegree * P.discr.natDegree ≤ G^[6] g :=
    aux_le_lem_10425 hB hG (aux_le_lem_5246 hB hG hn (by norm_num)) hδ
  have hr : r.natDegree ≤ P.discr.natDegree := natDegree_le_of_dvd h_step_43737 hΔ
  have h_step_48463 : G^[3] g ≤ G^[6] g := aux_le_lem_2949 hB hG (by norm_num) le_rfl
  have h_step_1224 : G^[5] g ≤ G^[6] g := aux_le_lem_2949 hB hG (by norm_num) le_rfl
  obtain ⟨H₂, hH₂⟩ : ∃ X : ℝ, X = (G^[99] (G^[3] g) : ℕ) * (1 + (G^[3] g : ℕ) * (1 + H)) :=
    ⟨_, rfl⟩
  rw [← hH₂] at h_step_20128 h_step_49669
  have h_step_32741 : 0 ≤ H₂ := hH₂ ▸ aux_le_lem_7012 hH₁
  have h_step_44079 : aux_decl_136 P ≤ H₂ := hH₂ ▸ h_step_43670.trans (aux_lem_27545 (aux_le_lem_8832 hB hG _ (by norm_num)) hH₁)
  have h_step_27543 := h_step_55733 G hG h_step_18731 F K P t y r h_step_15884.D (G^[6] g) (P.natDegree * P.discr.natDegree) H₂ hM
    h_step_21322 (of_poly_lem_206 aux_sym_8921 h_step_48463) h_step_44079 h_step_32741 hΔ (hδ.trans h_step_1224) (hr.trans (hδ.trans h_step_1224)) h_step_2858 h_step_20128 h_step_49669
  obtain ⟨a, ha⟩ : ∃ a, a = (G^[6] g + 2) ^ 9 + 6 := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ x, x = G^[(G^[6] g + 2) ^ 9] (G^[6] g) := ⟨_, rfl⟩
  rw [← hg₃] at h_step_27543
  have h_step_27644 : g₃ = G^[a] g := by rw [hg₃, ha, Function.iterate_add_apply]
  have h_step_31297 : a ≤ G^[9] g := ha ▸ aux_le_lem_9075 hB hG
    (aux_le_lem_5091 hB hG
      (aux_le_lem_9075 hB hG le_rfl (aux_le_lem_972 hB hG g (by norm_num) (by norm_num)))
      (aux_le_lem_972 hB hG g (by norm_num) (by norm_num)))
    (aux_le_lem_972 hB hG g (by norm_num) (by norm_num))
  have h_step_35420 : 7 ≤ a := by
    have : 1 ≤ (G^[6] g + 2) ^ 9 := Nat.one_le_pow _ _ (by omega)
    omega
  have h_step_43848 : G^[7] g ≤ g₃ := h_step_27644 ▸ aux_le_lem_2949 hB hG h_step_35420 le_rfl
  obtain ⟨H₃, h_step_21115⟩ : ∃ X : ℝ, X = (g₃ : ℝ) * (1 + H₂) := ⟨_, rfl⟩
  rw [← h_step_21115] at h_step_27543
  have h_step_53631 : 0 ≤ H₃ := h_step_21115 ▸ aux_le_lem_7012 h_step_32741
  have h_step_5482 : 1 ≤ g₃ := (aux_le_lem_8832 hB hG g (by norm_num : 0 < 7)).trans h_step_43848
  have h_step_40830 : aux_decl_136 P ≤ H₃ := h_step_21115 ▸ h_step_44079.trans (aux_lem_27545 h_step_5482 h_step_32741)
  have h_step_26328 : G^[3] g ≤ g₃ := (aux_le_lem_2949 hB hG (by norm_num) le_rfl).trans h_step_43848
  have hSp := h_step_53547 G G^[99] hlift F K P t y e g₃ H₃ (Fin P.natDegree × Fin (2 * P.discr.natDegree))
    (fun p => derivationPolyDef_4 h_step_15884.D t r P.natDegree (P.natDegree * P.discr.natDegree)
      (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) hK hM h_step_16576 (of_poly_lem_206 aux_sym_8921 h_step_26328) h_step_40830
    (he.trans h_step_26328) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact (aux_le_lem_10425 hB hG (aux_le_lem_5246 hB hG hn (by norm_num))
        (aux_le_lem_10425 hB hG (aux_le_lem_972 hB hG g (by norm_num) (by norm_num)) hδ)).trans h_step_43848)
    hinf hrep (fun p => ⟨hInt _ (C (X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)) (by
        rw [mul_div_cancel₀ _ h_step_16715, eval₂_mul, eval₂_C, eval₂_X_pow]
        simp), h_step_27543 _ _ p.2.2 p.1.2⟩)
    (fun x hx => by
      obtain ⟨A, c, hx⟩ := h_step_8071 x hx
      refine ⟨A, fun p => c p.1 p.2, ?_⟩
      rw [hx, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range])
  choose s hs using hSp
  have aux_sym_5406 : ∀ j < P.natDegree,
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ (e * P.natDegree)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, e * P.natDegree = e * j + k :=
      ⟨_, (Nat.add_sub_cancel' (Nat.mul_le_mul_left e hj.le)).symm⟩
    have hinv : IsIntegral (Algebra.adjoin F {t⁻¹}) t⁻¹ :=
      isIntegral_algebraMap (R := Algebra.adjoin F {t⁻¹}) (A := K)
        (x := ⟨t⁻¹, Algebra.self_mem_adjoin_singleton F _⟩)
    have heq : y ^ j / t ^ (e * P.natDegree) = (y / t ^ e) ^ j * t⁻¹ ^ k := by
      rw [hk, pow_add, pow_mul, div_pow, inv_pow]
      field_simp
    rw [heq]
    exact (hinf.pow j).mul (hinv.pow k)
  obtain ⟨𝓑, h_step_7644, hint, h_step_55929, hdl, h_step_2164, h_step_22829⟩ :=
    h_step_21885 hRE F K P t y (e * P.natDegree) s hK hM h_step_16576 aux_sym_5406
      (fun d _ => ⟨fun b hb => ((hs d).2.1 b hb).1, (hs d).2.2⟩)
  subst h_step_7644
  have h_step_16601 : e * P.natDegree ≤ G^[4] g :=
    aux_le_lem_10425 hB hG he hn
  obtain ⟨g₄, hg₄⟩ : ∃ x, x = G^[99] (g₃ + e * P.natDegree) := ⟨_, rfl⟩
  have h_step_18294 : g₃ + e * P.natDegree ≤ g₄ := hg₄ ▸ aux_le_lem_7419 hB hG _ _
  obtain ⟨H₄, h_step_29696⟩ : ∃ X : ℝ, X = (g₄ : ℝ) * (1 + H₃) := ⟨_, rfl⟩
  have h_step_25029 : 0 ≤ H₄ := h_step_29696 ▸ aux_le_lem_7012 h_step_53631
  have h_step_38178 : 1 ≤ g₄ := h_step_5482.trans (le_of_add_le_left h_step_18294)
  have h_step_22668 : aux_decl_136 P ≤ H₄ := h_step_29696 ▸ h_step_40830.trans (aux_lem_27545 h_step_38178 h_step_53631)
  have h_step_53253 : G^[3] g ≤ g₄ := h_step_26328.trans (le_of_add_le_left h_step_18294)
  have h_step_16920 := (hRS G G^[99] hlift F K 𝓑 P y g₄ H₄ hK hM h_step_16576 (of_poly_lem_206 aux_sym_8921 h_step_53253) h_step_22668
    (fun l => (hdl l).trans (le_of_add_le_right h_step_18294))).1
  obtain ⟨h_step_40358, h_step_39385⟩ : ∃ x, x = G^[99] g₄ := ⟨_, rfl⟩
  obtain ⟨h_step_51510, h_step_54747⟩ : ∃ X : ℝ, X = (h_step_40358 : ℝ) * (1 + H₄) := ⟨_, rfl⟩
  rw [← h_step_39385, ← h_step_54747] at h_step_16920
  have h_step_45013 : g₄ ≤ h_step_40358 := h_step_39385 ▸ aux_le_lem_7419 hB hG _ _
  have h_step_43735 : 0 ≤ h_step_51510 := h_step_54747 ▸ aux_le_lem_7012 h_step_25029
  have h_step_3052 : 1 ≤ h_step_40358 := h_step_38178.trans h_step_45013
  have h_step_44483 : aux_decl_136 P ≤ h_step_51510 := h_step_54747 ▸ h_step_22668.trans (aux_lem_27545 h_step_3052 h_step_25029)
  have h_step_729 : ∀ l, aux_sym_96 F 𝓑.t y h_step_40358 h_step_51510 (𝓑.ω l) := by
    intro l
    by_cases hl : l = 0
    · rw [hl, h_step_2164]
      exact aux_lem_21447 h_step_43735
    · obtain ⟨b, hb, heq⟩ := h_step_22829 l hl
      rw [heq]
      have h_step_2978 : G^[99] (g₃ + 𝓑.d l) ≤ g₄ :=
        hg₄ ▸ aux_le_lem_2949 hB hG le_rfl (Nat.add_le_add_left (hdl l) _)
      exact h_step_16920 b (aux_lem_21971 ((hs _).2.1 b hb).2 h_step_2978 (h_step_29696 ▸ aux_lem_5204 h_step_2978 le_rfl h_step_53631))
  have h_step_54208 := (hRS G G^[99] hlift F K 𝓑 P y h_step_40358 h_step_51510 hK hM h_step_16576
    (of_poly_lem_206 aux_sym_8921 (h_step_53253.trans h_step_45013)) h_step_44483
    (fun l => ((hdl l).trans (le_of_add_le_right h_step_18294)).trans h_step_45013)).2 h_step_729
  obtain ⟨h_step_34614, h_step_22740⟩ : ∃ x, x = G^[99] h_step_40358 := ⟨_, rfl⟩
  obtain ⟨h_step_8006, h_step_28505⟩ : ∃ X : ℝ, X = (h_step_34614 : ℝ) * (1 + h_step_51510) := ⟨_, rfl⟩
  rw [← h_step_22740, ← h_step_28505] at h_step_54208
  have h_step_20647 : h_step_40358 ≤ h_step_34614 := h_step_22740 ▸ aux_le_lem_7419 hB hG _ _
  have h_step_1315 : h_step_51510 ≤ h_step_8006 := h_step_28505 ▸ aux_lem_27545 (h_step_3052.trans h_step_20647) h_step_43735
  have aux_sym_5952 : ∀ x k, x ≤ G^[a + k] g → k ≤ 307 → x ≤ aux_sym_1727 G g := by
    intro x k hx hk
    have hk' : k ≤ G^[9] g := aux_le_lem_972 hB hG g (hk.trans (by norm_num)) (by norm_num)
    have hak : a + k ≤ G^[99] g :=
      aux_le_lem_5246 hB hG (aux_le_lem_9075 hB hG h_step_31297 hk') (by norm_num)
    exact hx.trans (aux_le_lem_2949 hB hG hak le_rfl)
  have hc₁ : G^[3] g ≤ G^[a] g := aux_le_lem_2949 hB hG (by omega) le_rfl
  have hc₂ : G^[99] (G^[3] g) * (1 + G^[3] g) ≤ G^[a + 103] g :=
    aux_le_lem_10425 hB hG (aux_le_lem_5246 hB hG (aux_le_lem_7542 hB hG 99 (le_refl (G^[3] g)))
      (by omega)) (aux_le_lem_5246 hB hG (aux_le_lem_3551 hB hG hc₁ (by omega)) (by omega))
  have hc₃ : g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)) ≤ G^[a + 105] g :=
    aux_le_lem_10425 hB hG (aux_le_lem_5246 hB hG h_step_27644.le (by omega))
      (aux_le_lem_3551 hB hG hc₂ (by omega))
  have h_step_48393 : g₄ ≤ G^[a + 106] g := by
    rw [hg₄]
    refine aux_le_lem_5246 hB hG (aux_le_lem_7542 hB hG 99 (aux_le_lem_9075 hB hG h_step_27644.le
      (aux_le_lem_5246 hB hG h_step_16601 (by omega)))) (by omega)
  have hc₄ : g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))) ≤ G^[a + 107] g :=
    aux_le_lem_10425 hB hG h_step_48393 (aux_le_lem_5246 hB hG (aux_le_lem_3551 hB hG hc₃ (by omega)) (by omega))
  have h_step_53223 : h_step_40358 ≤ G^[a + 206] g := by
    rw [h_step_39385]
    exact aux_le_lem_5246 hB hG (aux_le_lem_7542 hB hG 99 h_step_48393) (by omega)
  have h_step_26086 : h_step_40358 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)))) ≤ G^[a + 207] g :=
    aux_le_lem_10425 hB hG h_step_53223 (aux_le_lem_5246 hB hG (aux_le_lem_3551 hB hG hc₄ (by omega)) (by omega))
  have h_step_2124 : h_step_34614 ≤ G^[a + 306] g := by
    rw [h_step_22740]
    exact aux_le_lem_5246 hB hG (aux_le_lem_7542 hB hG 99 h_step_53223) (by omega)
  have h_step_48336 : h_step_34614 * (1 + h_step_40358 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) ≤
      G^[a + 307] g :=
    aux_le_lem_10425 hB hG h_step_2124 (aux_le_lem_5246 hB hG (aux_le_lem_3551 hB hG h_step_26086 (by omega)) (by omega))
  have h_step_3871 : h_step_8006 ≤ ((h_step_34614 * (1 + h_step_40358 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) :
      ℕ) : ℝ) * (1 + H) := by
    rw [h_step_28505]; refine aux_lem_13978 hH ?_
    rw [h_step_54747]; refine aux_lem_13978 hH ?_
    rw [h_step_29696]; refine aux_lem_13978 hH ?_
    rw [h_step_21115]; refine aux_lem_13978 hH ?_
    rw [hH₂]; exact aux_lem_13978 hH le_rfl
  have h_step_55315 : h_step_8006 ≤ (aux_sym_1727 G g : ℝ) * (1 + H) :=
    h_step_3871.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_5952 _ _ h_step_48336 le_rfl) (by linarith))
  have h_step_31856 : h_step_34614 ≤ aux_sym_1727 G g := aux_sym_5952 _ _ h_step_2124 (by norm_num)
  have hcard : Fintype.card 𝓑.AuxNs73 ≤ P.natDegree * (e * P.natDegree) := by
    have hm : 𝓑.m + 1 = P.natDegree := by
      rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    rw [Fintype.card_sigma]
    calc ∑ l, Fintype.card (Fin (𝓑.d l - 1)) ≤ ∑ _l : Fin (𝓑.m + 1), e * P.natDegree :=
          Finset.sum_le_sum fun l _ => by
            rw [Fintype.card_fin]
            exact (Nat.sub_le _ _).trans (hdl l)
      _ = (𝓑.m + 1) * (e * P.natDegree) := by simp
      _ = P.natDegree * (e * P.natDegree) := by rw [hm]
  refine ⟨𝓑, rfl, hint, h_step_55929, hcard.trans (aux_sym_5952 _ 0 ?_ (by norm_num)),
    fun l => (hdl l).trans (aux_sym_5952 _ 0 (aux_le_lem_5246 hB hG h_step_16601 (by omega)) (by norm_num)),
    fun l => ⟨aux_lem_21971 (h_step_729 l) ((h_step_20647.trans h_step_31856)) (h_step_1315.trans h_step_55315),
      aux_lem_21971 (h_step_54208.1 l) h_step_31856 h_step_55315⟩, fun l l' b j => (h_step_54208.2 l l' b j).trans h_step_55315⟩
  exact aux_le_lem_5246 hB hG
    (aux_le_lem_10425 hB hG (aux_le_lem_5246 hB hG hn (by norm_num)) h_step_16601) (by omega)

end AuxNs3019.AuxNs6255
