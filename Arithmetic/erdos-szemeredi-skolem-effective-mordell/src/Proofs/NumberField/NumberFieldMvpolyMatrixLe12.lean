module
public import Proofs.NumberField.NumberFieldDerivationMvpoly10
public import Proofs.NumberField.NumberFieldDerivationMvpoly6
public import Proofs.NumberField.NumberFieldPlaceFinrankEq3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype Matrix

theorem log_le_lem_384 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero L)
  exact_mod_cast this

theorem aux_le_lem_15 {G G' : ℕ → ℕ} (hL : Lift G G') {s s' : ℕ} (hs : s ≤ s') :
    10 * (s + 1) ^ 3 * (G (G s' + 8 * (s' + 1) ^ 3) + 1) ≤ G' s' := by
  have h := hL.1
  have h1 : s' + 1 ≤ G^[2] s' := h.up (i := 1) (by simpa using h.aux_sym_117 s') (by norm_num)
  have h2 : 1000 ≤ G^[2] s' := h.aux_le_lem_4309 s'
  have h3 : (s' + 1) ^ 3 ≤ G^[3] s' := h.aux_sym_32 h1 (by omega)
  have h4 : 8 * (s' + 1) ^ 3 ≤ G^[4] s' := h.aux_sym_351 (h.up h2 (by norm_num) |>.trans' (by norm_num)) h3
  have h5 : G s' ≤ G^[4] s' := h.up (i := 1) (by simp) (by norm_num)
  have aux_sym_10106 : G s' + 8 * (s' + 1) ^ 3 ≤ G^[5] s' := h.aux_sym_266 h5 h4
  have h7 : G (G s' + 8 * (s' + 1) ^ 3) ≤ G^[6] s' := h.aux_le_lem_6 aux_sym_10106
  have h_step_21241 : G (G s' + 8 * (s' + 1) ^ 3) + 1 ≤ G^[7] s' :=
    h.aux_sym_266 h7 (h.up h2 (by norm_num) |>.trans' (by norm_num))
  have h_step_256 : (s + 1) ^ 3 ≤ G^[6] s' :=
    le_trans (Nat.pow_le_pow_left (by omega) 3) (h.up h3 (by norm_num))
  have h_step_42554 : 10 * (s + 1) ^ 3 ≤ G^[7] s' := h.aux_sym_351 (h.up h2 (by norm_num) |>.trans' (by norm_num)) h_step_256
  have h_step_11541 := h.aux_sym_351 h_step_42554 h_step_21241
  exact hL.le h_step_11541 (by norm_num)

theorem aux_lem_24034 (hA : derivationAevalDef) (hR : AuxNs4413) (hB : AuxNs4623) (hC : auxDef_7354) :
    AuxNs6565 := by
  classical
  intro G G' hL hT h_step_55255 h_step_41356 h_step_35702 hGE s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ hS h_step_4500 aux_sym_9715 h_step_5373 h_step_48755 s' hs' T ρ
    hleft hρ h_step_31211
  have h_step_27204 := hL.1
  have hcard : card (𝒞.θ ⊕ 𝒞.η) ≤ s' := by have := hS.aux_sym_9480; omega
  have hx1 : x (.inl a₀) = 1 := by rw [h_step_48755.base, h_step_48755.one, map_one]
  have hxy : x ∘ Sum.inl = algebraMap L L' ∘ y := funext h_step_48755.base
  have h_step_22058 : G s' ≤ G' s' := hL.le (i := 1) (by simp) (by norm_num)
  rcases hGE s' (𝒞.θ ⊕ 𝒞.η) L' T ρ x (.inl a₀) hcard hρ h_step_31211 hx1 with hex | ⟨K, _, _, w, hind, aux_sym_1508, v, h_step_17875⟩
  · exact .inl (aux_lem_7501 h_step_22058 hex)
  set E : AuxNs1828 := AuxNs1828.mk K T _ hind
  let T' : E.τ → 𝒞.θ := fun t => (t.1).getLeft (hleft _ t.2)
  have hT' : Sum.inl ∘ T' = Subtype.val := funext fun t => Sum.inl_getLeft _ _
  have h_step_27747 : AuxNs4317 (G s') E w (.inl a₀) (.inl ∘ T') aux_sym_1508 x v := by rw [hT']; exact h_step_17875
  have h_step_14262 : x ∘ Sum.inl ∘ T' = fun t : T => x t := by
    rw [← Function.comp_assoc, Function.comp_assoc x, hT']; rfl
  have he1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hxe : logHeight (x ∘ Sum.inl) = finrank L L' * logHeight y := by
    rw [hxy]; exact aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5 y
  have hdisc := log_le_lem_384 L
  have hsG : s ≤ G s' := hs'.trans (h_step_27204.aux_sym_117 s').le
  rcases isEmpty_or_nonempty T with hE | aux_sym_8036
  ·
    right
    have aux_sym_2720 : AuxNs3351 w x := by
      have := aux_lem_9164 Sum.inl h_step_17875.aux_sym_3745
      exact this
    have hh := hB G h_step_27204 hT (G s') E (𝒞.θ ⊕ 𝒞.η) L' w x hE h_step_17875.aux_sym_425 aux_sym_2720
    have hy : logHeight y ≤ logHeight x := by
      have h1 : logHeight y ≤ logHeight (x ∘ Sum.inl) := by
        rw [hxe]; nlinarith [logHeight_nonneg y]
      exact h1.trans (logHeight_comp_le _ _)
    have hd : (finrank ℚ L' : ℝ) ≤ s := by exact_mod_cast h_step_48755.degree
    have hN : 2 * (G^[9] (G s') * s) ≤ G' s' := by
      have a1 : G^[9] (G s') ≤ G^[10] s' := by rw [← Function.iterate_succ_apply]
      have a2 : s ≤ G^[10] s' := hsG.trans (h_step_27204.up (i := 1) (by simp) (by norm_num))
      have a3 := h_step_27204.aux_sym_351 a1 a2
      have aux_sym_6438 : 2 ≤ G^[11] s' := (h_step_27204.up (h_step_27204.aux_le_lem_4309 s') (by norm_num)).trans' (by norm_num)
      exact hL.le (h_step_27204.aux_sym_351 aux_sym_6438 a3) (by norm_num)
    have hN' : (2 * (G^[9] (G s') * s) : ℝ) ≤ G' s' := by exact_mod_cast hN
    have hpos : 0 ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    have aux_sym_8491 : (0 : ℝ) ≤ G^[9] (G s') := Nat.cast_nonneg _
    unfold AuxNs1162
    nlinarith
  ·
    obtain ⟨f₀, hf₀⟩ := h_step_48755.ne_zero.2
    have h_step_48976 : ∀ {e : ℕ}, e ≤ G' s' → aux_sym_6190 e (x ∘ Sum.inl ∘ T') →
        aux_sym_6190 (G' s') (fun t : T => x t) := fun he hx => by
      rw [h_step_14262] at hx; exact aux_lem_7501 he hx
    have h_step_256 : G^[9] (G s') ≤ G' s' := by
      rw [← Function.iterate_succ_apply]; exact hL.le (i := 10) le_rfl (by norm_num)
    rcases hA G h_step_27204 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' aux_sym_1508 x v E₀ f₀ hS hsG h_step_27747 h_step_48755.isOpen
      h_step_48755.ne_zero.1 hf₀ with hex | ⟨h_step_32557, h_step_37703, h_step_16462, htan⟩
    · exact .inl (h_step_48976 h_step_256 hex)
    rcases hR G h_step_27204 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' aux_sym_1508 x v hS hsG h_step_27747 with hex | ⟨k, col, hrw, hrx⟩
    · exact .inl (h_step_48976 h_step_256 hex)
    set aux_sym_9204 := G s' + 8 * (s' + 1) ^ 3 with hsK
    have h_step_18593 : G s' ≤ aux_sym_9204 := Nat.le_add_right _ _
    have h_step_20922 : s ≤ aux_sym_9204 := hsG.trans h_step_18593
    have hGK : G aux_sym_9204 ≤ G' s' := le_trans (by
      have := aux_le_lem_15 hL hs'
      nlinarith [Nat.one_le_pow 3 (s + 1) (by omega)]) (aux_le_lem_15 hL hs')
    have aux_sym_8921 : finrank ℚ L' ≤ s := h_step_48755.degree
    have h_step_13698 : finrank ℚ L ≤ finrank ℚ L' := by
      rw [← Module.finrank_mul_finrank ℚ L L']
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    obtain ⟨hk, hP⟩ := h_step_55255 s g (aux_sym_2476 g n) k 𝒞 𝓗 E.τ L L' y x a₀ E₀ T' v col hS h_step_4500 h_step_48755 htan hrx
    have hK := h_step_41356 aux_sym_9204 g b k 𝒞 𝓗 E L' w a₀ T' aux_sym_1508 x v E₀ col (aux_lem_20031 h_step_20922 hS) h_step_4500 (by omega)
      (aux_lem_1095 h_step_20922 h_step_5373) (aux_sym_8921.trans h_step_20922) (aux_lem_6294 h_step_18593 h_step_27747) h_step_32557 h_step_37703 ⟨f₀, h_step_16462⟩ hrw
    dsimp only at hK
    rcases hK with hex | hK
    · exact .inl (h_step_48976 hGK hex)
    have h_step_54421 : AuxNs4317 aux_sym_9204 E (w ∘ Sum.inl) a₀ T' aux_sym_1508 (algebraMap L L' ∘ y) (fun t => v t ∘ Sum.inl) := by
      rw [← hxy]; exact aux_lem_6294 h_step_18593 (of_derivation_lem_111 h_step_27747)
    rcases h_step_35702 aux_sym_9204 𝒞.θ E L L' (w ∘ Sum.inl) a₀ T' aux_sym_1508 y (fun t => v t ∘ Sum.inl) ((h_step_13698.trans aux_sym_8921).trans h_step_20922)
      h_step_54421 with hex | aux_sym_7803
    · left
      have := aux_lem_20419 (algebraMap L L') hex
      refine h_step_48976 hGK ?_
      rw [show x ∘ Sum.inl ∘ T' = (algebraMap L L' ∘ y) ∘ T' from by rw [← hxy]; rfl]
      exact this
    right
    unfold numberFieldFinrankDef_41 at aux_sym_7803
    rw [← hxy] at aux_sym_7803
    rw [hxe] at hP hK
    have h_step_31858 := h_step_48755.aux_sym_7300
    have hfr := h_step_48755.frames
    rw [hxe] at h_step_31858 hfr
    have hc0 : (0 : ℝ) ≤ G aux_sym_9204 := Nat.cast_nonneg _
    have h_step_37432 : (G s : ℝ) ≤ G aux_sym_9204 := by exact_mod_cast h_step_27204.1 h_step_20922
    have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
    have hP' : 2 * logHeight (aux_sym_4365 (fun e (q : E.τ × 𝓗.E) => 𝓗.aux_sym_71 x a₀ (v q.1) e q.2) col) +
        (k * (card E.τ - 1 : ℝ) - 1 / (aux_sym_2476 g n + 1 : ℝ)) * (finrank L L' * logHeight y) ≤
        k * logHeight (aux_sym_3533 (x ∘ Sum.inl) fun t => v t ∘ Sum.inl) + G aux_sym_9204 * finrank ℚ L' := by
      have := mul_le_mul_of_nonneg_right h_step_37432 aux_sym_6653
      have hc : ((k * (card E.τ - 1) : ℕ) : ℝ) = k * (card E.τ - 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos)]; simp
      linarith
    have hfin := hC s aux_sym_9204 g n k 𝒞.k₁ (card E.τ) (G aux_sym_9204) (finrank L L') (finrank ℚ L') (logHeight y)
      (Real.log |(discr L : ℝ)|) (Real.log |(discr L' : ℝ)|) _ _ (logHeight fun E => aeval x (𝓗.D E))
      (logHeight fun f => aeval x (𝒞.W f)) hk (by have := hS.aux_sym_9480; omega) (by omega)
      (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)) (Nat.le_add_left _ _)) hc0 he1 (by exact_mod_cast aux_sym_8921) (logHeight_nonneg y) hdisc hP' hK aux_sym_7803
      (by linarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ s from le_rfl) aux_sym_6653])
      (by linarith) (by have := h_step_48755.discriminant; linarith)
    unfold AuxNs1162
    have h_step_26588 : (10 * (s + 1) ^ 3 * (G aux_sym_9204 + 1) : ℝ) ≤ G' s' := by exact_mod_cast aux_le_lem_15 hL hs'
    linarith

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
