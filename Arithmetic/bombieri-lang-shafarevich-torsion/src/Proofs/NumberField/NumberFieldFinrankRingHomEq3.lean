import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixRingHomSubgroup
import Proofs.NumberField.NumberFieldRingHomComplexEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe3

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs NumberField Height Module AuxNs3983 Finset

namespace AuxNs962

theorem complex_eq_lem_434 {ι : Type} {σ : RingAut ℂ} {v w : ι → ℂ} {c : ℂ} (c₀ : c ≠ 0) (aux_sym_6589 : v = c • w)
    (hw : ∀ b, σ (w b) = w b) : ∃ κ : ℂ, σ ∘ v = κ • v :=
  ⟨σ c / c, funext fun b => by
    simp only [aux_sym_6589, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hw]
    field_simp⟩

theorem log_sum_le_of_finset_lem_34 (S T : Finset ℕ) :
    ∑ p ∈ S ∪ T, Real.log p ≤ ∑ p ∈ S, Real.log p + ∑ p ∈ T, Real.log p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem aux_le_lem_3397 {e C : ℕ → ℕ → ℕ} {d t g k : ℕ} (hg : g ≤ t) (hk : k ≤ t) :
    (auxDef_6428 (auxDef_12550 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * aux_sym_5756 g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * auxDef_12550 g k d + 2) * auxDef_2374 e C g (2 * aux_sym_5756 g) (auxDef_12550 g k d)) *
        (auxDef_12550 g k d * (2 * aux_sym_5756 g) ^ 2) + auxDef_12550 g k d ≤ sumDef_54 e C d t := by
  let f : ℕ → ℕ → ℕ := fun g k =>
    (auxDef_6428 (auxDef_12550 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * aux_sym_5756 g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * auxDef_12550 g k d + 2) * auxDef_2374 e C g (2 * aux_sym_5756 g) (auxDef_12550 g k d)) *
        (auxDef_12550 g k d * (2 * aux_sym_5756 g) ^ 2) + auxDef_12550 g k d
  have e : sumDef_54 e C d t = ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k := rfl
  rw [e]
  exact (Finset.single_le_sum (f := fun k => f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega)))

theorem aux_sym_5639 {η fL N2 M2 sc aux_sym_4995 D h_step_55635 slope h0 hn T lb : ℝ} (h_step_565 : 0 ≤ η) (h_step_32958 : 0 ≤ fL) (aux_sym_9992 : fL ≤ D)
    (h_step_31078 : 0 ≤ N2) (h_step_23844 : 0 ≤ M2) (aux_sym_7801 : 0 ≤ sc) (h_step_47986 : 0 ≤ slope) (h_step_39276 : 0 ≤ h_step_55635) (h_step_53666 : 0 ≤ aux_sym_4995)
    (h_step_34272 : 0 ≤ h0) (D₀ : 0 ≤ D) (low : 1 + h0 ≤ sc * (fL * (N2 * η))) (hn₀ : hn ≤ h0)
    (hT : T = (slope + 2 * h_step_55635 + 2) * (M2 + (aux_sym_4995 * D + 2) * sc) * (D * N2) + D) (aux_sym_10381 : T ≤ lb) :
    hn ≤ lb * η ∧ ∀ aux_sym_1247 s1 s2 : ℝ, aux_sym_1247 ≤ 1 → s1 ≤ 2 * h_step_55635 * hn →
      s2 ≤ slope * (fL * (N2 * η) * M2 + h0 + aux_sym_4995 * D + 1) → 1 + (aux_sym_1247 + s1 + s2) ≤ lb * η := by
  set η' := fL * (N2 * η) with aux_sym_600
  have h_step_24919 : 0 ≤ η' := by positivity
  set Q := (M2 + (aux_sym_4995 * D + 2) * sc) * η' with hQ
  have one : 1 ≤ sc * η' := by linarith
  have h_step_10358 : 0 ≤ sc * η' := by positivity
  have h_step_20956 : sc * η' ≤ Q := by
    rw [hQ]
    nlinarith [mul_nonneg h_step_23844 h_step_24919, mul_nonneg (by positivity : (0 : ℝ) ≤ aux_sym_4995 * D + 1) h_step_10358]
  have h_step_46412 : η' * M2 + h0 + aux_sym_4995 * D + 1 ≤ Q := by
    rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ aux_sym_4995 * D)]
  set A := slope + 2 * h_step_55635 + 2 with hA
  have A₁ : 1 ≤ A := by rw [hA]; linarith
  have Q₀ : 0 ≤ Q := le_trans (le_trans zero_le_one one) h_step_20956
  have aux_sym_1465 : A * Q ≤ lb * η := by
    have P₀ : 0 ≤ A * (M2 + (aux_sym_4995 * D + 2) * sc) := by positivity
    have h1 : η' ≤ D * N2 * η := by
      rw [aux_sym_600, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_9992 h_step_31078) h_step_565
    have step : A * Q ≤ A * (M2 + (aux_sym_4995 * D + 2) * sc) * (D * N2 * η) := by
      rw [hQ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 P₀
    have h2 : T * η ≤ lb * η := mul_le_mul_of_nonneg_right aux_sym_10381 h_step_565
    rw [hT] at h2
    nlinarith [mul_nonneg D₀ h_step_565]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right A₁ Q₀], fun aux_sym_1247 s1 s2 hl hs1 aux_sym_4074 => ?_⟩
  have d1 : s2 ≤ slope * Q := aux_sym_4074.trans (mul_le_mul_of_nonneg_left h_step_46412 h_step_47986)
  have d2 : s1 ≤ 2 * h_step_55635 * Q := hs1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have : A * Q = slope * Q + 2 * h_step_55635 * Q + 2 * Q := by rw [hA]; ring
  linarith

end AuxNs962

open AuxNs962

theorem aux_sym_7441 : AuxNs3325 → AuxNs6624 → AuxNs2969 → AuxNs798 → AuxNs1604 → AuxNs1426 →
    AuxNs6683 → AuxNs962 := by
  intro unique field rules bound aux_sym_10934 red aux_sym_3750 e C aux_sym_8652 g k Γ X d t a η g₀ hgt i₀ hd fixed height h_step_3769
  have h_step_565 : 0 ≤ η := height.1
  set N := 2 * aux_sym_5756 g with hN
  have four : 4 ∣ N := ⟨2 ^ (g + 3) * (g + 2).factorial, by simp only [hN, aux_sym_5756]; ring⟩
  obtain ⟨h_step_28687, h_step_25619⟩ : ∃ c, c * 8 = N := ⟨2 ^ (g + 2) * (g + 2).factorial, by simp only [hN, aux_sym_5756]; ring⟩
  have N₀ : N ≠ 0 := by simp only [hN, aux_sym_5756]; positivity
  have h_step_45775 : 0 < h_step_28687 := Nat.pos_of_ne_zero fun h => N₀ (by rw [← h_step_25619, h, zero_mul])
  have even : Even N := even_two_mul _
  set D := auxDef_12550 g k d with hD
  obtain ⟨rat, -, h_step_12306⟩ := field g k Γ X N N₀ even
  obtain ⟨L, _, _, i, hL, rep⟩ := h_step_12306 d i₀ hd
  have hL' : finrank ℚ L ≤ D := hL
  have fix (j : ℕ) : X.AuxNs5938 (j • a) := by
    rcases Nat.eq_zero_or_pos j with rfl | j₀
    · intro σ
      simpa [aux_eq_zero_lem_1114] using (unique g k Γ X σ).2.1 0 0 (by rw [QuotientAddGroup.mk_zero, map_zero])
    · exact ((rules g k Γ X a η fixed).2 j _ j₀.ne' (by rw [sub_self]; exact zero_mem _)).1
  choose y hy using fun j : ℕ => rep _ (fix j)
  set a₀ : V (Fin g) := (N : ℝ) • a
  have repr (j : ℕ) : AuxNs352 i (y j) (aux_sym_296 N X.Ω (j • a₀)) := by
    have e : aux_sym_296 N X.Ω (j • a₀) = (matrixComplexDef_182 N X.Ω · (j • a)) := funext fun b => by
      simp only [matrixComplexDef_182, a₀, smul_comm j (N : ℝ) a]
    rw [e]
    exact hy j
  have fL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set η' : ℝ := finrank ℚ L * (N ^ 2 * η) with aux_sym_600
  have h_step_24919 : 0 ≤ η' := by positivity
  have aux_sym_1741 : numberFieldEventuallyFilterDef y η' := by
    intro ε ε₀
    filter_upwards [(height.2 N (aux_sym_6119 (Fin g) N) (matrixComplexDef_182 N X.Ω) rat) (ε / finrank ℚ L) (by positivity)]
      with j hj
    refine (hj L i (y j) (hy j)).trans (le_of_eq ?_)
    rw [aux_sym_600]
    field_simp
  have h_step_53624 : sumDef_220 e C d t ≠ 0 := by unfold sumDef_220; positivity
  have dvd : ((listSumDef_7 e C g N D + 2) * N ^ 2).factorial ∣ sumDef_220 e C d t := by
    unfold sumDef_220
    refine Dvd.dvd.mul_left (Nat.factorial_dvd_factorial ?_) 2
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show g < t + 1 by omega)))
    exact Finset.single_le_sum (f := fun k' => (listSumDef_7 e C g (2 * aux_sym_5756 g) (auxDef_12550 g k' d) + 2) *
      (2 * aux_sym_5756 g) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show k < t + 1 by omega))
  obtain ⟨aux_sym_4849, keep⟩ := aux_sym_10934 g k Γ X (sumDef_220 e C d t) N (listSumDef_7 e C g N D) a N₀ even h_step_53624 dvd h_step_3769
  obtain ⟨h_step_12677, h_step_5556⟩ := bound e C g N D X.Ω a₀ L i y η' aux_sym_8652 g₀ le_rfl four X.aux_sym_5808 hL' repr aux_sym_1741 aux_sym_4849
  set aux_sym_821 : aux_sym_6119 (Fin g) 8 → L := y 0 ∘ auxDef_10543 h_step_45775 h_step_25619
  have aux_sym_1009 : AuxNs352 i aux_sym_821 (aux_sym_1156 8 X.Ω) := by
    obtain ⟨κ, aux_sym_6518, hκ⟩ := repr 0
    rw [zero_smul] at hκ
    refine ⟨κ, aux_sym_6518, funext fun b => ?_⟩
    rw [eq_of_matrix_complex_lem_31 h_step_45775 h_step_25619 X.aux_sym_5808.1, hκ]
    rfl
  have h_step_16070 : logHeight aux_sym_821 ≤ logHeight (y 0) := logHeight_comp_le _ _
  set M := (16 * (N * k) ^ 2) ^ g
  set μ : ℝ := η' * (M : ℝ) ^ 2 + logHeight (y 0) + 4 ^ g * D with hμ
  have h_step_14393 (j : Fin M) : logHeight (y j) ≤ μ := by
    have hj : ((j : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr; exact_mod_cast j.2.le
    refine (h_step_5556 j).trans ?_
    rw [hμ]
    gcongr
  have M₀ : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero N₀ X.ne_zero))))
  have μ₀ : 0 ≤ μ := (logHeight_nonneg _).trans (h_step_14393 ⟨0, M₀⟩)
  obtain ⟨F, _, _, f, x, -, aux_sym_8326, hx⟩ := number_field_finrank_ne_zero_lem_10 (α := Fin M) (y := fun j => y j) hL' μ₀ h_step_14393
  obtain ⟨S₁, s₁, h_step_22106⟩ := (aux_sym_3750 L).1 (aux_sym_6119 (Fin g) 8) aux_sym_821
  obtain ⟨S₂, s₂, h_step_37264⟩ := (aux_sym_3750 F).2.1
  have arith := aux_sym_5639 (η := η) (fL := finrank ℚ L) (N2 := (N : ℝ) ^ 2) (M2 := (M : ℝ) ^ 2)
    (sc := ((auxDef_2374 e C g N D : ℕ) : ℝ)) (aux_sym_4995 := 4 ^ g) (D := D) (h_step_55635 := 64 ^ g)
    (slope := auxDef_6428 D) (h0 := logHeight (y 0)) (hn := logHeight aux_sym_821)
    (T := (((auxDef_6428 D + 2 * 64 ^ g + 2) * (M ^ 2 + (4 ^ g * D + 2) * auxDef_2374 e C g N D) *
      (D * N ^ 2) + D : ℕ) : ℝ))
    (lb := sumDef_54 e C d t) h_step_565 fL.le (by exact_mod_cast hL') (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (by positivity) (logHeight_nonneg _) (by positivity) h_step_12677 h_step_16070
    (by push_cast; ring) (by exact_mod_cast aux_le_lem_3397 (by omega) (by omega))
  have aux_sym_6661 : logHeight aux_sym_821 ≤ sumDef_54 e C d t * η := arith.1
  refine ⟨⟨L, inferInstance, inferInstance, i, aux_sym_821, aux_sym_1009, ?_, aux_sym_6661⟩, {2} ∪ S₁ ∪ S₂, ?_, ?_⟩
  · exact hL'.trans (le_trans (Nat.le_add_left _ _) (aux_le_lem_3397 (e := e) (C := C) (by omega) (by omega)))
  · intro e' p _ ι σ γ hp hσ hγ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hp
    obtain ⟨⟨p₂, p₁⟩, p₂'⟩ := hp
    obtain ⟨h_step_48308, h_step_18507⟩ := AuxNs962.ring_hom_eq_of_complex_lem i e'
    obtain ⟨h_step_37119, h_step_10959⟩ := AuxNs962.ring_hom_eq_of_complex_lem (i.comp f) e'
    have aux_sym_4428 : X.AuxNs5301 σ (matrixComplexDef_182 N X.Ω) := keep σ fixed fun j hj => by
      obtain ⟨κ₁, h_step_10259, h₁⟩ := hy j
      obtain ⟨κ₂, h_step_53436, h₂⟩ := (hx ⟨j, hj⟩).1
      refine complex_eq_lem_434 (w := i ∘ f ∘ x ⟨j, hj⟩) (mul_ne_zero h_step_10259 ((map_ne_zero i).2 h_step_53436)) ?_ fun b => ?_
      · rw [h₁]
        funext b
        have := congrFun h₂ b
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
        rw [this, map_mul]
        ring
      · have e₁ := RingHom.congr_fun h_step_10959 (x ⟨j, hj⟩ b)
        simp only [RingHom.comp_apply, Function.comp_apply] at e₁ ⊢
        rw [← e₁, hσ, h_step_37264 p h_step_37119 ι γ p₂' hγ]
    refine of_ring_hom_prime_lem_9 red N₀ four rat.form p₂ hσ hγ (y := h_step_48308 ∘ aux_sym_821) ?_ ?_ aux_sym_4428
    · obtain ⟨κ, aux_sym_6518, hκ⟩ := aux_sym_1009
      refine ⟨κ, aux_sym_6518, hκ.trans (funext fun b => ?_)⟩
      simp only [Pi.smul_apply, Function.comp_apply, ← h_step_18507, RingHom.comp_apply]
    · intro b b' hb hb'
      exact h_step_22106 p (ι.comp h_step_48308) p₁ b b' (fun h => hb (by simp [h])) (fun h => hb' (by simp [h]))
  · have s : ∑ p ∈ {2} ∪ S₁ ∪ S₂, Real.log p ≤ Real.log 2 + ∑ p ∈ S₁, Real.log p + ∑ p ∈ S₂, Real.log p := by
      refine (log_sum_le_of_finset_lem_34 _ _).trans (add_le_add ((log_sum_le_of_finset_lem_34 _ _).trans (le_of_eq ?_)) le_rfl)
      rw [Finset.sum_singleton, Nat.cast_ofNat]
    have card : (Fintype.card (aux_sym_6119 (Fin g) 8) : ℝ) = 64 ^ g := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [card] at s₁
    have aux_sym_5382 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := arith.2 (Real.log 2) (∑ p ∈ S₁, Real.log p) (∑ p ∈ S₂, Real.log p) aux_sym_5382 s₁
      (s₂.trans (by rw [hμ, aux_sym_600] at aux_sym_8326; exact aux_sym_8326))
    linarith

end AuxNs4304.AuxNs98
