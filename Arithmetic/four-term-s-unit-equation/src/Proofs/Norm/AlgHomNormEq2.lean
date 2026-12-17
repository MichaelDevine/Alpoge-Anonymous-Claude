import Proofs.Norm.AlgHomNorm3
import Proofs.Norm.NormEqZero

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_lem_22754 {f : ℝ} (aux_sym_1305 : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = aux_sym_326 q :=
  (pow_left_inj₀ (pow_nonneg aux_sym_1305 m) (aux_lt_lem_1122 q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [aux_eq_lem_16378 q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem aux_lem_30445 : auxDef_1244 := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩
  haveI := hR.aux_sym_8914
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.aux_decl_285 h2
  have s1 : aux_sym_2891 a = (C.z - 1 : aux_sym_3833 K (a 1)) := by rw [aux_sym_2891, ← hz]; rfl
  have s2 : auxDef_11174 a = (C.x - aux_decl_268 K (a 1) : aux_sym_3833 K (a 1)) := by rw [auxDef_11174, ← hx]; rfl
  have aux_sym_6544 : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have h_step_19978 : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have aux_sym_8407 := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (aux_sym_6544.trans (max_le (h3.le.trans b) le_rfl)))
    have aux_sym_6691 := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at aux_sym_6691
    have aux_sym_5404 : ‖α‖ * ‖v₁‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1.trans h3) h3.le
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_8407 (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have aux_sym_1186 := aux_sym_6544.trans_lt (max_lt h3 h_step_19978)
  have h_step_21577 := h7.aux_sym_344 h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : aux_sym_3833 K (a 1), aux_sym_10149 g ∧ (g : F) = algebraMap K F c ∧ aux_sym_6 g = ‖c‖ :=
    fun c h => ⟨aux_sym_5653 c h, of_norm_lem_8 _ _, rfl, norm_eq_lem_38 _ _⟩
  obtain ⟨μ, aux_sym_1713, h_step_20912, h_step_53767⟩ := lift v₁ h3.le
  obtain ⟨ν, h_step_19782, h_step_26797, h_step_30854⟩ := lift v₂ aux_sym_1186.le
  obtain ⟨r, cr, aux_sym_5656, aux_sym_10648⟩ := lift ρ h_step_19978.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : aux_sym_3833 K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (aux_le_lem_6822 _) two_ne_zero).1 (by
    rw [← aux_eq_lem_1220]; simpa using ad h_step_21577.le aux_le_lem_8088)⟩, rfl⟩
  have hS : aux_sym_6 (S ^ 2 - aux_decl_268 K (a 1)) < 1 := h_step_21577
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (aux_sym_3833 K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [aux_sym_5656, eβ, h_step_20912, h_step_26797, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have aux_sym_7858 : C.z - 1 = μ * aux_decl_268 K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, aux_sym_10106, ← h_step_20912, ← h_step_26797, ← aux_sym_5656]; rfl)
  have aux_sym_755 : aux_sym_6 (ν - μ) ≤ aux_sym_6 r := by
    rw [aux_sym_10648]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← aux_eq_lem_7830 (t := a 1), map_sub, ← h_step_20912, ← h_step_26797]; rfl
  have aux_sym_6595 : aux_sym_6 (C.x - aux_decl_268 K (a 1) - (C.z - 1)) ≤ aux_sym_6 r := by rw [s1, s2] at h_step_21241; rw [aux_sym_10648]; exact h_step_21241.aux_sym_344
  have hβ : aux_sym_6 β < aux_sym_6 μ := by rwa [nβ, h_step_53767]
  have hμ : aux_sym_6 μ < 1 := by rwa [h_step_53767]
  have hr : aux_sym_6 r ≤ aux_sym_6 μ := (aux_lt_lem_31 (((congrArg aux_sym_6 e2).trans_le (aux_le_lem_6500 _ _)).trans_lt (aux_lt_lem_277 hβ le_rfl))).le
  have m1 : aux_sym_6 (C.z - 1) ≤ aux_sym_6 μ := (congrArg aux_sym_6 (by linear_combination aux_sym_7858)).trans_le
    (aux_lem_11114 (aux_lem_11114 (aux_le_lem_6500 μ (1 + aux_decl_268 K (a 1))) (aux_sym_755.trans hr)) ((aux_le_lem_6500 r S).trans hr))
  have aux_sym_9946 : aux_sym_6 (2 : aux_sym_3833 K (a 1)) < aux_sym_6 (μ ^ 4) := by
    rw [← e1, aux_lem_21375, aux_lem_21375]; exact pow_lt_pow_left₀ hβ (aux_sym_3290 _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.aux_sym_225 aux_sym_1713 aux_sym_9946.le m1 ((congrArg aux_sym_6 (by ring)).trans_le (aux_lem_11114 (aux_sym_6595.trans hr) m1))
  obtain ⟨π, aux_sym_3453, rfl⟩ := N.aux_sym_2139.aux_sym_196 two_pos
  have hπ : aux_sym_6 π < 1 := by
    have := (aux_sym_1713.pow 4).aux_sym_9148 ((congrArg aux_sym_6 N.two.symm).trans_lt aux_sym_9946)
    rw [← pow_mul, aux_lem_21375] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have aux_sym_8197 : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have h_step_33036 := aux_le_lem_3800 (by norm_num) ((congrArg aux_sym_6 aux_sym_8197).trans_le (aux_le_lem_6500 _ _))
  obtain ⟨j, aux_sym_7117, -⟩ := (aux_sym_1713.mul N.aux_sym_2139).aux_sym_148 h_step_33036
  obtain ⟨w, aux_sym_8790, aux_sym_4323, -⟩ := (aux_sym_1713.mul N.aux_sym_2139).aux_sym_148 (aux_sym_755.trans h_step_33036)
  replace aux_sym_4323 := aux_sym_4323 (h_step_19782.aux_sym_60 aux_sym_1713)
  have aux_sym_8291 : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.aux_sym_3731 N.aux_sym_5027)) (by rw [← aux_sym_8197, aux_sym_7117]; ring)
  have aux_sym_10896 : b = 1 + aux_decl_268 K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.aux_sym_3731 (by linear_combination aux_sym_7858 - N.hz + aux_sym_8790 + S * aux_sym_7117)
  obtain ⟨R, -⟩ := C.red [] trivial
  have aux_sym_3946 : aux_sym_4202 1 (j * S) := by
    have := N.ga
    have e : b - 1 - aux_decl_268 K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination aux_sym_10896
    obtain ⟨y, hy, -, gy⟩ := N.aux_sym_2139.aux_sym_148 ((congrArg aux_sym_6 e).trans_le (aux_le_lem_6500 _ _))
    rw [mul_left_cancel₀ N.aux_sym_5027 (e.symm.trans hy)]; exact gy 1 (by gg)
  obtain ⟨b', c, r', n, Q, M⟩ := N.aux_decl_349 hμ hπ aux_sym_3453 aux_sym_4323 aux_sym_3946 aux_sym_10896 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) aux_sym_8291
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 ⊢
    rw [R.z (h_step_30854.trans_lt aux_sym_1186), add_zero, one_pow] at a1
    rw [aux_sym_22.aux_decl_111 (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + aux_decl_268 K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * aux_sym_10896
  have aux_sym_1247 : C.x - aux_decl_268 K (a 1) - μ * (1 + aux_decl_268 K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * aux_sym_10896
  have aux_sym_2187 : ∀ {y z : aux_sym_3833 K (a 1)}, y = μ * (π * z) → aux_sym_6 y < aux_sym_6 μ := fun e =>
    (congrArg aux_sym_6 e).trans_lt (aux_sym_1713.aux_sym_117 N.aux_sym_3731 ((aux_le_lem_6500 _ _).trans_lt hπ))
  have aux_sym_3490 : ∀ {y z : aux_sym_3833 K (a 1)}, y - μ * (1 + aux_decl_268 K (a 1)) = μ * (π * z) →
      AuxStruct24 K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← h_step_53767, ← h_step_20912, ← aux_lem_21375]
    exact aux_lem_13007 ((congrArg aux_sym_6 (show y ^ 2 - (μ * (1 + aux_decl_268 K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + aux_decl_268 K (a 1))) * e)).trans_lt
      (aux_lt_lem_277 (aux_sym_2187 e) (aux_le_lem_6500 μ (π * z + 2 * (1 + aux_decl_268 K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, aux_sym_6527⟩, ⟨k₁, h_step_46351⟩, aux_sym_2616⟩, ⟨i, ⟨i₀, aux_sym_1143⟩, aux_sym_9157⟩, l, l', ⟨l₀, el⟩, ⟨l₁, aux_sym_1275⟩, aux_sym_3991, aux_sym_2362, aux_sym_6272⟩ :=
    M.fin fun k k' m ⟨k₀, aux_sym_6527⟩ ⟨k₁, h_step_46351⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := aux_sym_10510 N.aux_sym_3731
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (aux_sym_6 (μ * m)) (aux_sym_10510 (mul_ne_zero N.aux_sym_3731 m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact aux_sym_3490 l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact aux_sym_3490 aux_sym_1247)
        (by rw [← h12, ← aux_sym_6527, ← hx]; exact aux_lem_12193 a1) (by rw [← hz', ← h_step_46351, ← hz]; exact aux_lem_12193 a2)
        (norm_pos_iff.1 (p1.trans_eq h_step_53767))
      rw [aux_sym_1713.aux_lem_30898, ← h_step_53767, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have aux_sym_8407 := hc.aux_sym_344.trans nm.ge
      have aux_sym_6691 := aux_sym_6682 (aux_lem_8509 C.p) (aux_sym_8407.trans (aux_lem_8509 m))
      have aux_sym_5404 : aux_sym_344 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg aux_sym_6 (mul_one (C.x * C.z)).symm).trans (C.aux_decl_445 fun R v => by
        rw [map_mul, M.aux_sym_10513, M.aux_sym_8374, mul_one]; exact AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v))).trans aux_eq_lem_4886
      rw [sub_sub_cancel, mul_assoc, aux_eq_lem_8588, aux_sym_5404, mul_one] at aux_sym_6691
      exact ⟨aux_sym_5653 c aux_sym_6691, of_norm_lem_8 _ _, aux_sym_8407⟩
  rw [aux_lem_21375] at f1 aux_sym_2616 aux_sym_9157 aux_sym_6272
  rw [aux_lem_22754 (aux_sym_3290 _) f1 (7 / 4) 28 (by norm_num)] at aux_sym_2616
  rw [aux_lem_22754 (aux_sym_3290 _) f1 (3 / 2) 24 (by norm_num)] at aux_sym_9157
  rw [aux_lem_22754 (aux_sym_3290 _) f1 (1 / 2) 8 (by norm_num)] at aux_sym_6272
  have two : ((2 : aux_sym_3833 K (a 1)) : F) = 2 := map_ofNat (aux_sym_3833 K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_pow, map_ofNat, ← h_step_20912, ← two]; exact f2
  · rw [s1, ← h_step_53767, ← h_step_20912]; exact aux_lem_13007 (aux_sym_2187 l1)
  · rw [s2, ← h_step_53767, ← h_step_20912]; exact aux_lem_13007 (aux_sym_2187 aux_sym_1247)
  · rw [← hz, ← aux_sym_6527, ← h_step_46351]; exact aux_lem_12193 aux_sym_2616
  · rw [← hp, ← hx, ← hz, ← aux_sym_1143]; exact aux_lem_12193 aux_sym_9157
  · rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_one, ← el]; exact aux_sym_3991
  · rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_pow, map_ofNat, ← aux_sym_1275, ← two]; exact aux_sym_2362
  · rw [← hx, ← hz, ← el, ← aux_sym_1275]; exact aux_lem_12193 aux_sym_6272

end aux_sym_5167.AuxNs1900
