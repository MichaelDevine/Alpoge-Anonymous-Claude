module
public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasurableMeasureExp12
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430.MeasureExpNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private def auxDef_11779 (sc : AuxStruct286) (hG : 4 * sc.T ≤ sc.G) (he : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹)
    (hτ : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ 6)⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46.trans (by linarith [sc.aux_sym_5686])
  aux_sym_5686 := by linarith [sc.aux_sym_5686]
  aux_sym_10381 := hG
  aux_sym_1729 := by have := sc.aux_sym_5686; positivity
  aux_sym_2272 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.aux_sym_5686]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by norm_num))
  aux_sym_3445 := sc.aux_sym_3445
  fld_2523 := hτ
  fld_1990 := by
    have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
    refine le_trans (pow_le_pow_left₀ (by have := sc.aux_sym_5686; positivity) ?_ 20) sc.fld_1990
    exact div_le_div_of_nonneg_left h_step_41509 sc.aux_sym_1729 he

private theorem aux_lem_13900 {c j : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {T'' : ℝ} (hW : aux_sym_4585 c sc g sc.T)
    (h_step_23329 : sc.T ≤ T'') (aux_sym_5406 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) :
    aux_sym_4585 j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := hW
  have aux_sym_4786 : 0 < T'' := by linarith [sc.aux_sym_5686]
  refine ⟨h1.trans h_step_23329, h2.trans h_step_23329, aux_sym_5406.trans h3, hb.trans h4, hb.trans h5, aux_sym_10106, fun P hP => ?_, h_step_21241⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) aux_sym_5406
  gcongr

private theorem aux_le_lem_10682 {x : ℝ} (hx : 5 ≤ x) : x ^ 2 + 1 ≤ x ^ 4 ∧ 4 * x ^ 3 + 1 ≤ x ^ 4 := by
  have h2 : 25 ≤ x ^ 2 := by nlinarith
  have h3 : 125 ≤ x ^ 3 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ x ^ 3)]

set_option maxHeartbeats 800000 in
theorem aux_lem_6477 (hS : expNnrealDef_4) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      AuxNs1802 c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      AuxNs1802 k (auxDef_3140 sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], Real.log Q₀ ≤ (auxDef_3140 sc k hG he).T / 2 →
      ∀ (J : w.AuxNs3805 sc Q a) (J₀ : w.AuxNs3805 (auxDef_3140 sc k hG he) Q₀ a),
      ∃ (S : AuxStruct286) (Q₂ : ℕ) (_ : NeZero Q₂), S.T = 4 * sc.T ∧ S.e ≤ (sc.T ^ 6)⁻¹ ∧
        S.τ ≤ (sc.T ^ 12)⁻¹ ∧ 4 * (Q : ℝ) ≤ S.τ * Q₂ ∧ 4 * (Q₀ : ℝ) ≤ S.τ * Q₂ ∧
        (Q₂ : ℝ) ≤ Real.exp S.T ∧ Nonempty (w.AuxNs3805 S Q₂ a) ∧ (∃ J' : w.AuxNs3805 S Q a, J'.Y = J.Y) ∧
        ∃ J₀' : w.AuxNs3805 S Q₀ a, J₀'.Y = J₀.Y := by
  obtain ⟨cH, hH⟩ := nnreal_le_lem_34 hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 13 * cH + 60 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro k hk w sc g q₀ l L m a q _ h_step_10179 hG he _ Q _ h_step_6634 Q₀ _ h_step_52877 J J₀
  obtain ⟨⟨⟨aux_sym_7728, h_step_37521⟩, hW⟩, h_step_32086, -, -, -, -, hm, hst, hle, hon, -, -, -⟩ := h_step_10179
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_47505 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have h_step_13241 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ aux_sym_9572 hj
  have h_step_46761 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ h_step_45884 hj
  have h_step_11398 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ (13 * cH) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ 6 ≤ g.β * sc.T ^ 12 := mul_le_mul_of_nonneg_left (h_step_47505 6) (by linarith)
      _ ≤ g.β ^ 13 * sc.T ^ 13 :=
          mul_le_mul (le_self_pow₀ hβ (by norm_num)) (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ 13 := (mul_pow _ _ _).symm
  have h_step_30018 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ C := h_step_11398.trans (h_step_46761 _ (by omega))
  have aux_sym_5406 : ((4 * sc.T) ^ 6) ^ cH ≤ sc.T ^ C := by
    rw [← pow_mul]; exact (h_step_47505 _).trans (h_step_13241 _ (by omega))
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; linarith)
  have h_step_30055 : sc.τ ≤ (sc.T ^ C)⁻¹ := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) (h1.trans he1) (by norm_num)
    exact sc.fld_2523.trans (h2.trans (h1.trans aux_sym_7728))
  have h_step_30106 : ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ 6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have aux_sym_10470 : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹ := by linarith [sc.aux_sym_1729]
  have h_step_24743 : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 := by
    have h_step_10116 : (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 = ((4 * sc.T) ^ 28)⁻¹ := by
      field_simp
    rw [h_step_10116]
    exact h_step_30055.trans (inv_anti₀ (by positivity) ((h_step_47505 28).trans (h_step_13241 _ (by omega))))
  have aux_sym_4670 : 4 * sc.T ≤ sc.G := by linarith
  have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
    have aux_sym_4939 : 1 ≤ sc.G := by linarith
    refine max_le aux_sym_4670 ?_
    calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_4939 (by norm_num)
      _ = sc.G := Real.rpow_one _
  have hx2 : Real.exp (2 * sc.T) = Real.exp sc.T ^ 2 := by
    have := Real.exp_nat_mul sc.T 2; push_cast at this; exact this
  have h_step_28230 : Real.exp (4 * sc.T) = Real.exp sc.T ^ 4 := by
    have := Real.exp_nat_mul sc.T 4; push_cast at this; exact this
  have hQ : (Q : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [← hx2, ← Real.exp_log h_step_17208]
    exact Real.exp_le_exp.2 (by linarith)
  have h_step_38679 : (Q₀ : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have h_step_17208 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
    rw [← hx2, ← Real.exp_log h_step_17208]
    exact Real.exp_le_exp.2 (h_step_52877.trans (by show 4 * sc.T / 2 ≤ 2 * sc.T; linarith))
  have h_step_11548 : 1 ≤ sc.lo := (one_le_pow₀ h_step_45884).trans hW.2.2.2.1
  have h_step_40752 : 1 ≤ sc.Y := h_step_11548.trans sc.aux_le_lem_5434
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have h_step_39010 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_step_40752
  have h_step_8188 : Real.log sc.Y ≤ sc.T := le_trans (le_mul_of_one_le_left h_step_39010 hn1) sc.log_fld_46
  have h_step_6022 : sc.Y ≤ Real.exp sc.T := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < sc.Y)]; exact Real.exp_le_exp.2 h_step_8188
  have h_step_29079 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    rw [← Real.exp_log (pow_pos (by linarith) _ : (0 : ℝ) < sc.Y ^ sc.n)]
    exact Real.exp_le_exp.2 (by rw [Real.log_pow]; exact sc.log_fld_46)
  have h_step_36925 : g.β ≤ Real.exp sc.T := by
    have : g.β ≤ (g.β * sc.T) ^ C :=
      (le_mul_of_one_le_right (by linarith) aux_sym_9572).trans (le_self_pow₀ h_step_45884 (by omega))
    exact this.trans (hW.2.2.2.1.trans (sc.aux_le_lem_5434.trans h_step_6022))
  have hbx : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T :=
    h_step_30018.trans (hW.2.2.2.1.trans (sc.aux_le_lem_5434.trans h_step_6022))
  have h_step_2274 : (Real.exp sc.T)⁻¹ ≤ sc.τ := (inv_anti₀ (by linarith) h_step_36925).trans h_step_37521
  have h_step_13333 : 5 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  have hxpos : 0 < Real.exp sc.T := Real.exp_pos _
  obtain ⟨h4, h_step_53731⟩ := aux_le_lem_10682 h_step_13333
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℕ, Q₂ = ⌊Real.exp sc.T ^ 4⌋₊ := ⟨_, rfl⟩
  have h_step_50756 : Real.exp sc.T ^ 4 - 1 ≤ Q₂ := by
    rw [hQ₂]; linarith [Nat.lt_floor_add_one (Real.exp sc.T ^ 4)]
  have h_step_52998 : (Q₂ : ℝ) ≤ Real.exp (4 * sc.T) := by
    rw [hQ₂, h_step_28230]; exact Nat.floor_le (by positivity)
  have h_step_9729 : 0 < Q₂ := by
    have : (0 : ℝ) < Q₂ := by have := pow_pos hxpos 2; linarith
    exact_mod_cast this
  have h_step_6490 : NeZero Q₂ := ⟨h_step_9729.ne'⟩
  have h_step_2030 : 4 * Real.exp sc.T ^ 2 ≤ sc.τ * Q₂ := by
    have h2 : 4 * Real.exp sc.T ^ 2 ≤ (Real.exp sc.T)⁻¹ * Q₂ := by
      rw [le_inv_mul_iff₀ hxpos]
      have : Real.exp sc.T * (4 * Real.exp sc.T ^ 2) = 4 * Real.exp sc.T ^ 3 := by ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right h_step_2274 (Nat.cast_nonneg _))
  have h_step_5484 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Q₂ := by
    have h1 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T * Real.exp sc.T :=
      mul_le_mul h_step_29079 hbx (by positivity) (by positivity)
    have : Real.exp sc.T * Real.exp sc.T = Real.exp sc.T ^ 2 := by ring
    linarith
  let S := auxDef_11779 sc aux_sym_4670 aux_sym_10470 h_step_24743
  have h_step_23329 : 4 * sc.T ≤ (4 * sc.T) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_37570 : aux_sym_4585 cH sc g ((4 * sc.T) ^ 6) := aux_lem_13900 hW (by linarith) aux_sym_5406 h_step_30018
  have h_step_18403 : aux_sym_4585 cH S g ((4 * sc.T) ^ 6) := h_step_37570
  have h_step_30031 : AuxNs5949 sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  have h_step_18401 : Nonempty (w.AuxNs3805 S Q₂ a) :=
    hH w S g ((4 * sc.T) ^ 6) h_step_23329 le_rfl h_step_18403 (h_step_30018.trans h_step_32086) (h_step_30055.trans (inv_anti₀ (by positivity) aux_sym_5406)) h_step_37521
      a Q₂ h_step_30031 hon hle h_step_5484 h_step_52998
  obtain ⟨J', hJ'⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w J (sc' := S) rfl rfl rfl rfl (show sc.T ≤ 4 * sc.T by linarith)
    aux_sym_10470 le_rfl le_rfl J.hat
  obtain ⟨J₀', h_step_40198⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w J₀ (sc' := S) rfl rfl rfl rfl (le_refl (4 * sc.T)) h_step_30106 hmax le_rfl
    J₀.hat
  refine ⟨S, Q₂, inferInstance, rfl, ?_, ?_, ?_, ?_, h_step_52998, h_step_18401, ⟨J', hJ'⟩, J₀', h_step_40198⟩
  · show ((4 * sc.T) ^ 6)⁻¹ ≤ (sc.T ^ 6)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ aux_sym_4786.le (by linarith) 6)
  · show sc.τ ≤ (sc.T ^ 12)⁻¹
    exact h_step_30055.trans (inv_anti₀ (by positivity) (h_step_13241 _ (by omega)))
  · show 4 * (Q : ℝ) ≤ sc.τ * Q₂
    linarith
  · show 4 * (Q₀ : ℝ) ≤ sc.τ * Q₂
    linarith

end aux_sym_10207.AuxNs4430.MeasureExpNs5
