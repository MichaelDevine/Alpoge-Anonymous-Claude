module

public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureFilterDistLe13
public import Proofs.Measure.MeasureZmodFilterLe33
public import Proofs.Measure.MeasureZmodFilterLe6
public import Proofs.Measure.MeasureZmodFilterLe28
public import Proofs.Measure.MeasureZmodFilterLe19
public import Proofs.Measure.MeasureFilterDistLe21
public import Proofs.Measure.MeasureZmodFilterLe21
public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Measure.MeasureFilterExpLe11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207
open aux_sym_10207.aux_sym_86.MeasureZmodNs111 aux_sym_10207.aux_sym_86.MeasureFilterNs24

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

def nnrealDef_5 (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : aux_decl_584 r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def zmodNnrealDef_29 {sc : AuxStruct286} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (g α)) :
    AuxStruct302 w (∀ α, ZMod (Q α)) :=
  AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toAuxStruct96.toAuxStruct302

def aux_sym_8110 (P : Nat.Primes) (n : ℕ) (a : Φ → aux_decl_584 r) (E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : AuxNs269) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then aux_sym_4518 Finset.univ fun φ => zmodDef_159 (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

theorem of_log_nnreal_lem_16 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (g α))
    (hst : ∀ α, AuxNs5949 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (aux_sym_5417 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    aux_sym_142.auxDef_258 sc (sc.τ / sc.T) (aux_sym_201 Q' v ρ₀ (zmodNnrealDef_29 ρ₀ J))
      (fun P E => aux_sym_8110 P sc.n (nnrealDef_5 ρ₀ g) E v) (aux_sym_7357.aux_decl_302 sc 5) := by
  show aux_sym_142.auxDef_258 sc (sc.τ / sc.T) (aux_sym_201 Q' v ρ₀ (zmodNnrealDef_6 ρ₀ J))
    (fun P E => zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v) (aux_sym_7357.aux_decl_302 sc 5)
  obtain ⟨aux_sym_3885, h_step_9279, h_step_18935, hB, h_step_16847⟩ := exp_log_le_lem_105 aux_sym_9897
  have h_step_35738 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by rw [h_step_18935]; exact (Real.exp_pos _).le
  have hε0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := by rw [h_step_9279]; exact (Real.exp_pos _).le
  have h_step_29987 : aux_sym_7357.aux_decl_302 sc 5 / 2 + aux_sym_7357.aux_decl_302 sc 5 / 8 ≤ aux_sym_7357.aux_decl_302 sc 5 := by linarith only [h_step_35738]
  intro X hX
  obtain ⟨aux_sym_7621, hIX⟩ := hX.1
  obtain ⟨A₁, hA₁, h_step_33606⟩ := aux_lem_9289 (∀ α, ZMod (Q α)) hX.1
  obtain ⟨aux_sym_10424, h_step_9325⟩ := hA₁.1
  have h₁ : AuxNs2909 (aux_sym_352 X A₁) := aux_sym_3104.2 ⟨hX, hA₁, h_step_33606.symm⟩
  have hI : DependsOn (aux_sym_352 X A₁) ((aux_sym_7621 ∪ aux_sym_10424 : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273 hIX h_step_9325
  obtain ⟨A₂, I₁, hd, hA₂, h_step_18016⟩ := aux_lem_31689 (∀ α, ZMod (Q α)) (aux_sym_7621 ∪ aux_sym_10424)
  have hI₁ : DependsOn A₂ (I₁ : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_18016
  have h₂ : AuxNs2909 (aux_sym_352 X A₂) :=
    aux_sym_3104.2 ⟨hX, hA₂, of_finset_lem_76 hIX hI₁ (Finset.disjoint_union_left.1 hd).1⟩
  have hG := MeasureZmodNs98.aux_lem_16506 aux_sym_9897 v aux_sym_6589 ρ₀ hρ J hst hg hQ hQ' aux_sym_5417 hnm X A₁ A₂ h₁ h₂ hd hI hI₁
  have hPa := MeasureZmodNs66.zmod_dist_le_of_log_lem_7 aux_sym_9897 v aux_sym_6589 ρ₀ hρ J hst hg hQ hQ' aux_sym_5417 hnm X A₁ h₁
  have h_step_27571 := MeasureZmodNs92.dist_le_of_zmod_nnreal_lem_18 v ρ₀ (zmodNnrealDef_6 ρ₀ J) X A₁ A₂ h₁ h₂ hd hI hI₁
  have h_step_40383 := (aux_sym_201 Q' v ρ₀ (zmodNnrealDef_6 ρ₀ J)).fix X hX
  generalize (aux_sym_201 Q' v ρ₀ (zmodNnrealDef_6 ρ₀ J)).Y X = z at h_step_27571 h_step_40383 ⊢
  generalize zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A₁) = y₁ at h_step_27571 hG hPa
  generalize zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A₂) = y₂ at h_step_27571 hG
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hG hPa) h_step_29987 ?_
  rintro P h_step_32314 ⟨h_step_15831, h_step_34355⟩ E hE h_step_37732
  beta_reduce
  have aux_sym_3898 := h_step_15831 E hE h_step_37732
  have hpa := h_step_34355 E hE h_step_37732
  have hpr := MeasureZmodNs4.dist_le_of_zmod_nnreal_lem_22 (w := w) aux_sym_9897 v aux_sym_6589 ρ₀ hρ hst hg hQ' hnm X A₁ h₁ P h_step_32314 E hE h_step_37732
  obtain ⟨aux_sym_1982, h_step_43576, hip⟩ :=
    MeasureZmodNs117.le_of_zmod_log_lem_5 (w := w) aux_sym_9897 v aux_sym_6589 ρ₀ hρ hst hg hQ' aux_sym_5417 hnm X A₁ h₁ P h_step_32314 E hE h_step_37732
  clear h_step_15831 h_step_34355 hG hPa
  generalize zmodFinsetDef_11 (w := w) P sc.n (nnrealDef_48 ρ₀ g) E v = t at hpa hpr aux_sym_1982 hip ⊢
  generalize zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₁ = aux_sym_6463 at aux_sym_3898 hpa hpr h_step_43576 hip
  have h_step_14260 : ∀ u, aux_sym_2804 ((w.core P).aux_decl_62 u) = aux_sym_2804 u := fun u => by
    show dist _ 0 = dist _ 0
    rw [← (w.core P).aux_eq_zero_lem_633, (w.core P).aux_lem_6748.dist_eq]
  have hm0 : 0 ≤ aux_sym_2804 aux_sym_6463 := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have h_step_34595 : 0 ≤ aux_sym_2804 ((w.core P).aux_decl_62 t) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have h_step_39113 : aux_sym_34 X (w.A.auxDef_6224 P z) := fun g hg => by rw [← aux_eq_lem_8263, h_step_40383 g hg]
  have hp : dist (aux_decl_921 X ((w.core P).aux_decl_62 (t ⊞₂ aux_sym_6463))) ((w.core P).aux_decl_62 t) ≤ aux_sym_7357.aux_decl_302 sc 3 := by
    rw [← aux_eq_lem_14360 (w.core P) hX.1]
    exact hpr
  have hyz : dist y₁ z ≤ aux_sym_2804 aux_sym_6463 + 3 * aux_sym_7357.aux_decl_302 sc 3 :=
    le_of_sqrt_lem dist_nonneg dist_nonneg hm0 hε0 aux_sym_3898 h_step_27571
  have hx : dist ((w.core P).aux_decl_62 (t ⊞₂ aux_sym_6463)) (w.A.auxDef_6224 P z) ≤ aux_sym_2804 aux_sym_6463 + 4 * aux_sym_7357.aux_decl_302 sc 3 := by
    have h1 := dist_triangle ((w.core P).aux_decl_62 (t ⊞₂ aux_sym_6463)) (w.A.auxDef_6224 P y₁) (w.A.auxDef_6224 P z)
    have h2 : dist ((w.core P).aux_decl_62 (t ⊞₂ aux_sym_6463)) (w.A.auxDef_6224 P y₁) ≤ aux_sym_7357.aux_decl_302 sc 3 := by
      rw [dist_comm]
      exact hpa
    have h3 := (aux_lem_20003 P y₁ z).trans hyz
    linarith only [h1, h2, h3]
  have hxn : aux_sym_2804 ((w.core P).aux_decl_62 t) ^ 2 + aux_sym_2804 aux_sym_6463 ^ 2 - 2 * aux_sym_7357.aux_decl_302 sc 3 * aux_sym_2804 aux_sym_6463 ≤
      aux_sym_2804 ((w.core P).aux_decl_62 (t ⊞₂ aux_sym_6463)) ^ 2 := by
    rw [h_step_14260, h_step_14260, aux_eq_lem_15214]
    linarith only [hip]
  have aux_sym_446 := MeasureFilterNs18.dist_le_lem_130 h_step_39113 hε0 h_step_16847 hm0 hp hx hxn
  have h_step_2030 := le_of_exp_lem_37 aux_sym_3885 h_step_9279 h_step_18935 hm0 h_step_34595 (hB ▸ h_step_43576) (by rw [h_step_14260, ← hB]; exact aux_sym_1982)
  exact aux_le_lem_9343 dist_nonneg h_step_35738 (aux_sym_446.trans h_step_2030)

theorem of_log_nnreal_lem_12 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ c : ℝ≥0) (hρ : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (g α))
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (aux_sym_5417 : ∀ α, Real.log (Q α) + Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    AuxNs5581 (AuxStruct302.smul c (aux_sym_201 Q' v ρ₀ (zmodNnrealDef_29 ρ₀ J))) (sc.G ^ 2) (aux_sym_7357.aux_decl_302 sc 5) := by
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) aux_sym_8951
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_6211
  have ha0 : 0 < a := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_22780 : a ^ 1000 = sc.T := by
    rw [h_step_6211, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [h_step_6211, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_47245 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [h_step_22780, ← pow_mul] at h
    exact absurd aux_sym_8951 (not_le.2 h)
  have aux_sym_4153 : 1 ≤ a := le_trans (by norm_num) h_step_47245
  have h_step_41943 : a ^ 1000 ≤ sc.G := by rw [h_step_22780]; exact sc.aux_sym_10381
  have hc0 : (0 : ℝ) ≤ c := c.2
  have h_step_22640 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_39170 : (r : ℝ) + ρ₀ ≤ a := by linarith
  obtain ⟨h_step_11261, h_step_30864⟩ := log_le_lem_413 (K := (r : ℝ) + ρ₀) h_step_47245 h_step_41943 (by positivity) hr0 (by linarith) h_step_39170
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have aux_sym_4939 : 1 ≤ sc.G := le_trans (one_le_pow₀ aux_sym_4153) h_step_41943
  have h_step_42554 : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) h_step_47245 10
  have h_step_52615 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left aux_sym_4939 (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans h_step_42554 h_step_52615)
  have aux_sym_10652 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  obtain ⟨ω, hω⟩ := aux_le_lem_9213 ((S₁ ^ 9) ^ 140)
  have h_step_4520 : AuxStruct74 (S₁ ^ 9) S₁ (a ^ 10)⁻¹ :=
    { fld_1307 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ aux_sym_10652 (by norm_num)))
      fld_2679 := hS1
      fld_526 := le_self_pow₀ aux_sym_10652 (by norm_num)
      fld_780 := pow_le_pow_right₀ aux_sym_10652 (by norm_num)
      fld_1423 := by
        rw [one_div]
        exact inv_anti₀ (by positivity) h_step_52615
      fld_2776 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_4153)
      aux_sym_7314 := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    have hle : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), Real.log (Q α) ≤ a := by
      intro α _
      have h1 := aux_sym_5417 α
      have h2 : 0 ≤ Real.log (Q' α : ℝ) := Real.log_natCast_nonneg _
      linarith
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum hle
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have h_step_32471 := aux_sym_10207.aux_sym_86.MeasureFilterNs12.of_nnreal_card_lem_9 aux_sym_9897 ρ₀ h_step_39170 J hnm
  rw [hb] at h_step_32471
  have h_step_44760 : AuxNs207.AuxNs243 (zmodNnrealDef_29 ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := h_step_32471
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ aux_sym_4153 (by norm_num)) h_step_52615
  have aux_sym_8683 := log_lem_4 (q' := Q') h_step_4520 v ρ₀ (by linarith) aux_sym_4153 haS hH h_step_11261 h_step_30864 h_step_44760
  have hca : (c : ℝ) ≤ a := by linarith
  have hS0 : 0 ≤ S₁ := le_trans zero_le_one aux_sym_10652
  have hε0 : 0 < (a ^ 10)⁻¹ := inv_pos.2 (by positivity)
  have h_step_47183 : 1 / sc.T ≤ (a ^ 10)⁻¹ := by
    rw [← h_step_22780, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_4153 (by norm_num))
  have h_step_36023 : 2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3 ≤ 4 * a := by linarith
  have ho' : 1 / sc.T + (2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3) * (a ^ 10)⁻¹ ≤ 5 * a * (a ^ 10)⁻¹ := by
    have h1 : (a ^ 10)⁻¹ ≤ a * (a ^ 10)⁻¹ := le_mul_of_one_le_left hε0.le aux_sym_4153
    have h2 := mul_le_mul_of_nonneg_right h_step_36023 hε0.le
    linarith
  have h_step_1806 : (a ^ 5)⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← h_step_22780, ← Real.rpow_natCast a 1000, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast a 5,
      ← Real.rpow_neg ha0.le]
    apply Real.rpow_le_rpow_of_exponent_le aux_sym_4153
    norm_num
  have h5 : 5 * a ^ 2 * (a ^ 10)⁻¹ ≤ (a ^ 5)⁻¹ := by
    have e : 5 * a ^ 2 * (a ^ 10)⁻¹ = (5 / a ^ 3) * (a ^ 5)⁻¹ := by
      field_simp
    rw [e]
    have aux_sym_8664 : 5 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ aux_sym_4153 (by norm_num))
    have hq : 5 / a ^ 3 ≤ 1 := (div_le_one (by positivity)).2 aux_sym_8664
    exact mul_le_of_le_one_left (inv_nonneg.2 (by positivity)) hq
  have h_step_11541 : 2 * a ^ 11 ≤ sc.G := by
    have e : a ^ 1000 = a ^ 11 * a ^ 989 := by ring
    have h2 : 2 ≤ a ^ 989 := le_trans (by linarith) (le_self_pow₀ aux_sym_4153 (by norm_num))
    have h3 : 0 ≤ a ^ 11 := by positivity
    nlinarith
  intro X hX
  obtain ⟨y, hy, h_step_33282⟩ := aux_sym_8683 X hX
  refine ⟨c • y, (hy.range.smul c).mono ?_, ?_⟩
  · calc (c : ℝ) * _ ≤ (c : ℝ) * S₁ := mul_le_mul_of_nonneg_left h_step_11261 hc0
      _ ≤ a * S₁ := mul_le_mul_of_nonneg_right hca hS0
      _ = (2 * a ^ 11) * sc.G := by rw [hS₁]; ring
      _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right h_step_11541 (le_trans zero_le_one aux_sym_4939)
      _ = sc.G ^ 2 := by ring
  · show dist (c • y) (c • (aux_sym_201 Q' v ρ₀ (zmodNnrealDef_29 ρ₀ J)).Y X) ≤ aux_sym_7357.aux_decl_302 sc 5
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    calc (c : ℝ) * dist y _ ≤ a * (5 * a * (a ^ 10)⁻¹) :=
          mul_le_mul hca (h_step_33282.trans ho') dist_nonneg ha0.le
      _ = 5 * a ^ 2 * (a ^ 10)⁻¹ := by ring
      _ ≤ (a ^ 5)⁻¹ := h5
      _ ≤ aux_sym_7357.aux_decl_302 sc 5 := h_step_1806

end aux_sym_10207.aux_sym_86
