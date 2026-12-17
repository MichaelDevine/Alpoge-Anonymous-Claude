import Proofs.Finset.NnrealFinsetCardLe15
import Proofs.Finset.ExpNnrealFinsetEq2
import Proofs.General.NnrealSumLe
import Proofs.Finset.TraceLogEnnrealLe
import Proofs.Measure.MeasureTendstoEventually7
import Proofs.Finset.FinsetIff2

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_eq_lem_9186 {σ : Type} [DecidableEq σ] (Z : σ → auxDef_3536) (α γ : σ) :
    auxDef_9074 Z α γ 1 0 = Z := by
  simp [auxDef_9074]

private theorem aux_lem_32304 {σ : Type} [Finite σ] [DecidableEq σ] {Z Z' : σ → auxDef_3536} {p : ℝ}
    (aux_sym_5944 : auxDef_8549 Z Z' p) (α γ : σ) (b c : ℤ) : auxDef_8549 (auxDef_9074 Z α γ b c) (auxDef_9074 Z' α
             γ b c) p := by
  have := Fintype.ofFinite σ
  convert aux_lem_16210 Z Z' p aux_sym_5944 (fun x v => if x = α then b * v α + c * v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx : x = α <;> simp [auxDef_9074, hx]

private theorem aux_eq_lem_12999 {σ : Type} (g : aux_sym_4202) (Z : σ → auxDef_3536) : auxDef_14037 g⁻¹ (auxDef_14037 g
    Z) = Z :=
  funext fun α => aux_sym_1256.AuxNs811.aux_eq_lem_7773 g (Z α)

private theorem aux_eq_zero_lem_1817 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ β₀ : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 β₀ = l ∧ G.aux_sym_788.aux_decl_404 β₀ = 0 ∧ ∀ β : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj0 : j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl

private theorem aux_lem_26461 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : AuxStruct196 dep → auxDef_3536)
    (z : ι → ℤ) (l : ι) (β₀ : aux_sym_788 dep) (hl : G.aux_sym_788.aux_sym_73 β₀ = l)
    (huniq : ∀ β : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 β = l → β = β₀) :
    auxDef_9074 (G.aux_sym_53 dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.aux_sym_53 dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [auxDef_9074, G.aux_sym_53]
  | false =>
    by_cases hβ : β = β₀
    · subst hβ
      simp [auxDef_9074, G.aux_sym_53, hl]
    · have h_step_3434 : G.aux_sym_788.aux_sym_73 β ≠ l := fun h => hβ (huniq β h)
      simp [auxDef_9074, G.aux_sym_53, hβ, h_step_3434]

namespace AuxNs97.AuxNs117
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : AuxNs97 K dep τ}
  (V : a.AuxNs117)

theorem aux_le_lem_8575 (h : K.AuxNs1447) (hs : NnrealCardStruct K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : aux_sym_788 dep → ℝ≥0) (hz : a.AuxNs331 z) (hl : dep l = 1) (h_step_8231 : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (h_step_16691 : g ≤ K.Q)
    (aux_sym_8119 : ∀ β, s β = if G.aux_sym_788.aux_sym_73 β = l then 1 else 0) :
    AuxNs4896.aux_sym_10995 A u (g * K.auxDef_5095) (V.auxDef_2123 ⟨z, s, 0, b⟩) (V.auxDef_2123 ⟨0, s, 0, b
        - g⟩) ≤
      3 * K.auxDef_10380 2 * K.J := by
  have hN := h.aux_sym_3841
  obtain ⟨β₀, h_step_28706, h_step_6431, h_step_49908⟩ := aux_eq_zero_lem_1817 hl
  have h_step_9443 : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [aux_sym_8119, h_step_28706]
    · have h_step_3434 : G.aux_sym_788.aux_sym_73 β ≠ l := fun h' => hβ (h_step_49908 β h')
      simp [aux_sym_8119, hβ, h_step_3434]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : aux_sym_788 dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [h_step_9443]; split_ifs <;> simp, by simp⟩
  have hw : nnrealDef_17 s 0 := ⟨hst, β₀, Or.inl (by simp [h_step_9443])⟩
  obtain ⟨h_step_10209, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have aux_sym_5033 : aux_sym_437 (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert aux_lem_1594 hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, nnrealDef_150, h_step_6431, h_step_9443]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (nnreal_sum_le_lem_2 hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.aux_le_lem_3917 (by norm_num)
    nlinarith [hN.aux_le_lem_8344]
  have h_step_36678 := aux_lem_22517 a.frame a.aux_sym_7746 0 a.aux_sym_662 (a.move z)
  have h_step_25907 : K.NnrealCardSumStruct (auxDef_14037 (a.move z) a.frame) a.aux_sym_7746 (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { aux_sym_662 := h_step_36678
      aux_sym_7269 := fun δ => (a.size δ).2
      card := (card_le_lem_233 hN hs).2.2
      ne := by simp
      aux_sym_10411 := a.aux_sym_10411 β₀
      aux_sym_5339 := h_step_10209.smul hN _ (V.fld_1060 s 0)
      rep := hrep.smul hN _ a.aux_sym_662.1
      aux_sym_10025 := aux_sym_5033
      sum_le := hsum }
  obtain ⟨f, h_step_23817, hcon⟩ := h.aux_sym_9234 _ _ _ _ _ _ h_step_25907
  have h_step_24589 : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.fld_2222 l = Real.exp (a.fld_2222 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.log_fld_34 l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.aux_lt_lem_956.le (hN.aux_le_lem_4665 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.fld_2222 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.fld_2222 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h_step_8231.le⟩
  have h_step_37036 : 0 < s₀ := by omega
  have h_step_18272 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have h_step_1361 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have h_step_12595 : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h_step_37036 h_step_18272
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos h_step_18272 h_step_37036)]
    linarith
  have h_step_17142 : 0 < K.k := by have := hN.nodes.1; omega
  have h_step_53081 : (0 : ℝ) < K.k := by exact_mod_cast h_step_17142
  obtain ⟨hC₁, hC₂, h_step_9145, -⟩ := hN.aux_le_lem_1149
  have hφ : 0 ≤ g * K.auxDef_5095 := mul_nonneg hg hN.aux_lt_lem_815.le
  have h_step_48359 : 1 ≤ K.auxDef_10380 4 := hN.aux_le_lem_8925 (by norm_num)
  have h_step_14054 : (K.k : ℝ) * (2 * K.auxDef_10380 60) ≤ K.k * K.auxDef_10380 52 := by
    have := hN.aux_le_lem_731 (i := 52) (j := 60) (by norm_num)
    have := hN.aux_lt_lem_1327 60
    gcongr
    linarith
  have h_step_35738 : (K.k : ℝ) * (2 * K.auxDef_10380 60) ≤ K.k * K.auxDef_10380 50 :=
    h_step_14054.trans (by gcongr; exact hN.aux_le_lem_2386 (by norm_num))
  have h_step_33051 : 2 ≤ K.Q ^ 10 := by
    have := hN.aux_le_lem_8804 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have h_step_55544 : 100 ≤ K.Q ^ 9 := by
    have := hN.aux_le_lem_8804 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, aux_sym_10160⟩ := hcon s₀ u ⌈g * K.auxDef_5095⌉₊ (K.k * ⌈K.auxDef_10380 4⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.auxDef_10380 4⌉₊ : ℕ)) h_step_37036 h_step_18272 (Nat.mul_pos h_step_17142 h_step_9145)
  have h_step_48793 : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.auxDef_10380 4⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.auxDef_10380 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have h_step_44181 : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have h_step_32048 : (V.level s 0 b : ℝ) - ⌈K.auxDef_10380 4⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ h_step_53081]
    linarith
  have h_step_43147 : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ h_step_53081]
    linarith
  have hw₁ := V.fld_888 s 0 b
  have hw₂ := V.fld_888 s 0 (b - g)
  have hG₁ : g * K.auxDef_5095 ≤ ⌈g * K.auxDef_5095⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.auxDef_5095⌉₊ : ℝ) < g * K.auxDef_5095 + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 2 * K.auxDef_10380 4 := by
    rw [abs_le]
    constructor <;> linarith
  have h_step_16943 : ((c - ⌈g * K.auxDef_5095⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.auxDef_5095⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.auxDef_5095⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      5 * K.auxDef_10380 4 := by
    rw [h_step_16943, sub_div, mul_div_cancel_right₀ _ h_step_53081.ne', abs_le]
    constructor <;> linarith
  have hf₀ := h_step_23817 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, aux_eq_lem_9186] at hf₀
  have h_step_14179 : K.AuxNs6121 (G.aux_sym_53 dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * K.auxDef_10380 52) 90 2 :=
    (hf₀.aux_lem_20695 (i := 97) hN (a.aux_sym_3615 z hz)).mono hN h_step_14054 (by norm_num) le_rfl
  have h_step_14939 := hf₀.smul hN (a.move z)⁻¹ h_step_36678.1
  rw [aux_eq_lem_12999] at h_step_14939
  have hHL := a.le_of_nnreal_lem_145 hN hs K.k s 0 _ h_step_17142 hst (h_step_14939.mono hN h_step_35738 (by norm_num) h_step_33051)
  rw [AuxNs3387.aux_eq_lem_8202 _ hf₀.1.1] at hHL
  rw [AuxNs3387.aux_eq_lem_8202 _ (V.fld_1060 s 0)] at aux_sym_10160
  have aux_sym_6822 := (h_step_23817 s₀ h_step_1361).aux_lem_20695 (i := 97) hN (aux_lem_32304 (a.aux_sym_3615 z hz) _ _ 1 _)
  rw [hs₀, aux_lem_26461 a.frame z l β₀ h_step_28706 h_step_49908] at aux_sym_6822
  have h_step_28198 : ∀ β, s β ≤ (0 : aux_sym_788 dep → ℝ≥0) β ∨ Function.update z l 0 (G.aux_sym_788.aux_sym_73 β) = 0 := by
    intro β
    by_cases hβ : G.aux_sym_788.aux_sym_73 β = l
    · right
      simp [hβ]
    · left
      simp [aux_sym_8119, hβ]
  have h_step_14992 : K.AuxNs6121 (G.aux_sym_53 dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * K.auxDef_10380 52) 90 2 := by
    rw [AuxNs3387.iff_of_nnreal_lem_3 a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [AuxNs3387.iff_of_nnreal_lem_3 a.frame (Function.update z l 0) s 0 _ _ _ _ _ h_step_28198] at aux_sym_6822
    exact aux_sym_6822.mono hN h_step_14054 (by norm_num) le_rfl
  have ts₁ := a.of_nnreal_lem_402 hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2 * K.auxDef_10380 4) h_step_17142 hw
    h_step_14179 hd₁
  have ts₂ := a.of_nnreal_lem_402 hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.auxDef_5095⌉₊ * K.k)
    (V.level s 0 (b - g)) (5 * K.auxDef_10380 4) h_step_17142 hw h_step_14992 hd₂
  rw [h_step_16943] at ts₂
  have h_step_46447 : a.AuxNs331 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_step_37957 := (aux_lem_13113 hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have h_step_21962 := (aux_lem_13113 hN hs V ⟨0, s, 0, b - g⟩ ⟨h_step_46447, hw⟩).1
  have dA := h_step_37957.aux_le_lem_6806 hN hs ts₁ (by omega)
  have h_step_10505 := ts₂.aux_le_lem_6806 hN hs h_step_21962 (by omega)
  have hmid : AuxNs4896.aux_sym_10995 A u ⌈g * K.auxDef_5095⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.auxDef_5095⌉₊ * K.k)) ≤ 5 * K.auxDef_10380 5 * K.J := by
    have hX := (AuxNs4896.aux_lem_19619 A u (⌈g * K.auxDef_5095⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.auxDef_5095⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have aux_sym_6640 : (1 : ℝ) ≤ K.k * K.auxDef_10380 9 * K.auxDef_482 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_step_17142)
        (hN.aux_le_lem_8925 (by norm_num))) hN.aux_le_lem_4513
    have aux_sym_5952 := le_mul_of_one_le_left hN.aux_lt_lem_956.le aux_sym_6640
    have h_step_14821 : (K.k : ℝ) * (K.auxDef_10380 60 * K.auxDef_482 * K.J) ≤
        K.k * (K.auxDef_10380 9 * K.auxDef_482 * K.J) := by
      have := hN.aux_le_lem_2386 (i := 9) (j := 60) (by norm_num)
      have := hN.aux_lt_lem_508
      have := hN.aux_lt_lem_956
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h_step_53081.le) hX
    have hB := mul_le_mul_of_nonneg_left hD h_step_53081.le
    have e : (K.k : ℝ) * K.auxDef_10380 4 * (5 * K.auxDef_10380 5 * K.J) =
        5 * (K.k * K.auxDef_10380 9 * K.auxDef_482 * K.J) := by
      linear_combination (5 * K.k * K.J) * K.aux_eq_lem_9291 4 5
    push_cast at aux_sym_10160
    refine le_of_mul_le_mul_left ?_ (mul_pos h_step_53081 (hN.aux_lt_lem_1327 4))
    linarith
  have hmono := (AuxNs4466.aux_lem_25002 A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ : K.auxDef_5095 ≤ K.auxDef_482 := by
    linarith [hN.aux_le_lem_8645.2, hN.aux_lt_lem_508]
  have h_step_55423 : g * K.auxDef_5095 ≤ K.Q * K.auxDef_482 :=
    mul_le_mul h_step_16691 hσ hN.aux_lt_lem_815.le hN.aux_lt_lem_1298.le
  have h_step_12490 := hN.aux_le_lem_4366 zero_le_one (i := 4) (j := 32) (by norm_num)
  have h_step_2116 := hN.aux_le_lem_4366 zero_le_one (i := 4) (j := 60) (by norm_num)
  have h_step_17229 := hN.aux_lt_lem_508.ne'
  have hq4 := (hN.aux_lt_lem_170 4).ne'
  have hr₁ : 2 * (2 * K.auxDef_10380 4) / K.auxDef_482 = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [AuxNs3387.aux_eq_lem_1283]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.auxDef_10380 4) / K.auxDef_482 = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [AuxNs3387.aux_eq_lem_1283]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at h_step_10505
  have h_step_50696 := AuxStruct315.aux_le_lem_9282 ((f 0).step c) (V.auxDef_2123 ⟨z, s, 0, b⟩)
  have h_step_31704 := AuxStruct315.aux_le_lem_9282 (V.auxDef_2123 ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.auxDef_5095⌉₊ * K.k))
  rw [AuxStruct315.aux_eq_lem_3486] at dA h_step_10505
  have hrel : AuxStruct315.rel (V.auxDef_2123 ⟨z, s, 0, b⟩) ((f 0).step c) +
      AuxStruct315.rel ((f s₀).step ((c : ℝ) - ⌈g * K.auxDef_5095⌉₊ * K.k))
        (V.auxDef_2123 ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.aux_lt_lem_170 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have h_step_13132 : Real.log u * (g * K.auxDef_5095) * (AuxStruct315.rel (V.auxDef_2123 ⟨z, s, 0, b⟩)
      ((f 0).step c) + AuxStruct315.rel ((f s₀).step ((c : ℝ) - ⌈g * K.auxDef_5095⌉₊ * K.k))
        (V.auxDef_2123 ⟨0, s, 0, b - g⟩)) ≤ 90 * K.auxDef_10380 3 * K.J := by
    have aux_sym_5952 := hN.aux_lt_lem_956
    have h₁ : Real.log u * (g * K.auxDef_5095) ≤ 3 * K.J * (K.Q * K.auxDef_482) :=
      mul_le_mul h_step_12595 h_step_55423 hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _))
      (by have := hN.aux_lt_lem_1298; have := hN.aux_lt_lem_508; positivity)
    have e : 3 * K.J * (K.Q * K.auxDef_482) * (30 * (1 / (K.Q : ℝ) ^ 4)) =
        90 * K.auxDef_10380 3 * K.J := by
      have := hN.aux_lt_lem_1298.ne'
      rw [AuxNs3387.aux_eq_lem_1283]
      field_simp
      ring
    linarith
  have hfin : 90 * K.auxDef_10380 3 * K.J + 5 * K.auxDef_10380 5 * K.J ≤ 3 * K.auxDef_10380 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.aux_le_lem_731 (i := 2) (j := 3) (by norm_num)) hN.aux_lt_lem_956.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.aux_le_lem_731 (i := 2) (j := 5) (by norm_num)) hN.aux_lt_lem_956.le
    have h₃ := mul_pos (hN.aux_lt_lem_1327 2) hN.aux_lt_lem_956
    linarith
  have t₁ := AuxNs4896.aux_lem_7486 A u _ (V.auxDef_2123 ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.auxDef_2123 ⟨0, s, 0, b - g⟩) hφ
  have t₂ := AuxNs4896.aux_lem_7486 A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.auxDef_5095⌉₊ * K.k)) (V.auxDef_2123 ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (AuxNs4896.aux_lem_19619 A u _ (V.auxDef_2123 ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (AuxNs4896.aux_lem_19619 A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.auxDef_5095⌉₊ *
      K.k))
    (V.auxDef_2123 ⟨0, s, 0, b - g⟩) hφ).2
  linarith

end AuxNs97.AuxNs117

end aux_sym_4781.AuxStruct286
