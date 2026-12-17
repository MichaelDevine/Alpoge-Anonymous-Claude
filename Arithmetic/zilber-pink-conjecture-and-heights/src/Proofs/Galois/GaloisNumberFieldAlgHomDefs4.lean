module
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasureExpNnreal6
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldEq162
public import Proofs.General.ExpLogNnrealLe20
public import Proofs.Galois.GaloisNumberFieldAlgHomEq23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure AuxNs4477 (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5829 : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → AuxNs38 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831) (p : aux_sym_360 L) (s : σ → ℝ) (cS : ℕ) where
  sc' : AuxStruct286
  aux_sym_5316 : AuxStruct286
  aux_sym_8970 : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  aux_sym_9102 : w.AuxNs3444 cS sc' g
  fld_1516 : aux_sym_5316.ω = sc.ω ∧ aux_sym_5316.n = sc.n ∧ aux_sym_5316.lo = sc.lo ∧ aux_sym_5316.Y = sc.Y ∧ aux_sym_5316.T = 2 * sc.T
  e'' : aux_sym_5316.e = (sc.T ^ 30)⁻¹
  τ'' : aux_sym_5316.τ ≤ sc.τ ∧ aux_sym_5316.τ ≤ sc'.τ ∧ aux_sym_5316.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ aux_sym_5316.G ∧ sc'.G ≤ aux_sym_5316.G
  h : ℕ
  D : σ → ℕ
  aux_sym_2186 : σ → ℕ
  aux_sym_9220 : NeZero h
  aux_sym_588 : ∀ α, NeZero (D α)
  aux_sym_5743 : ∀ α, NeZero (aux_sym_2186 α)
  aux_sym_9025 : ∀ α, NeZero (D α * h ^ 2)
  fld_2143 : sc.T ^ 41 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 41
  fld_2897 : ∀ α, (aux_sym_2186 α : ℝ) * sc.T ^ 41 ≤ q α
  fld_2672 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 265)
  fld_813 : ∀ α, sc.T ^ 3 * (h : ℝ) * D α * sc.T ^ 41 ≤ q α
  log_fld_22 : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  fld_2319 : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  fld_911 : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ aux_sym_2186 α
  fld_524 : ∀ α, 4 * sc.T ^ 3 * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * aux_sym_2186 α
  log_sum_fld : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (aux_sym_2186 α) +
    (Fintype.card w.D : ℝ) * Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  aux_sym_9387 : ∀ α, 4 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  aux_sym_2264 : ∀ α, @AuxNs1686.AuxNs3805 L _ _ _ w aux_sym_5316 aux_sym_5829 (aux_sym_2186 α) (aux_sym_5743 α)
    (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
  aux_sym_1681 : ∀ α, @AuxNs1686.AuxNs3805 L _ _ _ w aux_sym_5316 aux_sym_5829 (D α * h ^ 2) (aux_sym_9025 α)
    (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
  fld_2934 : ∀ (U' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_2186 α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (D α * h ^ 2)),
    (∀ α, @AuxNs2909 _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (aux_sym_5743 α)) (U' α)) →
    (∀ α, @AuxNs2909 _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (aux_sym_9025 α)) (Y' α)) →
    w.AuxNs6522 sc' (algHomNnrealDef_5 aux_sym_5829 fun k : σ ⊕ σ => k.elim
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 0)
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => w.algHomDef_175 1 (U' α)) (fun α => w.algHomDef_175 1 (Y' α)))
      (aux_sym_4518 Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (aux_sym_2264 α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (aux_sym_1681 α).Y (Y' α)))
  aux_sym_2506 : ∀ α, w.AuxNs3805 aux_sym_5316 aux_sym_5829 (q α) (S α).aux_sym_3831
  aux_sym_6057 : ∀ α, (aux_sym_2506 α).Y = (J α).Y

attribute [instance] AuxNs4477.aux_sym_9220 AuxNs4477.aux_sym_588 AuxNs4477.aux_sym_5743 AuxNs4477.aux_sym_9025

abbrev AuxNs4477.AuxNs4832 {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ]
    [DecidableEq σ] {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831} {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}
    (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) : Type :=
  (∀ α : σ, aux_sym_8728 w.D (ST.aux_sym_2186 α)) × (∀ _ : σ, aux_sym_8728 w.D (ST.h ^ 2)) × (∀ _ : σ, aux_sym_8728 w.D ST.h) ×
    (∀ α : σ, aux_sym_8728 w.D (ST.D α))

open AuxNs3631 AuxNs3893

theorem log_card_eq_zero_lem_4 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : expNnrealDef_4 L) (cS : ℕ) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g → ∀ (aux_sym_5829 : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → AuxNs38 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).AuxNs1162 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831) (p : aux_sym_360 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4, ?_⟩
  intro w sc g h_step_4520 aux_sym_5829 σ _ _ hcard S h_step_24276 hi h_step_43592 q _ hq h_step_7959 J p _hP s hs
  obtain ⟨⟨⟨he, h_step_37521⟩, hW⟩, h_step_8035⟩ := id h_step_4520
  have h_step_49311 : w.AuxNs1736 sc.ω ⌊sc.lo⌋₊ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4))⁻¹ := h_step_8035.2.1
  have h_step_49661 : w.aux_sym_9065 ^ 10 ≤ sc.T := h_step_8035.2.2
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have aux_sym_4620 : aux_sym_4585 (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) sc g sc.T := aux_sym_9833.AuxNs3631.aux_lem_15531 hW (by omega)
  have h_step_44292 : aux_sym_4585 (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) sc g sc.T := aux_sym_9833.AuxNs3631.aux_lem_15531 hW (by omega)
  have h_step_25591 : ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    aux_le_lem_298 (ch := ch + 2) hT hβ aux_sym_4620.2.2.2.2.1
  have aux_sym_7719 : sc.e ≤ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have h_step_5508 : (max sc.G ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    aux_le_lem_2627 (ch := ch + 2) hT hβ aux_sym_4620.2.2.2.2.1 sc.fld_1990 sc.aux_sym_1729 aux_sym_7719 (by linarith [sc.aux_sym_10381])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.fld_2271 (by linarith)).le.trans h.1
  have h_step_9443 : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (aux_le_lem_8446 hT) g.fld_2271.le)
  have h_step_21476 : w.AuxNs5751 ch sc g sc.T := AuxNs1686.AuxNs5751.aux_lem_21635 w h_step_8035 h1 (by omega)
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_2
  have aux_sym_6653 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := by linarith
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := by
    rcases le_total w.aux_sym_9065 1 with h | h
    · linarith
    · exact (le_self_pow₀ h (by norm_num : (10 : ℕ) ≠ 0)).trans h_step_49661
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_step_45000
  have h_step_29079 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (aux_le_lem_5068 hW (by omega)))
  have h_step_15453 : 1 ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := one_le_mul_of_one_le_of_one_le aux_sym_1538 h_step_29079
  have h_step_34827 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ h1
  have aux_sym_5010 : ∀ α, (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) ≤ q α := fun α => by
    have h_step_33835 : (Fintype.card w.D : ℝ) ≤ g.β * sc.T := h_step_53920.trans (le_mul_of_one_le_left (by linarith) hβ)
    calc (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3)
        = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (Fintype.card w.D : ℝ) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (g.β * sc.T) :=
        mul_le_mul_of_nonneg_left h_step_33835 (by positivity)
      _ = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4) := by ring
      _ ≤ q α := hq α
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have h_step_28299 : ∀ α, Real.log (q α) ≤ sc.T := fun α =>
    (le_mul_of_one_le_left (Real.log_nonneg (aux_sym_1386 α)) aux_sym_1538).trans (h_step_7959 α)
  obtain ⟨h, h_step_23650, h_step_269⟩ : ∃ h : ℕ, sc.T ^ 41 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 41 :=
    ⟨⌈sc.T ^ 41⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 41 by positivity)
      have := one_le_pow₀ (n := 41) h1
      linarith⟩
  have aux_sym_2965 := fun α => exp_le_of_log_lem_15 (ch := ch + 2) (cS := cS) (P := sc.T ^ 3) hT h_step_44292.2.2.1 h_step_15453 (aux_sym_5010 α)
    (h_step_28299 α) le_rfl h_step_37521 h_step_23650 h_step_269
  choose aux_sym_687 h_step_4302 h_step_3639 using aux_sym_2965
  have h_step_52855 : ∀ α {x : ℝ}, 0 < x → x ≤ q α → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T := fun α x hx hxq =>
    (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxq) aux_sym_6653).trans (h_step_7959 α)
  have h_step_23455 : ∀ α, (0 : ℝ) < h_step_4302 α := fun α => by have := (h_step_3639 α).2.1; exact_mod_cast this
  have h_step_33655 : ∀ α, (0 : ℝ) < ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) := fun α => by
    have h_step_48525 : (1 : ℝ) ≤ aux_sym_687 α := by exact_mod_cast (h_step_3639 α).1
    have h2' : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ (le_trans (one_le_pow₀ h1) h_step_23650)
    push_cast; nlinarith
  have h_step_52458 : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (h_step_4302 α) + (Fintype.card w.D : ℝ) * Real.log ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sum_le_of_card_lem_13 hT hcard _ _ (fun α => h_step_52855 α (h_step_23455 α) (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun α => h_step_52855 α (h_step_33655 α) (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have aux_sym_9220 : NeZero h := ⟨by
    have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) h_step_23650
    exact_mod_cast (show (h : ℝ) ≠ 0 by linarith)⟩
  have aux_sym_588 : ∀ α, NeZero (aux_sym_687 α) := fun α => ⟨by have := (h_step_3639 α).1; omega⟩
  have aux_sym_5743 : ∀ α, NeZero (h_step_4302 α) := fun α => ⟨by have := (h_step_3639 α).2.1; omega⟩
  have aux_sym_9025 : ∀ α, NeZero (aux_sym_687 α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (aux_sym_588 α).out (pow_ne_zero _ aux_sym_9220.out)⟩
  have hst : ∀ α (k : ℕ), AuxNs5949 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      g.AuxNs4445 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      ∀ m μ, nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≤ 1 :=
    fun α k => aux_le_lem_4223 sc.n g p.1.P (S α) (hi α) (h_step_24276 α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≠ 0 →
      1 < μ ∧ μ < sc.lo := by
    have h_step_6004 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ h_step_6004.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => ne_zero_of_exp_nnreal_lem (hst α k).2.1 hβ hW.2.1 hlo
  have h_step_290 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (h_step_4302 α : ℝ) := fun α =>
    (aux_le_lem_5142 aux_sym_1538 (by positivity) h_step_34827).trans (h_step_3639 α).2.2.2.2.2.2.2.2.2.1
  have h_step_4248 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) := fun α =>
    (aux_le_lem_5142 aux_sym_1538 (by positivity) h_step_34827).trans (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.1
  have h_step_38706 : ∀ α, w.AuxStruct96 sc.ω aux_sym_5829 (h_step_4302 α) sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w aux_sym_5829 sc g h_step_21476 _ (h_step_4302 α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (h_step_290 α)
      (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.1).some
  have h_step_12469 : ∀ α, w.AuxStruct96 sc.ω aux_sym_5829 (aux_sym_687 α * h ^ 2) sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w aux_sym_5829 sc g h_step_21476 _ (aux_sym_687 α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2 (h_step_4248 α)
      (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set aux_sym_4688 := auxDef_13194 sc g cS (ch + 2) hβ h_step_25591 with h_step_45983
  set aux_sym_9929 := auxDef_10954 sc g cS (ch + 2) hβ h_step_5508 with h_step_19931
  have aux_sym_7803 : sc.T ^ ch ≤ aux_sym_9929.G ∧ g.β * sc.T ^ ch ≤ aux_sym_9929.G := by
    have h_step_6004 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans h_step_6004
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) h_step_6004 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) h_step_6004 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have aux_sym_5187 : (sc.T ^ (3 * cS + 30))⁻¹ ≤ aux_sym_9929.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : aux_sym_9929.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have aux_sym_7472 : w.AuxStruct101 aux_sym_9929.ω := h_step_49311.2.1
  have aux_sym_10464 : sc.T ≤ aux_sym_9929.T := by show sc.T ≤ 2 * sc.T; linarith
  have h_step_6214 : ∀ α, ∃ aux_sym_2264 : w.AuxNs3805 aux_sym_9929 aux_sym_5829 (h_step_4302 α) (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0), aux_sym_2264.Y = (h_step_38706 α).Y :=
    fun α => eq_of_alg_hom_log_lem w aux_sym_9929 (h_step_38706 α) aux_sym_7803.1 aux_sym_7803.2 aux_sym_5187 hτ2 aux_sym_5187 aux_sym_7472 (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (by rw [mul_assoc]; exact (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((h_step_52855 α (h_step_23455 α) (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans aux_sym_10464)
  have h_step_21458 : ∀ α, ∃ aux_sym_1681 : w.AuxNs3805 aux_sym_9929 aux_sym_5829 (aux_sym_687 α * h ^ 2) (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1), aux_sym_1681.Y = (h_step_12469 α).Y :=
    fun α => eq_of_alg_hom_log_lem w aux_sym_9929 (h_step_12469 α) aux_sym_7803.1 aux_sym_7803.2 aux_sym_5187 hτ2 aux_sym_5187 aux_sym_7472 (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (by rw [mul_assoc]; exact (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((h_step_52855 α (h_step_33655 α) (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans aux_sym_10464)
  have h_step_36052 : ∀ α, ∃ J' : w.AuxNs3805 aux_sym_9929 aux_sym_5829 (q α) (S α).aux_sym_3831, J'.Y = (J α).Y := fun α =>
    (J α).aux_decl_337 w rfl rfl rfl rfl aux_sym_10464
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (by rw [mul_assoc]; exact (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  choose aux_sym_2264 h_step_9838 using h_step_6214
  choose aux_sym_1681 h_step_7598 using h_step_21458
  choose aux_sym_2506 h_step_34934 using h_step_36052
  refine ⟨{
    sc' := aux_sym_4688
    aux_sym_5316 := aux_sym_9929
    aux_sym_8970 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    aux_sym_9102 := ?_
    fld_1516 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    e'' := rfl
    τ'' := ?_
    G'' := ⟨le_max_left _ _, le_max_right _ _⟩
    h := h
    D := aux_sym_687
    aux_sym_2186 := h_step_4302
    aux_sym_9220 := aux_sym_9220
    aux_sym_588 := aux_sym_588
    aux_sym_5743 := aux_sym_5743
    aux_sym_9025 := aux_sym_9025
    fld_2143 := h_step_23650
    h_le := h_step_269
    fld_2897 := fun α => (h_step_3639 α).2.2.1
    fld_2672 := fun α => (h_step_3639 α).2.2.2.1
    fld_813 := fun α => (h_step_3639 α).2.2.2.2.1
    log_fld_22 := fun α => log_le_lem_476 hW (by omega) (hq α)
    fld_2319 := fun α => by
      have := (h_step_3639 α).2.2.2.2.2.1
      rw [mul_assoc] at this
      show sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ _
      exact (le_mul_of_one_le_left (mul_nonneg (by linarith) (pow_nonneg (mul_nonneg (by linarith)
        (by positivity)) _)) aux_sym_1538).trans this
    fld_911 := fun α => (h_step_3639 α).2.2.2.2.2.2.1
    fld_524 := fun α => (h_step_3639 α).2.2.2.2.2.2.2.1
    log_sum_fld := h_step_52458
    aux_sym_9387 := fun α => by rw [mul_assoc]; exact (h_step_3639 α).2.2.2.2.2.2.2.2.1
    aux_sym_2264 := aux_sym_2264
    aux_sym_1681 := aux_sym_1681
    fld_2934 := ?_
    aux_sym_2506 := aux_sym_2506
    aux_sym_6057 := h_step_34934 }⟩
  · refine ⟨⟨⟨?_, ?_⟩, aux_lem_33252 hW (by omega)⟩, aux_lem_33252 hW (by omega), ?_, h_step_49661.trans (aux_le_lem_8446 hT)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
    · show w.AuxNs1736 sc.ω ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ cS)⁻¹
      refine AuxNs1686.AuxNs1736.mono w ?_ h_step_49311
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim h_step_4302 (fun α => aux_sym_687 α * h ^ 2)
    let aux_sym_1895 : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) aux_sym_5743 aux_sym_9025 k
    let aux_sym_733 : ∀ k, w.AuxStruct96 aux_sym_4688.ω aux_sym_5829 (qq k) aux_sym_4688.n (aux_sym_1895 k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.AuxStruct96 aux_sym_4688.ω aux_sym_5829 (qq k) aux_sym_4688.n (aux_sym_1895 k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) h_step_38706 h_step_12469 k
    let aux_sym_604 : ∀ k, aux_sym_1797 → aux_sym_8728 w.D (qq k) := fun k => Sum.rec (motive := fun k => aux_sym_1797 → aux_sym_8728 w.D (qq k)) U' Y' k
    have h_step_27764 : ∀ k, AuxNs2909 (aux_sym_604 k) := fun k => Sum.rec (motive := fun k => AuxNs2909 (aux_sym_604 k)) hU' hY' k
    let cc : σ ⊕ σ → ℝ≥0 := Sum.elim (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
      (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
    have h_step_5902 : 0 < g.β * sc.T ^ 3 := by positivity
    have hcc : ∀ k, cc k ≤ 1 := by
      intro k
      have : ∀ α, (s α / (g.β * sc.T ^ 3)).toNNReal ≤ 1 := fun α => by
        rw [Real.toNNReal_le_one]; exact (div_le_one h_step_5902).2 (h_step_9443 α)
      cases k <;> exact this _
    have hN : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ + 1 := by rw [Fintype.card_sum]; omega
    have h_step_37502 := log_le_lem_448 (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ aux_sym_4620.2.2.2.2.1 (by omega)
      (by push_cast; linarith) aux_sym_6653 h_step_53920 h_step_35407 h_step_45000
    have key := AuxNs1686.finset_of_alg_hom_log_lem w aux_sym_4688 (β := aux_sym_5829) aux_sym_733
      (fun k => Sum.rec (motive := fun k => AuxNs5949 sc.n (aux_sym_1895 k)) (fun α => (hst α 0).1) (fun α => (hst α 1).1) k)
      aux_sym_604 h_step_27764 cc hcc hN (by omega) (one_le_pow₀ (by linarith)) (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) aux_sym_7472 h_step_37502.1 le_rfl h_step_37502.2.1 h_step_37502.2.2.1 h_step_37502.2.2.2.1 h_step_37502.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * aux_sym_4688.T) 0)
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * aux_sym_4688.T) 1)) =
        (fun k m μ => cc k * aux_sym_1895 k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (aux_eq_lem_13342 g _ _ _ (hs0 α) h_step_5902 0 m μ).symm
      | inr α => exact (aux_eq_lem_13342 g _ _ _ (hs0 α) h_step_5902 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => w.algHomDef_175 1 (U' α)) (fun α => w.algHomDef_175 1 (Y' α))) =
        (fun k => w.algHomDef_175 1 (aux_sym_604 k)) := by
      funext k; cases k <;> rfl
    have aux_sym_7858 : (fun k : σ ⊕ σ => k.elim (fun α => (s α / (g.β * aux_sym_4688.T)).toNNReal • (aux_sym_2264 α).Y (U' α))
        (fun α => (s α / (g.β * aux_sym_4688.T)).toNNReal • (aux_sym_1681 α).Y (Y' α))) = (fun k => cc k • (aux_sym_733 k).Y (aux_sym_604 k)) := by
      funext k
      cases k with
      | inl α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (aux_sym_2264 α).Y (U' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (h_step_38706 α).Y (U' α)
        rw [h_step_9838]
      | inr α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (aux_sym_1681 α).Y (Y' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (h_step_12469 α).Y (Y' α)
        rw [h_step_7598]
    rw [e1, e2, aux_sym_7858]
    exact key

end aux_sym_9833.Field.AuxNs305
