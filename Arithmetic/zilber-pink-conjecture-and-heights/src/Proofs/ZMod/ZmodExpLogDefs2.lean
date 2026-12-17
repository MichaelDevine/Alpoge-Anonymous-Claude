module

public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Measure.MeasureExpNnreal6
public import Proofs.ZMod.ZmodNnrealFinsetEqZero2
public import Proofs.Metric.ZmodDistLogEq10
public import Proofs.Metric.ZmodDistNnreal13
public import Proofs.General.ExpLogNnrealLe19
public import Proofs.Finset.ExpLogNnrealLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

structure AuxNs4477 (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : σ → AuxNs38 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)] (J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831)
    (P : Nat.Primes) (s : σ → ℝ) (cS : ℕ) where
  sc' : AuxStruct286
  aux_sym_5316 : AuxStruct286
  aux_sym_8970 : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  aux_sym_9102 : AuxNs1240 cS sc' g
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
  fld_2143 : sc.T ^ 40 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 40
  fld_2897 : ∀ α, (aux_sym_2186 α : ℝ) * sc.T ^ 40 ≤ q α
  fld_2672 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 262)
  fld_813 : ∀ α, (P : ℝ) * h * D α * sc.T ^ 41 ≤ q α
  log_fld_22 : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  fld_2319 : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  fld_911 : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ aux_sym_2186 α
  fld_524 : ∀ α, 4 * (P : ℝ) * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * aux_sym_2186 α
  log_sum_fld : ∑ α, (Real.log (aux_sym_2186 α) + Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  aux_sym_9387 : ∀ α, 4 * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  aux_sym_2264 : ∀ α, @AuxNs1686.AuxNs3805 w aux_sym_5316 (aux_sym_2186 α) (aux_sym_5743 α) (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0)
  aux_sym_1681 : ∀ α, @AuxNs1686.AuxNs3805 w aux_sym_5316 (D α * h ^ 2) (aux_sym_9025 α)
    (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1)
  fld_2934 : ∀ (U' : ∀ α, aux_sym_1797 → ZMod (aux_sym_2186 α)) (Y' : ∀ α, aux_sym_1797 → ZMod (D α * h ^ 2)),
    (∀ α, @AuxNs2909 _ (@ZMod.fintype _ (aux_sym_5743 α)) (U' α)) →
    (∀ α, @AuxNs2909 _ (@ZMod.fintype _ (aux_sym_9025 α)) (Y' α)) →
    w.AuxNs6522 sc' (fun k : σ ⊕ σ => k.elim
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc'.T) 0)
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => aux_sym_1850 (U' α)) (fun α => aux_sym_1850 (Y' α)))
      (aux_sym_4518 Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (aux_sym_2264 α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (aux_sym_1681 α).Y (Y' α)))
  aux_sym_2506 : ∀ α, w.AuxNs3805 aux_sym_5316 (q α) (S α).aux_sym_3831
  aux_sym_6057 : ∀ α, (aux_sym_2506 α).Y = (J α).Y

attribute [instance] AuxNs4477.aux_sym_9220 AuxNs4477.aux_sym_588 AuxNs4477.aux_sym_5743 AuxNs4477.aux_sym_9025

abbrev AuxNs4477.AuxNs4832 {w : AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {σ : Type} [Fintype σ] [DecidableEq σ]
    {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831}
    {P : Nat.Primes} {s : σ → ℝ} {cS : ℕ} (ST : AuxNs4477 w sc g S hi q J P s cS) : Type :=
  (∀ α : σ, ZMod (ST.aux_sym_2186 α)) × (∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h) × (∀ α : σ, ZMod (ST.D α))


open AuxNs3631

private theorem eq_of_log_nnreal_lem (w : AuxNs1686) (sc : AuxStruct286) {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.AuxStruct96 sc.ω q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G) (he : e ≤ sc.e) (hτ : sc.τ ≤ τ)
    (hε : ε ≤ sc.e) (hs : AuxNs5949 sc.n a) (hl : ∀ m μ, a m μ ≤ 1)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (h_step_24901 : 10 * sc.Y ^ sc.n ≤ sc.τ * q)
    (aux_sym_5417 : Real.log q ≤ sc.T) : ∃ J : w.AuxNs3805 sc q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hs, hl, hsupp, h_step_24901, aux_sym_5417⟩, h⟩

private def auxDef_10161 (sc : AuxStruct286) (g : aux_sym_6503) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46.trans (aux_le_lem_8446 sc.aux_sym_5686)
  aux_sym_5686 := (sc.aux_sym_5686).trans (aux_le_lem_8446 sc.aux_sym_5686)
  aux_sym_10381 := by
    have := (aux_le_lem_571 sc.aux_sym_5686 hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  aux_sym_1729 := inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) _)
  aux_sym_2272 := aux_le_lem_3221 sc.aux_sym_5686 cS
  aux_sym_3445 := inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) _)
  fld_2523 := aux_le_lem_5998 sc.aux_sym_5686 cS
  fld_1990 := hΛ

private def auxDef_8575 (sc : AuxStruct286) (g : aux_sym_6503) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46.trans (by linarith [sc.aux_sym_5686])
  aux_sym_5686 := by linarith [sc.aux_sym_5686]
  aux_sym_10381 := by
    have := (aux_le_lem_571 sc.aux_sym_5686 hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  aux_sym_1729 := inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) _)
  aux_sym_2272 := (aux_le_lem_8004 sc.aux_sym_5686 cS).1
  aux_sym_3445 := lt_min sc.aux_sym_3445 (inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) _))
  fld_2523 := (min_le_right _ _).trans (aux_le_lem_8004 sc.aux_sym_5686 cS).2
  fld_1990 := hΛ




theorem log_card_eq_zero_lem_4 (hH : expNnrealDef_4) (cS : ℕ) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → AuxNs38 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).AuxNs1162 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831) (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (AuxNs4477 w sc g S hi q J P s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000, ?_⟩
  intro w sc g h_step_4520 σ _ _ hcard S h_step_24276 hi h_step_43592 q _ hq h_step_7959 J P hP s hs
  obtain ⟨⟨he, h_step_37521⟩, hW⟩ := h_step_4520
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have h_step_25591 : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ := aux_le_lem_298 hT hβ hW.2.2.2.2.1
  have h_step_5508 : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    aux_le_lem_2627 hT hβ hW.2.2.2.2.1 sc.fld_1990 sc.aux_sym_1729 he (by linarith [sc.aux_sym_10381])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.fld_2271 (by linarith)).le.trans h.1
  have h_step_9443 : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (aux_le_lem_8446 hT) g.fld_2271.le)
  have h_step_21476 : aux_sym_4585 ch sc g sc.T := aux_lem_15531 hW (by omega)
  obtain ⟨h, h_step_23650, h_step_269⟩ : ∃ h : ℕ, sc.T ^ 40 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 40 :=
    ⟨⌈sc.T ^ 40⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 40 by positivity)
      have := one_le_pow₀ (n := 40) h1
      linarith⟩
  obtain ⟨aux_sym_687, h_step_4302, h_step_3639⟩ : ∃ aux_sym_687 h_step_4302 : σ → ℕ, ∀ α, 1 ≤ aux_sym_687 α ∧ 1 ≤ h_step_4302 α ∧
      (h_step_4302 α : ℝ) * sc.T ^ 40 ≤ q α ∧ (q α : ℝ) ≤ 2 * aux_sym_687 α * sc.T ^ (12 * cS + 262) ∧
      (P : ℝ) * h * aux_sym_687 α * sc.T ^ 41 ≤ q α ∧ sc.n * g.K * g.η ≤ Real.log (q α) ∧
      sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) ∧
      ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) * (sc.T ^ 3) ^ cS ≤ h_step_4302 α ∧
      4 * (P : ℝ) * ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_step_4302 α ∧
      4 * sc.Y ^ sc.n ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (h_step_4302 α : ℝ) ∧ (h_step_4302 α : ℝ) ≤ Real.exp sc.T ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) ∧
      ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) ≤ Real.exp sc.T ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * h_step_4302 α ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * q α ∧
      Real.log (h_step_4302 α) ≤ sc.T ∧ Real.log ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ) ≤ sc.T := by
    have h_step_29079 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (aux_le_lem_5068 hW (by omega)))
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have aux_sym_2965 := fun α => exp_log_le_lem_30 (ch := ch) (cS := cS) hT hW.2.2.1 h_step_29079 (hq α) (h_step_7959 α) hP1 hP h_step_37521 h_step_23650 h_step_269
    choose aux_sym_687 h_step_4302 h_step_3639 using aux_sym_2965
    refine ⟨aux_sym_687, h_step_4302, fun α => ?_⟩
    obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_5108⟩ := h_step_3639 α
    exact ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, log_le_lem_476 hW (by omega) (hq α), aux_sym_5108⟩
  have h_step_52458 : ∑ α, (Real.log (h_step_4302 α) + Real.log ((aux_sym_687 α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sum_le_of_card_lem_13 hT hcard _ _ (fun α => (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun α => (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have aux_sym_9220 : NeZero h := ⟨by have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) h_step_23650; exact_mod_cast (show (h:ℝ) ≠ 0 by linarith)⟩
  have aux_sym_588 : ∀ α, NeZero (aux_sym_687 α) := fun α => ⟨by have := (h_step_3639 α).1; omega⟩
  have aux_sym_5743 : ∀ α, NeZero (h_step_4302 α) := fun α => ⟨by have := (h_step_3639 α).2.1; omega⟩
  have aux_sym_9025 : ∀ α, NeZero (aux_sym_687 α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (aux_sym_588 α).out (pow_ne_zero _ aux_sym_9220.out)⟩
  have hst : ∀ α (k : ℕ), AuxNs5949 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k) ∧
      g.AuxNs4445 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k) ∧
      ∀ m μ, nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k m μ ≤ 1 :=
    fun α k => aux_le_lem_4223 sc.n g P (S α) (hi α) (h_step_24276 α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    have h_step_6004 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ h_step_6004.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => ne_zero_of_exp_nnreal_lem (hst α k).2.1 hβ hW.2.1 hlo
  have h_step_38706 : ∀ α, w.AuxStruct96 sc.ω (h_step_4302 α) sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g h_step_21476 _ (h_step_4302 α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.1
      (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.1).some
  have h_step_12469 : ∀ α, w.AuxStruct96 sc.ω (aux_sym_687 α * h ^ 2) sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g h_step_21476 _ (aux_sym_687 α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2
      (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.1 (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set aux_sym_4688 := auxDef_10161 sc g cS ch hβ h_step_25591 with h_step_45983
  set aux_sym_9929 := auxDef_8575 sc g cS ch hβ h_step_5508 with h_step_19931
  have aux_sym_7803 : sc.T ^ ch ≤ aux_sym_9929.G ∧ g.β * sc.T ^ ch ≤ aux_sym_9929.G := by
    have h_step_6004 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans h_step_6004
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) h_step_6004 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * ch + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) h_step_6004 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have aux_sym_5187 : (sc.T ^ (3 * cS + 30))⁻¹ ≤ aux_sym_9929.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : aux_sym_9929.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have h_step_6214 : ∀ α, ∃ aux_sym_2264 : w.AuxNs3805 aux_sym_9929 (h_step_4302 α) (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0), aux_sym_2264.Y = (h_step_38706 α).Y :=
    fun α => eq_of_log_nnreal_lem w aux_sym_9929 (h_step_38706 α) aux_sym_7803.1 aux_sym_7803.2 aux_sym_5187 hτ2 aux_sym_5187 (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have h_step_21458 : ∀ α, ∃ aux_sym_1681 : w.AuxNs3805 aux_sym_9929 (aux_sym_687 α * h ^ 2) (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1),
      aux_sym_1681.Y = (h_step_12469 α).Y :=
    fun α => eq_of_log_nnreal_lem w aux_sym_9929 (h_step_12469 α) aux_sym_7803.1 aux_sym_7803.2 aux_sym_5187 hτ2 aux_sym_5187 (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have h_step_36052 : ∀ α, ∃ J' : w.AuxNs3805 aux_sym_9929 (q α) (S α).aux_sym_3831, J'.Y = (J α).Y := fun α =>
    (J α).aux_decl_337 w rfl rfl rfl rfl (by show sc.T ≤ 2 * sc.T; linarith)
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (h_step_3639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
    log_fld_22 := fun α => (h_step_3639 α).2.2.2.2.2.1
    fld_2319 := fun α => (h_step_3639 α).2.2.2.2.2.2.1
    fld_911 := fun α => (h_step_3639 α).2.2.2.2.2.2.2.1
    fld_524 := fun α => (h_step_3639 α).2.2.2.2.2.2.2.2.1
    log_sum_fld := h_step_52458
    aux_sym_9387 := fun α => (h_step_3639 α).2.2.2.2.2.2.2.2.2.1
    aux_sym_2264 := aux_sym_2264
    aux_sym_1681 := aux_sym_1681
    fld_2934 := ?_
    aux_sym_2506 := aux_sym_2506
    aux_sym_6057 := h_step_34934 }⟩
  · refine ⟨⟨?_, ?_⟩, aux_lem_33252 hW (by omega)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim h_step_4302 (fun α => aux_sym_687 α * h ^ 2)
    let aux_sym_1895 : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0)
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) aux_sym_5743 aux_sym_9025 k
    let aux_sym_733 : ∀ k, w.AuxStruct96 aux_sym_4688.ω (qq k) aux_sym_4688.n (aux_sym_1895 k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.AuxStruct96 aux_sym_4688.ω (qq k) aux_sym_4688.n (aux_sym_1895 k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) h_step_38706 h_step_12469 k
    let aux_sym_604 : ∀ k, aux_sym_1797 → ZMod (qq k) := fun k => Sum.rec (motive := fun k => aux_sym_1797 → ZMod (qq k)) U' Y' k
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
    have h_step_37502 := log_le_lem_753 (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ hW.2.2.2.2.1 (by omega)
      (by push_cast; linarith)
    have key := w.finset_of_log_nnreal_lem aux_sym_4688 aux_sym_733 (fun k => Sum.rec (motive := fun k => AuxNs5949 sc.n (aux_sym_1895 k))
      (fun α => (hst α 0).1) (fun α => (hst α 1).1) k) aux_sym_604 h_step_27764 cc hcc hN (by omega) (one_le_pow₀ (by linarith))
      (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) h_step_37502.1 le_rfl h_step_37502.2.1 h_step_37502.2.2.1 h_step_37502.2.2.2.1 h_step_37502.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * aux_sym_4688.T) 0)
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * aux_sym_4688.T) 1)) = (fun k m μ => cc k * aux_sym_1895 k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (aux_eq_lem_13342 g _ _ _ (hs0 α) h_step_5902 0 m μ).symm
      | inr α => exact (aux_eq_lem_13342 g _ _ _ (hs0 α) h_step_5902 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => aux_sym_1850 (U' α)) (fun α => aux_sym_1850 (Y' α))) = (fun k => aux_sym_1850 (aux_sym_604 k)) := by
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

end aux_sym_9833
