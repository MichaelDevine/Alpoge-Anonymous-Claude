import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical

namespace AuxNs4436

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]

theorem aux_lem_16432 (f : K) (h : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) → f ∈ V) :
    IsIntegral Ω f := by
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap Ω K) ⊆ V.toSubring},
      V.1.toSubring) := Subring.mem_iInf.2 fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  rw [iInf_valuationSubring_superset] at hmem
  have e : Subring.closure (Set.range (algebraMap Ω K)) = (algebraMap Ω K).range := by
    rw [← RingHom.coe_range]; exact Subring.closure_eq _
  have hI : IsIntegral (Subring.closure (Set.range (algebraMap Ω K))) f := hmem
  rw [e] at hI
  let φ : Ω ≃+* (algebraMap Ω K).range := RingEquiv.ofBijective (algebraMap Ω K).rangeRestrict
    ⟨fun a b hab => (algebraMap Ω K).injective (congrArg Subtype.val hab),
      (algebraMap Ω K).rangeRestrict_surjective⟩
  exact (RingEquiv.isIntegral_iff φ (by ext a; rfl) f).2 hI

theorem aux_mem_lem_1893 {W : Type} [AddCommGroup W] [Module K W] {V : ValuationSubring K} {u : K} (hu : u ≠ 0)
    {ι : Type} (g : ι → W) (S : Set ι) {y : W} (hy : y ∈ Submodule.span V ((fun f => u • g f) '' S)) :
    u⁻¹ • y ∈ Submodule.span V (g '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    rw [inv_smul_smul₀ hu]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a z _ hz =>
    rw [smul_comm]
    exact Submodule.smul_mem _ a hz

def submoduleDef_123 {ρ : ℕ} (V : ValuationSubring K) (u σ : K) (w' : Fin ρ → K) : Submodule V (aux_sym_5458 K ρ) where
  carrier := {z | z.2 / σ ∈ V ∧ ∀ j, (z.1 j - z.2 / σ * w' j) / u ∈ V}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa [add_div] using add_mem ha hb, fun j => ?_⟩
    have : ((a + b).1 j - (a + b).2 / σ * w' j) / u =
        (a.1 j - a.2 / σ * w' j) / u + (b.1 j - b.2 / σ * w' j) / u := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    rw [this]; exact add_mem (ha' j) (hb' j)
  zero_mem' := by simp
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    refine ⟨?_, fun j => ?_⟩
    · have : (c • z).2 / σ = (c : K) * (z.2 / σ) := by
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h2, mul_div_assoc]
      rw [this]; exact mul_mem c.2 hz
    · have : ((c • z).1 j - (c • z).2 / σ * w' j) / u = (c : K) * ((z.1 j - z.2 / σ * w' j) / u) := by
        have h1 : (c • z).1 j = (c : K) * z.1 j := rfl
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h1, h2]; ring
      rw [this]; exact mul_mem c.2 (hz' j)

end AuxNs4436

open AuxNs4436 in
theorem aux_sym_6911 : auxDef_5377 := by
  intro aux_sym_6199 aux_sym_3262 aux_sym_8265 nb L Ω K _ _ _ _ _ t x hL h_step_54887 A A' hD r κ ν P G D aux_sym_9593 aux_sym_4950 hS
  have := h_step_54887.closed
  intro w hw m hm s hs H
  by_cases hρ : aux_sym_7793 κ w = 0
  ·
    have aux_sym_5848 : w.2 = 0 := (Prod.ext_iff.1 hρ).2
    obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := by
      by_contra! h
      exact hw (Prod.ext (funext h) aux_sym_5848)
    obtain ⟨b, hb⟩ := aux_exists_lem_222 aux_sym_6199 hL hS.flat
    have key : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) →
        s * w.1 j ^ m ∈ V ∧ s * w.1 j ^ m * x ∈ V := by
      intro V h_step_27684
      have hH : AuxNs1608 b.1 V := fun a _ => h_step_27684 a
      obtain ⟨c, u, hc, hu, hwl, h1, -, h3⟩ := H V (aux_lem_7139 hH)
      obtain ⟨u', θ, x', hu', hθ, hx', -, p, -, ⟨c', p₀, -, rfl⟩, w', h_step_26873⟩ := hS.shape b V hH
      obtain ⟨-, hgen, -⟩ := aux_sym_8265 K V
      have hu0 := (hgen D u hu).1
      have h_step_19278 := (hgen D u' hu').1
      have h_step_54337 := (hgen aux_sym_9593 θ hθ).1
      have h_step_13186 := (hgen (-aux_sym_4950) x' hx').1
      have hvx : V.valuation x' = 1 := by
        have h := (hgen aux_sym_4950 1 (hb V hH)).2.1
        simpa using ((hgen (-aux_sym_4950) _ h).2.2.1 x').1 hx'
      have h_step_48036 : x'⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hvx, inv_one]
      have hσ : u' * θ * x' ≠ 0 := mul_ne_zero (mul_ne_zero h_step_19278 h_step_54337) h_step_13186
      have hle : aux_sym_5846 G V ≤ submoduleDef_123 V u' (u' * θ * x') w' := by
        unfold aux_sym_5846
        rw [h_step_26873, Submodule.span_le]
        rintro z (⟨e, -, rfl⟩ | hz)
        · refine ⟨by simp [up], fun i => ?_⟩
          simpa [up, h_step_19278] using h_step_27684 (e i)
        · rcases hz with rfl | rfl
          · refine ⟨by simp [up], fun i => ?_⟩
            have : (((u' / x') • up K (c' • p₀)).1 i - ((u' / x') • up K (c' • p₀)).2 / (u' * θ * x') * w' i) / u' =
                algebraMap Ω K ((c' • p₀) i) * x'⁻¹ := by
              simp only [up, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_div,
                zero_mul, sub_zero]
              field_simp
            rw [this]; exact mul_mem (h_step_27684 _) h_step_48036
          · exact ⟨by simp [div_self hσ], fun i => by simp [div_self hσ]⟩
      have hz := hle hwl
      have hwc : w.1 j / c ∈ V := by
        have h4 := hz.2 j
        have e1 : ((u / c) • w).1 j - ((u / c) • w).2 / (u' * θ * x') * w' j = u / c * w.1 j := by
          simp [aux_sym_5848]
        rw [e1] at h4
        have h5 : u' / u ∈ V := by
          rw [← aux_lem_474 V hu0, ((hgen D u hu).2.2.1 u').1 hu']
        have : w.1 j / c = u / c * w.1 j / u' * (u' / u) := by field_simp
        rw [this]; exact mul_mem h4 h5
      have e2 : s * w.1 j ^ m = s * c ^ m * (w.1 j / c) ^ m := by rw [div_pow]; field_simp
      refine ⟨?_, ?_⟩
      · rw [e2]; exact mul_mem h1 (pow_mem hwc m)
      · rw [e2, mul_right_comm]; exact mul_mem h3 (pow_mem hwc m)
    have hf : s * w.1 j ^ m ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hj)
    have aux_sym_7635 := aux_lem_16432 (Ω := Ω) _ fun V hV => (key V hV).1
    have aux_sym_4725 := aux_lem_16432 (Ω := Ω) _ fun V hV => (key V hV).2
    have : x = s * w.1 j ^ m * x * (s * w.1 j ^ m)⁻¹ := by field_simp
    exact h_step_54887.trans (this ▸ (aux_sym_4725.mul aux_sym_7635.inv).isAlgebraic)
  ·
    obtain ⟨Ψ, hΨ⟩ := hS.log
    refine nb L Ω K t x hL h_step_54887 A A' hD Ψ (aux_sym_7793 κ w) m s hρ hm hs fun V hV => ?_
    obtain ⟨c, u, hc, hu, hwl, h1, h2, h3⟩ := H V hV
    have hu0 := ((aux_sym_8265 K V).2.1 D u hu).1
    refine ⟨c, hc, ?_, h1, h2, h3⟩
    have h_step_6662 : ∀ z ∈ aux_sym_5846 G V, aux_sym_7793 κ z ∈ Submodule.span V ((fun f => u • aux_decl_102 A A' f) '' (Ψ : Set K)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem g hg => exact hΨ V hV u hu g hg
      | zero =>
        have : aux_sym_7793 κ (0 : aux_sym_5458 K (r + 1)) = 0 := by rw [← aux_eq_lem_9958, map_zero]
        rw [this]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [← aux_eq_lem_9958, map_add, aux_eq_lem_9958, aux_eq_lem_9958]; exact add_mem ha hb
      | smul a z _ hz =>
        have : aux_sym_7793 κ (a • z) = (a : K) • aux_sym_7793 κ z := by
          rw [← aux_eq_lem_9958, ← aux_eq_lem_9958]; exact (linearMapFinsetDef_5 κ).map_smul (a : K) z
        rw [this]; exact Submodule.smul_mem _ a hz
    have h := aux_mem_lem_1893 hu0 (aux_decl_102 A A') (Ψ : Set K) (h_step_6662 _ hwl)
    have e : u⁻¹ • aux_sym_7793 κ ((u / c) • w) = c⁻¹ • aux_sym_7793 κ w := by
      rw [← aux_eq_lem_9958, map_smul, aux_eq_lem_9958, smul_smul]
      congr 1; field_simp
    rwa [e] at h

end aux_sym_5167.AuxNs6225.AuxNs18
