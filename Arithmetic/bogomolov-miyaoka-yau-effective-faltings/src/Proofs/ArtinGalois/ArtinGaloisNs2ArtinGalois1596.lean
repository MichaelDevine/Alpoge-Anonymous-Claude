import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical

namespace ArtinGaloisNs2064

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]

theorem artin_galois_prop_lem_1596 (f : K) (h : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) → f ∈ V) :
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

theorem artin_galois_mem_of_coeff_lem_10 {W : Type} [AddCommGroup W] [Module K W] {V : ValuationSubring K} {u : K} (hu : u ≠ 0)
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

def submoduleDef_276 {ρ : ℕ} (V : ValuationSubring K) (u σ : K) (w' : Fin ρ → K) : Submodule V (IsMultiplicativeSpectrumPoint K ρ) where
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

end ArtinGaloisNs2064

open ArtinGaloisNs2064 in
theorem artin_galois_eq_lem_6486 : IsMatrixLinearEqPred714 := by
  intro matrix_linear_eq_lem_7804 abs_exists_lem_148 convexMeasureDef_662 nb L Ω K _ _ _ _ _ t x hL h_step_hyp_61992 A A' hD r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 hS
  have := h_step_hyp_61992.closed
  intro w hw m hm s hs H
  by_cases hρ : rho κ w = 0
  ·
    have core_arithmetic_exists_lem_718 : w.2 = 0 := (Prod.ext_iff.1 hρ).2
    obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := by
      by_contra! h
      exact hw (Prod.ext (funext h) core_arithmetic_exists_lem_718)
    obtain ⟨b, hb⟩ := artin_galois_exists_lem_386 matrix_linear_eq_lem_7804 hL hS.flat
    have key : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) →
        s * w.1 j ^ m ∈ V ∧ s * w.1 j ^ m * x ∈ V := by
      intro V h_step_hyp_31388
      have hH : MatrixLinearNs622 b.1 V := fun a _ => h_step_hyp_31388 a
      obtain ⟨c, u, hc, hu, hwl, h1, -, h3⟩ := H V (artin_galois_eq_lem_2210 hH)
      obtain ⟨u', θ, x', hu', hθ, hx', -, p, -, ⟨c', p₀, -, rfl⟩, w', h_mem_hyp_2074⟩ := hS.shape b V hH
      obtain ⟨-, hgen, -⟩ := convexMeasureDef_662 K V
      have hu0 := (hgen D u hu).1
      have h_ne_zero_hyp_660 := (hgen D u' hu').1
      have h_ne_zero_hyp_2022 := (hgen PolynomialRingsNs2010 θ hθ).1
      have h_log_height_le_hyp_4 := (hgen (-PolynomialRingsNs1076) x' hx').1
      have hvx : V.valuation x' = 1 := by
        have h := (hgen PolynomialRingsNs1076 1 (hb V hH)).2.1
        simpa using ((hgen (-PolynomialRingsNs1076) _ h).2.2.1 x').1 hx'
      have h_step_hyp_54252 : x'⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hvx, inv_one]
      have hσ : u' * θ * x' ≠ 0 := mul_ne_zero (mul_ne_zero h_ne_zero_hyp_660 h_ne_zero_hyp_2022) h_log_height_le_hyp_4
      have hle : polynomial_rings_ne_zero_of_matrix_abs_lem G V ≤ submoduleDef_276 V u' (u' * θ * x') w' := by
        unfold polynomial_rings_ne_zero_of_matrix_abs_lem
        rw [h_mem_hyp_2074, Submodule.span_le]
        rintro z (⟨e, -, rfl⟩ | hz)
        · refine ⟨by simp [up], fun i => ?_⟩
          simpa [up, h_ne_zero_hyp_660] using h_step_hyp_31388 (e i)
        · rcases hz with rfl | rfl
          · refine ⟨by simp [up], fun i => ?_⟩
            have : (((u' / x') • up K (c' • p₀)).1 i - ((u' / x') • up K (c' • p₀)).2 / (u' * θ * x') * w' i) / u' =
                algebraMap Ω K ((c' • p₀) i) * x'⁻¹ := by
              simp only [up, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_div,
                zero_mul, sub_zero]
              field_simp
            rw [this]; exact mul_mem (h_step_hyp_31388 _) h_step_hyp_54252
          · exact ⟨by simp [div_self hσ], fun i => by simp [div_self hσ]⟩
      have hz := hle hwl
      have hwc : w.1 j / c ∈ V := by
        have h4 := hz.2 j
        have e1 : ((u / c) • w).1 j - ((u / c) • w).2 / (u' * θ * x') * w' j = u / c * w.1 j := by
          simp [core_arithmetic_exists_lem_718]
        rw [e1] at h4
        have h5 : u' / u ∈ V := by
          rw [← val_le_lem_4 V hu0, ((hgen D u hu).2.2.1 u').1 hu']
        have : w.1 j / c = u / c * w.1 j / u' * (u' / u) := by field_simp
        rw [this]; exact mul_mem h4 h5
      have e2 : s * w.1 j ^ m = s * c ^ m * (w.1 j / c) ^ m := by rw [div_pow]; field_simp
      refine ⟨?_, ?_⟩
      · rw [e2]; exact mul_mem h1 (pow_mem hwc m)
      · rw [e2, mul_right_comm]; exact mul_mem h3 (pow_mem hwc m)
    have hf : s * w.1 j ^ m ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hj)
    have core_arithmetic_le_lem_4728 := artin_galois_prop_lem_1596 (Ω := Ω) _ fun V hV => (key V hV).1
    have core_arithmetic_le_lem_2850 := artin_galois_prop_lem_1596 (Ω := Ω) _ fun V hV => (key V hV).2
    have : x = s * w.1 j ^ m * x * (s * w.1 j ^ m)⁻¹ := by field_simp
    exact h_step_hyp_61992.trans (this ▸ (core_arithmetic_le_lem_2850.mul core_arithmetic_le_lem_4728.inv).isAlgebraic)
  ·
    obtain ⟨Ψ, hΨ⟩ := hS.log
    refine nb L Ω K t x hL h_step_hyp_61992 A A' hD Ψ (rho κ w) m s hρ hm hs fun V hV => ?_
    obtain ⟨c, u, hc, hu, hwl, h1, h2, h3⟩ := H V hV
    have hu0 := ((convexMeasureDef_662 K V).2.1 D u hu).1
    refine ⟨c, hc, ?_, h1, h2, h3⟩
    have h_step_hyp_7594 : ∀ z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V, rho κ z ∈ Submodule.span V ((fun f => u • matrixDef_2 A A' f) '' (Ψ : Set K)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem g hg => exact hΨ V hV u hu g hg
      | zero =>
        have : rho κ (0 : IsMultiplicativeSpectrumPoint K (r + 1)) = 0 := by rw [← artin_galois_eq_lem_6238, map_zero]
        rw [this]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [← artin_galois_eq_lem_6238, map_add, artin_galois_eq_lem_6238, artin_galois_eq_lem_6238]; exact add_mem ha hb
      | smul a z _ hz =>
        have : rho κ (a • z) = (a : K) • rho κ z := by
          rw [← artin_galois_eq_lem_6238, ← artin_galois_eq_lem_6238]; exact (artinGaloisDef_1212 κ).map_smul (a : K) z
        rw [this]; exact Submodule.smul_mem _ a hz
    have h := artin_galois_mem_of_coeff_lem_10 hu0 (matrixDef_2 A A') (Ψ : Set K) (h_step_hyp_7594 _ hwl)
    have e : u⁻¹ • rho κ ((u / c) • w) = c⁻¹ • rho κ w := by
      rw [← artin_galois_eq_lem_6238, map_smul, artin_galois_eq_lem_6238, smul_smul]
      congr 1; field_simp
    rwa [e] at h

end Arithmetic2.Parshin.ArtinGaloisNs2
