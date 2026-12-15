module

public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGalois720
import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart5

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1390
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private theorem artin_galois_prop_of_inj_lem_52 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {ν ν' : Type} [Fintype ν] [Fintype ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, ConvexMeasureNs1910 sc.n (a' p))
    {V : ν → towerBound → 𝓞 L} {V' : ν' → towerBound → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.ArtinGaloisNs2986 sc a V x) : w.ArtinGaloisNs2986 sc a' V' x := by
  obtain ⟨hm, hA, h_step_hyp_568⟩ := h
  refine ⟨hm, hA, ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) h_step_hyp_568 le_rfl fun P _ hP E' h_exp_le_hyp_114 => ?_⟩
  let e₀ : ν × (L ≃ₐ[ℚ] L) → ν' × (L ≃ₐ[ℚ] L) := fun p => (e p.1, p.2)
  have he₀ : Function.Injective e₀ := he.prodMap Function.injective_id
  have hU : MatrixLinearNs1134 fun o p => E' (e₀ p) o := by
    let f : (ν' × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) →+ (ν × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x β => x (e₀ β), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y =>
      ⟨Function.extend e₀ y 0, funext fun β => he₀.extend_apply y 0 β⟩
    exact h_exp_le_hyp_114.1.comp (convex_measure_prop_of_surj_lem_8 f hf)
  have hE : w.IsPrimeZmodPropPred2 P sc.n sc.τ (fun p => E' (e₀ p)) V := by
    refine ⟨hU, fun α τ' => ?_⟩
    have h1 := h_exp_le_hyp_114.2 (e α) τ'
    rw [hV α] at h1
    exact h1
  have h_ne_zero_hyp_982 : ∀ β, (∀ p ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), e₀ p ≠ β) → a' β = 0 := by
    rintro ⟨j, τ⟩ hβ
    refine ha0 j (fun i hi => hβ (i, τ) (Finset.mem_univ _) ?_) τ
    simp only [e₀, hi]
  have hsum : (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a' i) (E' i)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun p => w.combinatoricsGraphDef_32.cone_2 P sc.n (a p) (E' (e₀ p)) := by
    rw [← w.convex_measure_eq_of_prime_zmod_lem_46 P sc.n a' hs E' h_exp_le_hyp_114.1 Finset.univ e₀ (fun i _ j _ hij => he₀ hij) h_ne_zero_hyp_982]
    refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun p => ?_)
    obtain ⟨i, τ⟩ := p
    simp only [e₀, hae]
  exact (le_of_eq (congrArg (dist (w.zmodZmodDef P x)) hsum)).trans (hP _ hE)

theorem artin_galois_prop_of_inj_lem_18 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν']
    [DecidableEq ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, ConvexMeasureNs1910 sc.n (a' p))
    {V : ν → towerBound → 𝓞 L} {V' : ν' → towerBound → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.ArtinGaloisNs2986 sc a V x) : w.ArtinGaloisNs2986 sc a' V' x :=
  artin_galois_prop_of_inj_lem_52 e he hae ha0 hs hV h

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1390
