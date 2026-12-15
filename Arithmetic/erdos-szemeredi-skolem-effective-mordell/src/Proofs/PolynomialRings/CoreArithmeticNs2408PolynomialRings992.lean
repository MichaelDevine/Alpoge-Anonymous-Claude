module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.SchemesCurves.NeronSchemesCurvesEq
public import Proofs.PolynomialRings.ArtinGaloisNs2892IndependenceDerivEqMvpoly

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal
open NumberField Neron

private theorem polynomial_rings_prop_lem_992 (h : SchemesCurvesNs386) {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
    [Algebra ArtinGaloisStruct462 F] {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F} (hψ : SchemesCurvesNs520 a ψ) {g : ℕ} {φ : K} {x : Fin g → K} {O : Set K}
    {O' : Set F} (le : ∀ y ∈ O, ψ y ∈ O') (r : RegularOn L O (sum_eq_lem_32 L φ x)) :
    RegularOn ArtinGaloisStruct462 O' (sum_eq_lem_32 ArtinGaloisStruct462 (ψ φ) (ψ ∘ x)) := by
  obtain ⟨n, b, f, hb, e⟩ := r
  refine ⟨n, ψ ∘ b, fun j => ψ ∘ f j, fun j => ⟨le _ (hb j).1, fun i => le _ ((hb j).2 i)⟩, ?_⟩
  have := (h L K ArtinGaloisStruct462 F a ψ g (n + 1) (Fin.cons (-φ) b) (Fin.cons x f) hψ.1).1 (by
    simpa [Fin.sum_univ_succ, sum_eq_lem_32, neg_add_eq_zero] using e)
  simpa [Fin.sum_univ_succ, sum_eq_lem_32, neg_add_eq_zero] using this

public theorem polynomial_rings_eq_lem_7428 : IsCoreArithmeticEqPred2786 := by
  intro K₀ hP hQ hG hN hM K _ A m hm
  obtain ⟨F, _, _, ψ, G, hψ, polynomial_rings_iff_lem_290, inv, comp⟩ := hG K A m hm
  refine ⟨F, _, _, ψ, hψ, polynomial_rings_iff_lem_290, fun 𝒩 h c hc s => ?_⟩
  obtain ⟨w, hw⟩ := (K₀.core_arithmetic_eq_lem_21558 K (algebraMap K ArtinGaloisStruct462)).2.1 s
  have h_step_hyp_31174 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap ArtinGaloisStruct462 F (algebraMap K ArtinGaloisStruct462 d) := RingHom.congr_fun hψ.1
  have key : ∀ (v : Valuation F ℝ≥0) t z, IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 (ψ m.coeff) fun j => ψ (m.coord j)) t →
      (∀ y ∈ 𝒩.localRing z, v (ψ y) ≤ 1) → s.v (algebraMap K ArtinGaloisStruct462 c) * t ≤ 1 := by
    rintro v _ z ⟨core_arithmetic_eq_lem_15176, T, χ, hT, e, rfl⟩ le
    refine (hN F s _ (ψ (algebraMap K _ c * m.coeff)) (ψ ∘ fun j => m.coord j)).1 v _
      ⟨core_arithmetic_eq_lem_15176, T, ψ (algebraMap K _ c) * χ, hT, ?_, by rw [map_mul, h_step_hyp_31174, core_arithmetic_eq_lem_15176.const]⟩
      (polynomial_rings_prop_lem_992 K₀.core_arithmetic_eq_lem_5192 hψ le (by simpa [sum_eq_lem_32, AbelianHeightsNs168.primeSpectrumCoeffDef, mul_smul] using hc z))
    simp only [sum_eq_lem_32, map_mul, mul_smul, Function.comp] at e ⊢
    rw [e]
  obtain h | h := h
  · obtain ⟨z, O, k, φ, k₀, hz, hO, matrixLinearDef_184, mul, fix⟩ := hP K A 𝒩 w s.p s.prime.pos h
    obtain ⟨T, hT⟩ := ArtinGaloisNs2892.polynomial_rings_eq_lem_6030 K _ _ w O _ m.isTranscendenceBasis hO matrixLinearDef_184
    obtain ⟨ν, v, j, hν, j₀, convex_measure_exists_lem_240, core_arithmetic_eq_lem_15176, fr, cut⟩ := hQ K _ F _ ψ hψ _ s w O T φ hw hT
      (((K₀.core_arithmetic_eq_lem_16476 K _ _ _).2.2 ((K₀.core_arithmetic_eq_lem_14966 K _ _).1 m).1).2.1 T hT.indep) fix
    obtain ⟨χ, e, -⟩ := ((K₀.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F _ _).2.2 fr.basis).1 (sum_eq_lem_32 ArtinGaloisStruct462 (ψ m.coeff) fun j => ψ (m.coord j))
    have tensorPower : ∀ i : ℕ, G.pt (ν ^ i) = s.p ^ (k * i) • G.pt (AlgHom.id ArtinGaloisStruct462 F) := fun i => by
      induction i with
      | zero => exact (one_smul ℕ _).symm
      | succ i ih =>
        rw [pow_succ, show ν ^ i * ν = (ν ^ i).comp ν from rfl, ← G.map_pt, comp _ φ ν mul hν, map_nsmul, G.map_pt,
          AlgHom.comp_id, ih, smul_smul, ← pow_add, mul_add, mul_one, add_comm]
    obtain ⟨n, n₀, hn⟩ := (hN F s _ _ _).2 polynomial_rings_iff_lem_290
    have fin : artinGaloisDef_1520 s (ψ m.coeff) (fun j => ψ (m.coord j)) < ⊤ := lt_top_iff_ne_top.2 fun q => by
      simpa [q, n₀.ne'] using hn s
    refine (mul_le_mul_right (hM F G s _ _ _ _ _ v _ inv fin (Nat.mul_pos k₀ j₀) (tensorPower j) convex_measure_exists_lem_240 ⟨core_arithmetic_eq_lem_15176, _, χ, fr, e, rfl⟩) _).trans ?_
    exact_mod_cast key v _ z ⟨core_arithmetic_eq_lem_15176, _, χ, fr, e, rfl⟩ fun y hy => (cut y).1 (by rwa [hz] at hy)
  · simp only [artinGaloisDef_1520, ENNReal.mul_iSup]
    refine iSup₂_le fun v t => iSup_le fun ht => ?_
    have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
    obtain ⟨z, hz⟩ := schemes_curves_eq_lem_908 K (𝓞 K) ⊥ A 𝒩 h (v.comap ψ).valuationSubring fun r => by
      rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, h_step_hyp_31174, ht.1.const, hw]
      exact w.valuation_le_one r
    exact_mod_cast key v t z ht fun y hy => hz hy

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
