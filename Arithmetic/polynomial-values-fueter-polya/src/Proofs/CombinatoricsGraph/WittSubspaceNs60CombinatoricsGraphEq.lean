module
public import Proofs.ArtinGalois.WittSubspaceNs60MatrixLinearEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
open Polynomial IntermediateField Corollaries.Curves Corollaries.CombinatoricsGraphNs610 Corollaries.CombinatoricsGraphNs610.CombinatoricsGraphNs138

namespace CombinatoricsGraphNs114

theorem combinatorics_graph_eq_lem_5468 {L : Type} [Field L] [Algebra ℚ L] (A : ℚ[X][X]) (B : ℚ[X]) (a b : ℚ) :
    (A.map (mapRingHom (algebraMap ℚ L))).evalEval (a : L) (b : L) / (B.map (algebraMap ℚ L)).eval (a : L) =
      algebraMap ℚ L (A.evalEval a b / B.eval a) := by
  rw [← eq_ratCast (algebraMap ℚ L) a, ← eq_ratCast (algebraMap ℚ L) b, poly_eq_lem_362, eval_map, eval₂_at_apply,
    map_div₀]

theorem finrank_submodule_le_of_deriv_lem (combinatoricsGraphDef_72 : ArtinGaloisNs2918) {K : Type} [Field K] [Algebra ℚ K] {P : ℚ[X][X]} {x y : K}
    {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic) (hm : IsModel P x y) (h0 : P.evalEval x₀ y₀ = 0)
    (h1 : (derivative P).evalEval x₀ y₀ ≠ 0) (hK : MatrixLinearNs232 ℚ K) (hb : IsDerivCoeffEqZeroPred ι x y x₀ y₀)
    (hg : genus ℚ K = 1) (j : ℕ) : ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, IsAbelianHeightsIffPred2 ι j f := by
  obtain ⟨V, hV, hf⟩ := combinatoricsGraphDef_72 K P x y x₀ y₀ ι hP hm h0 h1 hK hb j
  exact ⟨V, by omega, hf⟩

end CombinatoricsGraphNs114

open CombinatoricsGraphNs114 in
theorem schemes_curves_eq_lem_4016 (branch : PolynomialRingsNs486) (combinatoricsGraphDef_72 : ArtinGaloisNs2918) (artin_galois_exists_lem_316 : ArtinGaloisNs1942)
    (fraction : MatrixLinearNs638) (line : ArtinGaloisStruct536) : CombinatoricsGraphNs114 := by
  intro K _ _ P x y x₀ y₀ n J T hP hm hg IsPolyCoeffNatDegLePred6 h0 h1 hT
  obtain ⟨hK, ι, hb⟩ := branch K P x y x₀ y₀ hP hm h0 h1
  rcases artin_galois_exists_lem_316 K ι hK (finrank_submodule_le_of_deriv_lem combinatoricsGraphDef_72 hP hm h0 h1 hK hb hg) with
    ⟨s, -, -, hs⟩ | ⟨u, v, c, hu, core_arithmetic_eq_lem_15176, finrank_le_lem_38, abs_eq_lem_1044, hc3, hcs, huv⟩
  · have := line K s hK hs
    omega
  have hu3 : IsAbelianHeightsIffPred2 ι 3 u := ⟨by have := hu.1; push_cast at this ⊢; omega, hu.2⟩
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := fraction K P x y _ n hP hm hK IsPolyCoeffNatDegLePred6 (norm_le_lem_768 hb hu3)
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := fraction K P x y _ n hP hm hK IsPolyCoeffNatDegLePred6 (norm_le_lem_768 hb core_arithmetic_eq_lem_15176)
  have hn : 1 ≤ n := hm.natDegree_pos.trans_le IsPolyCoeffNatDegLePred6.1
  have hN : (n + 2) ^ 3 + (n + 2) ^ 3 + 3 ≤ (n + 2) ^ 4 := by
    have h_eq_hyp_3496 : 3 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 3 * (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set B := B₁ * B₂ * (X - C x₀) ^ 3 with h_step_hyp_21066
  set A := A₁ * C B₂ with h_step_hyp_60346
  set A' := A₂ * C B₁ with h_step_hyp_33168
  have hfA : ArtinGaloisSpreadNs8 (fun _ => True) P.natDegree ((n + 2) ^ 4) A B :=
    artin_galois_prop_of_mvpoly_poly_lem_420 hA₁ hA₂.2.2.1 hA₂.2.2.2.1 hN
  have h_step_hyp_39486 : ArtinGaloisSpreadNs8 (fun _ => True) P.natDegree ((n + 2) ^ 4) A' B := by
    have h := artin_galois_prop_of_mvpoly_poly_lem_420 (x₀ := x₀) hA₂ hA₁.2.2.1 hA₁.2.2.2.1 hN
    rwa [mul_comm B₂ B₁] at h
  have hB0 : B ≠ 0 := hfA.2.2.1
  have hAx : aevalAeval x y A = aevalAeval x y (C B) * u := by
    rw [h_step_hyp_60346, map_mul, ← hB₁, aevalAeval_C, aevalAeval_C, h_step_hyp_21066]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have h_step_hyp_49080 : aevalAeval x y A' = aevalAeval x y (C B) * v := by
    rw [h_step_hyp_33168, map_mul, ← hB₂, aevalAeval_C, aevalAeval_C, h_step_hyp_21066]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have h_step_hyp_31332 : ∀ r : ℚ, (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).toRingHom (C (C r)) = algebraMap ℚ K r := fun r => by
    simp
  have hQ : aevalAeval x y (IsCoeffNatDegSumMemPred A A' B c) = 0 := by
    have h := combinatorics_graph_eq_of_nat_deg_lem_14 _ h_step_hyp_31332 hc3 hAx h_step_hyp_49080
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, huv, sub_self, mul_zero]
  have log_height_le_lem_26 := combinatorics_graph_eq_zero_lem_226 hP hm hQ
  obtain ⟨e, he, mvpoly_poly_tot_deg_le_lem_206⟩ := inj_prod_exists_lem abs_eq_lem_1044 hc3 hcs
  set f := algebraMap ℚ (AlgebraicClosure ℚ)
  let E : Finset ℚ := (T.image Prod.fst).filter (fun r => B.eval r = 0)
  refine ⟨A.map (mapRingHom f), A'.map (mapRingHom f), B.map f, e, E, combinatorics_graph_eq_lem_5082 hfA, combinatorics_graph_eq_lem_5082 h_step_hyp_39486, ?_,
    he, fun _ => trivial, ?_, ?_⟩
  · intro c' h
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
    have hc' : c' = f ((A.coeff 0).coeff B.natDegree / B.leadingCoeff) := by
      have h' := congrArg (fun p : (AlgebraicClosure ℚ)[X][X] => (p.coeff 0).coeff B.natDegree) h
      simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h'
      rw [map_div₀, h', ← leadingCoeff, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hlc)]
    set q := (A.coeff 0).coeff B.natDegree / B.leadingCoeff
    have h_le_hyp_10526 : A = C (C q * B) := by
      apply Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f f.injective)
      rw [h, hc']
      simp [Polynomial.map_mul]
    have h_ne_zero_hyp_872 : aeval x B ≠ 0 := fun h0 => hm.transcendental ⟨B, hB0, h0⟩
    have hu' : u = algebraMap ℚ K q := by
      have h' := hAx
      rw [h_le_hyp_10526, aevalAeval_C, aevalAeval_C, map_mul, aeval_C, mul_comm] at h'
      exact (mul_left_cancel₀ h_ne_zero_hyp_872 h').symm
    have hC : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.C q :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) q
    rw [hu', AlgHom.commutes, hC, HahnSeries.order_C] at finrank_le_lem_38
    omega
  · calc E.card ≤ B.roots.toFinset.card := Finset.card_le_card fun r hr => by
          have hr' := (Finset.mem_filter.1 hr).2
          simpa [Multiset.mem_toFinset, mem_roots hB0] using hr'
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ (n + 2) ^ 4 := hfA.2.2.2.1
  · intro z hz h_abs_hyp_52
    have h_step_hyp_35344 : B.eval z.1 ≠ 0 := fun h => h_abs_hyp_52 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨?_, ?_⟩
    · rw [← eq_ratCast f, eval_map, eval₂_at_apply]
      exact (map_ne_zero f).2 h_step_hyp_35344
    · rw [combinatorics_graph_eq_lem_5468, combinatorics_graph_eq_lem_5468, ← mvpoly_poly_tot_deg_le_lem_206, eval_map, eval₂_at_apply, ← map_pow]
      congr 1
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r : ℚ, evalEvalRingHom z.1 z.2 (C (C r)) = algebraMap ℚ ℚ r := fun r => by simp
      have hCB : evalEvalRingHom z.1 z.2 (C B) = B.eval z.1 := by simp
      have h_det_lt_hyp_2 : ∀ D : ℚ[X][X], evalEvalRingHom z.1 z.2 D =
          evalEvalRingHom z.1 z.2 (C B) * (D.evalEval z.1 z.2 / B.eval z.1) := fun D => by
        rw [hCB, coe_evalEvalRingHom, mul_div_cancel₀ _ h_step_hyp_35344]
      have h := combinatorics_graph_eq_of_nat_deg_lem_14 _ matrix_linear_eq_of_mvpoly_poly_lem_12 hc3 (h_det_lt_hyp_2 A) (h_det_lt_hyp_2 A')
      rw [← modByMonic_add_div (IsCoeffNatDegSumMemPred A A' B c) P, log_height_le_lem_26, zero_add, map_mul, coe_evalEvalRingHom,
        (hT z hz).2.2, zero_mul, evalEval_C] at h
      have h3 := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 3 h_step_hyp_35344)
      rw [sub_eq_zero] at h3
      rw [h3, coe_aeval_eq_eval]

end Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
