module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.PolynomialRings.CoreArithmeticNs174FintypeMvpolyPoly998

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 (WittSubspaceNs1086)

namespace PolynomialRingsFrameNs

theorem mvpoly_poly_submodule_exists_lem_10 {σ : Type} (W : Polynomial (MvPolynomial σ ℤ)) (hW : W.Monic) (D : ℕ)
    (hD : ∀ k, (W.coeff k).totalDegree ≤ D) : ∀ (n E : ℕ) (q : Polynomial (MvPolynomial σ ℤ)), q.natDegree ≤ n →
      (∀ k, (q.coeff k).totalDegree ≤ E) → ∃ t r : Polynomial (MvPolynomial σ ℤ), q = W * t + r ∧
        r.natDegree ≤ W.natDegree ∧ ∀ k, (r.coeff k).totalDegree ≤ E + D * n := by
  intro n
  induction n with
  | zero =>
    intro E q hq hE
    exact ⟨0, q, by ring, by omega, fun k => by simpa using hE k⟩
  | succ n ih =>
    intro E q hq hE
    by_cases hm : n + 1 ≤ W.natDegree
    · exact ⟨0, q, by ring, by omega, fun k => (hE k).trans (Nat.le_add_right _ _)⟩
    set j := n + 1 - W.natDegree
    set q' := q - Polynomial.C (q.coeff (n + 1)) * (Polynomial.X ^ j * W) with hq'
    have hc : ∀ k, q'.coeff k = q.coeff k - q.coeff (n + 1) * (if j ≤ k then W.coeff (k - j) else 0) := by
      intro k
      rw [hq', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have IsPolyCoeffNatDegLePred6 : q'.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc N]
      simp only [show j ≤ N by omega, ↓reduceIte]
      rcases Nat.lt_or_ge (n + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < N),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < N - j)]
        ring
      · have hN' : N = n + 1 := by omega
        subst hN'
        rw [show n + 1 - j = W.natDegree by omega, hW.coeff_natDegree]
        ring
    have h_exp_le_hyp_114 : ∀ k, (q'.coeff k).totalDegree ≤ E + D := by
      intro k
      rw [hc k]
      refine (totalDegree_sub _ _).trans (max_le ((hE k).trans (Nat.le_add_right _ _)) ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (hE _) ?_)
      split_ifs
      · exact hD _
      · simp
    obtain ⟨t, r, hqr, hr, hrk⟩ := ih (E + D) q' IsPolyCoeffNatDegLePred6 h_exp_le_hyp_114
    refine ⟨t + Polynomial.C (q.coeff (n + 1)) * Polynomial.X ^ j, r, ?_, hr, fun k => ?_⟩
    · linear_combination hqr - hq'
    · calc (r.coeff k).totalDegree ≤ E + D + D * n := hrk k
        _ = E + D * (n + 1) := by ring

def degreeBound (g : ℕ) : ℕ := g + g * (2 * g) + 1

section Frame
open PolynomialRingsFintypeNs
variable {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)
  (𝓜 : ArtinGaloisNs80 γ s Φ B) {g : ℕ} (hg : PolynomialRingsNs1628 g 𝓜) {I : Ideal (MvPolynomial γ ℤ)} (h_step_hyp_41126 : PolyDerivProdStruct 𝓜 I)
  (hc : MatrixLinearNs402 I c)
include hg h_step_hyp_41126 hc

theorem mvpoly_poly_nat_deg_le_lem (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ degreeBound g) ∧
      aeval (fun i => PolynomialRingsFintypeNs.gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * PolynomialRingsFintypeNs.gen c 𝓜 x * matrixLinearDef_20 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => PolynomialRingsFintypeNs.gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * matrixLinearDef_20 c 𝓜 ^ (b : ℕ) := by
  obtain ⟨-, -, ⟨h_nat_deg_eq_hyp, h_cont_hyp_88⟩, h_le_hyp_4608, -⟩ := hg
  have hq : (𝓜.el x * Polynomial.X ^ (a : ℕ)).natDegree ≤ 2 * g := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (h_le_hyp_4608 x).1
    have h2 : (Polynomial.X ^ (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)).natDegree ≤ g :=
      (Polynomial.natDegree_X_pow_le _).trans (by omega)
    omega
  have hE : ∀ k, ((𝓜.el x * Polynomial.X ^ (a : ℕ)).coeff k).totalDegree ≤ g := by
    intro k
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((h_le_hyp_4608 x).2 _).1
    · simp
  obtain ⟨t, r, hqr, hr, hrk⟩ := mvpoly_poly_submodule_exists_lem_10 𝓜.W 𝓜.monic.1 g (fun k => (h_cont_hyp_88 k).1) (2 * g) g _ hq hE
  refine ⟨fun b => mvpolyPolyDef_998 c (r.coeff b), fun b => (tot_deg_le_of_mvpoly_poly_lem_144 c _).trans ?_, ?_⟩
  · exact (hrk b).trans (by unfold degreeBound; omega)
  · simp only [den, polynomial_rings_eq_of_mvpoly_poly_lem_996 c 𝓜 h_step_hyp_41126 hc]
    have h1 : (𝓜.el x).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜) * matrixLinearDef_20 c 𝓜 ^ (a : ℕ) =
        (𝓜.el x * Polynomial.X ^ (a : ℕ)).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [polynomial_rings_eq_lem_3400, h1, hqr, Polynomial.eval₂_add, Polynomial.eval₂_mul, poly_eq_zero_lem_14, zero_mul, zero_add,
      Polynomial.eval₂_eq_sum_range' (core_arithmetic_eq_lem_110 c 𝓜) (Nat.lt_succ_of_le hr), Finset.sum_range]

def natDegDef_14 : WittSubspaceNs1086 Λ (SchemesCurvesNs6 c 𝓜) s (degreeBound g) 𝓜.W.natDegree Φ B :=
  { PolynomialRingsFintypeNs.natDegDef_14 c 𝓜 h_step_hyp_41126 hc with
    deg := fun β => by
      have h1 := tot_deg_le_of_mvpoly_poly_lem_144 c (𝓜.P β)
      have h2 := hg.2.2.2.2 β
      have h3 := h2.1
      show (mvpolyPolyDef_998 c (𝓜.P β)).totalDegree < degreeBound g
      unfold degreeBound
      omega
    tot_deg_le_fld_4 := by
      refine ⟨(PolynomialRingsFintypeNs.natDegDef_14 c 𝓜 h_step_hyp_41126 hc).tot_deg_le_fld_4.1, ?_⟩
      have h1 := tot_deg_le_of_mvpoly_poly_lem_144 c 𝓜.dl
      have h2 := hg.2.1.1
      show (mvpolyPolyDef_998 c 𝓜.dl).totalDegree ≤ degreeBound g
      unfold degreeBound
      omega
    table := mvpoly_poly_nat_deg_le_lem c 𝓜 hg h_step_hyp_41126 hc }

theorem polynomial_rings_eq_lem_30 : IsWittSubspacePropPred32 𝓜 c (natDegDef_14 c 𝓜 hg h_step_hyp_41126 hc) :=
  PolynomialRingsFintypeNs.polynomial_rings_eq_lem_30 c 𝓜 h_step_hyp_41126 hc

end Frame

theorem abs_le_lem_1464 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : degreeBound g + g ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold degreeBound
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h; norm_num
  · have h3 : (g + 2) ^ 3 = (g + 2) * (g + 2) * (g + 2) := by ring
    calc g + g * (2 * g) + 1 + g ≤ (g + 2) ^ 3 := by rw [h3]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  have coreArithmeticDef_2274 : id ≤ G := fun x =>
    ((by omega : x ≤ x + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.1.2 x)
  rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G b)

end PolynomialRingsFrameNs

open PolynomialRingsFrameNs in
theorem nat_deg_le_lem_298 : PolynomialRingsFrameNs := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 g hg
  refine ⟨degreeBound g, 𝓜.W.natDegree, ?_, fun I h_step_hyp_41126 Λ _ c hc => ?_⟩
  · have h1 := abs_le_lem_1464 hG.1 g
    have h2 := polynomial_rings_le_lem_1000 hG g
    have h3 := hg.2.2.1.1
    omega
  · exact ⟨PolynomialRingsFintypeNs.SchemesCurvesNs6 c 𝓜, inferInstance, inferInstance, natDegDef_14 c 𝓜 hg h_step_hyp_41126 hc, polynomial_rings_eq_lem_30 c 𝓜 hg h_step_hyp_41126 hc⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
