module
public import Proofs.PolynomialRings.MatrixLinearNs172PolynomialRingsMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace MatrixLinearNs172

theorem sum_eq_lem_1888 (S : MatrixLinearNs708) (hC : ArtinGaloisNs1264) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.IsMvpolyPolyEqZeroPred o ζ) (Φ : S.ω.SchemesCurvesNs168 o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (h_mem_hyp_2364 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {L : Type} [Field L] [Algebra S.k L] (x : Fin (S.r + 1) → L) (hx : S.ω.IsAbelianHeightsEqZeroPred8 b x)
    (D : Derivation S.k L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value_2 a b x D * aeval x (d a l) := by
  obtain ⟨K₀, _, _, _, _, Z, -, IsConvexMeasureExistsPred82⟩ := MatrixLinearNs708.ArtinGaloisStruct656 hC S hgen
  let Ω := AlgebraicClosure L
  let h_step_hyp_32544 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_step_hyp_32544.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_step_hyp_32544.commutes c).symm
  obtain ⟨D₁, h_le_hyp_11480⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := S.k) (C := L) (K := Ω) D
  have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
    MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
  obtain ⟨h_step_hyp_14714, h_witt_eq_hyp_12⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := S.k) (C := S.E) (K := Ω) D₁ hE
  have hc : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap L Ω (x m)) p = algebraMap L Ω (aeval x p) := fun p =>
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom S.k L Ω) x p
  have h_mem_hyp_2324 : S.ω.IsAbelianHeightsEqZeroPred8 b fun m => algebraMap L Ω (x m) :=
    ⟨hx.1, show algebraMap L Ω (x b) = 1 by rw [hx.2.1, map_one], fun i => by rw [hc, hx.2.2 i, map_zero]⟩
  have key := polynomial_rings_prop_of_mvpoly_poly_lem_170 S hgen Φ hb h_mem_hyp_2364 d hd IsConvexMeasureExistsPred82 _ h_mem_hyp_2324 h_step_hyp_14714 l
  apply (algebraMap L Ω).injective
  rw [← h_le_hyp_11480, ← h_witt_eq_hyp_12, key, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [PolynomialRingsNs1216.value_2, map_mul, map_sum, hc, h_witt_eq_hyp_12, h_le_hyp_11480]

end MatrixLinearNs172

theorem polynomial_rings_eq_zero_lem_50 : MatrixLinearNs172 := by
  intro hC h_ne_zero_hyp_1314 k _ _ r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 K _ _ o ζ hgen b hb
  classical
  by_cases h_mem_hyp_2364 : ζ b = 0
  · refine ⟨fun _ _ => 0, fun L _ _ x hx D l => absurd ?_ (one_ne_zero (α := L))⟩
    obtain ⟨P, hP⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
    have h0 := hgen.2.2 L P (X b) 1 (isHomogeneous_X k b) (by simp [h_mem_hyp_2364])
    obtain ⟨u, -, hxu⟩ := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P).artin_galois_ne_zero_lem_280 hP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact this
  obtain ⟨Φ⟩ := h_ne_zero_hyp_1314 k r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 K o ζ hgen
  have hreg := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hreg
  choose h hh using hreg
  obtain ⟨lam, val_fld_4140⟩ := MatrixLinearNs172.sum_eq_of_lin_indep_lem Φ.independent
  refine ⟨fun a l => ∑ j, C (lam a j) * h j l, fun L _ _ x hx D l => ?_⟩
  have hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
      Φ.D i (ζ l / ζ b) := by
    intro i l
    have e1 : ∀ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
        ∑ j, algebraMap k K (Φ.e i a * lam a j) * aeval (fun m => ζ m / ζ b) (h j l) := fun a => by
      simp only [map_sum, map_mul, aeval_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, val_fld_4140]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp)]
    rw [if_pos rfl, map_one, one_mul, hh]
  exact MatrixLinearNs172.sum_eq_lem_1888
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := mvpoly_poly_submodule_exists_lem_6, closed := polynomial_rings_eq_lem_148,
      E := AlgebraicClosure k } hC hgen Φ hb h_mem_hyp_2364 _ hd x hx D l

end Corollaries.LogCotangent
