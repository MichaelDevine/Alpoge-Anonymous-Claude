module
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPolyEq
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField MvPolynomial

def polynomialRingsDef_826 {ι F : Type} [Field F] {T : Finset ι} (w : ι → MvPowerSeries T F) (t : T) (j : ι) :
    F :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv t (w j))

private theorem artin_galois_eq_of_mvpoly_poly_lem_100 {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_352 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  rw [artin_galois_eq_of_mvpoly_poly_lem_100]
  simp only [hw0]

theorem polynomial_rings_eq_lem_7024 {ι F : Type} [Field F] [DecidableEq ι] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) (s t : T) :
    polynomialRingsDef_826 w s t = if s = t then 1 else 0 := by
  rw [polynomialRingsDef_826, h_mem_hyp_3222 t, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

theorem deriv_sum_eq_zero_of_mvpoly_poly_lem_8 {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (s : T) (i : ι) (hi : i ∉ T) :
    ∑ j, polynomialRingsDef_826 w s j * aeval x (pderiv j (mvpoly_poly_fld_6 i)) = 0 := by
  have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hw i hi)
  simp only [PolynomialRingsNs1850.mvpoly_poly_eq_of_supp_lem, map_zero, map_sum, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_352 x w hw0]
    at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem polynomial_rings_eq_of_mvpoly_poly_lem_70 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (abelianHeightsDef_396 N : MvPolynomial ι ℤ) (t : T) (j : ι)
    (h : aeval w abelianHeightsDef_396 * MvPowerSeries.pderiv t (w j) = aeval w N) :
    aeval x abelianHeightsDef_396 * polynomialRingsDef_826 w t j = aeval x N := by
  have h' := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_352 x w hw0, polynomial_rings_eq_of_mvpoly_poly_lem_352 x w hw0] at h'

theorem polynomial_rings_prop_of_mvpoly_poly_lem_414 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_coeff_ne_hyp : z o = 1) {ι : Type} {T : Finset ι}
    (x : ι → F) (wittSubspaceDef_1026 : Fin (r + 1) → ι) (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (Z : PolynomialRingsNs116 k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) (h_step_hyp_4080 : ∀ i, aeval Z.ξ (ρ i) = 0) (s : T) :
    Arithmetic2.AmpleCotangent.Tangent2 ρ z (fun l => polynomialRingsDef_826 w s (wittSubspaceDef_1026 l)) := by
  have witt_subspace_eq_zero_lem_174 : ∀ i, aeval (fun l => w (wittSubspaceDef_1026 l)) (ρ i) = 0 := fun i => by
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_308 Z e (fun l => w (wittSubspaceDef_1026 l)) h_step_hyp_41830, h_step_hyp_4080, map_zero, map_zero]
  have hcc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      MvPowerSeries.constantCoeff (aeval (fun l => w (wittSubspaceDef_1026 l)) p) = aeval z p := fun p => by
    rw [artin_galois_eq_of_mvpoly_poly_lem_100]
    simp only [hw0, hxc]
  refine ⟨fun h => by simpa [h_coeff_ne_hyp] using congrFun h o, fun i => ⟨?_, ?_⟩⟩
  · rw [← hcc, witt_subspace_eq_zero_lem_174, map_zero]
  · have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (witt_subspace_eq_zero_lem_174 i)
    simp only [PolynomialRingsNs1850.mvpoly_poly_eq_of_supp_lem, map_zero, map_sum, map_mul, hcc] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
