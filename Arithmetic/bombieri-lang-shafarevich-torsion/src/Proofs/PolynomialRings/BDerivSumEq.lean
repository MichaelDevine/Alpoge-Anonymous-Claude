import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.ArtinGalois.BArtinGalois970
import Proofs.ComplexAnalytic.ComplexAnalyticNs184ComplexAnalyticIff
import Proofs.ZetaLSeries.ZetaLSeriesNs30Deriv46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.B

open Filter Topology MvPolynomial
open TensorLiouvilleNs66.Z (CombinatoricsGraphNs1064 ArtinGaloisStruct74)

noncomputable section

theorem deriv_sum_eq_of_mvpoly_poly_lem_140 {k F κ : Type} [Field k] [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra k F]
    [IsScalarTower k ℂ F] [Fintype κ] (D : Derivation ℂ F F) (y : κ → F) (G : MvPolynomial κ k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k ℂ F]
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

def polynomialRingsDef_1188 (s : ArtinGaloisStruct74) : CombinatoricsGraphNs1064 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ArtinGaloisStruct74 => ℂ) s).comp CombinatoricsGraphNs1064.val

theorem polynomial_rings_eq_lem_7120 (s : ArtinGaloisStruct74) (f : CombinatoricsGraphNs1064) : polynomialRingsDef_1188 s f = (f : ArtinGaloisStruct74 → ℂ) s := rfl

theorem polynomial_rings_ne_zero_lem_304 {f g : CombinatoricsGraphNs1064} (h : ∀ s, polynomialRingsDef_1188 s f = polynomialRingsDef_1188 s g) : f = g := Subtype.ext (funext h)

theorem polynomial_rings_ne_zero_lem_326 [IsDomain CombinatoricsGraphNs1064] {f : CombinatoricsGraphNs1064} (s : ArtinGaloisStruct74) (hs : polynomialRingsDef_1188 s f ≠ 0) : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f ≠ 0 :=
  fun h => hs (by rw [(map_eq_zero_iff _ (IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064))).1 h, map_zero])

def IsPolynomialRingsLtPred126 (z : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) : CombinatoricsGraphNs1064 := ⟨_, (TensorLiouvilleNs66.Z.zeta_lseries_eq_lem_42 _ z.2 hz).1⟩
def IsPolynomialRingsLtPred14 (z : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) : CombinatoricsGraphNs1064 := ⟨_, (TensorLiouvilleNs66.Z.zeta_lseries_eq_lem_42 _ z.2 hz).2.1⟩
def IsPolynomialRingsLtPred104 (z : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) : CombinatoricsGraphNs1064 := ⟨_, (TensorLiouvilleNs66.Z.zeta_lseries_eq_lem_42 _ z.2 hz).2.2.1⟩
def polynomialRingsDef_900 (z : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) : CombinatoricsGraphNs1064 := ⟨_, (TensorLiouvilleNs66.Z.zeta_lseries_eq_lem_42 _ z.2 hz).2.2.2.1⟩
def IsPolynomialRingsLtPred56 : CombinatoricsGraphNs1064 := ⟨fun s => ((s : ℝ) : ℂ), ⟨Complex.ofRealCLM, fun t _ => Complex.ofRealCLM.analyticAt t,
  fun t => (Complex.ofRealCLM_apply _).symm⟩⟩

theorem polynomial_rings_eq_lem_3700 (z : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) (s : ArtinGaloisStruct74) :
    polynomialRingsDef_1188 s (IsPolynomialRingsLtPred126 z hz) = artinGaloisDef_970 z s := rfl

theorem polynomial_rings_eq_lem_4758 [IsDomain CombinatoricsGraphNs1064] (CoreArithmeticNs646 : Derivation ℂ (FractionRing CombinatoricsGraphNs1064) (FractionRing CombinatoricsGraphNs1064))
    (hD0 : ∀ f : CombinatoricsGraphNs1064, ∃ g : CombinatoricsGraphNs1064, (g : ArtinGaloisStruct74 → ℂ) = TensorLiouvilleNs66.Z.matrix_det_sum_eq_lem f ∧
      CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f) = algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) g)
    (z : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) :
    CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred14 z hz)) = CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 _ (IsPolynomialRingsLtPred126 z hz)) *
             (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred14 z hz) ^ 2 - algebraMap CombinatoricsGraphNs1064 _ (IsPolynomialRingsLtPred104 z hz)) ∧
      CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred104 z hz)) = CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 _ (IsPolynomialRingsLtPred126 z hz)) *
        (4 * (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred14 z hz) * algebraMap CombinatoricsGraphNs1064 _ (IsPolynomialRingsLtPred104 z hz) -
          algebraMap CombinatoricsGraphNs1064 _ (polynomialRingsDef_900 z hz))) ∧
      CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (polynomialRingsDef_900 z hz)) = CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 _ (IsPolynomialRingsLtPred126 z hz)) *
        (6 * (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred14 z hz) * algebraMap CombinatoricsGraphNs1064 _ (polynomialRingsDef_900 z hz) -
          algebraMap CombinatoricsGraphNs1064 _ (IsPolynomialRingsLtPred104 z hz) ^ 2)) := by
  have h5 := (TensorLiouvilleNs66.Z.zeta_lseries_eq_lem_42 _ z.2 hz).2.2.2.2.1
  obtain ⟨gt, hgt, ht⟩ := hD0 (IsPolynomialRingsLtPred126 z hz)
  obtain ⟨gp, hgp, hp⟩ := hD0 (IsPolynomialRingsLtPred14 z hz)
  obtain ⟨submoduleDef_162, hgq, hq⟩ := hD0 (IsPolynomialRingsLtPred104 z hz)
  obtain ⟨matrixLinearDef_1292, hgr, hr⟩ := hD0 (polynomialRingsDef_900 z hz)
  rw [ht, hp, hq, hr]
  refine ⟨?_, ?_, ?_⟩
  · have e : gp = gt * (IsPolynomialRingsLtPred14 z hz ^ 2 - IsPolynomialRingsLtPred104 z hz) := polynomial_rings_ne_zero_lem_304 fun s => by
      simp only [map_mul, map_sub, map_pow, polynomial_rings_eq_lem_7120]
      rw [congrFun hgp s, congrFun hgt s]
      exact (h5 s).1
    rw [e]; simp only [map_mul, map_sub, map_pow]
  · have e : submoduleDef_162 = gt * (4 * (IsPolynomialRingsLtPred14 z hz * IsPolynomialRingsLtPred104 z hz - polynomialRingsDef_900 z hz)) := polynomial_rings_ne_zero_lem_304 fun s => by
      simp only [map_mul, map_sub, map_ofNat, polynomial_rings_eq_lem_7120]
      rw [congrFun hgq s, congrFun hgt s]
      exact (h5 s).2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat]
  · have e : matrixLinearDef_1292 = gt * (6 * (IsPolynomialRingsLtPred14 z hz * polynomialRingsDef_900 z hz - IsPolynomialRingsLtPred104 z hz ^ 2)) := polynomial_rings_ne_zero_lem_304 fun s => by
      simp only [map_mul, map_sub, map_ofNat, map_pow, polynomial_rings_eq_lem_7120]
      rw [congrFun hgr s, congrFun hgt s]
      exact (h5 s).2.2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat, map_pow]

theorem polynomial_rings_ne_zero_lem_368 [IsDomain CombinatoricsGraphNs1064] (z : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) (s0 : ArtinGaloisStruct74) :
    algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred104 z hz) ^ 3 - algebraMap CombinatoricsGraphNs1064 _ (polynomialRingsDef_900 z hz) ^ 2 ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_sub]
  refine polynomial_rings_ne_zero_lem_326 s0 ?_
  simp only [map_sub, map_pow]
  exact sub_ne_zero.2 ((TensorLiouvilleNs66.Z.zeta_lseries_eq_lem_42 _ z.2 hz).2.2.2.2.1 s0).2.2.2.1

theorem polynomial_rings_eq_lem_7034 [IsDomain CombinatoricsGraphNs1064] (z : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) (s0 : ArtinGaloisStruct74) (matrixDetDef_42 : CombinatoricsGraphNs1064)
    (h_step_hyp_16642 : ∀ s, (matrixDetDef_42 : ArtinGaloisStruct74 → ℂ) s = TensorLiouvilleNs66.artinGaloisDef_834 ((z : ArtinGaloisStruct74 → ℂ) s)) :
    1728 * algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred104 z hz) ^ 3 /
      (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred104 z hz) ^ 3 - algebraMap CombinatoricsGraphNs1064 _ (polynomialRingsDef_900 z hz) ^ 2) =
        algebraMap CombinatoricsGraphNs1064 _ matrixDetDef_42 := by
  have hxj : 1728 * IsPolynomialRingsLtPred104 z hz ^ 3 = matrixDetDef_42 * (IsPolynomialRingsLtPred104 z hz ^ 3 - polynomialRingsDef_900 z hz ^ 2) := polynomial_rings_ne_zero_lem_304 fun s => by
    simp only [map_mul, map_sub, map_pow, map_ofNat, polynomial_rings_eq_lem_7120, h_step_hyp_16642]
    have h4 := ((TensorLiouvilleNs66.Z.zeta_lseries_eq_lem_42 _ z.2 hz).2.2.2.2.1 s).2.2.2.1
    have h5 := ((TensorLiouvilleNs66.Z.zeta_lseries_eq_lem_42 _ z.2 hz).2.2.2.2.1 s).2.2.2.2
    simp only [TensorLiouvilleNs66.mvpolyPolyDef_302] at h5
    exact (div_eq_iff (sub_ne_zero.2 h4)).1 h5
  rw [div_eq_iff (polynomial_rings_ne_zero_lem_368 z hz s0)]
  have := congrArg (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)) hxj
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using this

end

end ArtinGaloisNs1714.B
