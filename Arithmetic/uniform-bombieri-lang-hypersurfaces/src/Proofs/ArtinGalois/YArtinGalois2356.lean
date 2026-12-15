import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.PolynomialRings.WMvpolyPolyTot
import Proofs.PolynomialRings.YCoreArithmeticEq
import Proofs.PolynomialRings.YPolyMvpolyPolyCoeff
import Proofs.PolynomialRings.YTop

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs2566.Y
open MvPolynomial Set IntermediateField
open MatrixLinearNs2212 (PolynomialRingsNs8 CoreArithmeticNs3798 U core_arithmetic_le_lem_1462 MatrixLinearNs192)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open DynamicalSetting (ArtinGaloisStruct462)
open UniformPoints2.S (tot_deg_le_lem_72)
open UniformPoints2.W (AbelianHeightsNs314)
open Fintype (card)
open scoped Classical

theorem artin_galois_prop_lem_2356 (artin_galois_eq_lem_3756 : UniformPoints2.Y.IsMvpolyPolyDegNeZeroPred2) (down : UniformBounds.MatrixLinearNs2428) (sub : UniformBounds.IsMatrixLinearEqPred912) {K W W' σ : Type} [Field K] [Field W] [Field W'] [Algebra ArtinGaloisStruct462 K]
    [Algebra K W] [Algebra K W'] [Fintype σ] {M : Finset (Option σ →₀ ℕ)} {r r' : M → K} {w : Option σ → W} {w' : Option σ → W'}
    (t : adjoin K (range w) = ⊤) (t' : adjoin K (range w') = ⊤) (i : AlgebraicIndependent K (w ∘ some))
    (i' : AlgebraicIndependent K (w' ∘ some)) (le : polyIdealPrimeDef ArtinGaloisStruct462 r' ≤ polyIdealPrimeDef ArtinGaloisStruct462 r) (z : aeval w (mvpoly_poly_coeff_ne_zero_lem r) = 0) (z' : aeval w' (mvpoly_poly_coeff_ne_zero_lem r') = 0)
    (n : mvpoly_poly_coeff_ne_zero_lem r ≠ 0) (d : ∀ m ∈ M, m none ≤ tot_deg_le_lem_72 K w) (gt : GT.GeneralType K W) : GT.GeneralType K W' := by
  obtain ⟨F, _, _, j, p, submoduleDef_184, rfl⟩ := gen (k := ArtinGaloisStruct462) r
  obtain ⟨F', _, _, j', p', tp', rfl⟩ := gen (k := ArtinGaloisStruct462) r'
  rw [ideal_mem_lem_218, ideal_mem_lem_218] at le
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 F).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 F').injective
  let _ : Algebra F K := j.toRingHom.toAlgebra
  let _ : Algebra F' K := j'.toRingHom.toAlgebra
  let _ : Algebra F W := ((algebraMap K W).comp (algebraMap F K)).toAlgebra
  let _ : Algebra F' W' := ((algebraMap K W').comp (algebraMap F' K)).toAlgebra
  have : IsScalarTower F K W := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' K W' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨E, _, _, a, v, absMeasurableDef, rfl⟩ := gen (k := F) w
  obtain ⟨E', _, _, a', v', h_step_hyp_4682, rfl⟩ := gen (k := F') w'
  let _ : Algebra ArtinGaloisStruct462 E' := ((algebraMap F' E').comp (algebraMap ArtinGaloisStruct462 F')).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 F' E' := .of_algebraMap_eq fun _ => rfl
  have e : mvpoly_poly_coeff_ne_zero_lem (j ∘ p) = MvPolynomial.map (algebraMap F K) (mvpoly_poly_coeff_ne_zero_lem p) := (polynomial_rings_eq_lem_3984 (algebraMap F K) p).symm
  have e' : mvpoly_poly_coeff_ne_zero_lem (j' ∘ p') = MvPolynomial.map (algebraMap F' K) (mvpoly_poly_coeff_ne_zero_lem p') := (polynomial_rings_eq_lem_3984 (algebraMap F' K) p').symm
  rw [e] at z n
  rw [e'] at z'
  obtain ⟨n1, d1, g1⟩ := deriv_norm_integral_le_lem_2 down absMeasurableDef t i z n gt
  refine up sub t' (artin_galois_eq_lem_3756 ArtinGaloisStruct462 F' E' F E M σ (mvpoly_poly_coeff_ne_zero_lem X) p' p v' v tp' submoduleDef_184 le h_step_hyp_4682 absMeasurableDef (low i' z').1 (low i z).1 ?_ ?_ ?_
    ((deg_le_lem_50 _ d).trans d1) g1)
  · rw [mvpoly_poly_eq_lem_1576]
    exact (low i' z').2
  · rw [mvpoly_poly_eq_lem_1576]
    exact (low i z).2
  · rwa [mvpoly_poly_eq_lem_1576]

def mvpoly_poly_eq_lem_10 (s : ℕ) : ℕ := (s + 2) ^ 2 ^ (s + 16)
def matrix_det_ne_zero_of_lin_indep_lem_4 (s : ℕ) : ℕ := U 9 s + (s + 1) * (mvpoly_poly_eq_lem_10 s + 2) ^ s + mvpoly_poly_eq_lem_10 s + s
def IsMatrixLinearLePred76 (s : ℕ) : ℕ := (matrix_det_ne_zero_of_lin_indep_lem_4 s + 1) ^ (s + 1)
def suppCoeffSumDef_2 (s : ℕ) : ℕ := (matrix_det_ne_zero_of_lin_indep_lem_4 s + 9) * (IsMatrixLinearLePred76 s + s)

theorem bound (s : ℕ) : U 35 (U 20 (U 9 (U 9 (U 3 (99 * (suppCoeffSumDef_2 s + 1)))))) ≤ UniformPoints2.W.SchemesCurvesNs264 7 (100 ^ 3) s := by
  have c : AbelianHeightsNs314 7 4 s (mvpoly_poly_eq_lem_10 s) := .pow (.computable_eq_lem_30 .coreArithmeticDef_56) (.pow .abelian_heights_le_lem_14 (.add .coreArithmeticDef_56 .abelian_heights_le_lem_14))
  have u : AbelianHeightsNs314 7 203 s (U 9 s) := AbelianHeightsNs314.mono (UniformPoints2.PolynomialRingsNs1966.W.polynomial_rings_le_lem_1670 9 s)
  have c1 : AbelianHeightsNs314 7 200 s (mvpoly_poly_eq_lem_10 s) := c.mono
  have c2 : AbelianHeightsNs314 7 204 s (mvpoly_poly_eq_lem_10 s) := c.mono
  have b : AbelianHeightsNs314 7 206 s (matrix_det_ne_zero_of_lin_indep_lem_4 s) := .add (.add (.add u (.mul (.computable_eq_lem_30 .coreArithmeticDef_56) (.pow (.computable_eq_lem_30 c1) .coreArithmeticDef_56))) c2) .coreArithmeticDef_56
  have m : AbelianHeightsNs314 7 208 s (IsMatrixLinearLePred76 s) := .pow (.computable_eq_lem_30 b) (.computable_eq_lem_30 .coreArithmeticDef_56)
  have mvpoly_poly_eq_lem_1986 : AbelianHeightsNs314 7 208 s (matrix_det_ne_zero_of_lin_indep_lem_4 s) := b.mono
  have p : AbelianHeightsNs314 7 210 s (suppCoeffSumDef_2 s) := .mul (.add mvpoly_poly_eq_lem_1986 .abelian_heights_le_lem_14) (.add m .coreArithmeticDef_56)
  have g : AbelianHeightsNs314 7 212 s (99 * (suppCoeffSumDef_2 s + 1)) := .mul .abelian_heights_le_lem_14 (.computable_eq_lem_30 p)
  generalize 99 * (suppCoeffSumDef_2 s + 1) = x at g
  have h : U 35 (U 20 (U 9 (U 9 (U 3 x)))) ≤ U 76 x :=
    MatrixLinearNs192 (b := 41) (MatrixLinearNs192 (b := 21) (MatrixLinearNs192 (b := 12) (MatrixLinearNs192 (b := 3) le_rfl)))
  exact AbelianHeightsNs314.mono (AbelianHeightsNs314.matrix_linear_exists_lem_20 (h.trans (UniformPoints2.PolynomialRingsNs1966.W.polynomial_rings_le_lem_1670 76 x)) g)

theorem core_arithmetic_le_lem_6802 (s : ℕ) : s ≤ mvpoly_poly_eq_lem_10 s ∧ matrix_det_ne_zero_of_lin_indep_lem_4 s < IsMatrixLinearLePred76 s ∧ (U 9 s + 1) ^ s ≤ IsMatrixLinearLePred76 s ∧ U 9 s * ((U 9 s + 1) ^ s + s) ≤ suppCoeffSumDef_2 s ∧ IsMatrixLinearLePred76 s + s ≤ suppCoeffSumDef_2 s ∧
    (s + 2) * IsMatrixLinearLePred76 s ≤ suppCoeffSumDef_2 s ∧ U 9 s + (s + 1) * (mvpoly_poly_eq_lem_10 s + 2) ^ s + mvpoly_poly_eq_lem_10 s + s = matrix_det_ne_zero_of_lin_indep_lem_4 s := by
  have e : U 9 s + (s + 1) * (mvpoly_poly_eq_lem_10 s + 2) ^ s + mvpoly_poly_eq_lem_10 s + s = matrix_det_ne_zero_of_lin_indep_lem_4 s := rfl
  have a : (U 9 s + 1) ^ s ≤ IsMatrixLinearLePred76 s := (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
  exact ⟨(Nat.le_add_right s 2).trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _), Nat.le_self_pow (Nat.succ_ne_zero s) _, a,
    Nat.mul_le_mul (by omega) (by omega), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by omega), e⟩

theorem first (matrix_linear_eq_lem_6916 : UniformPoints2.S.IsMvpolyPolyTotDegExistsPred46) (polynomial_rings_eq_lem_4616 : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138) (va : UniformPoints2.PolynomialRingsNs2042.IsAbsExistsPred164) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {N s c B e : ℕ} {X : Set (Fin N → K)} (cut : UniformBounds.GeneralPosition.CutOutInWeight s X) (h : UniformBounds.GeneralPosition.Dominates e X) (supp_coeff_eq_lem_16 : (s + 2) ^ 2 ^ (N + 16) ≤ c)
    (n1 : s ≤ c) (polynomial_rings_not_lem_24 : c ≤ B) (convexMeasureDef_106 : (N + 1) * (c + 2) ^ N ≤ B) :
    ∃ (L W : Type) (_ : Field L) (_ : Field W) (_ : Algebra K L) (_ : Algebra K W) (ξ : Fin N → L) (d : ℕ) (w : Option (Fin d) → W)
      (M : Finset (Fin N →₀ ℕ)) (M' : Finset (Option (Fin d) →₀ ℕ)) (co : Option (Option (Fin d)) → M → K) (r : M' → K),
      d ≤ N ∧ Nonempty (Fin d) ∧ (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ m ∈ M, m.degree ≤ B) ∧ (∀ m ∈ M', m.degree ≤ B) ∧
      aeval ξ (mvpoly_poly_coeff_ne_zero_lem (co none)) ≠ 0 ∧ (AlgebraicIndependent K fun o => aeval ξ (mvpoly_poly_coeff_ne_zero_lem (co (some (some o)))) / aeval ξ (mvpoly_poly_coeff_ne_zero_lem (co none))) ∧
      aeval (fun o => aeval ξ (mvpoly_poly_coeff_ne_zero_lem (co (some o))) / aeval ξ (mvpoly_poly_coeff_ne_zero_lem (co none))) (mvpoly_poly_coeff_ne_zero_lem r) = 0 ∧ adjoin K (range w) = ⊤ ∧
      AlgebraicIndependent K (w ∘ some) ∧ aeval w (mvpoly_poly_coeff_ne_zero_lem r) = 0 ∧ mvpoly_poly_coeff_ne_zero_lem r ≠ 0 ∧ (∀ m ∈ M', m none ≤ tot_deg_le_lem_72 K w) ∧ GT.GeneralType K W := by
  obtain ⟨L, _, _, ξ₁, a₁, b₁, W, h_step_hyp_42484, -, -, hW, CoreArithmeticNs2152, gt⟩ := h
  obtain ⟨L₀, _, _, j₀, ξ, h_step_hyp_10866, rfl⟩ := gen (k := K) ξ₁
  have hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P =>
    (SetLike.ext_iff.1 (ideal_mem_lem_218 j₀ ξ) P).symm.trans (h_step_hyp_42484 P)
  have le : W ≤ j₀.fieldRange := hW.trans_le (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact div_mem ⟨_, comp_aeval_apply ξ j₀ _⟩ ⟨_, comp_aeval_apply ξ j₀ _⟩))
  have j : W →ₐ[K] L₀ := ((AlgEquiv.ofInjectiveField j₀).symm : j₀.range →ₐ[K] L₀).comp (inclusion le)
  obtain ⟨d, hd, w, absDef_436, primeSpectrumIdealPrimeSpectrumDef_10, hw⟩ := matrix_linear_eq_lem_6916 va K L₀ N s _ ξ cut hξ h_step_hyp_10866 W gt ⟨j⟩
  obtain ⟨a, b, artin_galois_eq_lem_276, cont_sum_eq_lem_2, matrix_linear_eq_lem_4104, hab⟩ := hw j
  have coreArithmeticDef_1900 : j ∘ w = fun o => aeval ξ (a o) / aeval ξ b := _root_.funext hab
  have ind : AlgebraicIndependent K ((j ∘ w) ∘ some) := absDef_436.1.map' j.injective
  have dp : ¬ AlgebraicIndependent K (j ∘ w) := fun i => matrix_linear_eq_of_finrank_lem absDef_436 (.of_comp j i)
  obtain ⟨R, hR, derivDef_48, submoduleDef_244⟩ : ∃ R, polyIdealPrimeDef K (j ∘ w) = Ideal.span {R} ∧ R.degreeOf none = tot_deg_le_lem_72 K (j ∘ w) ∧
      R.totalDegree ≤ (N + 1) * (c + 2) ^ N := by
    rw [coreArithmeticDef_1900] at ind dp ⊢
    exact polynomial_rings_eq_lem_4616 K L₀ N s _ ξ cut hξ h_step_hyp_10866 c n1 (Fin d) a b (fun o => (artin_galois_eq_lem_276 o).trans supp_coeff_eq_lem_16) (cont_sum_eq_lem_2.trans supp_coeff_eq_lem_16) ind dp
  have MatrixLinearNs1918 : R ≠ 0 := fun z => dp (algebraicIndependent_iff.2 fun P hP => by
    have : P ∈ Ideal.span {R} := hR.le hP
    rwa [z, Ideal.mem_span_singleton, zero_dvd_iff] at this)
  have ArtinGaloisNs1956 : R ∈ polyIdealPrimeDef K (j ∘ w) := hR.ge (Ideal.mem_span_singleton_self R)
  obtain ⟨M, co, convexMeasureDef_96, core_arithmetic_le_lem_5014⟩ := box (B := B) (fun o : Option (Option (Fin d)) => o.elim b a) fun o => by
    cases o with
    | none => exact (cont_sum_eq_lem_2.trans supp_coeff_eq_lem_16).trans polynomial_rings_not_lem_24
    | some o => exact ((artin_galois_eq_lem_276 o).trans supp_coeff_eq_lem_16).trans polynomial_rings_not_lem_24
  obtain ⟨M', artin_galois_eq_zero_lem_818, h_step_hyp_28332, h_step_hyp_18000⟩ := box (B := B) (fun _ : Unit => R) fun _ => submoduleDef_244.trans convexMeasureDef_106
  have matrixLinearDef_622 : ∀ m ∈ M', m none ≤ tot_deg_le_lem_72 K w := fun m hm =>
    ((h_step_hyp_28332 m hm).2.elim fun _ h => monomial_le_degreeOf none h).trans (derivDef_48.trans_le (polynomial_rings_le_lem_170 j absDef_436))
  have ArtinGaloisNs2232 : aeval w R = 0 := (ideal_mem_lem_218 j w).le ArtinGaloisNs1956
  rw [coreArithmeticDef_1900] at ind ArtinGaloisNs1956
  have e1 : mvpoly_poly_coeff_ne_zero_lem (co none) = b := core_arithmetic_le_lem_5014 none
  have e2 : ∀ o, mvpoly_poly_coeff_ne_zero_lem (co (some o)) = a o := fun o => core_arithmetic_le_lem_5014 (some o)
  have matrix_linear_eq_lem_9940 : mvpoly_poly_coeff_ne_zero_lem (artin_galois_eq_zero_lem_818 ()) = R := h_step_hyp_18000 ()
  refine ⟨L₀, W, inferInstance, inferInstance, inferInstance, inferInstance, ξ, d, w, M, M', co, artin_galois_eq_zero_lem_818 (), hd, absDef CoreArithmeticNs2152 absDef_436, hξ,
    fun m hm => (convexMeasureDef_96 m hm).1, fun m hm => (h_step_hyp_28332 m hm).1, ?_⟩
  simp only [e1, e2, matrix_linear_eq_lem_9940]
  exact ⟨matrix_linear_eq_lem_4104, ind, ArtinGaloisNs1956, primeSpectrumIdealPrimeSpectrumDef_10, absDef_436.1, ArtinGaloisNs2232, MatrixLinearNs1918, matrixLinearDef_622, gt⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_14 {K L : Type} [Field K] [Field L] [Algebra K L] {N d : ℕ} {X : Set (Fin N → K)} {ξ : Fin N → L}
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (A : Option (Option (Fin d)) → MvPolynomial (Fin N) K) (o : Fin d)
    {R : MvPolynomial (Option (Fin d)) K} (ind : AlgebraicIndependent K fun o => aeval ξ (A (some (some o))) / aeval ξ (A none))
    (hR : aeval (fun o => aeval ξ (A (some o)) / aeval ξ (A none)) R = 0)
    (H : ∀ (W : Type) [Field W] [Algebra K W] (v : Option (Fin d) → W), adjoin K (range v) = ⊤ → AlgebraicIndependent K (v ∘ some) →
      aeval v R = 0 → GT.GeneralType K W) : ∃ e, UniformBounds.GeneralPosition.Dominates e X := by
  obtain ⟨f, hf⟩ := IsWittSubspaceLtPred2 d (d + 1 + ∑ o, (A o).totalDegree) (by omega)
  have dA : ∀ o, (A o).totalDegree ≤ d + 1 + ∑ o, (A o).totalDegree := fun o =>
    (Finset.single_le_sum (f := fun o => (A o).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin d) → L, u = fun o => aeval ξ (A (some o)) / aeval ξ (A none) := ⟨_, rfl⟩
  have e0 : adjoin K (range u) = adjoin K (range fun i => aeval ξ (A (some (f i))) / aeval ξ (A none)) := by
    rw [← hf.range_comp u, hu]
    rfl
  have matrix_linear_ne_zero_lem_490 : AlgebraicIndependent K (u ∘ some) := by
    rw [hu]
    exact ind
  rw [← hu] at hR
  obtain ⟨v, absMeasurableDef, core_arithmetic_eq_lem_15176⟩ := top (k := K) u rfl
  have e1 : (adjoin K (range u)).val ∘ v = u := _root_.funext core_arithmetic_eq_lem_15176
  refine ⟨_, L, inferInstance, inferInstance, ξ, fun i => A (some (f i)), A none, adjoin K (range u), hξ, fun i => dA _, dA _, e0,
    fun h => ?_, H _ v absMeasurableDef (.of_comp (adjoin K (range u)).val ?_) ((ideal_mem_lem_218 (adjoin K (range u)).val v).le ?_)⟩
  · obtain ⟨x, hx⟩ := mem_bot.1 (h.le (subset_adjoin _ _ ⟨some o, rfl⟩))
    exact matrix_linear_ne_zero_lem_490.transcendental o (by
      have := isAlgebraic_algebraMap (A := L) x
      rwa [hx] at this)
  · rw [← Function.comp_assoc, e1]
    exact matrix_linear_ne_zero_lem_490
  · rw [e1]
    exact hR

set_option maxHeartbeats 400000 in
theorem mid (matrix_linear_eq_lem_6916 : UniformPoints2.S.IsMvpolyPolyTotDegExistsPred46) (polynomial_rings_eq_lem_4616 : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138) (artin_galois_eq_lem_3756 : UniformPoints2.Y.IsMvpolyPolyDegNeZeroPred2) (down : UniformBounds.MatrixLinearNs2428) (sub : UniformBounds.IsMatrixLinearEqPred912) (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502)
    (h_step_hyp_17284 : MatrixLinearNs2212.IsIdealSubmodulePrimeExistsPred) (cmp : MatrixLinearNs2212.IsMatrixLinearEqPred1446) (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) (va : UniformPoints2.PolynomialRingsNs2042.IsAbsExistsPred164) {K ι : Type} [Field K] [Algebra ArtinGaloisStruct462 K]
    [IsAlgClosed K] [Uncountable K] [Fintype ι] {N s c B m g e : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) ArtinGaloisStruct462)} {κ η : ι → K}
    (hs : card ι + N ≤ s) (hT : ∀ A ∈ T, PolynomialRingsNs8 s A) (hη : MatrixLinearNs2212.CoreArithmeticNs930 s η) (hκ : MatrixLinearNs2212.CoreArithmeticNs4008 (U 35 (U 20 (U 9 (U 9 (U 3 g))))) (polyIdealPrimeDef ArtinGaloisStruct462 η) κ)
    (h : UniformBounds.GeneralPosition.Dominates e (UniformPoints2.Y.matrix_norm_sum_eq_lem T κ)) (hm : (B + 1) ^ (s + 1) ≤ m) (polynomial_rings_le_lem_1608 : 9 * ((s + 2) * m + m + s + B) + 9 ≤ g)
    (n : (s + 2) ^ 2 ^ (N + 16) ≤ c ∧ s ≤ c ∧ c ≤ B ∧ (N + 1) * (c + 2) ^ N ≤ B ∧
      9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) : ∃ e, UniformBounds.GeneralPosition.Dominates e (UniformPoints2.Y.matrix_norm_sum_eq_lem T η) := by
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  have : Countable ArtinGaloisStruct462 := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ ArtinGaloisStruct462).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  have cut : UniformBounds.GeneralPosition.CutOutInWeight s (UniformPoints2.Y.matrix_norm_sum_eq_lem T κ) := ⟨ev κ '' T, by
    rintro _ ⟨A, a, rfl⟩
    exact (artin_galois_eventually_lem_26 κ A).trans (hT A a).1, Set.ext fun x => by
      simp only [UniformPoints2.Y.matrix_norm_sum_eq_lem, mem_setOf_eq, forall_mem_image, mvpoly_poly_tot_deg_le_lem_200]⟩
  obtain ⟨L, W, _, _, _, _, ξ, d, w, M, M', co, r, hd, ⟨o⟩, hξ, convexMeasureDef_96, h_step_hyp_28332, matrix_linear_eq_lem_4104, ind, ArtinGaloisNs1956, primeSpectrumIdealPrimeSpectrumDef_10, IsSumEqZeroPred24, ArtinGaloisNs2232, MatrixLinearNs1918, matrixLinearDef_622, gt⟩ :=
    first matrix_linear_eq_lem_6916 polynomial_rings_eq_lem_4616 va cut h n.1 n.2.1 n.2.2.1 n.2.2.2.1
  have pr := complex_analytic_eq_zero_of_mvpoly_poly_lem_12 matrix_linear_eq_of_mvpoly_poly_lem_274 matrixMatrixDef_114 h_step_hyp_17284 (g := g) (X := UniformPoints2.Y.matrix_norm_sum_eq_lem T κ) (κ := κ) (η := η) (by simpa using hs) hT n.2.2.2.2
    ((hκ.matrix_linear_le_lem_2338 (MatrixLinearNs2212.CoreArithmeticNs4008.self η)).norm_sum_le_lem ((core_arithmetic_le_lem_1462 20 _).trans (core_arithmetic_le_lem_1462 35 _))) (fun _ => Iff.rfl) hξ
  clear n
  have g1 : g ≤ U 9 (U 9 (U 3 g)) := (core_arithmetic_le_lem_1462 3 g).trans ((core_arithmetic_le_lem_1462 9 _).trans (core_arithmetic_le_lem_1462 9 _))
  have matrixDef_390 : card M ≤ m := (card_le_of_matrix_lem_2 convexMeasureDef_96).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  have cM' : card M' ≤ m := (card_le_of_matrix_lem_2 h_step_hyp_28332).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  clear hm
  have val_fld_2010 : card (Option (Option (Fin d)) × M ⊕ M') ≤ (s + 2) * m + m := by
    rw [Fintype.card_sum, Fintype.card_prod]
    exact add_le_add (Nat.mul_le_mul (by simp; omega) matrixDef_390) cM'
  generalize (s + 2) * m = q at polynomial_rings_le_lem_1608 val_fld_2010
  obtain ⟨c', matrix_linear_le_lem_2338, le'⟩ := matrix_linear_mem_lem_1994 cmp h_step_hyp_45510 (fun k E _ _ _ _ _ _ => UniformPoints2.CoreArithmeticNs510.Y.IsCoreArithmeticEqPred10 k K E)
    (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r) (by omega) (hη.mono (by omega)) hκ
  obtain ⟨L', _, _, val_fld_48, h_step_hyp_25460, -⟩ := mvpolyPolySumDef (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0})
  have h_step_hyp_30254 : ∀ P, aeval val_fld_48 P = 0 ↔ ∀ x ∈ UniformPoints2.Y.matrix_norm_sum_eq_lem T η, eval x P = 0 := fun P => (SetLike.ext_iff.1 h_step_hyp_25460 P).trans (by
    simp only [mem_vanishingIdeal_iff, aeval_eq_eval, UniformPoints2.Y.matrix_norm_sum_eq_lem])
  have c0 : card (ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) = card ι + card (Option (Option (Fin d)) × M ⊕ M') := Fintype.card_sum
  have c1 : card (Fin N) = N := Fintype.card_fin N
  have c2 : card (Fin d) = d := Fintype.card_fin d
  obtain ⟨matrix_linear_ne_zero_lem_490, hR'⟩ := mvpoly_poly_eq_lem_4 matrix_linear_eq_of_mvpoly_poly_lem_274 matrixMatrixDef_114 (τ := ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) (M := M) (M' := M') (g := g) (T := T)
    (X := UniformPoints2.Y.matrix_norm_sum_eq_lem T κ) (X' := UniformPoints2.Y.matrix_norm_sum_eq_lem T η) (ξ := ξ) (val_fld_48 := val_fld_48)
    (z := Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) (z' := Sum.elim η c')
    Sum.inl (fun o m => Sum.inr (Sum.inl (o, m))) (fun m => Sum.inr (Sum.inr m))
    (fun A h => (hT A h).mono (by omega)) (fun m hm => (convexMeasureDef_96 m hm).trans_lt (by omega))
    (fun m hm => (h_step_hyp_28332 m hm).trans_lt (by omega)) (by omega) matrix_linear_le_lem_2338 (fun _ => Iff.rfl) hξ (fun _ => Iff.rfl) h_step_hyp_30254 matrix_linear_eq_lem_4104 ind ArtinGaloisNs1956
  refine matrix_linear_prop_of_mvpoly_poly_lem_14 h_step_hyp_30254 (fun o => mvpoly_poly_coeff_ne_zero_lem (Sum.elim η c' ∘ fun m : M => Sum.inr (Sum.inl (o, m)))) o matrix_linear_ne_zero_lem_490 hR' fun W' _ _ v absMeasurableDef core_arithmetic_iff_lem_206 artinGaloisDef_98 =>
    artin_galois_prop_lem_2356 artin_galois_eq_lem_3756 down sub (r := r) (r' := Sum.elim η c' ∘ fun m : M' => Sum.inr (Sum.inr m)) primeSpectrumIdealPrimeSpectrumDef_10 absMeasurableDef IsSumEqZeroPred24 core_arithmetic_iff_lem_206 (fun P hP => ?_) ArtinGaloisNs2232 artinGaloisDef_98 MatrixLinearNs1918 matrixLinearDef_622 gt
  exact (aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) P).symm.trans
    (le' ((aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim η c') P).trans hP))

theorem artin_galois_prop_lem_316 (matrix_linear_eq_lem_6916 : UniformPoints2.S.IsMvpolyPolyTotDegExistsPred46) (polynomial_rings_eq_lem_4616 : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138) (artin_galois_eq_lem_3756 : UniformPoints2.Y.IsMvpolyPolyDegNeZeroPred2) (down : UniformBounds.MatrixLinearNs2428) (sub : UniformBounds.IsMatrixLinearEqPred912) (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502)
    (h_step_hyp_17284 : MatrixLinearNs2212.IsIdealSubmodulePrimeExistsPred) (cmp : MatrixLinearNs2212.IsMatrixLinearEqPred1446) (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) : UniformPoints2.Y.IsPolynomialRingsExistsPred126 := by
  intro va
  refine ⟨fun s => U 35 (U 20 (U 9 (U 9 (U 3 (99 * (suppCoeffSumDef_2 s + 1)))))), bound, ?_⟩
  intro s K ι _ _ _ _ _ N T κ hs hT η hη hκ h
  obtain ⟨e, h⟩ := h
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756, polynomial_rings_le_lem_1080, val_fld_6070⟩ := core_arithmetic_le_lem_6802 s
  have deriv_norm_integral_le_lem : N ≤ s := (Nat.le_add_left N _).trans hs
  have h_ne_zero_hyp_1104 : (N + 1) * (mvpoly_poly_eq_lem_10 s + 2) ^ N ≤ (s + 1) * (mvpoly_poly_eq_lem_10 s + 2) ^ s :=
    Nat.mul_le_mul (Nat.succ_le_succ deriv_norm_integral_le_lem) (Nat.pow_le_pow_right (Nat.succ_pos _) deriv_norm_integral_le_lem)
  have h_le_hyp_3226 : (s + 2) ^ 2 ^ (N + 16) ≤ mvpoly_poly_eq_lem_10 s :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right deriv_norm_integral_le_lem 16))
  refine mid matrix_linear_eq_lem_6916 polynomial_rings_eq_lem_4616 artin_galois_eq_lem_3756 down sub matrix_linear_eq_of_mvpoly_poly_lem_274 matrixMatrixDef_114 h_step_hyp_17284 cmp h_step_hyp_45510 va (c := mvpoly_poly_eq_lem_10 s) (B := matrix_det_ne_zero_of_lin_indep_lem_4 s) (m := IsMatrixLinearLePred76 s) (g := 99 * (suppCoeffSumDef_2 s + 1)) hs hT hη hκ h
    le_rfl ?_ ⟨h_le_hyp_3226, n1, ?_, h_ne_zero_hyp_1104.trans ?_, ?_⟩
  all_goals
    clear h_ne_zero_hyp_1104 h_le_hyp_3226 hκ
    omega

end UniformPoints2.ArtinGaloisNs2566.Y
