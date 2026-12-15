module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEq
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphNe
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88

open scoped ContDiff

private def polynomialRingsDef_348 (i : combinatoricsGraphDef_252 g) (r : ℂ) (x : combinatoricsGraphDef_252 g → ℂ) : combinatoricsGraphDef_252 g → ℂ :=
  fun k => (if k = i then r else 1) * x k

private theorem polynomial_rings_ne_lem_40 (i : combinatoricsGraphDef_252 g) (r : ℂ) : ContDiff ℂ ∞ (polynomialRingsDef_348 i r) := by
  refine contDiff_pi.2 fun k => ?_
  unfold polynomialRingsDef_348
  fun_prop

private theorem polynomial_rings_prop_lem_108 {i : combinatoricsGraphDef_252 g} (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    Set.MapsTo (polynomialRingsDef_348 i r) (absDef_116 g) (absDef_116 g) := by
  intro x hx
  have h : matrixDef_182 (fun s => polynomialRingsDef_348 i r x (.inl s)) = matrixDef_182 fun s => x (.inl s) := by
    simp only [matrixDef_182, polynomialRingsDef_348]
    congr 1
    funext p
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hi p).symm), one_mul]
  show Siegel (matrixDef_182 _)
  rw [h]
  exact hx

private def polynomialRingsDef_604 (i : combinatoricsGraphDef_252 g) (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    combinatoricsGraphDef_514 g →ₐ[ℂ] combinatoricsGraphDef_514 g :=
  MatrixLinearNs2920.matrixLinearDef_40 (polynomialRingsDef_348 i r) (polynomial_rings_ne_lem_40 i r).contDiffOn (polynomial_rings_prop_lem_108 hi r)

private theorem polynomial_rings_eq_lem_4576 (i : combinatoricsGraphDef_252 g) {r : ℂ} (hr : r ≠ 0) (x : combinatoricsGraphDef_252 g → ℂ) :
    polynomialRingsDef_348 i r (polynomialRingsDef_348 i r⁻¹ x) = x := by
  funext k
  simp only [polynomialRingsDef_348]
  split_ifs
  · exact mul_inv_cancel_left₀ hr (x k)
  · rw [one_mul, one_mul]

private theorem inj_prop_lem_236 {i : combinatoricsGraphDef_252 g} (hi : ∀ p, i ≠ .inl (some p)) {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (polynomialRingsDef_604 i hi r) := by
  intro f f' h
  refine Subtype.ext (funext fun x => ?_)
  have h1 : f.1 ⟨polynomialRingsDef_348 i r (polynomialRingsDef_348 i r⁻¹ x), polynomial_rings_prop_lem_108 hi r (polynomial_rings_prop_lem_108 hi r⁻¹ x.2)⟩ =
      f'.1 ⟨polynomialRingsDef_348 i r (polynomialRingsDef_348 i r⁻¹ x), polynomial_rings_prop_lem_108 hi r (polynomial_rings_prop_lem_108 hi r⁻¹ x.2)⟩ :=
    congrArg (fun f : combinatoricsGraphDef_514 g => f.1 ⟨polynomialRingsDef_348 i r⁻¹ x, polynomial_rings_prop_lem_108 hi r⁻¹ x.2⟩) h
  have hx : (⟨polynomialRingsDef_348 i r (polynomialRingsDef_348 i r⁻¹ x), polynomial_rings_prop_lem_108 hi r (polynomial_rings_prop_lem_108 hi r⁻¹ x.2)⟩ :
      absDef_116 g) = x := Subtype.ext (polynomial_rings_eq_lem_4576 i hr x)
  rwa [hx] at h1

private def schemesCurvesDef_62 (φ : combinatoricsGraphDef_514 g →+* combinatoricsGraphDef_514 g) (hφ : Function.Injective φ) :
    CoreArithmeticStruct348 g →+* CoreArithmeticStruct348 g :=
  IsFractionRing.lift (g := (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)).comp φ)
    ((IsFractionRing.injective _ _).comp hφ)

private theorem polynomial_rings_eq_of_inj_lem_36 (φ : combinatoricsGraphDef_514 g →+* combinatoricsGraphDef_514 g) (hφ : Function.Injective φ)
    (f : combinatoricsGraphDef_514 g) : schemesCurvesDef_62 φ hφ (algebraMap _ _ f) = algebraMap _ _ (φ f) :=
  IsFractionRing.lift_algebraMap _ _

private theorem polynomial_rings_eq_lem_622 (F : combinatoricsGraphDef_64 g) :
    injDef_124 g F = algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_602 g F) := rfl

private theorem polynomial_rings_eq_lem_6670 (F : combinatoricsGraphDef_64 g) :
    coreArithmeticDef_1292 g (algebraMap _ _ F) = injDef_124 g F :=
  IsFractionRing.lift_algebraMap _ _

private theorem polynomial_rings_eq_of_inj_lem_8 (φ : combinatoricsGraphDef_514 g →+* combinatoricsGraphDef_514 g) (hφ : Function.Injective φ)
    (h : ∀ F, φ (combinatoricsGraphDef_602 g F) = combinatoricsGraphDef_602 g F) (x : FractionRing (combinatoricsGraphDef_64 g)) :
    schemesCurvesDef_62 φ hφ (coreArithmeticDef_1292 g x) = coreArithmeticDef_1292 g x := by
  have : (schemesCurvesDef_62 φ hφ).comp (coreArithmeticDef_1292 g) = coreArithmeticDef_1292 g :=
    IsFractionRing.ringHom_ext (A := combinatoricsGraphDef_64 g) fun F => by
      rw [RingHom.comp_apply, polynomial_rings_eq_lem_6670, polynomial_rings_eq_lem_622, polynomial_rings_eq_of_inj_lem_36, h]
  exact congrArg (fun ψ : FractionRing (combinatoricsGraphDef_64 g) →+* CoreArithmeticStruct348 g => ψ x) this

private theorem polynomial_rings_eq_lem_1578 {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K) (σ : K →+* K)
    {A B : K} (hB : B ≠ 0) (hA : σ (D A) = D (σ A)) (hB' : σ (D B) = D (σ B)) :
    σ (D (A / B)) = D (σ (A / B)) := by
  have key : ∀ {A B : K}, B ≠ 0 → D (A / B) * B = D A - A / B * D B := by
    intro A B hB
    have h1 : D (A / B * B) = A / B * D B + B * D (A / B) := D.leibniz (A / B) B
    rw [div_mul_cancel₀ _ hB] at h1
    rw [h1]
    ring
  have h_ne_zero_hyp_1136 : σ B ≠ 0 := (map_ne_zero σ).2 hB
  apply mul_right_cancel₀ h_ne_zero_hyp_1136
  rw [map_div₀ σ A B, key h_ne_zero_hyp_1136, ← map_mul σ, key hB, map_sub, map_mul, map_div₀ σ A B, hA, hB']

private theorem polynomial_rings_eq_of_inj_lem_28 (φ : combinatoricsGraphDef_514 g →+* combinatoricsGraphDef_514 g) (hφ : Function.Injective φ)
    (j : Fin g) (h : ∀ f, φ (combinatoricsGraphDef_480 j f) = combinatoricsGraphDef_480 j (φ f)) (x : CoreArithmeticStruct348 g) :
    schemesCurvesDef_62 φ hφ (coreArithmeticDef_2636 j x) = coreArithmeticDef_2636 j (schemesCurvesDef_62 φ hφ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := combinatoricsGraphDef_514 g) x
  have hD : ∀ f, coreArithmeticDef_2636 j (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) f) =
      algebraMap _ _ (combinatoricsGraphDef_480 j f) := matrix_linear_eq_zero_lem_1430 j
  have hc : ∀ f, schemesCurvesDef_62 φ hφ (coreArithmeticDef_2636 j (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) f)) =
      coreArithmeticDef_2636 j (schemesCurvesDef_62 φ hφ (algebraMap _ _ f)) := by
    intro f
    rw [hD, polynomial_rings_eq_of_inj_lem_36, polynomial_rings_eq_of_inj_lem_36, h, hD]
  exact polynomial_rings_eq_lem_1578 _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (hc a) (hc b)

private theorem polynomial_rings_eq_lem_6724 (hi : ∀ p, (.inr none : combinatoricsGraphDef_252 g) ≠ .inl (some p)) (r : ℂ)
    (F : combinatoricsGraphDef_64 g) : polynomialRingsDef_604 (.inr none) hi r (combinatoricsGraphDef_602 g F) = combinatoricsGraphDef_602 g F := by
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨_, _⟩ = F.1 ⟨_, _⟩
  refine congrArg F.1 (Subtype.ext (funext fun s => ?_))
  show polynomialRingsDef_348 (.inr none) r x.1 (.inl s) = x.1 (.inl s)
  simp [polynomialRingsDef_348]

private theorem polynomial_rings_eq_lem_798 (hi : ∀ p, (.inr none : combinatoricsGraphDef_252 g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    polynomialRingsDef_604 (.inr none) hi r (combinatoricsGraphDef_348 M c) = algebraMap ℂ _ r * combinatoricsGraphDef_348 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show polynomialRingsDef_348 (.inr none) r x.1 (.inr none) *
      matrixDef_900 0 M (matrixDef_182 fun s => polynomialRingsDef_348 (.inr none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => polynomialRingsDef_348 (.inr none) r x.1 (.inr (some j))) c =
    r * (x.1 (.inr none) * matrixDef_900 0 M (matrixDef_182 fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c)
  simp only [polynomialRingsDef_348]
  simp
  ring

private theorem polynomial_rings_eq_lem_428 (hi : ∀ p, (.inl none : combinatoricsGraphDef_252 g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    polynomialRingsDef_604 (.inl none) hi r (combinatoricsGraphDef_348 M c) = combinatoricsGraphDef_348 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show polynomialRingsDef_348 (.inl none) r x.1 (.inr none) *
      matrixDef_900 0 M (matrixDef_182 fun s => polynomialRingsDef_348 (.inl none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => polynomialRingsDef_348 (.inl none) r x.1 (.inr (some j))) c =
    x.1 (.inr none) * matrixDef_900 0 M (matrixDef_182 fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c
  simp [polynomialRingsDef_348, matrixDef_182]

private theorem polynomial_rings_eq_lem_3708 (hi : ∀ p, (.inl none : combinatoricsGraphDef_252 g) ≠ .inl (some p)) (r : ℂ)
    {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) :
    polynomialRingsDef_604 (.inl none) hi r (combinatoricsGraphDef_602 g F) = algebraMap ℂ _ (r ^ d) * combinatoricsGraphDef_602 g F := by
  obtain ⟨f, hf⟩ := hF
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨fun s => polynomialRingsDef_348 (.inl none) r x.1 (.inl s), _⟩ = r ^ d * F.1 ⟨fun s => x.1 (.inl s), x.2⟩
  rw [hf, hf]
  simp [polynomialRingsDef_348, matrixDef_182, mul_pow]
  ring

private theorem polynomial_rings_eq_lem_1128 (hi : ∀ p, (.inl none : combinatoricsGraphDef_252 g) ≠ .inl (some p))
    (r : ℂ) (j : Fin g) (f : combinatoricsGraphDef_514 g) :
    polynomialRingsDef_604 (.inl none) hi r (combinatoricsGraphDef_480 j f) = combinatoricsGraphDef_480 j (polynomialRingsDef_604 (.inl none) hi r f) := by
  refine Subtype.ext (funext fun x => ?_)
  set v : combinatoricsGraphDef_252 g → ℂ := Pi.single (.inr (some j)) 1 with core_arithmetic_eq_lem_15176
  have matrixLinearDef_1242 : ∀ u : ℂ, polynomialRingsDef_348 (.inl none) r (x.1 + u • v) = polynomialRingsDef_348 (.inl none) r x.1 + u • v := by
    intro u
    funext k
    simp only [polynomialRingsDef_348, Pi.add_apply, Pi.smul_apply, smul_eq_mul, core_arithmetic_eq_lem_15176]
    split_ifs with hk
    · subst hk
      simp
    · ring
  have hm := polynomial_rings_prop_lem_108 hi r x.2
  have hd : (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v (polynomialRingsDef_604 (.inl none) hi r f)).1 x =
      (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v f).1 ⟨polynomialRingsDef_348 (.inl none) r x.1, hm⟩ := by
    refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _
      (F := fun y => MatrixLinearNs2920.extend_2 f (polynomialRingsDef_348 (.inl none) r y))
      (fun y => (MatrixLinearNs2920.matrix_linear_eq_lem_10724 f _).symm) x ?_
    rw [MatrixLinearNs2920.matrix_linear_eq_lem_3016]
    simp only [matrixLinearDef_1242]
    have hl : HasDerivAt (fun u : ℂ => polynomialRingsDef_348 (.inl none) r x.1 + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (polynomialRingsDef_348 (.inl none) r x.1)
    have hF : HasFDerivAt (MatrixLinearNs2920.extend_2 f) (fderiv ℂ (MatrixLinearNs2920.extend_2 f) (polynomialRingsDef_348 (.inl none) r x.1))
        (polynomialRingsDef_348 (.inl none) r x.1 + (0 : ℂ) • v) := by
      simpa using (MatrixLinearNs2920.diff_prop_lem_32 f hm).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℂ) hl
  show (2 * Real.pi * I : ℂ)⁻¹ * (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v f).1 ⟨_, hm⟩ =
    (2 * Real.pi * I : ℂ)⁻¹ * (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v (polynomialRingsDef_604 (.inl none) hi r f)).1 x
  rw [hd]


private theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {ι R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {H : MvPolynomial ι R} {m : ℕ} (hH : H.IsHomogeneous m) (c : S) (y : ι → S) :
    MvPolynomial.aeval (fun a => c * y a) H = c ^ m * MvPolynomial.aeval y H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : (∑ i ∈ d.support, d i) = m := by
    have h := hH (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem MatrixLinearNs1776.polynomial_rings_prop_lem_336 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (T : MatrixLinearNs1776 g M c B) :
    IsMvpolyPolyIdealEqZeroPred10 B (coreArithmeticDef_2682 (g := g) M) := by
  classical
  intro G hG m
  have hi : ∀ p, (.inr none : combinatoricsGraphDef_252 g) ≠ .inl (some p) := fun p h => by cases h
  set y := coreArithmeticDef_2682 (g := g) M with hy
  set N := G.totalDegree
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ t : ℂ, t ≠ 0 → ∑ n ∈ Finset.range (N + 1),
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (CoreArithmeticStruct348 g) t ^ n = 0 := by
    intro t ht
    set σ := schemesCurvesDef_62 (polynomialRingsDef_604 (.inr none) hi t).toRingHom (inj_prop_lem_236 hi ht)
    have h_ne_zero_hyp_1136 : ∀ b : B, σ (algebraMap B (CoreArithmeticStruct348 g) b) = algebraMap B (CoreArithmeticStruct348 g) b := by
      intro b
      obtain ⟨x, hx⟩ := T.mem_range b
      rw [← hx]
      exact polynomial_rings_eq_of_inj_lem_8 _ _ (polynomial_rings_eq_lem_6724 hi t) x
    let h_step_hyp_53762 : CoreArithmeticStruct348 g →ₐ[B] CoreArithmeticStruct348 g := { σ with commutes' := h_ne_zero_hyp_1136 }
    have h_step_hyp_11542 : ∀ a, h_step_hyp_53762 (y a) = algebraMap ℂ (CoreArithmeticStruct348 g) t * y a := by
      intro a
      show σ (algebraMap _ _ (combinatoricsGraphDef_348 M a)) = _
      rw [polynomial_rings_eq_of_inj_lem_36]
      show algebraMap _ _ (polynomialRingsDef_604 (.inr none) hi t (combinatoricsGraphDef_348 M a)) = _
      rw [polynomial_rings_eq_lem_798, map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h1 : h_step_hyp_53762 (MvPolynomial.aeval y G) = MvPolynomial.aeval (fun a => algebraMap ℂ (CoreArithmeticStruct348 g) t * y a) G := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [h_step_hyp_11542]
    rw [hG, map_zero] at h1
    have h2 : MvPolynomial.aeval (fun a => algebraMap ℂ (CoreArithmeticStruct348 g) t * y a) G = ∑ n ∈ Finset.range (N + 1),
        MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (CoreArithmeticStruct348 g) t ^ n := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [matrix_linear_eq_of_mvpoly_poly_lem_186 (MvPolynomial.homogeneousComponent_isHomogeneous n G), mul_comm]
    exact h2.symm.trans h1.symm
  set P : Polynomial (CoreArithmeticStruct348 g) := ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G)) with hP
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (algebraMap ℂ (CoreArithmeticStruct348 g)) '' {t | t ≠ 0} ⊆ {x | P.IsRoot x} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact nat_deg_eq_of_mvpoly_poly_lem_12 t ht
  have hinf : ((algebraMap ℂ (CoreArithmeticStruct348 g)) '' {t : ℂ | t ≠ 0}).Infinite :=
    Set.Infinite.image (fun _ _ _ _ h => (algebraMap ℂ (CoreArithmeticStruct348 g)).injective h)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono witt_subspace_prop_of_mvpoly_poly_lem_138)
  by_cases hm : m ≤ N
  · have h := congrArg (fun p : Polynomial (CoreArithmeticStruct348 g) => p.coeff m) hP0
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hm] using h
  · rw [MvPolynomial.homogeneousComponent_eq_zero (φ := G) (n := m) (by omega), map_zero]

private def polynomialRingsDef_88 (α : Fin g → ℝ) (β : Fin g → ℂ) (x : matrixDef_596 g → ℂ) : combinatoricsGraphDef_252 g → ℂ :=
  Sum.elim x fun o => o.elim (x none * matrixDef_738 (matrixDef_182 x) β α)
    fun j => (matrixDef_182 x *ᵥ fun k => (α k : ℂ)) j + β j

private theorem abs_sum_eq_lem_2 (α : Fin g → ℝ) (β : Fin g → ℂ) : ContDiff ℂ ∞ (polynomialRingsDef_88 α β) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with s | _ | j
  · exact contDiff_apply ℂ ℂ s
  · have h : (fun x : matrixDef_596 g → ℂ => polynomialRingsDef_88 α β x (.inr none)) = fun x => x none *
        exp (Real.pi * I * ∑ p, x (some p) * (2 * ((α p.1.1 : ℂ) * α p.1.2)) +
          2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ β)) := by
      funext x
      simp only [polynomialRingsDef_88, Sum.elim_inr, Option.elim, matrixDef_738, matrixDef_182, sum_eq_lem_2342]
    rw [h]
    fun_prop
  · have h : (fun x : matrixDef_596 g → ℂ => polynomialRingsDef_88 α β x (.inr (some j))) = fun x =>
        ∑ k, (∑ p, x (some p) * matrixDef_632 p j k) * (α k : ℂ) + β j := by
      funext x
      simp [polynomialRingsDef_88, matrixDef_182, IsMatrixSumLePred2, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [h]
    fun_prop

private theorem polynomial_rings_prop_lem_1500 (α : Fin g → ℝ) (β : Fin g → ℂ) :
    Set.MapsTo (polynomialRingsDef_88 α β) (absDef_104 g) (absDef_116 g) := fun _ hx => hx

private def polynomialRingsDef_380 (α : Fin g → ℝ) (β : Fin g → ℂ) : combinatoricsGraphDef_514 g →ₐ[ℂ] combinatoricsGraphDef_64 g :=
  MatrixLinearNs2920.matrixLinearDef_40 (polynomialRingsDef_88 α β) (abs_sum_eq_lem_2 α β).contDiffOn (polynomial_rings_prop_lem_1500 α β)

private theorem polynomial_rings_eq_lem_2348 (α : Fin g → ℝ) (β : Fin g → ℂ) (F : combinatoricsGraphDef_64 g) :
    polynomialRingsDef_380 α β (combinatoricsGraphDef_602 g F) = F := rfl

private theorem polynomial_rings_eq_of_matrix_lem_16 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (A α : Fin g → ℝ)
    (β w : Fin g → ℂ) :
    matrixDef_738 τ β α * matrixSumMatrixDef_30 0 τ A (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j) =
      exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ w))) * matrixSumMatrixDef_30 0 τ (A + α) (fun j => β j + w j) := by
  have h1 := combinatorics_graph_eq_of_matrix_lem_50 hτ A α (fun j => β j + w j)
  have h2 := combinatorics_graph_eq_of_matrix_lem_122 τ β w 1 α
  rw [one_smul, mul_one] at h2
  have h_step_hyp_24144 : (fun j => β j + w j) + τ *ᵥ (fun j => (α j : ℂ)) =
      fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j := by
    funext j
    simp only [Pi.add_apply]
    ring
  have hw : (fun j => β j + w j) = β + w := rfl
  rw [h1, h_step_hyp_24144, hw, h2, mul_comm (matrixDef_738 τ β α) (cexp _), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

private theorem polynomial_rings_eq_lem_3746 {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * q / (8 * M ^ 2)) = matrixLinearDef_1310 M ^ n := by
  have hm : (0 : ℤ) < 8 * M ^ 2 := by positivity
  refine ⟨(q % (8 * M ^ 2)).toNat, ?_⟩
  have hq : (q : ℂ) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ) := by
    have h0 : (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) = ((q % (8 * M ^ 2) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')]
    rw [h0]
    have h := Int.emod_add_mul_ediv q (8 * M ^ 2)
    exact_mod_cast h.symm
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul, hq]
  have he : 2 * Real.pi * I * ((((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ)) /
      (8 * M ^ 2) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) +
        ((q / (8 * M ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem polynomial_rings_exists_lem_390 {M : ℕ} (hM : 0 < M) (a' b' : Fin g → ℤ)
    (a : CoreArithmeticNs3768 g M) : ∃ (c : CoreArithmeticNs3768 g M) (n : ℕ),
      (∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((a.1 j : ℕ) : ℤ) + a' j [ZMOD M] ∧
        ((c.2 j : ℕ) : ℤ) ≡ ((a.2 j : ℕ) : ℤ) + b' j [ZMOD M]) ∧
      polynomialRingsDef_380 (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) (combinatoricsGraphDef_348 M a) =
        algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M ^ n) * matrixSumMatrixDef_10 M c := by
  obtain ⟨c, k, hc, hθ⟩ := matrix_exists_lem_310 hM (fun j => ((a.1 j : ℕ) : ℤ) + a' j)
    (fun j => ((a.2 j : ℕ) : ℤ) + b' j)
  set S : ℤ := ∑ j, a' j * ((a.2 j : ℕ) : ℤ) with hS
  obtain ⟨n, hn⟩ := polynomial_rings_eq_lem_3746 hM (8 * M * k - 8 * S)
  refine ⟨c, n, hc, Subtype.ext (funext fun x => ?_)⟩
  set α : Fin g → ℝ := fun j => (a' j : ℝ) / M with hα
  set β : Fin g → ℂ := fun j => (b' j : ℂ) / M with hβ
  set τ := matrixDef_182 x.1 with h_step_hyp_22742
  have hτ : τ.IsSymm := x.2.1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  show x.1 none * matrixDef_738 τ β α *
      matrixDef_900 0 M τ ((1 : ℂ) • fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j) a =
    matrixLinearDef_1310 M ^ n * (x.1 none * matrixDef_900 0 M τ 0 c)
  rw [one_smul]
  show x.1 none * matrixDef_738 τ β α * matrixSumMatrixDef_30 0 τ (fun j => ((a.1 j : ℕ) : ℝ) / M)
      (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + ((a.2 j : ℕ) : ℂ) / M) = _
  rw [mul_assoc, polynomial_rings_eq_of_matrix_lem_16 hτ]
  have hA : (fun j => ((a.1 j : ℕ) : ℝ) / M) + α = fun j => ((((a.1 j : ℕ) : ℤ) + a' j : ℤ) : ℝ) / M := by
    funext j
    simp only [Pi.add_apply, hα]
    push_cast
    ring
  have hB : (fun j => β j + ((a.2 j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((((a.2 j : ℕ) : ℤ) + b' j : ℤ) : ℂ) / M := by
    funext j
    simp only [hβ, Pi.zero_apply]
    push_cast
    ring
  have h_step_hyp_27092 := hθ 0 τ 0
  beta_reduce at h_step_hyp_27092
  rw [hA, hB, h_step_hyp_27092, matrixDef_900]
  have hX : (fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M) = (S : ℂ) / M ^ 2 := by
    simp only [dotProduct, hα, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hζ : exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M)))) *
      exp (2 * Real.pi * I / M) ^ k = exp (2 * Real.pi * I * ((8 * M * k - 8 * S : ℤ) : ℂ) / (8 * M ^ 2)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hX]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hn, ← hζ]
  ring

private theorem card_exists_of_log_height_lem {ι B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (hB : ∀ b : B, algebraMap B (CoreArithmeticStruct348 g) b ∈ (coreArithmeticDef_1292 g).range) (G : MvPolynomial ι B) :
    ∃ q : combinatoricsGraphDef_64 g, q ≠ 0 ∧ ∃ H : MvPolynomial ι (combinatoricsGraphDef_64 g), ∀ w : ι → combinatoricsGraphDef_514 g,
      injDef_124 g q * MvPolynomial.aeval (fun a => algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (w a)) G =
        algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (MvPolynomial.eval₂ (combinatoricsGraphDef_602 g).toRingHom w H) := by
  classical
  choose x hx using hB
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (combinatoricsGraphDef_64 g)) G.support
    (fun d => x (G.coeff d))
  have hq' : ∀ d ∈ G.support, ∃ r : combinatoricsGraphDef_64 g,
      algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) r =
        algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) q * x (G.coeff d) := by
    intro d hd
    obtain ⟨r, hr⟩ := RingHom.mem_rangeS.1 (hq d hd)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  choose p hp using hq'
  refine ⟨q, nonZeroDivisors.ne_zero q.2,
    ∑ d ∈ G.support.attach, MvPolynomial.monomial d.1 (p d.1 d.2), fun w => ?_⟩
  have hcoeff : ∀ d (hd : d ∈ G.support), injDef_124 g q * algebraMap B (CoreArithmeticStruct348 g) (G.coeff d) =
      algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_602 g (p d hd)) := by
    intro d hd
    rw [← hx, ← polynomial_rings_eq_lem_622, ← polynomial_rings_eq_lem_6670, ← polynomial_rings_eq_lem_6670, ← map_mul,
      hp d hd]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.eval₂_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc, hcoeff d.1 d.2, map_mul,
    map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_948 {ι B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (hinj : Function.Injective (algebraMap B (CoreArithmeticStruct348 g)))
    (hB : ∀ b : B, algebraMap B (CoreArithmeticStruct348 g) b ∈ (coreArithmeticDef_1292 g).range)
    (ψ : combinatoricsGraphDef_514 g →+* combinatoricsGraphDef_64 g) (hψ : ∀ F, ψ (combinatoricsGraphDef_602 g F) = F) (v : ι → combinatoricsGraphDef_514 g) (y : ι → B)
    (hy : ∀ a, algebraMap B (CoreArithmeticStruct348 g) (y a) = injDef_124 g (ψ (v a))) (G : MvPolynomial ι B)
    (hG : MvPolynomial.aeval (fun a => algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (v a)) G = 0) :
    MvPolynomial.aeval y G = 0 := by
  obtain ⟨q, hq, H, hH⟩ := card_exists_of_log_height_lem hB G
  have h1 : MvPolynomial.eval₂ (combinatoricsGraphDef_602 g).toRingHom v H = 0 := by
    apply IsFractionRing.injective (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)
    rw [← hH, hG, mul_zero, map_zero]
  have hc : ψ.comp (combinatoricsGraphDef_602 g).toRingHom = RingHom.id _ := RingHom.ext hψ
  have h2 : MvPolynomial.eval₂ (RingHom.id _) (fun a => ψ (v a)) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left ψ (combinatoricsGraphDef_602 g).toRingHom v H
    rw [h1, map_zero, hc] at h
    exact h.symm
  have h3 := hH fun a => combinatoricsGraphDef_602 g (ψ (v a))
  have h4 : MvPolynomial.eval₂ (combinatoricsGraphDef_602 g).toRingHom (fun a => combinatoricsGraphDef_602 g (ψ (v a))) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left (combinatoricsGraphDef_602 g).toRingHom (RingHom.id _) (fun a => ψ (v a)) H
    rw [h2, map_zero, RingHom.comp_id] at h
    exact h.symm
  rw [h4, map_zero] at h3
  apply hinj
  show Algebra.ofId B (CoreArithmeticStruct348 g) (MvPolynomial.aeval y G) = algebraMap B (CoreArithmeticStruct348 g) 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero]
  have hy' : (fun a => Algebra.ofId B (CoreArithmeticStruct348 g) (y a)) =
      fun a => algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_602 g (ψ (v a))) := funext hy
  rw [hy']
  exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero_iff _ (inj_eq_lem_94 (g := g))).2 hq)

private theorem polynomial_rings_eq_lem_7264 {M : ℕ} {c t : CoreArithmeticNs3768 g M}
    (h : ∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((t.1 j : ℕ) : ℤ) [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ ((t.2 j : ℕ) : ℤ) [ZMOD M]) :
    c = t := by
  have key : ∀ u v : Fin M, ((u : ℕ) : ℤ) ≡ ((v : ℕ) : ℤ) [ZMOD M] → u = v := fun u v huv =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 huv) u.2 v.2)
  exact Prod.ext (funext fun j => key _ _ (h j).1) (funext fun j => key _ _ (h j).2)

private theorem matrix_linear_ne_zero_lem_440 (M : ℕ) (hM : 0 < M) : matrixLinearDef_1310 M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
  push_cast
  rw [show (8 * (M : ℂ) ^ 2) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem MatrixLinearNs1776.schemes_curves_prop_of_ideal_lem_288 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M) (T : MatrixLinearNs1776 g M c B)
    (a₀ t : CoreArithmeticNs3768 g M) :
    ∃ (s : Algebra.adjoin B (Set.range (coreArithmeticDef_2682 (g := g) M)) →ₐ[B] B) (u : Bˣ),
      s ⟨coreArithmeticDef_2682 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ = u * T.null t := by
  classical
  set a' : Fin g → ℤ := fun j => ((t.1 j : ℕ) : ℤ) - ((a₀.1 j : ℕ) : ℤ) with ha'
  set b' : Fin g → ℤ := fun j => ((t.2 j : ℕ) : ℤ) - ((a₀.2 j : ℕ) : ℤ) with hb'
  choose e n he hψ using fun a => polynomial_rings_exists_lem_390 (g := g) hM a' b' a
  set ψ := polynomialRingsDef_380 (g := g) (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) with h_step_hyp_45494
  set y' : CoreArithmeticNs3768 g M → B := fun a => T.root ^ n a * T.null (e a) with hy'
  have zmodDef_48 : ∀ a, algebraMap B (CoreArithmeticStruct348 g) (y' a) = injDef_124 g (ψ.toRingHom (combinatoricsGraphDef_348 M a)) := by
    intro a
    simp only [hy', map_mul, map_pow, T.prop_fld_46, T.prop_fld_788]
    show _ = injDef_124 g (ψ (combinatoricsGraphDef_348 M a))
    rw [hψ a, map_mul, AlgHom.commutes, map_pow]
  set f := MvPolynomial.aeval (R := B) (coreArithmeticDef_2682 (g := g) M) with hf
  have det_exists_lem_30 : ∀ G ∈ RingHom.ker f, MvPolynomial.aeval y' G = 0 := fun G hG =>
    polynomial_rings_prop_of_mvpoly_poly_lem_948 T.injective T.mem_range ψ.toRingHom (fun F => rfl) (combinatoricsGraphDef_348 M) y' zmodDef_48 G
      (RingHom.mem_ker.1 hG)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : IsUnit T.root := by
    refine IsUnit.of_pow_eq_one (n := 8 * M ^ 2) (T.injective ?_) (by positivity)
    rw [map_pow, T.prop_fld_46, ← map_pow, matrix_linear_ne_zero_lem_440 M hM, map_one, map_one]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval y') det_exists_lem_30).comp
    ((Ideal.quotientKerEquivRange f).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B _)).toAlgHom),
    (witt_subspace_prop_of_mvpoly_poly_lem_138.pow (n a₀)).unit, ?_⟩
  have ht : e a₀ = t := by
    refine polynomial_rings_eq_lem_7264 fun j => ⟨?_, ?_⟩
    · have h := (he a₀ j).1
      rwa [ha', add_sub_cancel] at h
    · have h := (he a₀ j).2
      rwa [hb', add_sub_cancel] at h
  have hsymm : (Ideal.quotientKerEquivRange f).symm ⟨coreArithmeticDef_2682 M a₀, ⟨MvPolynomial.X a₀, by simp [hf]⟩⟩ =
      Ideal.Quotient.mk _ (MvPolynomial.X a₀) := by
    rw [AlgEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp [Ideal.quotientKerEquivRange, hf]
  simp only [AlgHom.comp_apply]
  have hr : (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B (coreArithmeticDef_2682 (g := g) M))).toAlgHom
      ⟨coreArithmeticDef_2682 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ =
        ⟨coreArithmeticDef_2682 M a₀, ⟨MvPolynomial.X a₀, by simp⟩⟩ := rfl
  rw [hr]
  erw [hsymm]
  show MvPolynomial.aeval y' (MvPolynomial.X a₀) = _
  rw [MvPolynomial.aeval_X]
  simp [hy', ht]

theorem core_arithmetic_lt_of_matrix_lem (g : ℕ) : ∃ σ : CoreArithmeticStruct348 g →+* CoreArithmeticStruct348 g,
    (∀ (M : ℕ) (a : CoreArithmeticNs3768 g M), σ (coreArithmeticDef_2682 M a) = coreArithmeticDef_2682 M a) ∧
    (∀ (j : Fin g) (f : CoreArithmeticStruct348 g), σ (coreArithmeticDef_2636 j f) = coreArithmeticDef_2636 j (σ f)) ∧
    ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), WittSubspaceNs1122 d F → σ (injDef_124 g F) = 2 ^ d * injDef_124 g F := by
  have hi : ∀ p, (.inl none : combinatoricsGraphDef_252 g) ≠ .inl (some p) := fun p h => by cases h
  have hinj := inj_prop_lem_236 hi (two_ne_zero (α := ℂ))
  refine ⟨schemesCurvesDef_62 (polynomialRingsDef_604 (.inl none) hi 2).toRingHom hinj, fun M a => ?_, fun j f => ?_,
    fun d F hF => ?_⟩
  · show schemesCurvesDef_62 _ _ (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_348 M a)) =
      algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_348 M a)
    rw [polynomial_rings_eq_of_inj_lem_36]
    exact congrArg _ (polynomial_rings_eq_lem_428 hi 2 M a)
  · exact polynomial_rings_eq_of_inj_lem_28 _ _ j (polynomial_rings_eq_lem_1128 hi 2 j) f
  · rw [polynomial_rings_eq_lem_622, polynomial_rings_eq_of_inj_lem_36]
    show algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (polynomialRingsDef_604 (.inl none) hi 2 (combinatoricsGraphDef_602 g F)) = _
    rw [polynomial_rings_eq_lem_3708 hi 2 hF, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]

end Arithmetic2.AbelianHeights
