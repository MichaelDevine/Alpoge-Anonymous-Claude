import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.CoreArithmetic.WittSubspaceNs586ConvexMeasureLt

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 matrixLinearDef_1512)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586 (witt_subspace_eq_of_sum_lem_14 prime_eq_lem_50 core_arithmetic_eq_lem_12004)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem polynomial_rings_eq_lem_4688 (ω : ι → ℝ) (t s : ConvexMeasureNs106 dep → ℕ) :
    primeSumDef_6 p ω (t + s) = primeSumDef_6 p ω t + primeSumDef_6 p ω s := by
  simp only [primeSumDef_6, convexMeasureDef_572, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem polynomial_rings_eq_lem_4998 (ω : ι → ℝ) (s : CombinatoricsGraphNs4 dep) :
    primeSumDef_6 p ω s = matrixLinearDef_1512 p ω s := by
  rw [matrixLinearDef_1512, witt_subspace_eq_of_sum_lem_14]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [convexMeasureDef_572]
  ring

variable (p) in
private def IsSumLePred62 (a : CombinatoricsGraphNs4 dep) (t u : ConvexMeasureNs106 dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, primeSumDef_6 p ω u = primeSumDef_6 p ω t + matrixLinearDef_1512 p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem polynomial_rings_prop_lem_1768 {a b : CombinatoricsGraphNs4 dep} {t e u : ConvexMeasureNs106 dep → ℕ} (hb : IsSumLePred62 p b t e)
    (ha : IsSumLePred62 p a e u) : IsSumLePred62 p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, prime_eq_lem_50]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem supp_lt_lem_4 (t : ConvexMeasureNs106 dep → ℕ) (s : CombinatoricsGraphNs4 dep) : IsSumLePred62 p s t (t + s) := by
  refine ⟨fun ω => by rw [polynomial_rings_eq_lem_4688, polynomial_rings_eq_lem_4998], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem polynomial_rings_eq_of_supp_lem_4 {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : ConvexMeasureNs106 dep} {s : CombinatoricsGraphNs4 dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ matrixLinearDef_1512 p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : matrixLinearDef_1512 p ω s = matrixLinearDef_1512 p ω (Finsupp.single β 1) := by
  have key : matrixLinearDef_1512 p ω s = ω β.1.1 * matrixLinearDef_1512 p 1 s := by
    rw [matrixLinearDef_1512, matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, core_arithmetic_eq_lem_12004]
  ring

namespace ConvexMeasureBlocksNs2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : ConvexMeasureBlocksNs2 p dep)

private def ConvexMeasureNs1152 (R : (ConvexMeasureNs106 dep → ℕ) → (ConvexMeasureNs106 dep → ℕ) → Prop) (f : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem supp_sum_mem_lem_58 : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem supp_sum_mem_lem_30 (f : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.supp_sum_mem_lem_58, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem combinatorics_graph_eq_lem_1852 (f g : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282) (t u : ConvexMeasureNs106 dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.supp_sum_mem_lem_58, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem polynomial_rings_eq_lem_4136 (R : (ConvexMeasureNs106 dep → ℕ) → (ConvexMeasureNs106 dep → ℕ) → Prop) : Z.ConvexMeasureNs1152 R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem artin_galois_prop_lem_2018 {R : (ConvexMeasureNs106 dep → ℕ) → (ConvexMeasureNs106 dep → ℕ) → Prop} {f g : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hf : Z.ConvexMeasureNs1152 R f) (hg : Z.ConvexMeasureNs1152 R g) : Z.ConvexMeasureNs1152 R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases core_arithmetic_eq_zero_lem_46 : Z.G.π u * f * Z.G.π t = 0
  · rw [core_arithmetic_eq_zero_lem_46, zero_add] at h
    exact hg t u h
  · exact hf t u core_arithmetic_eq_zero_lem_46

private theorem sum_mem_lem_2192 {R : (ConvexMeasureNs106 dep → ℕ) → (ConvexMeasureNs106 dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.toCoreArithmeticNs170.matrixLinearDef_1282) (h : ∀ k ∈ s, Z.ConvexMeasureNs1152 R (f k)) : Z.ConvexMeasureNs1152 R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.ConvexMeasureNs1152 R) (fun _ _ => Z.artin_galois_prop_lem_2018) (Z.polynomial_rings_eq_lem_4136 R) h

private theorem polynomial_rings_prop_lem_1882 {R : (ConvexMeasureNs106 dep → ℕ) → (ConvexMeasureNs106 dep → ℕ) → Prop} {f : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (c : CoreArithmeticNs2718 p) (hf : Z.ConvexMeasureNs1152 R f) : Z.ConvexMeasureNs1152 R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem polynomial_rings_prop_lem_1096 {R R' R'' : (ConvexMeasureNs106 dep → ℕ) → (ConvexMeasureNs106 dep → ℕ) → Prop}
    {f g : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Z.ConvexMeasureNs1152 R f) (hg : Z.ConvexMeasureNs1152 R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.ConvexMeasureNs1152 R'' (f * g) := fun t u coeff_ne_zero_of_val_lem => by
  rw [Z.combinatorics_graph_eq_lem_1852] at coeff_ne_zero_of_val_lem
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem polynomial_rings_prop_lem_1428 {R : (ConvexMeasureNs106 dep → ℕ) → (ConvexMeasureNs106 dep → ℕ) → Prop}
    {f : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282} (s : ConvexMeasureNs106 dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.ConvexMeasureNs1152 R f := fun t u coeff_ne_zero_of_val_lem => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.matrix_linear_eq_zero_lem_1342 u _ hu, zero_mul] at coeff_ne_zero_of_val_lem
    exact (coeff_ne_zero_of_val_lem rfl).elim

private theorem polynomial_rings_prop_lem_1498 {R R' : (ConvexMeasureNs106 dep → ℕ) → (ConvexMeasureNs106 dep → ℕ) → Prop} {f : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hf : Z.ConvexMeasureNs1152 R f) (h : ∀ t u, R t u → R' t u) : Z.ConvexMeasureNs1152 R' f :=
  fun t u coeff_ne_zero_of_val_lem => h t u (hf t u coeff_ne_zero_of_val_lem)

section h_step_hyp_13096
variable [Fintype ι]

private theorem convex_measure_eq_lem_1628 : Z.ConvexMeasureNs1152 (IsSumLePred62 p 0) 1 :=
  Z.polynomial_rings_prop_lem_1428 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using supp_lt_lem_4 (p := p) t 0

private theorem mvpoly_poly_prop_lem_312 (β : ConvexMeasureNs106 dep) :
    Z.ConvexMeasureNs1152 (IsSumLePred62 p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.artin_galois_prop_lem_2018 (Z.polynomial_rings_prop_lem_1428 (Pi.single β 1) (Z.core_arithmetic_exists_lem_1016 β) fun t => ?_)
    (Z.sum_mem_lem_2192 _ _ fun s hs => Z.polynomial_rings_prop_lem_1428 s (Z.prop_fld_1000 β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact supp_lt_lem_4 t _
  · have hl := Z.supp_mem_fld β s hs
    have coeff_ne_zero_of_val_lem : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [matrixLinearDef_1512, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 coeff_ne_zero_of_val_lem
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(supp_lt_lem_4 (p := p) t s).1, polynomial_rings_eq_of_supp_lem_4 hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem mvpoly_poly_prop_lem_330 (β : ConvexMeasureNs106 dep) (k : ℕ) :
    Z.ConvexMeasureNs1152 (IsSumLePred62 p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.convex_measure_eq_lem_1628
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.polynomial_rings_prop_lem_1096 ih (Z.mvpoly_poly_prop_lem_312 β) fun _ _ _ hb ha => polynomial_rings_prop_lem_1768 hb ha

private theorem mvpoly_poly_prop_lem_238 (a : CombinatoricsGraphNs4 dep) :
    Z.ConvexMeasureNs1152 (IsSumLePred62 p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.convex_measure_eq_lem_1628
  | add a b ha hb =>
    rw [← mul_one (1 : CoreArithmeticNs2718 p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.polynomial_rings_prop_lem_1096 ha hb fun _ _ _ hb' ha' => polynomial_rings_prop_lem_1768 hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.mvpoly_poly_prop_lem_330 β k

end h_step_hyp_13096

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_908 [Finite ι] (ψ : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have h_measurable_hyp_84 : Z.ConvexMeasureNs1152 (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.sum_mem_lem_2192 _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.polynomial_rings_prop_lem_1882 _ (Z.polynomial_rings_prop_lem_1498 (Z.mvpoly_poly_prop_lem_238 a) fun t u h => by have := h.2; omega)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, Z.ConvexMeasureNs1152 (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.polynomial_rings_prop_lem_1428 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.polynomial_rings_prop_lem_1096 ih h_measurable_hyp_84 fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.supp_sum_mem_lem_30 (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra coeff_ne_zero_of_val_lem
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := deriv_coeff_nat_deg_le_lem_6 (top + 1) t u coeff_ne_zero_of_val_lem
  omega

end ConvexMeasureBlocksNs2

theorem mvpoly_poly_eq_zero_lem_92 : IsDerivEqZeroPred6 := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.mvpoly_poly_prop_lem_238 a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.polynomial_rings_prop_of_mvpoly_poly_lem_908 (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end Arithmetic2.EffectiveAbcEngine
