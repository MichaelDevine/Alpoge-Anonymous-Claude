module
public import Proofs.PolynomialRings.AbelianHeightsNs50PolynomialRingsShift
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50

open scoped IntermediateField.algebraAdjoinAdjoin

namespace PolynomialRingsShiftNs

variable {L : Type*} [Field L]

def polynomialRingsDef_1146 {K : Type*} [CommRing K] [Algebra L K] {ι κ : Type*} [Fintype ι]
    (a : κ → ι → L) (r : ι → K) : κ → K :=
  fun j => ∑ c, algebraMap L K (a j c) * r c

theorem sum_eq_lem_810 {K : Type*} [CommRing K] [Algebra L K] {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] (b : ν → κ → L) (e : κ → ι → L) (r : ι → K) :
    polynomialRingsDef_1146 b (polynomialRingsDef_1146 e r) = polynomialRingsDef_1146 (fun j c => ∑ k, b j k * e k c) r := by
  funext j
  simp only [polynomialRingsDef_1146, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem polynomial_rings_eq_lem_4350 {K : Type*} [CommRing K] [Algebra L K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (r : ι → K) : polynomialRingsDef_1146 (fun j => Pi.single j (1 : L)) r = r := by
  funext j
  simp [polynomialRingsDef_1146, Pi.single_apply]

theorem polynomial_rings_prop_lem_1866 {K : Type*} [CommRing K] [Algebra L K] (B : Subalgebra L K) {x : K}
    (hx : x ∈ B) : IsIntegral B x :=
  isIntegral_algebraMap (R := B) (x := ⟨x, hx⟩)

section Shift

variable {S : Type*} [CommRing S] [Algebra L S] {σ : Type*}

def shift (y : σ → S) (μ : σ → L) (i : σ) : Polynomial S :=
  Polynomial.C (algebraMap L S (μ i)) * Polynomial.X + Polynomial.C (y i)

theorem poly_coeff_nat_deg_le_lem_2 (y : σ → S) (μ : σ → L) (i : σ) : (shift y μ i).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

theorem coeff_eq_lem_350 (y : σ → S) (μ : σ → L) (i : σ) :
    (shift y μ i).coeff 1 = algebraMap L S (μ i) := by
  simp [shift]

theorem coeff_nat_deg_sum_le_lem_12 (y : σ → S) (μ : σ → L) (s : Finset σ) (k : σ → ℕ) :
    (∏ i ∈ s, shift y μ i ^ k i).natDegree ≤ ∑ i ∈ s, k i ∧
      (∏ i ∈ s, shift y μ i ^ k i).coeff (∑ i ∈ s, k i) = ∏ i ∈ s, algebraMap L S (μ i) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (shift y μ a ^ k a).natDegree ≤ k a := by
      simpa using Polynomial.natDegree_pow_le_of_le (k a) (poly_coeff_nat_deg_le_lem_2 y μ a)
    have h2 : (shift y μ a ^ k a).coeff (k a) = algebraMap L S (μ a) ^ k a := by
      have := Polynomial.coeff_pow_of_natDegree_le (m := k a) (poly_coeff_nat_deg_le_lem_2 y μ a)
      rw [mul_one] at this
      rw [this, coeff_eq_lem_350]
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add h1 ih.1),
      by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h1 ih.1, h2, ih.2]⟩

theorem mvpoly_poly_coeff_le_lem_154 (y : σ → S) (μ : σ → L) (e : σ →₀ ℕ) (c : L) :
    (MvPolynomial.aeval (shift y μ) (MvPolynomial.monomial e c)).natDegree ≤ e.degree ∧
      (MvPolynomial.aeval (shift y μ) (MvPolynomial.monomial e c)).coeff e.degree =
        algebraMap L S (MvPolynomial.eval μ (MvPolynomial.monomial e c)) := by
  obtain ⟨h1, h2⟩ := coeff_nat_deg_sum_le_lem_12 y μ e.support e
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Polynomial.algebraMap_apply,
    Finsupp.prod, Finsupp.degree_apply]
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans h1, ?_⟩
  rw [Polynomial.coeff_C_mul, h2, Finsupp.prod, map_mul, map_prod]
  simp [map_pow]

theorem mvpoly_poly_coeff_le_lem_138 (y : σ → S) (μ : σ → L) (F : MvPolynomial σ L) :
    (MvPolynomial.aeval (shift y μ) F).natDegree ≤ F.totalDegree ∧
      (MvPolynomial.aeval (shift y μ) F).coeff F.totalDegree =
        algebraMap L S (MvPolynomial.eval μ (MvPolynomial.homogeneousComponent F.totalDegree F)) := by
  classical
  have IsPolyCoeffNatDegLePred6 : ∀ e ∈ F.support, e.degree ≤ F.totalDegree := fun e he =>
    MvPolynomial.le_totalDegree he
  have hsum : MvPolynomial.aeval (shift y μ) F =
      ∑ e ∈ F.support, MvPolynomial.aeval (shift y μ) (MvPolynomial.monomial e (F.coeff e)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _
    fun e he => (mvpoly_poly_coeff_le_lem_154 y μ e _).1.trans (IsPolyCoeffNatDegLePred6 e he), ?_⟩
  rw [Polynomial.finset_sum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  split_ifs with h
  · rw [← h]
    exact (mvpoly_poly_coeff_le_lem_154 y μ e _).2
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((mvpoly_poly_coeff_le_lem_154 y μ e _).1.trans_lt (lt_of_le_of_ne (IsPolyCoeffNatDegLePred6 e he) h))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_368 {K : Type*} [CommRing K] [Algebra L K] [Algebra S K]
    [IsScalarTower L S K] (F : MvPolynomial σ L) (μ : σ → L) (y : σ → S) (t : K)
    (hμ : MvPolynomial.eval μ (MvPolynomial.homogeneousComponent F.totalDegree F) ≠ 0)
    (hF : MvPolynomial.aeval (fun i => algebraMap S K (y i) + algebraMap L K (μ i) * t) F = 0) :
    IsIntegral S t := by
  obtain ⟨h1, h2⟩ := mvpoly_poly_coeff_le_lem_138 y μ F
  set c := MvPolynomial.eval μ (MvPolynomial.homogeneousComponent F.totalDegree F)
  set P := MvPolynomial.aeval (shift y μ) F
  have hP : Polynomial.aeval t P = 0 := by
    have h := congrArg (fun φ => φ F)
      (MvPolynomial.comp_aeval (f := shift y μ) ((Polynomial.aeval t).restrictScalars L))
    have h_eq_hyp_9734 : (fun i => ((Polynomial.aeval t).restrictScalars L : Polynomial S →ₐ[L] K)
        (shift y μ i)) = fun i => algebraMap S K (y i) + algebraMap L K (μ i) * t := by
      funext i
      simp [shift, ← IsScalarTower.algebraMap_apply, add_comm]
    simp only [AlgHom.comp_apply] at h
    rw [h_eq_hyp_9734, hF] at h
    exact h
  refine ⟨Polynomial.C (algebraMap L S c⁻¹) * P, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one F.totalDegree
      ((Polynomial.natDegree_C_mul_le _ _).trans h1) ?_
    rw [Polynomial.coeff_C_mul, h2, ← map_mul, inv_mul_cancel₀ hμ, map_one]
  · rw [← Polynomial.aeval_def, map_mul, hP, mul_zero]

end Shift


theorem polynomial_rings_exists_lem_820 [Infinite L] {K : Type*} [Field K] [Algebra L K] :
    ∀ (m : ℕ) (r : Fin m → K), ∃ (s : ℕ) (a : Fin s → Fin m → L),
      AlgebraicIndependent L (polynomialRingsDef_1146 a r) ∧
        ∀ c, IsIntegral (Algebra.adjoin L (Set.range (polynomialRingsDef_1146 a r))) (r c) := by
  intro m
  induction m with
  | zero =>
    intro r
    exact ⟨0, fun j => j.elim0, algebraicIndependent_empty_type, fun c => c.elim0⟩
  | succ m ih =>
    intro r
    classical
    by_cases hr : AlgebraicIndependent L r
    · refine ⟨m + 1, fun j => Pi.single j 1, ?_, ?_⟩ <;> rw [polynomial_rings_eq_lem_4350]
      · exact hr
      · exact fun c => polynomial_rings_prop_lem_1866 _ (Algebra.subset_adjoin ⟨c, rfl⟩)
    obtain ⟨F, h_step_hyp_39358, hF0⟩ : ∃ F : MvPolynomial (Fin (m + 1)) L,
        MvPolynomial.aeval r F = 0 ∧ F ≠ 0 := by
      simpa [algebraicIndependent_iff] using hr
    have hH : MvPolynomial.homogeneousComponent F.totalDegree F ≠ 0 := by
      obtain ⟨e, he, hed⟩ := Finset.exists_mem_eq_sup F.support
        (MvPolynomial.support_nonempty.mpr hF0) (fun s => s.sum fun _ e => e)
      have hd : e.degree = F.totalDegree := hed.symm
      intro h0
      have := congrArg (fun p : MvPolynomial (Fin (m + 1)) L => p.coeff e) h0
      simp only [MvPolynomial.coeff_homogeneousComponent, if_pos hd] at this
      exact (MvPolynomial.mem_support_iff.mp he) (by simpa using this)
    obtain ⟨μ, hμ⟩ : ∃ μ : Fin (m + 1) → L, MvPolynomial.eval μ
        (MvPolynomial.homogeneousComponent F.totalDegree F * MvPolynomial.X (Fin.last m)) ≠ 0 := by
      by_contra! h
      exact mul_ne_zero hH (MvPolynomial.X_ne_zero _)
        (MvPolynomial.funext fun x => by rw [h x, map_zero])
    rw [map_mul, MvPolynomial.eval_X] at hμ
    obtain ⟨h_step_hyp_13950, hl⟩ := mul_ne_zero_iff.mp hμ
    set l := μ (Fin.last m)
    set t : K := algebraMap L K l⁻¹ * r (Fin.last m)
    set e : Fin m → Fin (m + 1) → L := fun k =>
      Pi.single k.castSucc 1 - (μ k.castSucc * l⁻¹) • Pi.single (Fin.last m) 1 with he
    have hr' : ∀ k, polynomialRingsDef_1146 e r k = r k.castSucc - algebraMap L K (μ k.castSucc) * t := by
      intro k
      simp only [polynomialRingsDef_1146, he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
        sub_mul, Finset.sum_sub_distrib, mul_assoc]
      rw [Finset.sum_eq_single k.castSucc (fun b _ hb => by simp [Pi.single_apply, hb])
          (by simp),
        Finset.sum_eq_single (Fin.last m) (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp [t]
    obtain ⟨s, b, hind, hint⟩ := ih (polynomialRingsDef_1146 e r)
    refine ⟨s, fun j c => ∑ k, b j k * e k c, ?_, ?_⟩ <;> rw [← sum_eq_lem_810]
    · exact hind
    intro c
    set B := Algebra.adjoin L (Set.range (polynomialRingsDef_1146 b (polynomialRingsDef_1146 e r)))
    have hy : ∀ i, r i - algebraMap L K (μ i) * t ∈ integralClosure B K := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [show r (Fin.last m) - algebraMap L K l * t = 0 by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hl, map_one, one_mul, sub_self]]
        exact zero_mem _
      | cast k =>
        rw [← hr' k]
        exact hint k
    have ht : IsIntegral B t := by
      have h := polynomial_rings_prop_of_mvpoly_poly_lem_368 (S := integralClosure B K) F μ (fun i => ⟨_, hy i⟩) t h_step_hyp_13950
        (by
          have h_eq_hyp_9734 : (fun i => algebraMap (integralClosure B K) K ⟨_, hy i⟩ +
              algebraMap L K (μ i) * t) = r := funext fun i => sub_add_cancel _ _
          rw [h_eq_hyp_9734]
          exact h_step_hyp_39358)
      exact isIntegral_trans t h
    have h_step_hyp_6602 : IsIntegral B (algebraMap L K (μ c)) := by
      rw [IsScalarTower.algebraMap_apply L B K]
      exact isIntegral_algebraMap
    have h3 : r c - algebraMap L K (μ c) * t + algebraMap L K (μ c) * t ∈ integralClosure B K :=
      add_mem (hy c) (mul_mem h_step_hyp_6602 ht)
    rw [sub_add_cancel] at h3
    exact h3

end PolynomialRingsShiftNs

open PolynomialRingsShiftNs in
public theorem polynomial_rings_eq_lem_3246 : PolynomialRingsShiftNs := by
  intro L K _ _ _ _ n ι _ r htop ⟨x, hx⟩
  classical
  let eι := Fintype.equivFin ι
  obtain ⟨s, a, hind, hint⟩ := polynomial_rings_exists_lem_820 (L := L) (K := K) _ (r ∘ eι.symm)
  set u := polynomialRingsDef_1146 a (r ∘ eι.symm)
  have hrc : ∀ c, IsIntegral (Algebra.adjoin L (Set.range u)) (r c) := fun c => by
    simpa using hint (eι c)
  have hu : IsTranscendenceBasis L u := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    have h_step_hyp_29440 : ∀ c, IsIntegral (IntermediateField.adjoin L (Set.range u)) (r c) := fun c =>
      (IntermediateField.isAlgebraic_adjoin_iff.mpr (hrc c).isAlgebraic).isIntegral
    have halg := IntermediateField.isAlgebraic_adjoin
      (K := IntermediateField.adjoin L (Set.range u)) (S := Set.range r)
      (by rintro _ ⟨c, rfl⟩; exact h_step_hyp_29440 c)
    have hmem : ∀ z : K, z ∈ IntermediateField.adjoin (IntermediateField.adjoin L (Set.range u))
        (Set.range r) := by
      intro z
      have hle : IntermediateField.adjoin L (Set.range r) ≤
          (IntermediateField.adjoin (IntermediateField.adjoin L (Set.range u))
            (Set.range r)).restrictScalars L :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
      exact hle (htop ▸ IntermediateField.mem_top)
    exact ⟨fun z => (IntermediateField.isAlgebraic_iff).mp (halg.isAlgebraic ⟨z, hmem z⟩)⟩
  have hsn : s = n := by
    have := IsTranscendenceBasis.cardinalMk_eq (R := L) (A := K) hx hu
    simpa using this.symm
  subst hsn
  have heq : (fun j => ∑ c, algebraMap L K (a j (eι c)) * r c) = u := by
    funext j
    exact Fintype.sum_equiv eι _ _ fun c => by simp [u, polynomialRingsDef_1146]
  exact ⟨fun j c => a j (eι c), heq ▸ hind, fun c => heq ▸ hrc c⟩

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50
