import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRingsNs906Part2
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace PolynomialRingsNs1898

variable {τ Ψ : Type} [Fintype Ψ]

def IsMvpolyPolySuppNeZeroPred (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem matrix_linear_exists_of_submodule_lem_36 {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem prod_eq_of_mvpoly_poly_lem_8 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (IsMvpolyPolySuppNeZeroPred g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [IsMvpolyPolySuppNeZeroPred, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g :=
      fun f => (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.tot_deg_le_of_mvpoly_poly_lem_256 h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [matrix_linear_exists_of_submodule_lem_36, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_272 {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : Bounded2 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpolyPolySuppDef_48 _ ≤ _
    rw [MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_supp_eq_zero_lem_6]
    simpa using Nat.one_le_two_pow

theorem polynomial_rings_prop_of_mvpoly_poly_lem_72 {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : Bounded2 e num)
    (hd : Bounded2 e den)
    (hk : k ≤ g) : Bounded2 (g * e) (num ^ k * den ^ (g - k)) := by
  have := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 hn k)
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem sum_mem_of_mvpoly_poly_lem_74 {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, Bounded2 G (T a)) :
    Bounded2 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpolyPolySuppDef_48 _ ≤ _
    have h_abs_hyp_36 : ∀ a ∈ s, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpolyPolySuppDef_48 (C (c a) * T a) ≤ (c a).natAbs * 2 ^
        G := fun a ha => by
      refine (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_272 _ _).trans ?_
      rw [C_apply, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_supp_eq_zero_lem_6]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpolyPolySuppDef_48 (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^
          G :=
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum h_abs_hyp_36)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_370 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : Bounded2 g h) :
    Bounded2 (g + (g + card Ψ * (g * e))) (IsMvpolyPolySuppNeZeroPred g num den h) := by
  refine sum_mem_of_mvpoly_poly_lem_74 h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_272 hh.1 ha) ?_
  have := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_72 (hnd f).1 (hnd f).2 ((MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.tot_deg_le_of_mvpoly_poly_lem_256 h
          ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end PolynomialRingsNs1898

theorem polynomial_rings_eq_lem_3374 : PolynomialRingsNs1898 := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_step_hyp_38046 h hh h0
  have hK := PolynomialRingsNs1898.prod_eq_of_mvpoly_poly_lem_8 num den hh.1 y q fun f => (hy f).2
  have hS := PolynomialRingsNs1898.prod_eq_of_mvpoly_poly_lem_8 num den hh.1 w q' fun f => (hw f).2
  have hB : Bounded2 (2 * (g + 1) * (card Ψ * e + 1)) (PolynomialRingsNs1898.IsMvpolyPolySuppNeZeroPred g num den h) :=
    MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
        (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (PolynomialRingsNs1898.polynomial_rings_prop_of_mvpoly_poly_lem_370 num den hnd hh)
  have h1 := h_step_hyp_38046 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
