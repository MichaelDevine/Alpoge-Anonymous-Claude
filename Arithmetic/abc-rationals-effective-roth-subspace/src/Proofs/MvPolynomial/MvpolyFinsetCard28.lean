import Proofs.MvPolynomial.MvpolyMatrixDet176
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs5663

variable {τ Ψ : Type} [Fintype Ψ]

def aux_decl_544 (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem prod_lem_72 {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aeval_of_mvpoly_lem_10 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (aux_decl_544 g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [aux_decl_544, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g :=
      fun f => (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_le_lem_232 h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [prod_lem_72, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem finsupp_of_mvpoly_lem_2 {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : aux_sym_388 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 _ ≤ _
    rw [AuxNs3157.AuxNs210.AuxNs3435.aux_lem_10125]
    simpa using Nat.one_le_two_pow

theorem of_mvpoly_lem_29 {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : aux_sym_388 e num)
    (hd : aux_sym_388 e den)
    (hk : k ≤ g) : aux_sym_388 (g * e) (num ^ k * den ^ (g - k)) := by
  have := AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 hn k)
      (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem sum_mem_of_mvpoly_finset_lem_9 {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, aux_sym_388 G (T a)) :
    aux_sym_388 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 _ ≤ _
    have h_step_12338 : ∀ a ∈ s, AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 (C (c a) * T a) ≤ (c a).natAbs * 2 ^
        G := fun a ha => by
      refine (AuxNs3157.AuxNs210.AuxNs3435.le_of_mvpoly_lem_131 _ _).trans ?_
      rw [C_apply, AuxNs3157.AuxNs210.AuxNs3435.aux_lem_10125]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^
          G :=
          (AuxNs3157.AuxNs210.AuxNs3435.sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum h_step_12338)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem card_of_mvpoly_lem_4 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : aux_sym_388 g h) :
    aux_sym_388 (g + (g + card Ψ * (g * e))) (aux_decl_544 g num den h) := by
  refine sum_mem_of_mvpoly_finset_lem_9 h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (finsupp_of_mvpoly_lem_2 hh.1 ha) ?_
  have := AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      of_mvpoly_lem_29 (hnd f).1 (hnd f).2 ((AuxNs3157.AuxNs210.AuxNs3435.mvpoly_le_lem_232 h
          ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end AuxNs5663

theorem aux_lem_15301 : AuxNs5663 := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_step_33593 h hh h0
  have hK := AuxNs5663.aeval_of_mvpoly_lem_10 num den hh.1 y q fun f => (hy f).2
  have hS := AuxNs5663.aeval_of_mvpoly_lem_10 num den hh.1 w q' fun f => (hw f).2
  have hB : aux_sym_388 (2 * (g + 1) * (card Ψ * e + 1)) (AuxNs5663.aux_decl_544 g num den h) :=
    AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (AuxNs5663.card_of_mvpoly_lem_4 num den hnd hh)
  have h1 := h_step_33593 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end aux_sym_4781.aux_sym_9190.AuxNs207
