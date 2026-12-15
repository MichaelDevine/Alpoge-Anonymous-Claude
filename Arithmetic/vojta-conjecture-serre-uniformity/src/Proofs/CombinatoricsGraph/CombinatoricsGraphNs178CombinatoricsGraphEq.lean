module
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30.CombinatoricsGraphNs178
open Polynomial

theorem combinatorics_graph_eq_lem_4346 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A) (i : Fin N) :
    f (mvpolyPolyIdealDef ε i) = mvpolyPolyIdealDef (fun j => f (ε j)) i := by
  have hg : (∏ j, (X - C (ε j))).map f = ∏ j, (X - C (f (ε j))) := by
    simp [Polynomial.map_prod]
  simp only [mvpolyPolyIdealDef, map_mul, ← hg, derivative_map, eval_map, eval₂_hom]

theorem coeff_prod_eq_lem_4 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A)
    (j : ℕ) : f ((∏ i, (X - C (ε i))).coeff j) = (∏ i, (X - C (f (ε i)))).coeff j := by
  rw [← coeff_map]
  simp [Polynomial.map_prod]

theorem combinatorics_graph_eq_lem_2584 {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    mvpolyPolyIdealDef (fun j => ε (σ j)) i = mvpolyPolyIdealDef ε (σ i) := by
  have h : ∏ j, (X - C (ε (σ j))) = ∏ j, (X - C (ε j)) := Equiv.prod_comp σ fun j => X - C (ε j)
  simp only [mvpolyPolyIdealDef, h]

theorem mvpoly_poly_coeff_eq_lem_214 {N : ℕ} (j : ℕ) (hj : j ≤ N) :
    (∏ i : Fin N, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j =
      (-1) ^ (N - j) * MvPolynomial.esymm (Fin N) ℤ (N - j) := by
  have h := Multiset.prod_X_sub_C_coeff
    (Finset.univ.val.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)) (k := j) (by simpa using hj)
  simp only [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  rw [MvPolynomial.esymm_eq_multiset_esymm, ← h]
  rfl

end Arithmetic2.V.CombinatoricsGraphNs30.CombinatoricsGraphNs178

namespace Arithmetic2.V.CombinatoricsGraphNs30
open Polynomial CombinatoricsGraphNs178

theorem mvpoly_poly_eq_lem_328 : CombinatoricsGraphNs178 := by
  intro N E
  let P : MvPolynomial (Fin N) ℤ := ∑ i, mvpolyPolyIdealDef MvPolynomial.X i ^ E
  have hsymm : P ∈ MvPolynomial.symmetricSubalgebra (Fin N) ℤ := by
    rw [MvPolynomial.mem_symmetricSubalgebra]
    intro σ
    have hw : ∀ i, MvPolynomial.rename ⇑σ (mvpolyPolyIdealDef (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i) =
        mvpolyPolyIdealDef MvPolynomial.X (σ i) := by
      intro i
      have h := combinatorics_graph_eq_lem_4346 (MvPolynomial.rename ⇑σ : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ).toRingHom
        MvPolynomial.X i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at h
      rw [h]
      exact combinatorics_graph_eq_lem_2584 MvPolynomial.X σ i
    simp only [P, map_sum, map_pow, hw]
    exact Equiv.sum_comp σ fun i => mvpolyPolyIdealDef MvPolynomial.X i ^ E
  obtain ⟨ρ, hρ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin N) (R := ℤ) (n := N) (by simp) ⟨P, hsymm⟩
  have zmodDef_48 : (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.comp (MvPolynomial.esymmAlgHom (Fin N) ℤ N) =
      MvPolynomial.aeval fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    ext i
    simp [MvPolynomial.esymmAlgHom]
  have h_le_hyp_10960 : MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1)) ρ = P := by
    rw [← zmodDef_48, AlgHom.comp_apply, hρ]
    rfl
  let c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have hc : ∀ i : Fin N, (-1) ^ ((i : ℕ) + 1) * c (Fin.rev i) = MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    intro i
    have h1 : N - (Fin.rev i : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_rev]
      omega
    simp only [c, mvpoly_poly_coeff_eq_lem_214 _ (Fin.rev i).isLt.le, h1, ← mul_assoc, ← mul_pow]
    simp
  let τ : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.aeval (fun i : Fin N => (-1) ^ ((i : ℕ) + 1) * MvPolynomial.X (Fin.rev i)) ρ
  have hτ : MvPolynomial.aeval c τ = P := by
    rw [← h_le_hyp_10960, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, hc]
  refine ⟨τ, fun S _ ε => ?_⟩
  have h_mvpoly_poly_eq_hyp_36 : (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) = fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := coeff_prod_eq_lem_4 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [h_mvpoly_poly_eq_hyp_36, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, hτ]
  simp only [P, map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := combinatorics_graph_eq_lem_4346 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

end Arithmetic2.V.CombinatoricsGraphNs30
