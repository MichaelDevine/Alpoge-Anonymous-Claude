import Proofs.NumberField.NumberFieldMvpolyPoly119
import Proofs.Computability.ComputableLe8

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs3373

theorem aux_sym_6714 (aux_sym_8186 : AuxNs3435) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_sym_8186 σ σ g g' P P).1 h hP

def aux_sym_2463 {σ : Type} [Fintype σ] {d : ℕ} (x : σ → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
  ∑ p, rename Sum.inl (x p) * X (Sum.inr (Sum.inl p))

theorem card_of_mvpoly_lem_6 (aux_sym_8186 : AuxNs3435) {σ : Type} [Fintype σ] {d g : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (hx : ∀ p, aux_sym_388 g (x p)) :
    aux_sym_388 (g + 1 + card σ) (aux_sym_2463 x) := by
  have term : ∀ p ∈ (Finset.univ : Finset σ),
      aux_sym_388 (g + 1) (rename Sum.inl (x p) * X (Sum.inr (Sum.inl p)) :
        MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ) := by
    intro p _
    obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ :=
        aux_sym_8186 (Fin d) (Fin d ⊕ (σ ⊕ Fin d)) g g (x p) (x p)
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := aux_sym_8186 (Fin d ⊕ (σ ⊕ Fin d)) (Fin d ⊕ (σ ⊕ Fin d)) g 1
      (rename Sum.inl (x p)) (X (Sum.inr (Sum.inl p)))
    exact hmul (h_step_55918 (hx p) Sum.inl) (hX _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    aux_sym_8186 (Fin d ⊕ (σ ⊕ Fin d)) σ (g + 1) (g + 1) 0 0
  have := (hsum Finset.univ _ term).1
  rwa [Finset.card_univ] at this

theorem aeval_eq_of_mvpoly_lem_4 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ B] (f : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) :
    aeval (f ∘ v) P = f (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem eq_of_ring_hom_lem_287 {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Fin d → A) :
    AuxNs609.aux_decl_325 (f ∘ z) = f ∘ AuxNs609.aux_decl_325 z := by
  funext i
  simp only [AuxNs609.aux_decl_325, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
      Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

theorem mvpoly_aeval_lem_70 {σ ι A : Type} [CommRing A] {inst : Algebra ℤ (MvPolynomial σ A)}
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ e) : σ ⊕ ι → MvPolynomial σ A) R =
      map (aeval e).toRingHom (sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem aeval_lem_17 {σ : Type} [Fintype σ] {d : ℕ} {A : Type} [CommRing A]
    {inst : Algebra ℤ (MvPolynomial σ A)}
    (x : σ → MvPolynomial (Fin d) ℤ) (z : Fin d → A) (s : Fin d → Fin d) :
    aeval (Sum.elim ((C ∘ z) ∘ s) (Sum.elim X (C ∘ AuxNs609.aux_decl_325 z)) :
        Fin d ⊕ (σ ⊕ Fin d) → MvPolynomial σ A) (aux_sym_2463 x) =
      ∑ p, C (aeval (z ∘ s) (x p)) * X p := by
  simp only [aux_sym_2463, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (C ∘ z) ∘ s = (C : A →+* MvPolynomial σ A) ∘ (z ∘ s) from rfl, aeval_eq_of_mvpoly_lem_4]

theorem aux_le_lem_82 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (2 * g + 1) ≤ G' g := by
  have h₀ : 2 * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.1.2 g)
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hG.le (hG.1.aux_le_lem_6 h₀) (by norm_num)

end AuxNs3373

open AuxNs3373 in
theorem aux_lem_14421 : AuxNs609.AuxNs3373 := by
  intro aux_sym_8186 G G' hG maps g d σ _ x hd hx
  have hH : aux_sym_388 (2 * g + 1) (aux_sym_2463 x) :=
    aux_sym_6714 aux_sym_8186 (by omega) (card_of_mvpoly_lem_6 aux_sym_8186 x hx)
  obtain ⟨R, hR, aux_sym_1515⟩ := maps (2 * g + 1) d d (σ ⊕ Fin d) Sum.inr (aux_sym_2463 x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, aux_sym_8282, -⟩ :=
      aux_sym_8186 σ (Fin d) (G (2 * g + 1)) 0 0 0
    exact aux_sym_6714 aux_sym_8186 (aux_le_lem_82 hG g) (aux_sym_8282 R hR α)
  · have hy : (Sum.elim X (C ∘ AuxNs609.aux_decl_325 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      AuxNs609.aux_decl_325 (C ∘ z) := by
      rw [eq_of_ring_hom_lem_287]; rfl
    have h := aux_sym_1515 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ AuxNs609.aux_decl_325 z)) hy
    rw [mvpoly_aeval_lem_70] at h
    simp only [aeval_lem_17] at h
    rw [← h, coeff_map]
    rfl

end aux_sym_4781.aux_sym_2335.AuxNs609
