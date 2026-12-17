import Proofs.General.AuxLeLemmas159
import Proofs.NumberField.NumberFieldMvpolyFinrankEq19
import Proofs.MvPolynomial.Mvpoly45
import Proofs.NumberField.NumberFieldMvpolyFinset19

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_309 aux_sym_5167.V.aux_sym_309.AuxNs5257
open AuxNs32.AuxNs3550 (aux_lem_33424 aux_lem_8754 aux_sym_6714)
open aux_sym_8946.AuxNs1390 (aux_sym_10023 aux_lem_16499)

namespace AuxNs3465

abbrev auxDef_11557 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (auxDef_11557 σ κ) :=
    (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (auxDef_11557 σ κ) :=
    Fintype.ofFinite _

theorem card_le_lem_183 (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (auxDef_11557 σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : auxDef_11557 σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem aux_lem_17869 {τ : Type} (s : τ →₀ ℕ) : aux_sym_388 s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem mvpoly_lem_226 {τ : Type} (i : τ) : aux_sym_388 1 (X i : MvPolynomial τ ℤ) := by
  have h := aux_lem_17869 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem aux_lem_27481 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact aux_lem_33424 hP (aux_lem_16499 hQ)

theorem of_mvpoly_lem_261 {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : aux_sym_388 g den)
    (hnum : ∀ l, aux_sym_388 g (num l)) (ha : a ≤ g) (hE : E ≤ g) (h_step_16576 : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : aux_sym_388 (2 * g + 4) (mvpolyDef_288 den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyDef_288]
    exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_lem_8754 (aux_sym_10023 _ hden) (mvpoly_lem_226 _))
      (aux_sym_6714 (by omega) (aux_sym_10023 _ (hnum l))))
  · cases b
    · simp only [mvpolyDef_288]
      exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_sym_6714 (by omega : 1 ≤ 1 + g) (mvpoly_lem_226 _))
        (aux_lem_8754 (mvpoly_lem_226 _) (aux_sym_10023 _ hden)))
    · simp only [mvpolyDef_288]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := aux_lem_17869 ((Finsupp.single
          (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ auxDef_117 α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact aux_sym_6714 (by omega) (aux_lem_27481
          (aux_sym_6714 (by omega : 1 ≤ 2 * g + 3) (mvpoly_lem_226 _))
        (aux_sym_6714 (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [mvpolyDef_288]
    have h1 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ auxDef_117 α β μ))
      (aux_sym_10023 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (aux_lem_17869 (mon i)))
    have h2 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ auxDef_117 α β μ))
      (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ auxDef_117 α β μ))
    have h3 := aux_lem_33424 (aux_sym_6714 (by have := h_step_16576 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (aux_sym_6714 (by omega : 1 + 1 ≤ g + 1) h2)
    exact aux_sym_6714 (by omega) (aux_lem_27481
        (aux_sym_6714 (by omega : 1 ≤ g + 1 + 1) (mvpoly_lem_226 _)) h3)

section AuxNs896
variable {G : ℕ → ℕ} {b i j x y : ℕ}

end AuxNs896

end AuxNs3465

end aux_sym_5167.V.aux_sym_7037.AuxNs207
