module
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyRingHomAevalEq2
public import Proofs.MvPolynomial.MvpolyPolyMatrix37
public import Proofs.NumberField.NumberFieldMvpolyMatrix51

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_309 aux_sym_5167.V.aux_sym_309.AuxNs5257
open AuxNs32.AuxNs3550 (aux_lem_33424 aux_lem_8754 aux_sym_6714)
open aux_sym_8946.AuxNs1390 (aux_sym_10023 aux_lem_16499)

namespace AuxNs3465

abbrev auxDef_11557 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (auxDef_11557 σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (auxDef_11557 σ κ) := Fintype.ofFinite _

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

theorem aux_lem_27481 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact aux_lem_33424 hP (aux_lem_16499 hQ)

theorem of_mvpoly_lem_261 {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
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
      have hm := aux_lem_17869 ((Finsupp.single (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ auxDef_117 α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_sym_6714 (by omega : 1 ≤ 2 * g + 3) (mvpoly_lem_226 _))
        (aux_sym_6714 (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [mvpolyDef_288]
    have h1 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ auxDef_117 α β μ))
      (aux_sym_10023 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (aux_lem_17869 (mon i)))
    have h2 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ auxDef_117 α β μ))
      (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ auxDef_117 α β μ))
    have h3 := aux_lem_33424 (aux_sym_6714 (by have := h_step_16576 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (aux_sym_6714 (by omega : 1 + 1 ≤ g + 1) h2)
    exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_sym_6714 (by omega : 1 ≤ g + 1 + 1) (mvpoly_lem_226 _)) h3)

section AuxNs896
variable {G : ℕ → ℕ} {b i j x y : ℕ}

theorem aux_le_lem_1324 (h : aux_sym_8606 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.aux_sym_266 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem aux_le_lem_463 (h : aux_sym_8606 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.aux_sym_351 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem aux_le_lem_7879 (h : aux_sym_8606 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.aux_sym_32 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem aux_le_lem_1608 (h : aux_sym_8606 G) (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := h.aux_le_lem_6 hx

end AuxNs896

theorem aux_lem_27651 (A W r : ℝ) (d B Q : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j)
    (hB : A ≤ r / 4 * B) (hQ : W * d ≤ r / 4 * ((Q : ℝ) - 1)) (j : ℕ) :
    A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j := by
  simp only [hΓ]
  have h_step_54523 : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have h_step_37414 : (0 : ℝ) ≤ B := by positivity
  have hX : 0 ≤ (B : ℝ) * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        have := mul_le_mul_of_nonneg_right hQ hX
        linarith
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, h_step_54523]
        ring

theorem finset_sum_le_lem_6 (B Q d : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j) (hQ : 1 ≤ Q) :
    ∑ j ∈ Finset.range d, Γ j ≤ d * (B * Q ^ d) := by
  calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ j ∈ Finset.range d, B * Q ^ d :=
        Finset.sum_le_sum fun j hj => by
          rw [hΓ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (Finset.mem_range.mp hj).le)
    _ = d * (B * Q ^ d) := by simp

theorem aux_le_lem_5775 {c x y : ℝ} (hx : 1 ≤ c * x) (hy : 1 ≤ c * y) : 1 ≤ c * min x y := by
  rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

theorem aux_le_lem_2864 {b g C E d N G : ℕ} {r ρ' : ℝ} (f1 : 1 ≤ b) (f2 : g * (4 * (C + 1)) ≤ b)
    (aux_sym_2616 : 8 * E * d ^ 2 + 1 ≤ b) (aux_sym_9157 : G * (N + 1) ≤ b) (hr : 1 ≤ g * r) (hr0 : 0 < r) (h_step_39170 : 1 ≤ G * ρ')
    (h_step_53667 : 0 < ρ') :
    1 ≤ (b : ℝ) * min (min 1 (r / (4 * (C + 1)))) (min (1 / (8 * E * d ^ 2 + 1)) (ρ' / (N + 1))) := by
  refine aux_le_lem_5775 (aux_le_lem_5775 ?_ ?_) (aux_le_lem_5775 ?_ ?_)
  · have : (1 : ℝ) ≤ b := by exact_mod_cast f1
    linarith
  · have h2 : (g : ℝ) * (4 * (C + 1)) ≤ b := by exact_mod_cast f2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hr0.le
    have h4 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 4 * (C + 1))
    linarith
  · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast aux_sym_2616
  · have h2 : (G : ℝ) * (N + 1) ≤ b := by exact_mod_cast aux_sym_9157
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h2 h_step_53667.le
    have aux_sym_10106 := mul_le_mul_of_nonneg_left h_step_39170 (by positivity : (0 : ℝ) ≤ N + 1)
    linarith

end AuxNs3465

end aux_sym_5167.V.aux_sym_7037.AuxNs207
