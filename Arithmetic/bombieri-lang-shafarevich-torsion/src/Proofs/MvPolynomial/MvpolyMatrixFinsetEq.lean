import Proofs.NumberField.NumberFieldPlaceMvpoly9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs2585

theorem eval_lem_30 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = aux_sym_636 c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, aux_sym_636]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [aux_sym_636]

theorem mvpoly_lem_10 {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end AuxNs2585

open AuxNs2585 in
theorem aux_lem_16983 : AuxNs2585 := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_31185, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [aux_decl_31, Option.elim]
    rw [eval_lem_30]
    exact h_step_31185.zero i
  · simp only [aux_decl_31, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [matrixDef_226]
      field_simp [h_step_31185.ne_zero l]
    simp_rw [hcol, mvpoly_lem_10, eval_lem_30, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := h_step_31185.tangent b i
    calc ∑ l, aux_sym_636 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, aux_sym_636 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end aux_sym_5167.AuxNs1036
