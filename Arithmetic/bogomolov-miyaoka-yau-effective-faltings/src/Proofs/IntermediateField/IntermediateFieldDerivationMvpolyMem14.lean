module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3388
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aeval_mem_of_mvpoly_lem_35 {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) {σ : Type} (w : σ → K)
    (hw : ∀ i, w i ∈ L) (P : MvPolynomial σ ℤ) : aeval w P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem L a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hw i)

theorem mem_of_intermediate_field_derivation_lem_14 {G : ℕ → ℕ} (hG : AuxNs32.AuxNs263 G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} (hτ : Fintype.card τ ≤ g)
    (L : IntermediateField ℚ K) (hyL : ∀ i, y i ∈ L) (D : Derivation ℚ K K)
    (hD : ∀ i, D (y i) ∈ L ∧ aux_sym_9536 g y (D (y i))) {x : K} (hx : x ∈ L) (hs : aux_sym_9536 g y x) :
    D x ∈ L ∧ aux_sym_9536 (G g) y (D x) := by
  let B : AuxNs1828 := { K := K, τ := τ, y := y, indep := hy }
  refine ⟨?_, (hG.2.2.2.2.2.2.2.1 : AuxNs32.derivationDef_3 G) B g D x ⟨hτ, hτ, fun i => (hD i).2⟩ hs⟩
  obtain ⟨P, -, hP0, hP1⟩ := (hG.2.2.2.2.2.2.1 : AuxNs32.AuxNs46 G) B g x hs
  have h_step_10583 : ∀ o : Option τ, o.elim x y ∈ L := by
    rintro (_ | i)
    · exact hx
    · exact hyL i
  have hchain := IntermediateFieldDerivationNs38.aeval_lem (D.restrictScalars ℤ) (fun o : Option τ => o.elim x y) P
  rw [show aeval (fun o : Option τ => o.elim x y) P = 0 from hP0, map_zero, Fintype.sum_option] at hchain
  simp only [Derivation.coe_restrictScalars, smul_eq_mul, Option.elim_none, Option.elim_some] at hchain
  have aux_sym_8036 : aeval (fun o : Option τ => o.elim x y) (pderiv none P) ≠ 0 := hP1
  have h_step_14152 : D x = -(∑ i, aeval (fun o : Option τ => o.elim x y) (pderiv (some i) P) * D (y i)) /
      aeval (fun o : Option τ => o.elim x y) (pderiv none P) := by
    rw [eq_div_iff aux_sym_8036]
    linear_combination -hchain
  rw [h_step_14152]
  exact div_mem (neg_mem (sum_mem fun i _ => mul_mem (aeval_mem_of_mvpoly_lem_35 L _ h_step_10583 _) (hD i).1))
    (aeval_mem_of_mvpoly_lem_35 L _ h_step_10583 _)

end AuxNs3019.AuxNs3294.AuxNs3388
