import Proofs.IntermediateField.IntermediateFieldPolyMatrix28

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_10314.AuxNs1994
open aux_sym_6671
variable {R : ℕ}
theorem aux_lem_22498 {q : ℚ} (h : (aux_sym_10453 q).p R) : aux_sym_1701 R (q : ℝ) := (aux_lem_24355 h).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem aux_sym_120 {D : AuxStruct54} (h : (aux_sym_10453 D).p R) : D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R :=
  ⟨(aux_iff_lem_965.1 h).2.1.1, fun i j k => by
    rw [ad, Finset.sum_eq_single i (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
    exact (aux_iff_lem_965.1 h).2.1.2 i j k⟩
theorem aux_sym_2248 {σ : Type} {P : MvPolynomial σ ℚ} {R' : ℕ} (h : AuxNs30 R P) (l : R ≤ R') : AuxNs30 R' P := ⟨h.1.trans l, (aux_sym_10208 P.coeff).mono h.2 l⟩
theorem aux_le_lem_10215 [Sc] {ι : Type} [Fintype ι] (S : AuxStruct232) (k : ℕ) (f : ι → ℕ) (h : ∀ x, aux_sym_6738 S (aux_sym_10453 (f x)) k) : aux_sym_2678 S k aux_sym_10453 fun C => ∀ x, f x ≤ C :=
  .intro (Finset.univ.sup f) (b := ⟨fun R s => show _ ≤ _ from Finset.sup_le fun x _ => (h x).le R s⟩) fun x => Finset.le_sup (f := f) (Finset.mem_univ x)
end aux_sym_4729.aux_sym_10314.AuxNs1994
