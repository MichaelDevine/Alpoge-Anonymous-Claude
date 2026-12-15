import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4
import Proofs.MatrixLinear.ArtinGaloisNs1554NormPolynomialRingsEq

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1554

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical

theorem lin_indep_prop_of_matrix_lem_2 (k : ArtinGaloisNs206) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
    (hB : CoreArithmeticValuesNs L t) {r r' : ℕ} {ν : ArtinGaloisDefsNs6 L t → (Fin (r + 1) → Ω) → ℝ≥0}
    (hν : ∀ b, AbelianHeightsNs22 b.1 (ν b) ⊤) (e : Fin r' → Fin (r + 1) → Ω) (N' : CoreArithmeticNs172 L t) (A : Finset (Fin (r + 1) → Ω))
    (co : (Fin (r + 1) → Ω) → Fin r' → Ω) (matrix_linear_eq_lem_10524 : ∀ v, ∑ i, co v i • e i = v) (hN' : ∀ v ∈ A, ∀ i, co v i ∈ N'.1)
    (τ : ArtinGaloisDefsNs6 L t → Ω) (hQ : ∀ (b : ArtinGaloisDefsNs6 L t) (q : A), ν b ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) ≤ 1)
    (hgen : ∀ (b : ArtinGaloisDefsNs6 L t) (v : Fin (r + 1) → Ω), ν b v ≤ 1 → ∃ c : A → Ω, (∀ q, b.1 (c q) ≤ 1) ∧
      v = ∑ q, c q • ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)))
    (Con : Finset (ArtinGaloisDefsNs6 L t × (Fin (r + 1) → Ω))) (h_eq_hyp_4186 : ∀ x ∈ Con, ν x.1 x.2 = 1) :
    ∀ i ≤ r, ∃ h : Fin i → Fin (r + 1) → Ω,
      (∀ j, ∃ η : Fin r' → Ω, (∀ n, η n ∈ N'.1) ∧ h j = ∑ n, η n • e n) ∧
      ∀ x ∈ Con, MatrixLinearNs1310 x.1.1 (ν x.1) (Fin.cons x.2 (fun j => (τ x.1)⁻¹ • h j) : Fin (i + 1) → Fin (r + 1) → Ω) := by
  have : Infinite L := by
    have := hB.val_fld_5836
    infer_instance
  intro i
  induction i with
  | zero => exact fun _ => ⟨Fin.elim0, fun j => j.elim0, fun x hx => matrix_linear_prop_lem_1528 (hν x.1) (h_eq_hyp_4186 x hx) _⟩
  | succ i ih =>
    intro hi
    obtain ⟨h, hη, h_step_hyp_2712⟩ := ih (by omega)
    have hS : ∀ x : Con, ∃ S : Submodule L (A → L), S ≠ ⊤ ∧ ∀ l ∉ S, MatrixLinearNs1310 x.1.1.1 (ν x.1.1)
        (Fin.snoc (Fin.cons x.1.2 (fun j => (τ x.1.1)⁻¹ • h j) : Fin (i + 1) → Fin (r + 1) → Ω)
          (abs_sum_ne_zero_lem L Ω (fun q : A => (τ x.1.1)⁻¹ • (q : Fin (r + 1) → Ω)) l) : Fin (i + 1 + 1) → Fin (r + 1) → Ω) :=
      fun x => submodule_ne_of_finrank_sum_lem (hν x.1.1) (k.val_fld_1726.norm Ω _ _ x.1.1.1) (fun c => x.1.1.artin_galois_exists_lem_4 c) _
        (hQ x.1.1) (hgen x.1.1) _ (h_step_hyp_2712 x.1 x.2) (by rw [Module.finrank_fin_fun]; omega)
    choose S h_nonempty_hyp_44 h_step_hyp_17086 using hS
    obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S h_nonempty_hyp_44
    refine ⟨Fin.snoc h (∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)), ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last =>
        refine ⟨fun n => ∑ q : A, algebraMap L Ω (l q) * co q n, fun n => ?_, ?_⟩
        · refine N'.1.sum_mem fun q _ => N'.1.mul_mem ?_ (hN' q q.2 n)
          exact N'.1.algebraMap_mem ⟨algebraMap L Ω (l q), L⟮t⟯.algebraMap_mem (l q)⟩
        · simp only [Fin.snoc_last, Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.smul_sum, matrix_linear_eq_lem_10524]
      | cast j => simpa using hη j
    · intro x hx
      have h1 := h_step_hyp_17086 ⟨x, hx⟩ l (hl ⟨x, hx⟩)
      have h2 : abs_sum_ne_zero_lem L Ω (fun q : A => (τ x.1)⁻¹ • (q : Fin (r + 1) → Ω)) l =
          (τ x.1)⁻¹ • ∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω) := by
        simp only [abs_sum_ne_zero_lem, Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _
      have h3 : (fun j => (τ x.1)⁻¹ • Fin.snoc h (∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)) j) =
          Fin.snoc (fun j => (τ x.1)⁻¹ • h j) ((τ x.1)⁻¹ • ∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)) :=
        Fin.comp_snoc (fun v => (τ x.1)⁻¹ • v) h _
      rw [h3, Fin.cons_snoc_eq_snoc_cons, ← h2]
      exact h1

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1554
