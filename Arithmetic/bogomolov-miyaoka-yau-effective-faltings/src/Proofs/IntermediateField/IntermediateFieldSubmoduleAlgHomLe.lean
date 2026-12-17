import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff
import Proofs.Valuation.ValuationFinrankSubmoduleEq

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3500

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical

theorem aux_lem_3207 (k : AuxStruct41) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
    (hB : AuxNs311 L t) {r r' : ℕ} {ν : aux_sym_3292 L t → (Fin (r + 1) → Ω) → ℝ≥0}
    (hν : ∀ b, AuxNs420 b.1 (ν b) ⊤) (e : Fin r' → Fin (r + 1) → Ω) (N' : AuxNs345 L t) (A : Finset (Fin (r + 1) → Ω))
    (co : (Fin (r + 1) → Ω) → Fin r' → Ω) (aux_sym_8282 : ∀ v, ∑ i, co v i • e i = v) (hN' : ∀ v ∈ A, ∀ i, co v i ∈ N'.1)
    (τ : aux_sym_3292 L t → Ω) (hQ : ∀ (b : aux_sym_3292 L t) (q : A), ν b ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) ≤ 1)
    (hgen : ∀ (b : aux_sym_3292 L t) (v : Fin (r + 1) → Ω), ν b v ≤ 1 → ∃ c : A → Ω, (∀ q, b.1 (c q) ≤ 1) ∧
      v = ∑ q, c q • ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)))
    (Con : Finset (aux_sym_3292 L t × (Fin (r + 1) → Ω))) (h_step_23767 : ∀ x ∈ Con, ν x.1 x.2 = 1) :
    ∀ i ≤ r, ∃ h : Fin i → Fin (r + 1) → Ω,
      (∀ j, ∃ η : Fin r' → Ω, (∀ n, η n ∈ N'.1) ∧ h j = ∑ n, η n • e n) ∧
      ∀ x ∈ Con, AuxNs3290 x.1.1 (ν x.1) (Fin.cons x.2 (fun j => (τ x.1)⁻¹ • h j) : Fin (i + 1) → Fin (r + 1) → Ω) := by
  have : Infinite L := by
    have := hB.fld_2584
    infer_instance
  intro i
  induction i with
  | zero => exact fun _ => ⟨Fin.elim0, fun j => j.elim0, fun x hx => aux_lem_20746 (hν x.1) (h_step_23767 x hx) _⟩
  | succ i ih =>
    intro hi
    obtain ⟨h, hη, h_step_2341⟩ := ih (by omega)
    have hS : ∀ x : Con, ∃ S : Submodule L (A → L), S ≠ ⊤ ∧ ∀ l ∉ S, AuxNs3290 x.1.1.1 (ν x.1.1)
        (Fin.snoc (Fin.cons x.1.2 (fun j => (τ x.1.1)⁻¹ • h j) : Fin (i + 1) → Fin (r + 1) → Ω)
          (aux_decl_294 L Ω (fun q : A => (τ x.1.1)⁻¹ • (q : Fin (r + 1) → Ω)) l) : Fin (i + 1 + 1) → Fin (r + 1) → Ω) :=
      fun x => aux_lem_1838 (hν x.1.1) (k.fld_761.norm Ω _ _ x.1.1.1) (fun c => x.1.1.alg_hom_le_lem c) _
        (hQ x.1.1) (hgen x.1.1) _ (h_step_2341 x.1 x.2) (by rw [Module.finrank_fin_fun]; omega)
    choose S h_step_50788 h_step_15074 using hS
    obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S h_step_50788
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
          rw [← Finset.smul_sum, aux_sym_8282]
      | cast j => simpa using hη j
    · intro x hx
      have h1 := h_step_15074 ⟨x, hx⟩ l (hl ⟨x, hx⟩)
      have h2 : aux_decl_294 L Ω (fun q : A => (τ x.1)⁻¹ • (q : Fin (r + 1) → Ω)) l =
          (τ x.1)⁻¹ • ∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω) := by
        simp only [aux_decl_294, Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _
      have h3 : (fun j => (τ x.1)⁻¹ • Fin.snoc h (∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)) j) =
          Fin.snoc (fun j => (τ x.1)⁻¹ • h j) ((τ x.1)⁻¹ • ∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)) :=
        Fin.comp_snoc (fun v => (τ x.1)⁻¹ • v) h _
      rw [h3, Fin.cons_snoc_eq_snoc_cons, ← h2]
      exact h1

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3500
