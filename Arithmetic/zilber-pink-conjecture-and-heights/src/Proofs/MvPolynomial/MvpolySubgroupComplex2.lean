import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Matrix.MatrixDetTraceDefs5

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9015
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 MvPolynomial aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}
open aux_sym_4729.K in
theorem aux_lem_28842 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) : aux_sym_4729.M.auxDef_6954 ℱ := fun T m R h p hp lt V v k z => by
  obtain ⟨x, n⟩ := not_forall.1 (mt (fun e : ∀ x, T.ev x (m.z k) = 0 => (aux_eq_lem_11073 fun x => (e x).trans (map_zero (T.ev x)).symm : m.z k = 0)) z)
  have b := h.1
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) h.2.2.2.2.2).comp
  have c : aux_sym_4729.aux_decl_368 ℂ (m.κ → ℂ) ≤ R := by simpa [aux_sym_4729.aux_decl_368, aux_sym_4729.AuxNs165.ι] using h.2.1
  have u : ∀ j, aux_sym_4729.aux_decl_368 ℂ Unit ≤ j := fun j => by simp [aux_sym_4729.aux_decl_368, aux_sym_4729.AuxNs165.ι]
  obtain ⟨_, ⟨⟨y, rfl⟩, n⟩, r⟩ := (AuxNs366.aux_lem_6471 Unit _ _ (aux_sym_4729.AuxNs4961.aux_sym_7269 (j := 5) b) (u _) (aux_sym_4729.AuxNs4961.aux_sym_151 c)
    (fun _ q => q.2 ∈ Set.range (aux_sym_4729.M.aux_sym_6799 m) ∧ q.2 k ≠ 0) (aux_sym_10488 (aux_sym_10768 b) 5) () () _ ⟨⟨x, rfl⟩, n⟩).1
  rw [aux_sym_4729.AuxNs4961.aux_eq_lem_6854] at r
  have xs := AuxNs366.aux_sym_8548.1 Unit _ _ (aux_sym_4729.AuxNs4961.aux_sym_7269 b) (u _) (aux_sym_4729.AuxNs4961.aux_sym_151 c) () _ (·.elim) r
  rw [aux_sym_4729.AuxNs4961.aux_eq_lem_6854] at xs
  replace xs : aux_sym_4729.M.aux_sym_2741 m (ℱ R) y := aux_sym_4729.M.aux_lem_25768 xs aux_sym_10862.aux_sym_7235
  exact ⟨y, xs.aux_sym_283 p hp lt V v, aux_sym_4729.M.aux_eq_lem_7309 (xs.aux_decl_274 k) n p hp lt V v⟩
end aux_sym_6671.aux_sym_2206.aux_sym_9015
