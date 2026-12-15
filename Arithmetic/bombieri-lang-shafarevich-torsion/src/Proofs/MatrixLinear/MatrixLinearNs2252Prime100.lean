import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

noncomputable section
namespace Arithmetic2.FixedDegree.MatrixLinearNs2252
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.FixedDegree

variable {p : ℕ} [Fact p.Prime]

def primeDef_100 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : ConvexMeasureNs106 fun _ : κ' => n) : ConvexMeasureNs106 fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_11036 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : CombinatoricsGraphNs4 fun _ : κ' => n) :
    deg_ne_lem p (1 : κ → ℝ) (Finsupp.mapDomain (primeDef_100 n f) a) = deg_ne_lem p 1 a := by
  unfold deg_ne_lem
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h := fun (i : ConvexMeasureNs106 fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * val_iff_lem_160 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem matrix_linear_mem_lem_1996 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : CoreArithmeticNs16 R fun _ : κ' => n} (hP : P ∈ IsSubmoduleAbsLePred p (fun _ : κ' => n) R 1 γ) :
    rename (primeDef_100 n f) P ∈ IsSubmoduleAbsLePred p (fun _ : κ => n) R 1 γ' := by
  rw [supp_iff_lem_50] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [matrix_linear_eq_lem_11036]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem matrix_linear_mem_lem_1562 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ} {P : CoreArithmeticNs16 R fun _ : κ' => n}
    (hP : P ∈ IsSubmoduleAbsLePred4 p (fun _ : κ' => n) R 1 γ) : rename (primeDef_100 n f) P ∈ IsSubmoduleAbsLePred4 p (fun _ : κ => n) R 1 γ := by
  rw [supp_iff_lem_72] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [matrix_linear_eq_lem_11036]
  exact hP u (mem_support_iff.2 hu)

end MatrixLinearNs2252

open MvPolynomial

theorem matrix_linear_eq_lem_8136 : MatrixLinearNs2252 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (MatrixLinearNs2252.primeDef_100 n e) P,
    ⟨MatrixLinearNs2252.matrix_linear_mem_lem_1562 e hP.1, MatrixLinearNs2252.matrix_linear_mem_lem_1996 e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end Arithmetic2.FixedDegree
