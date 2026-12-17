import Proofs.MvPolynomial.MvpolyAlgHomPrime10
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.WittVector.WittMvpolySubmodule34

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section h_step_9205
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem aux_lem_14762 :
    aux_sym_240 (κ := κ) (φ := φ) (s := s) p n =
      rename (AuxNs2270.aux_decl_674 (h_step_5712 := fun _ : ι => n) (dep := aux_sym_2524 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem aux_mem_lem_1190 {γ : ℝ} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)} (hQ : Q ∈ submoduleDef_45 p _ _ 1 γ) :
    aux_sym_240 (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDef_45 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 γ := by
  rw [aux_lem_14762]
  exact AuxNs2270.aux_mem_lem_1915 _ hQ

theorem mem_of_mvpoly_lem_29 (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))
    (hP : P.totalDegree ≤ k) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) P ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := mem_of_mvpoly_lem_114 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine aux_sym_6919.2 fun a ha => ?_
  rw [aux_iff_lem_956.1 h a ha]
  have h_step_23905 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast h_step_23905

end h_step_9205

end aux_sym_5167.aux_sym_10514
