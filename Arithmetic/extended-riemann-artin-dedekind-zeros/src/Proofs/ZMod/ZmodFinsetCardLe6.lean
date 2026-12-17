module
public import Proofs.ZMod.ZmodFinset3
public import Proofs.ZMod.ZmodFinsetCardLe5

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ZmodFinsetNs8

theorem sum_le_lem_240 {ι : Type} (s : Finset ι) (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, aux_sym_297 (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact (AuxNs325.aux_eq_zero_lem_490 fun ω ⟨j, hj, _⟩ => by simp at hj).le
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (AuxNs325.aux_le_lem_2945 (A := fun ω => ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω => ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    intro ω h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem aux_lem_25377 {q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 D q} (hX : AuxNs2909 X) (j : D) :
    AuxNs2909 (fun ω => X ω j) :=
  ((aux_iff_lem_1763 (E := fun (j : D) (ω : aux_sym_1797) => X ω j)).1 hX).1 j

theorem aux_le_lem_10562 (b : Module.Basis D ℤ O) {t : O} {B : ℕ} (h : finsetDef_86 b t ≤ B) (j : D) :
    |((b.repr t j : ℤ) : ℝ)| ≤ B := by
  have h1 : (b.repr t j).natAbs ≤ B :=
    (Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)).trans h
  have h2 : |b.repr t j| ≤ (B : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  exact_mod_cast h2

theorem eq_of_zmod_lem_347 (b : Module.Basis D ℤ O) {q : ℕ} (x : aux_sym_8728 D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    aux_sym_1850 b (auxDef_3892 b x t) = aux_sym_1850 b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [aux_sym_1850, auxDef_3892, zmodDef_268, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end ZmodFinsetNs8

open ZmodFinsetNs8 in
theorem card_le_lem_85 (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 D q} (hX : AuxNs2909 X)
    {t : aux_sym_1797 → O} (ht : Indep X t) {B : ℕ} (hB : ∀ ω, finsetDef_86 b (t ω) ≤ B) :
    aux_sym_297 (fun ω => aux_sym_1850 b (auxDef_3892 b (X ω) (t ω)) ≠ aux_sym_1850 b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have h_step_3873 : ∀ j, aux_sym_297 (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    AuxNs325.aux_le_lem_4354 (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (aux_lem_25377 hX j)
      (ht.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => aux_le_lem_10562 b (hB ω) j)
  calc aux_sym_297 _ ≤ aux_sym_297 (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine AuxNs325.aux_le_lem_3747 fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (eq_of_zmod_lem_347 b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), aux_sym_297 (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      sum_le_lem_240 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((B : ℝ) / q) := Finset.sum_le_sum fun j _ => h_step_3873 j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end aux_sym_9833.Field
