module
public import Proofs.ZMod.RingHomZmodSum
public import Proofs.Measure.MeasureZmodNnreal34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.ZmodFinsetNs10
open aux_sym_4249 aux_sym_1256

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem sum_le_of_finset_lem_101 {ι : Type} (s : Finset ι) (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, aux_sym_297 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (AuxNs325.aux_eq_zero_lem_490 fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AuxNs325.aux_le_lem_2945 (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem sum_eq_lem_654 (b : Module.Basis D ℤ O) {q : ℕ} (x : aux_sym_8728 D q) (y : aux_sym_8728 D m) (c : D → ℕ)
    (h : ∀ j, ((x j).val : ℤ) = ((y j).val : ℤ) + (m : ℤ) * (c j : ℤ)) :
    aux_sym_1850 b x = aux_sym_1850 b y + (m : ℤ) • ∑ j, ((c j : ℕ) : ℤ) • b j := by
  simp only [aux_sym_9833.Field.aux_sym_1850, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem card_sum_le_lem_42 {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → aux_sym_1797 → aux_sym_8728 D (q α)} (hX : AuxNs2909 fun o α => X α o)
    {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → aux_sym_1797 → aux_sym_8728 D m) (Q : (α : σ) → aux_sym_1797 → (D → Fin (q α / m))),
      AuxNs2909 (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, aux_sym_297 (fun o => aux_sym_1850 (b α) (X α o) ≠
          aux_sym_1850 (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α := by
  classical
  haveI : ∀ p : σ × D, NeZero (q p.1) := fun p => inferInstance
  let X' : (p : σ × D) → aux_sym_1797 → ZMod (q p.1) := fun p o => X p.1 o p.2
  let e : ((α : σ) → aux_sym_8728 D (q α)) ≃ ((p : σ × D) → ZMod (q p.1)) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g α j => g (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX' : AuxNs2909 fun o p => X' p o := aux_sym_1069.aux_lem_17925 hX e
  have h_step_56153 : Indep (fun o p => X' p o) Z := by
    refine AuxNs325.aux_lem_28188 hXZ ?_
    intro o o' h
    funext p
    exact congrFun (congrFun h p.1) p.2
  obtain ⟨E, Q, hU, hI, hE⟩ := zmod_le_lem_13 (q := fun p : σ × D => q p.1) hX' aux_sym_5944 h_step_56153 (m := m)
    (fun p => hm p.1)
  let e' : ((p : σ × D) → ZMod m × Fin (q p.1 / m)) ≃ ((α : σ) → aux_sym_8728 D m × (D → Fin (q α / m))) :=
    { toFun := fun g α => (fun j => (g (α, j)).1, fun j => (g (α, j)).2)
      invFun := fun f p => ((f p.1).1 p.2, (f p.1).2 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α o j => E (α, j) o, fun α o j => Q (α, j) o, ?_, ?_, ?_⟩
  · exact aux_sym_1069.aux_lem_17925 hU e'
  · refine AuxNs325.aux_lem_28188 hI ?_
    intro o o' h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · funext α j
      exact congrFun h1 (α, j)
    · funext α j
      exact congrFun h2 (α, j)
    · funext α j
      exact congrFun h3 (α, j)
  · intro α
    have hsub : ∀ o, aux_sym_1850 (b α) (X α o) ≠
        aux_sym_1850 (b α) (fun j => E (α, j) o) + (m : ℤ) • ∑ j, (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) • b α j →
        ∃ j ∈ (Finset.univ : Finset D), aux_sym_4249.aux_sym_1256.aux_sym_1850 (X' (α, j)) o ≠
          aux_sym_4249.aux_sym_1256.aux_sym_1850 (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) := by
      intro o aux_sym_8036
      by_contra aux_sym_3246
      push_neg at aux_sym_3246
      exact aux_sym_8036 (sum_eq_lem_654 (b α) (X α o) (fun j => E (α, j) o) (fun j => (Q (α, j) o : ℕ))
        (fun j => aux_sym_3246 j (Finset.mem_univ j)))
    calc _ ≤ _ := AuxNs325.aux_le_lem_3747 hsub
      _ ≤ ∑ j : D, aux_sym_297 (fun o => aux_sym_4249.aux_sym_1256.aux_sym_1850 (X' (α, j)) o ≠
            aux_sym_4249.aux_sym_1256.aux_sym_1850 (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ)) :=
          sum_le_of_finset_lem_101 _ _
      _ ≤ ∑ _j : D, (m : ℝ) / q α := Finset.sum_le_sum fun j _ => hE (α, j)
      _ = Fintype.card D * (m : ℝ) / q α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end aux_sym_9833.Field.ZmodFinsetNs10
