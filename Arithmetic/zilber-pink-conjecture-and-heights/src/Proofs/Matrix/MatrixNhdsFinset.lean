import Proofs.IntermediateField.IntermediateFieldPolyMatrix26
import Proofs.Matrix.MatrixSubmoduleLinearMap73
import Proofs.Matrix.MatrixDetLinearMap23
import Proofs.Matrix.MatrixNhdsFinset2

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_5183.T
open Matrix Finset aux_sym_6671.Lie aux_sym_6671.LT
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {x y z : aux_sym_8101 r}

theorem aux_lem_1450 (x : aux_sym_8101 r) (i : Fin r) : aux_sym_5425 A x (x - A *ᵥ Pi.single i (x i)) :=
  ⟨_, aux_decl_482.z.s 0 i, by rw [zero_vecMul, sub_zero, zero_add]⟩
theorem aux_lem_15044 (a : aux_sym_5425 A x y) (b : aux_sym_5425 A y z) : aux_sym_5425 A x z := by
  obtain ⟨m, o, rfl⟩ := a
  obtain ⟨m', o', rfl⟩ := b
  refine ⟨m + m', ?_, by rw [mulVec_add, sub_sub]⟩
  induction o' with
  | z => rwa [add_zero]
  | s k i _ h => rw [← add_assoc, sub_sub, ← vecMul_transpose, ← add_vecMul]; exact h.s _ i
theorem aux_decl_225 : matrixDef_110 := fun r A 𝓜 aux_sym_1814 sym l m z => by
  obtain ⟨N, aux_sym_6129⟩ := aux_exists_lem_230 aux_sym_1814 sym
  have h : AuxStruct50 A := ⟨sym, aux_sym_1814.two, aux_sym_1814.neg, aux_sym_6129.pos, by simpa using l, fun S _ n c =>
    coe_eq_univ.1 (aux_sym_1814.con S n fun i a j => c i a j (mem_univ j))⟩
  have aux_sym_3 : ∀ μ ∈ 𝓜, AuxNs133 A μ := fun μ a v q => m μ a v (aux_sym_6129.aux_lem_5680 q.1)
  suffices aux_sym_5197 A 𝓜 by
    obtain ⟨e, f, a, t⟩ := this
    refine ⟨e, f, fun μ k => (h.aux_sym_152 e).aux_decl_765 (fun x => ⟨0, .z, by rw [mulVec_zero, sub_zero]⟩) (fun x _ i => aux_lem_15044 (aux_lem_1450 x i))
      (fun x y i p => ?_) ((aux_sym_3 μ k).aux_sym_152 e) ?_ (a μ k), t⟩
    · convert aux_lem_15044 p (aux_lem_1450 _ i) using 1
      rw [sub_sub, ← mulVec_add, ← Pi.single_add, Pi.sub_apply, show (A.submatrix e e *ᵥ Pi.single i (y i)) i = 2 * y i from
        (dotProduct_single _ _ _).trans (congrArg (· * _) (aux_sym_1814.two _)), show y i + (y i - 2 * y i) = 0 by ring, Pi.single_zero,
        mulVec_zero, sub_zero]
    obtain ⟨_, _, _, _, _, _, t⟩ := t
    exact (t.mu _ ⟨μ, k, rfl⟩).1
  have k : ∀ {n} {X : Matrix (Fin n) (Fin n) ℤ}, Is A X →
      (∀ {𝓝}, AuxStruct50 X → (∀ μ ∈ 𝓝, AuxNs133 X μ) → (∃ x ∈ 𝓝, x ≠ 0) → aux_sym_5197 X 𝓝) → aux_sym_5197 A 𝓜 := fun ⟨e, q⟩ t => by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
    subst q
    obtain ⟨x, a, d⟩ := z
    exact aux_lem_7143 e.symm (t (h.aux_sym_152 _) (Set.forall_mem_image.2 fun x a => (aux_sym_3 x a).aux_sym_152 _)
      ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e i))⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 1 := ⟨r - 2, by omega⟩
  rcases aux_sym_1934 _ A aux_sym_1814 with q | q | q | ⟨l, q⟩ | q | q | q | q | q
  · exact k q aux_lem_20168
  · exact k q fun h => (aux_lem_21161 h).elim
  · exact k q fun h => (aux_lem_10771 h).elim
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact k q aux_lem_16483
  exacts [k q aux_lem_23961, k q aux_lem_19267, k q aux_lem_3980, k q fun h => absurd h.sym (by decide), k q fun h => absurd h.sym (by decide)]

end aux_sym_6671.aux_sym_5183.T
