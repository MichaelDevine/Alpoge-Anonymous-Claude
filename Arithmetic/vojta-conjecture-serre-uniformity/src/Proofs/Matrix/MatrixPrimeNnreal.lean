import Proofs.Matrix.MatrixZmodPrime10

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058 aux_sym_10020

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def nnrealDef_172 (n : ℕ) (β : aux_sym_9450.aux_sym_384 dep) : G.AuxStruct196 dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem finset_eq_zero_lem_6 (n : ℕ) :
    G.wt dep (n := n) (aux_sym_4076 (∅ : Finset (aux_sym_9450.aux_sym_384 dep))) 0 = 0 := by
  funext q
  simp [G.wt, aux_sym_4076]

private theorem eq_of_finset_lem_64 (n : ℕ) {β : aux_sym_9450.aux_sym_384 dep} {T : Finset (aux_sym_9450.aux_sym_384 dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (aux_sym_4076 (insert β T)) 0 = nnrealDef_172 n β + G.wt dep (aux_sym_4076 T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, aux_sym_4076, nnrealDef_172, hβ, G.aux_sym_788.aux_decl_404]
  · cases b <;> simp [G.wt, aux_sym_4076, nnrealDef_172, hγ, G.aux_sym_788.aux_decl_404]

private theorem matrix_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (y : ι → AuxNs265 p) (β : aux_sym_9450.aux_sym_384 dep) :
    (Matrix.of (G.aux_sym_53 dep y fun α : G.AuxStruct196 dep => Pi.single α (1 : AuxNs265 p))).submatrix
      (fun _ : Unit => (β, false)) id = matrixDef_179 β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.aux_sym_53, matrixDef_179, G.aux_sym_788.aux_sym_73]
  · cases b <;> simp [G.aux_sym_53, matrixDef_179, G.aux_sym_788.aux_sym_73, hγ]

private theorem aux_eq_lem_8740 (n : ℕ) (β : aux_sym_9450.aux_sym_384 dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => nnrealDef_172 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [nnrealDef_172, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem aux_lem_16709 : matrixZmodPrimeDef_14 := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj aux_sym_5969 hE hw
  have cone : ∀ T, matrixZmodFinsetDef_2 ξ E y T =
      ξ E (Matrix.of (G.aux_sym_53 dep y fun α : G.AuxStruct196 dep => Pi.single α (1 : AuxNs265 p))) (G.wt dep (aux_sym_4076 T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, finset_eq_zero_lem_6]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.AuxStruct196 dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [aux_sym_5969.smul E _ 0 0 hE hw, aux_sym_10020.nnreal_eq_zero_lem_2]
  · rw [cone, cone, eq_of_finset_lem_64 n hβ, aux_sym_5969.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.AuxStruct196 dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [aux_sym_5969.sub E _ i _ hE hw]
    · rw [← matrix_eq_of_prime_lem_2 y β, ← aux_eq_lem_8740 n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [nnrealDef_172]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
