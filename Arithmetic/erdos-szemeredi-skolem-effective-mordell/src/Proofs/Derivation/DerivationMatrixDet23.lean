module
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def algHomSubalgebraComplexDef (g M : ℕ) : Subalgebra ℚ (aux_sym_765 g) :=
  Algebra.adjoin ℚ (insert (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)) (insert (auxDef_13853 g)
    (Set.range fun p : Multiset (Fin g) × aux_sym_10374 g M => multisetDef_2 p.1 M p.2)))

private def complexDef_262 (t : optionDef_95 g) : ℂ := t.elim 1 fun _ => (2 * Real.pi * I)⁻¹

private def derivationComplexDef_4 (t : optionDef_95 g) : Derivation ℂ (aux_sym_765 g) (aux_sym_765 g) :=
  complexDef_262 t • AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1)

private theorem det_mem_of_matrix_lem_4 {n : Type} [Fintype n] [DecidableEq n] {S : Subalgebra ℚ (aux_sym_765 g)}
    (A : Matrix n n (aux_sym_765 g)) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  have h := RingHom.map_det S.val.toRingHom (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S))
  have hm : S.val.toRingHom.mapMatrix (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S)) = A := by
    ext i j
    rfl
  rw [hm] at h
  rw [← h]
  exact Subtype.property _

private theorem aux_mem_lem_2722 (M : ℕ) : auxDef_13853 g ∈ algHomSubalgebraComplexDef g M :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

private theorem mem_of_multiset_lem (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) :
    multisetDef_2 s M c ∈ algHomSubalgebraComplexDef g M :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨(s, c), rfl⟩))

private theorem aux_mem_lem_1330 {M : ℕ} (t : optionDef_95 g) {F : aux_sym_765 g} (hF : F ∈ algHomSubalgebraComplexDef g M) :
    derivationComplexDef_4 t F ∈ algHomSubalgebraComplexDef g M := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨⟨s, c⟩, rfl⟩
    · rw [derivationComplexDef_4, Derivation.smul_apply, Derivation.map_algebraMap, smul_zero]
      exact zero_mem _
    · rw [derivationComplexDef_4, Derivation.smul_apply, aux_eq_lem_4599]
      split_ifs with ht
      · subst ht
        rw [complexDef_262, Option.elim_none, one_smul]
        exact one_mem _
      · rw [smul_zero]
        exact zero_mem _
    · cases t with
      | none =>
        rw [derivationComplexDef_4, Derivation.smul_apply, eq_zero_of_multiset_lem_3, smul_zero]
        exact zero_mem _
      | some p =>
        rw [derivationComplexDef_4, Derivation.smul_apply, complex_of_multiset_lem, smul_smul, complexDef_262,
          Option.elim_some, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
        exact mem_of_multiset_lem _ M c
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (aux_sym_765 g), Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem matrix_det_eq_lem_32 (G : optionDef_95 g → aux_sym_765 g) :
    cardDef_99 G = auxDef_13853 g ^ (2 * g + 3) * (Matrix.of fun s t => derivationComplexDef_4 t (G s)).det := by
  have hB : (Matrix.of fun s t => derivationComplexDef_4 t (G s)) = Matrix.of fun s t =>
      (fun t => algebraMap ℂ (aux_sym_765 g) (complexDef_262 t)) t *
        (Matrix.of fun s t => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (G s)) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, derivationComplexDef_4, Derivation.smul_apply,
      Algebra.smul_def]
  rw [hB, Matrix.det_mul_row, Fintype.prod_option, cardDef_99, AuxNs6910.aux_sym_343]
  simp only [complexDef_262, Option.elim_none, Option.elim_some, map_one, one_mul, Finset.prod_const,
    Finset.card_univ, ← map_pow, inv_pow, Algebra.smul_def]
  ring

theorem aux_le_lem_7236 (g M : ℕ) : aux_sym_7552 g M ≤ algHomSubalgebraComplexDef g M := by
  refine sInf_le ⟨Algebra.subset_adjoin (Set.mem_insert _ _), fun c => ?_, fun E => ?_, fun F hF f i => ?_⟩
  · exact mul_mem (aux_mem_lem_2722 M) (mem_of_multiset_lem 0 M c)
  · exact mul_mem (pow_mem (aux_mem_lem_2722 M) _)
      (det_mem_of_matrix_lem_4 _ fun i j => mem_of_multiset_lem {j} M (E i))
  · have hG : ∀ s, Function.update (fun s => aux_sym_3115 M (f s)) i F s ∈ algHomSubalgebraComplexDef g M := by
      intro s
      rcases eq_or_ne s i with rfl | hs
      · rw [Function.update_self]
        exact hF
      · rw [Function.update_of_ne hs]
        exact mul_mem (aux_mem_lem_2722 M) (mem_of_multiset_lem 0 M (f s))
    rw [matrix_det_eq_lem_32]
    exact mul_mem (pow_mem (aux_mem_lem_2722 M) _)
      (det_mem_of_matrix_lem_4 _ fun s t => aux_mem_lem_1330 t (hG s))

end aux_sym_5167.aux_sym_6953
