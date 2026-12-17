import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.MvPolynomial.MvpolyFinrankSubmodule
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_7988 : aux_sym_3085.cardDef_63 := by
  intro ι Z _ y S k₀ m N J hy hS
  have : Infinite aux_sym_3085.Q := Infinite.of_injective (Nat.cast : ℕ → aux_sym_3085.Q) Nat.cast_injective
  have : Nonempty S := hS.to_subtype
  have hy' : ∀ z : S, (fun z : S => y z) z ≠ 0 := fun z => hy z
  have hr : ∀ e, aux_sym_3085.aux_sym_332 e y S = Module.finrank aux_sym_3085.Q (aux_sym_3085.P.MvpolyFinrankNs8.submoduleProdDef e fun z : S => y z) := fun e => rfl
  have aux_sym_918 := fun e => aux_sym_3085.P.MvpolyFinrankNs8.aux_sym_9800 (fun z : S => y z) hy' e
  refine ⟨fun e => ?_, fun hN aux_sym_5952 => ?_⟩
  · simp only [hr]
    exact aux_sym_918 e
  · obtain ⟨i, hi, h⟩ := aux_sym_3085.P.MvpolyFinrankNs8.aux_sym_3108 (fun i => aux_sym_3085.aux_sym_332 (k₀ + i * m) y S) N J hN
      (by simp only [hr]; exact (aux_sym_918 _).1)
      (lt_of_le_of_lt (by simp only [hr]; exact (aux_sym_918 _).2.2) aux_sym_5952)
    refine ⟨i, hi, ?_⟩
    have h' : N * aux_sym_3085.aux_sym_332 (k₀ + (i + 1) * m) y S ≤ (N + 1) * aux_sym_3085.aux_sym_332 (k₀ + i * m) y S := h
    have e1 : k₀ + (i + 1) * m = k₀ + i * m + m := by ring
    rw [e1] at h'
    exact h'
