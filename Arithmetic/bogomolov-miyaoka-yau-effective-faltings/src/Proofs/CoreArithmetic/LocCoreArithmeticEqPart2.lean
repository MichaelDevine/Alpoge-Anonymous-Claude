import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_24074 : IsMatrixLinearEqPred132 := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have matrixLinearDef_486 := hb L Ω F t₀ hB X b S M hM
  have id := hI L Ω F t₀ hB X b S M hM
  have de := h1 L Ω F t₀ hB X b S M hM
  have e : ∀ a a' g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) + -(a' * g ^ 7) * (g * X.D (a * g ^ 7)) := fun a a' g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  refine ⟨fun φ hφ => ⟨(matrixLinearDef_486 15).2.2.1 (matrix_linear_subset_lem_68 ?_ hφ), fun β hβ => ?_⟩, fun a ha a' ha' β => ?_⟩
  · rintro _ ⟨a, ha, a', ha', rfl⟩
    refine submodule_mem_lem_82 (((matrixLinearDef_486 15).1 _).mpr fun β => ?_)
    have m := ((matrixLinearDef_486 7).1 a).mp ha β
    have m' := ((matrixLinearDef_486 7).1 a').mp ha' β
    exact e .. ▸ (M.ring hC β).add_mem (mul_mem m (de β _ m').1) (mul_mem (neg_mem m') (de β _ m).1)
  · obtain ⟨-, ideal_zmod_eventually_lem, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := id β
    refine matrix_linear_prop_lem_2428 (fun φ => IsMatrixLinearExistsPred226 M β (φ * M.gen X β ^ 15)) (by simpa) ?_ (fun a a' h h' => add_mul a a' _ ▸ mvpolyPolyDef_950 _ _ h h')
      (fun c a hc h => ?_) hφ
    · rintro _ ⟨a, ha, a', ha', rfl⟩
      have m := ((matrixLinearDef_486 7).1 a).mp ha β
      have m' := ((matrixLinearDef_486 7).1 a').mp ha' β
      exact e .. ▸ mvpolyPolyDef_950 _ _ (core_arithmetic_eq_lem_9840 _ m _ ((de β _ m').2 hβ)) (core_arithmetic_eq_lem_9840 _ ((M.ring hC β).neg_mem m') _ ((de β _ m).2 hβ))
    · rw [Algebra.smul_def, mul_assoc]
      exact core_arithmetic_eq_lem_9840 _ (M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β hc) _ h
  have m := ((matrixLinearDef_486 7).1 a).mp ha β
  have m' := ((matrixLinearDef_486 7).1 a').mp ha' β
  have n' := (M.ring hC β).neg_mem m'
  obtain ⟨r1, r2⟩ := h2 L Ω F t₀ hB X b S M hM β _ m'
  have g1 := (hm.value β _ m).1
  have g2 : β.2.suppSumProdDef (if β ∈ S.convexMeasureDef_14 then 1 else 0) (M.red β.1 (M.gen X β * X.D (a * M.gen X β ^ 7))) := by
    split_ifs with h
    · exact (Place.matrix_linear_iff_lem_4 _ hC (hm.value β _ (de β _ m).1).1).mp ((id β).2.2.2.2.1 _ ((de β _ m).2 h)).2
    · exact (hm.value β _ (de β _ m).1).1
  simp only [convex_measure_eq_lem_128]
  rw [e, hM.zmod_le_lem_42 _ _ _ (hM.core_arithmetic_le_lem_4136 m.2.1 (de β _ m').1.2.1) (hM.core_arithmetic_le_lem_4136 n'.2.1 (de β _ m).1.2.1),
    hM.zmod_le_lem_74 _ _ _ m.2.1 (de β _ m').1.2.1, hM.zmod_le_lem_74 _ _ _ n'.2.1 (de β _ m).1.2.1, hM.core_arithmetic_eq_lem_6620 m'.2.1]
  refine ⟨fun linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => ?_, fun hn k => hC.artinGaloisDef_482 _ _ _ _ _ _ (by simpa using β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 g1 (r2 hn k))
    (by simpa using β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (β.2.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 k) (hm.value β _ (de β _ m).1).1)⟩
  obtain ⟨s0, s1⟩ := r1 linear_recurrence_eq_lem_500
  have a0 : M.red β.1 (a * M.gen X β ^ 7) ≠ 0 := fun h => linear_recurrence_eq_lem_486 ((Place.matrix_linear_iff_lem_4 _ hC g1).mpr (.inl h))
  have matrix_linear_le_lem_2040 := hC.val_eq_lem_308 _ _ β.2 _ _ a0 s0
  rw [(Place.core_arithmetic_iff_lem_16 _ hC a0 g1).mp linear_recurrence_eq_lem_486, s1, zero_add] at matrix_linear_le_lem_2040
  rcases β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (β.2.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 (.inr linear_recurrence_eq_lem_500.ge)) g2 with h | h
  · rw [h, add_zero]
    exact ⟨mul_ne_zero a0 s0, matrix_linear_le_lem_2040⟩
  · refine ⟨fun h' => ?_, (β.2.core_arithmetic_eq_lem_19856 hC (mul_ne_zero a0 s0) (by omega)).trans matrix_linear_le_lem_2040⟩
    rw [eq_neg_of_add_eq_zero_left h', β.2.artin_galois_eq_lem_102 hC.val_eq_lem_308] at matrix_linear_le_lem_2040
    omega

end Arithmetic2.Parshin.Loc
