import Proofs.MvPolynomial.MvpolyMatrixDet218

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7303.AuxNs1334
export aux_sym_6671.aux_sym_7303 (aux_sym_1830 AuxNs173 finrankSubmoduleComplexDef_6 AuxNs188 aux_sym_10453 auxDef_3761 auxDef_502 traceSubmoduleDef auxDef_388 submoduleRingHomComplexDef_3 aux_sym_9070 AuxNs223 AuxNs2654 complexDef_293 auxDef_12252 auxDef_8730 auxDef_6616 AuxStruct302 auxDef_1129 detDef_6 auxDef_12462 linIndepComplexDef_14)
open Matrix Complex
theorem of_submodule_lem_5 {m : ℕ} {A : aux_sym_5046 m ℝ} {U : Set (aux_sym_5046 m ℤ)} (h3 : A ^ 3 = -A) (s : A ∈ Submodule.span ℝ (aux_sym_9078.matrixDef_73 '' U))
    (c : ∀ u ∈ U, ∀ u' ∈ U, u * u' = u' * u) {B : ℝ} {d : ℕ} {i j} (h : W.aux_sym_1830 B (d * (I * A i j))) (l : (3 ^ m ^ 2 : ℕ) ≤ B) :
    aux_sym_1830 B (d * (I * A i j)) := by
  classical
  obtain ⟨T, t1, t2⟩ := aux_sym_1134 m ((Int.castRingHom ℂ).mapMatrix '' U) (by
    rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
    rw [← map_mul, ← map_mul, c u a v b])
  obtain ⟨L, l1, -, aux_sym_1247⟩ := aux_lem_8385.aux_sym_1032 ext h.1.tower_top (T.image fun X => d * X i j) (y := B) (le_trans (Nat.cast_le.2
    (Finset.card_image_le.trans t1)) (by linarith [aux_sym_8114 B])) fun σ _ => by
      let f := (σ.toRingHom.comp ofRealHom).mapMatrix (m := Fin m)
      refine Finset.mem_image.2 ⟨σ I • f A, t2 _ (Submodule.smul_mem _ _ ?_) ?_, by simp [f]⟩
      · refine Submodule.span_induction (p := fun X _ => f X ∈ _) ?_ (by simp) (fun _ _ _ _ a b => map_add f _ _ ▸ add_mem a b)
          (fun t X _ a => ?_) s
        · rintro _ ⟨u, a, rfl⟩
          exact Submodule.subset_span ⟨u, a, Matrix.ext fun i j => by simp [f, aux_sym_9078.matrixDef_73]⟩
        · rw [show f (t • X) = σ t • f X from Matrix.ext fun i j => by simp [f]]
          exact Submodule.smul_mem _ _ a
      · rw [smul_pow, ← map_pow, ← map_pow, h3, I_pow_three, map_neg, map_neg, neg_smul_neg]
  exact .aux_decl_157 h l1 aux_sym_1247 (by linarith [aux_sym_8114 B])
theorem aux_lem_7917 (h : aux_sym_10278.submoduleRingHomComplexDef_3) : submoduleRingHomComplexDef_3 := fun m => by
  obtain ⟨c, h⟩ := h m
  refine ⟨c + 2 * 3 ^ m ^ 2, fun Q A U B q a s u => (h Q A U B q a s u).imp fun d e => ⟨e.1, e.2.1.trans
    (Nat.pow_le_pow_right (by omega) (by omega)), fun i j => ⟨?_, (e.2.2 i j).2⟩⟩⟩
  have l : Real.log 2 ≤ Real.log (B + 2) := Real.log_le_log two_pos (le_add_of_nonneg_left B.cast_nonneg)
  have aux_sym_1247 := Real.log_two_gt_d9
  have c0 : (0 : ℝ) ≤ c * Real.log (B + 2) := mul_nonneg c.cast_nonneg (by linarith)
  have c1 : (3 : ℝ) ^ m ^ 2 ≤ 2 * 3 ^ m ^ 2 * Real.log (B + 2) := by nlinarith [show (0 : ℝ) < 3 ^ m ^ 2 by positivity]
  have c2 : (0 : ℝ) < 3 ^ m ^ 2 := by positivity
  exact of_submodule_lem_5 a s (fun v b => (u v b).2.1) (W.aux_sym_3091.mono (e.2.2 i j).1 (by push_cast; linarith)) (by push_cast; linarith)

end aux_sym_6671.aux_sym_7303.AuxNs1334
