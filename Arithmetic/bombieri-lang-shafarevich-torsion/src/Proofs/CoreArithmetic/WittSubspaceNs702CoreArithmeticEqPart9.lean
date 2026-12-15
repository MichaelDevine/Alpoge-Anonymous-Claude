import Proofs.WittSubspace.WittSubspaceNs702ZmodExistsPred16

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs1504

variable {p : ℕ}

def IsCoreArithmeticEqZeroPred26 : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem core_arithmetic_eq_zero_lem_558 : IsCoreArithmeticEqZeroPred26 false = 0 := rfl

@[simp] theorem sum_zmod_eq_lem_20 : IsCoreArithmeticEqZeroPred26 true = 1 := rfl

theorem sum_zmod_eq_lem {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • convexMeasureDef_40 (IsCoreArithmeticEqZeroPred26 k) : IsSubmoduleIffPred42 p m) = convexMeasureDef_40 (IsCoreArithmeticEqZeroPred26 l) := by
  cases l <;> simp

theorem sum_eq_of_zmod_lem_14 {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (IsCoreArithmeticEqZeroPred26 k) : IsSubmoduleIffPred42 p m)) l
      (polynomial_rings_iff_lem_218 ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • convexMeasureDef_40 (IsCoreArithmeticEqZeroPred26 k) : IsSubmoduleIffPred42 p m)) =
      zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [zmodZmodDef_158, Function.update]

theorem witt_subspace_eq_of_zmod_lem_22 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) := by
  have h := (matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) 2).comp
    (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodZmodDef_158, MatrixLinearNs370.matrix_linear_exists_lem, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem matrix_linear_eq_lem_6608 (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : IsSubmoduleIffPred42 p m}
    (hu : IsPrimeIffPred22 u) : S.IsMatrixLinearExistsPred624 γ lam ι (coreArithmeticDef_62 u) = S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι u) := by
  rw [show coreArithmeticDef_62 u = mvpolyPolyDef_42 u (m + 1) from (matrix_linear_eq_lem_1652 u).symm, S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _), S.matrix_linear_eq_lem_13140 hγ hu le_rfl]

end CoreArithmeticNs1504

open CoreArithmeticNs1504 in
theorem core_arithmetic_ne_lem_142 : CoreArithmeticNs1504 := by
  intro h_step_hyp_33560 hz p _ _ W _ D S U lam m hU hI ok o ho ξ val_fld_48 ι IsArtinGaloisEqPred2082 hξ h_step_hyp_30254 h_step_hyp_26672 h_lin_indep_not_hyp hunif
  classical
  have coeff_ne_zero_of_val_lem : ∀ a b, IsCoreArithmeticIffPred60 p a ι 1 ≠ IsCoreArithmeticIffPred60 p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)
  have h_step_hyp_42240 : MatrixLinearNs370.MatrixLinearNs1134 IsArtinGaloisEqPred2082 := by
    have := (MatrixLinearNs370.convex_measure_iff_lem_316.1 hunif).1 false
    convert this using 1
    funext ω
    simp [zmodZmodDef_158]
  obtain ⟨I, hI1, h_step_hyp_7284⟩ := h_lin_indep_not_hyp
  obtain ⟨h, h_eq_hyp_9790, hh⟩ := MatrixLinearNs370.conj (Z := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (Z' := IsArtinGaloisEqPred2082) (I := insert (IsCoreArithmeticIffPred60 p m ι 0) I)
    (prime_eq_zero_lem_4 (Finset.mem_insert_self _ _)) (h_step_hyp_7284.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532) h_step_hyp_42240)
  have core_arithmetic_eq_lem_3242 : Disjoint ({IsCoreArithmeticIffPred60 p m ι 1} : Finset CombinatoricsGraphNs16) (insert (IsCoreArithmeticIffPred60 p m ι 0) I) := by
    simp [hI1, coeff_ne_zero_of_val_lem]
  have hX : MatrixLinearNs370.convex_measure_eq_lem_1760 h X = X :=
    MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 core_arithmetic_eq_lem_3242.symm (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
  obtain ⟨N, hN, mvpoly_poly_ideal_exists_lem_42, hdn⟩ := hξ.1.2 ι IsCoreArithmeticEqZeroPred26 true (fun k => if k = true then 1 else 0) (by simp)
  rw [sum_eq_of_zmod_lem_14] at hN
  have hM := h_step_hyp_33560 p W (m + 1) (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ _ true N h (witt_subspace_eq_of_zmod_lem_22 ι)
    (fun a => (S.convex_measure_prop_lem_1608 ok.pf ok.le).zmod_eq_lem_226 _ a h (witt_subspace_eq_of_zmod_lem_22 ι)) (fun w a hw => hξ.2.zmod_eq_lem_226 _ w a h (witt_subspace_eq_of_zmod_lem_22 ι) hw) hN
  have heq : (fun α => MatrixLinearNs370.convex_measure_eq_lem_1760 h (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) X 0 α)) = zmodZmodDef_158 IsArtinGaloisEqPred2082 X 0 := by
    funext b ω
    cases b
    · simpa [zmodZmodDef_158] using congrFun hh ω
    · simpa [zmodZmodDef_158] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨ConvexMeasureCellNs8.map (W.prop_fld_1460 h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [mvpoly_poly_ideal_exists_lem_42, sum_zmod_eq_lem, sum_zmod_eq_lem_20, matrix_linear_eq_lem_6608 S ok.pf lam ι matrix_linear_eq_lem_12532,
      (S.convex_measure_le_lem_3974 ok.pf le_rfl).eqv h _ (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532)]
    exact congrArg _ hX
  · change h • N.deriv_norm_integral_le_lem_2 = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ h_eq_hyp_9790 core_arithmetic_eq_lem_3242
  have h_step_hyp_49262 : MatrixLinearNs370.MatrixLinearNs1134 fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (X ω) := by
    have := (MatrixLinearNs370.convex_measure_iff_lem_316.1 (core_arithmetic_eq_of_zmod_lem_28 hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [zmodZmodDef_158] using this
  obtain ⟨h', h_step_hyp_5746, hh'⟩ := MatrixLinearNs370.conj (Z := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) (Z' := fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (X ω))
    (I := {IsCoreArithmeticIffPred60 p o ι 1, IsCoreArithmeticIffPred60 p m ι 1}) (prime_eq_zero_lem_4 (by simp))
    (fun x y hxy => congrArg (MatrixLinearNs370.zmodZmodDef p (o + 1)) (prime_eq_zero_lem_4 (I := {IsCoreArithmeticIffPred60 p o ι 1, IsCoreArithmeticIffPred60 p m ι 1}) (by simp) hxy))
    (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532) h_step_hyp_49262)
  have has_deriv_eq_lem_62 : Disjoint ({IsCoreArithmeticIffPred60 p o ι 0} : Finset CombinatoricsGraphNs16) {IsCoreArithmeticIffPred60 p o ι 1, IsCoreArithmeticIffPred60 p m ι 1} := by
    simp [fun a b => (coeff_ne_zero_of_val_lem a b).symm]
  have h_step_hyp_4904 : MatrixLinearNs370.convex_measure_eq_lem_1760 h' (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) :=
    MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_step_hyp_5746 has_deriv_eq_lem_62.symm (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
  obtain ⟨N', hN', h_eq_hyp_8056, h_le_hyp_11326⟩ := h_step_hyp_30254.1.2 ι IsCoreArithmeticEqZeroPred26 false (fun k => if k = false then 1 else 0) (by simp)
  rw [sum_eq_of_zmod_lem_14] at hN'
  have hM' := h_step_hyp_33560 p W (o + 1) (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1)) val_fld_48 _ false N' h' (witt_subspace_eq_of_zmod_lem_22 ι)
    (fun a => (S.convex_measure_prop_lem_1608 ok.pf ok.le).zmod_eq_lem_226 _ a h' (witt_subspace_eq_of_zmod_lem_22 ι))
    (fun w a hw => h_step_hyp_30254.2.zmod_eq_lem_226 _ w a h' (witt_subspace_eq_of_zmod_lem_22 ι) hw) hN'
  have heq' : (fun α => MatrixLinearNs370.convex_measure_eq_lem_1760 h' (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 α)) =
      fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 IsArtinGaloisEqPred2082 X 0 b ω) := by
    funext b ω
    cases b
    · simpa [zmodZmodDef_158] using (congrFun h_step_hyp_4904 ω).trans (congrFun h_step_hyp_26672 ω).symm
    · simpa [zmodZmodDef_158] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨ConvexMeasureCellNs8.map (W.prop_fld_1460 h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [h_eq_hyp_8056, sum_zmod_eq_lem, core_arithmetic_eq_zero_lem_558, matrix_linear_eq_lem_6608 S ok.pf lam ι matrix_linear_eq_lem_12532,
      (S.convex_measure_le_lem_3974 ok.pf le_rfl).eqv h' _ (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532), h_step_hyp_4904]
  · change h' • N'.deriv_norm_integral_le_lem_2 = _
    rw [h_le_hyp_11326]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ h_step_hyp_5746 has_deriv_eq_lem_62

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
