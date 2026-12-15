import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace CoreArithmeticNs3576

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def conj (j : F ≃+* F) (a : Derivation ℤ F F) : Derivation ℤ F F :=
  Derivation.mk'
    { toFun := fun f => j (a (j.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by simp only [map_zsmul, RingHom.id_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

theorem matrix_linear_eq_of_poly_lem (j : F ≃+* F) (a : Derivation ℤ F F) (f : F) : conj j a f = j (a (j.symm f)) := rfl

def coreArithmeticDef_606 (j : CoreArithmeticValuesNs2 k F F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk'
    { toFun := fun f => j.σ (D (j.σ.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
        simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, j.comm, RingEquiv.apply_symm_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

variable [MatrixLinearNs232 k F]

theorem core_arithmetic_iff_lem_170 (hT : ArtinGaloisStruct262) (j : CoreArithmeticValuesNs2 k F F) (P : Place k F) (n : ℤ) (f : F) :
    (P.convex_measure_le_lem_14 j).suppSumProdDef n (j.σ f) ↔ P.suppSumProdDef n f := by
  unfold Place.suppSumProdDef
  rw [(hT k F F j P f).1, map_eq_zero_iff _ j.σ.injective]

theorem core_arithmetic_eq_lem_800 (hT : ArtinGaloisStruct262) (j : CoreArithmeticValuesNs2 k F F) (P : Place k F) (z f : F) (m : ℕ) :
    (P.convex_measure_le_lem_14 j).norm_exists_of_submodule_lem (j.σ z) (j.σ f) m = j.σ (P.norm_exists_of_submodule_lem z f m) := by
  induction m with
  | zero => simp only [Place.norm_exists_of_submodule_lem, map_mul, map_zpow₀, (hT k F F j P f).1]
  | succ m ih =>
    simp only [Place.norm_exists_of_submodule_lem, ih, map_div₀, map_sub, j.comm, (hT k F F j P _).2]

theorem core_arithmetic_eq_lem_20534 (hT : ArtinGaloisStruct262) (j : CoreArithmeticValuesNs2 k F F) (P : Place k F) (z f : F) (i : ℤ) :
    (P.convex_measure_le_lem_14 j).mvpoly_poly_tot_deg_exists_lem (j.σ z) i (j.σ f) = j.τ (P.mvpoly_poly_tot_deg_exists_lem z i f) := by
  unfold Place.mvpoly_poly_tot_deg_exists_lem
  rw [(hT k F F j P f).1]
  split_ifs
  · simp
  · rw [core_arithmetic_eq_lem_800 hT, (hT k F F j P _).2]

end CoreArithmeticNs3576

open CoreArithmeticNs3576

theorem core_arithmetic_eq_lem_1914 : IsMatrixLinearEqPred694 := by
  intro hC _ hL hS k F _ _ _ _ X j d d' a h_diff_on_diff_hyp_6 ha
  have hT := hC.val_fld_4910
  have h_ne_zero_hyp_1314 := hC.val_fld_3306
  obtain ⟨⟨D, N, hP⟩, h_step_hyp_30152⟩ := hL k F X d a ha
  set a' := conj j.σ a with h_step_hyp_11394
  have ha' : ConvexMeasureNs256 d' a' := fun c => by
    have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
    rw [h_step_hyp_11394, matrix_linear_eq_of_poly_lem, hs, ha, j.comm, ← h_diff_on_diff_hyp_6, RingEquiv.apply_symm_apply]
  have h_norm_hyp_46 : X.D (j.σ X.x) ≠ 0 ∧ ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := by
    have h1 : coreArithmeticDef_606 j X.D (j.σ X.x) = 1 := by
      simp [coreArithmeticDef_606, X.hD]
    have h2 := hC.val_fld_2134 k F (coreArithmeticDef_606 j X.D) X.D (j.σ X.x) h1
    have h3 : ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := fun w => by
      conv_lhs => rw [h2]
      simp [coreArithmeticDef_606]
    refine ⟨fun h0 => ?_, h3⟩
    have := congrArg (fun D : Derivation k F F => D X.x) h2
    simp [h0, X.hD] at this
  obtain ⟨hD0, h_le_hyp_2874⟩ := h_norm_hyp_46
  set D' := D.image (Place.convex_measure_le_lem_14 j) with h_step_hyp_19630
  set z' : Place k F → F := fun P' => j.σ (P'.convex_measure_le_lem_14 j.symm).polynomial_rings_exists_lem_18 with h_step_hyp_39472
  have hinj : Set.InjOn (Place.convex_measure_le_lem_14 j) (D : Set (Place k F)) :=
    fun P _ Q _ h => (Place.bij_eq_lem_30 j).1 h
  have hP' : CoreArithmeticNs524 a' D' z' N := by
    refine ⟨fun P' h_step_hyp_50712 => ?_, fun P' h_step_hyp_50712 => ?_⟩
    · obtain ⟨P, h_step_hyp_56208, rfl⟩ := Finset.mem_image.mp h_step_hyp_50712
      simp only [h_step_hyp_39472, Place.core_arithmetic_eq_lem_13534, h_step_hyp_11394, matrix_linear_eq_of_poly_lem, RingEquiv.symm_apply_apply]
      refine ⟨?_, (core_arithmetic_iff_lem_170 hT j P _ _).2 (hP.1 P h_step_hyp_56208).2⟩
      rw [(hT k F F j P _).1]
      exact (hP.1 P h_step_hyp_56208).1
    · set P₀ := P'.convex_measure_le_lem_14 j.symm with hP₀
      have h_step_hyp_50850 : P₀ ∉ D := fun h => h_step_hyp_50712 (Finset.mem_image.mpr ⟨P₀, h, Place.bij_eq_lem_28 j P'⟩)
      have hw : P₀.nat_deg_exists_lem (j.σ.symm P'.polynomial_rings_exists_lem_18) = 1 := by
        rw [hP₀]
        exact (hT k F F j.symm P' P'.polynomial_rings_exists_lem_18).1.trans (P'.matrix_linear_exists_lem_1188 h_ne_zero_hyp_1314)
      have hw0 : P₀.suppSumProdDef 0 (j.σ.symm P'.polynomial_rings_exists_lem_18) := Or.inr (by rw [hw]; norm_num)
      have hA := ((h_step_hyp_30152 P₀ P₀.polynomial_rings_exists_lem_18 (P₀.matrix_linear_exists_lem_1188 h_ne_zero_hyp_1314)).2.1 (hP.2 P₀ h_step_hyp_50850) _).1 hw0
      have h := (core_arithmetic_iff_lem_170 hT j P₀ 0 _).2 hA
      rw [hP₀, Place.bij_eq_lem_28] at h
      exact h
  refine ⟨a', ha', fun q hq hq' => ?_⟩
  rw [hS k F X d' a' D' z' N ha' hP' _ hq', hS k F X d a D (fun P => P.polynomial_rings_exists_lem_18) N ha hP q hq, map_sum,
    h_step_hyp_19630, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [h_step_hyp_39472, Place.core_arithmetic_eq_lem_13534, h_step_hyp_11394, matrix_linear_eq_of_poly_lem, RingEquiv.symm_apply_apply]
  rw [h_le_hyp_2874 P.polynomial_rings_exists_lem_18, ← core_arithmetic_eq_lem_20534 hT j P]
  congr 1
  rw [map_mul, map_div₀, map_pow, mul_pow, mul_comm (X.D (j.σ X.x) ^ 2) (j.σ (X.D P.polynomial_rings_exists_lem_18) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hD0)]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
