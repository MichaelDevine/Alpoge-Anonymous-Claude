import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingMatrixLt2
import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIff

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace MatrixLinearRegularNs4

section h_step_hyp_6128
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem matrix_linear_eq_of_matrix_lem_1092 [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    arithmeticAction W (matrixMatrixDef_262 R (matrixMatrixDef_176 n t)) y = fun p => arithmeticAction W (matrixMatrixDef_262 R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [matrix_sum_iff_lem_12, matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [matrixMatrixDef_262, matrixMatrixDef_176, Ne.symm hc]) (by simp)]
  simp [matrixMatrixDef_262, matrixMatrixDef_176]

theorem matrix_lt_lem_130 (f : κ → ι) : matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixMatrixDef_176, IsCoreArithmeticExistsPred526, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem matrix_lt_lem_134 (e : ι ≃ κ) : matrixMatrixDef_176 n (matrixDef_274 ℤ e) = matrixDef_274 ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixMatrixDef_176, matrixDef_274, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end h_step_hyp_6128

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem core_arithmetic_eq_of_matrix_lem_664 (t : Matrix κ ι ℤ) : lin_indep_eq_lem b (matrixMatrixDef_262 𝔽 t) = matrixMatrixDef_262 ℚ (matrixMatrixDef_176 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [lin_indep_eq_lem, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply, matrixMatrixDef_176]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem matrix_linear_eq_lem_5248 (R : Type) [CommRing R] (f : κ → ι) : matrixMatrixDef_262 R (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 R f := submodule_iff_lem_204 (Int.castRingHom R) f

theorem matrix_linear_eq_lem_12564 (R : Type) [CommRing R] (e : ι ≃ κ) : matrixMatrixDef_262 R (matrixDef_274 ℤ e) = matrixDef_274 R e := by
  funext k i; simp [matrixMatrixDef_262, matrixDef_274, apply_ite (Int.cast : ℤ → R)]

theorem matrix_linear_eq_lem_3356 (f : κ → ι) : lin_indep_eq_lem b (IsCoreArithmeticExistsPred526 𝔽 f) = IsCoreArithmeticExistsPred526 ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← matrix_linear_eq_lem_5248, core_arithmetic_eq_of_matrix_lem_664, matrix_lt_lem_130, matrix_linear_eq_lem_5248]

end Regular

section Stable
variable {A : MatrixLinearNs110} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : ConvexMeasureNs826.{0} 𝔽} (st : MatrixLinearStableNs b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem matrix_linear_eq_lem_3066 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.convex_measure_eq_lem_4092 S') =
      MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ n).symm (MatrixLinearNs110.matrix_linear_prop_lem_1388 (st.e ι S) (st.e κ S')) := by
  have h : (S.convex_measure_eq_lem_4092 S' : N.Sub (ι ⊕ κ)) = S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 𝔽 Sum.inl) ⊓ S'.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 𝔽 Sum.inr) :=
    CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => by
      simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_7196]; rfl
  rw [h, map_inf, st.comap, st.comap, matrix_linear_eq_lem_3356, matrix_linear_eq_lem_3356]
  refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => ?_
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_7196, CombinatoricsGraphNs838.matrix_linear_iff_lem_1054, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
  rfl

end Stable

theorem matrix_linear_eq_lem_6900 {A : MatrixLinearNs110} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.tau_2 (matrixDef_212 (ι × n) (κ × n)) (MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ n) X) = A.tau_2 (matrixMatrixDef_176 n (matrixDef_212 ι κ)) X := by
  have h : (matrixMatrixDef_176 n (matrixDef_212 ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      matrixDef_212 (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixMatrixDef_176, matrixDef_212, eq_comm]
    · simp [matrixMatrixDef_176, matrixDef_212]
  rw [← h]
  exact CoreArithmeticNs3200.matrix_linear_eq_of_matrix_lem_284 _ _ _ _

section CoreArithmeticNs2644
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem matrix_eq_lem_510 [Nonempty n] (g : Matrix κ ι ℤ) : matrixMatrixDef_2 (matrixMatrixDef_176 n g) = matrixMatrixDef_2 g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixMatrixDef_176, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixMatrixDef_176 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixMatrixDef_176]

omit [Fintype κ] in
theorem matrix_linear_eq_of_matrix_lem_164 (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixMatrixDef_176 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixMatrixDef_176, ite_mul]

omit [Fintype κ] in
theorem inj_prop_of_matrix_lem_30 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixMatrixDef_176 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← matrix_linear_eq_of_matrix_lem_164, ← matrix_linear_eq_of_matrix_lem_164, h]
  exact congrFun (hg h') i

theorem card_ne_zero_of_matrix_lem_4 (g : Matrix κ ι ℤ) : matrixLogPrimeDef (matrixMatrixDef_176 n g) = Fintype.card n * matrixLogPrimeDef g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixMatrixDef_176 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixMatrixDef_176]
    · intro i h
      simp_all [matrixMatrixDef_176]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixMatrixDef_176]
    · intro i _
      rfl
  unfold matrixLogPrimeDef
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end CoreArithmeticNs2644

section CombinatoricsGraphNs1102
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : CoreArithmeticNs2482 A 𝔽} (val_fld_4966 : FinrankStruct64 (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include val_fld_4966

theorem matrix_linear_ne_of_matrix_lem (d : ConvexMeasureNs62 A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.ConvexMeasureNs104 S) : B.logPrimeSumDef_10 t S ≠ ∞ := by
  have h := d.summable (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (val_fld_4966.st.e ι S) (val_fld_4966.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.logPrimeSumDef_10 (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (val_fld_4966.st.e ι S) = finrank ℚ 𝔽 * B.logPrimeSumDef_10 t S := by
    simp only [MatrixLinearNs110.logPrimeSumDef_10, ← val_fld_4966.tau, CoreArithmeticNs2482.logPrimeSumDef_10, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end CombinatoricsGraphNs1102

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def IsMatrixMatrixEqPred12 (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem matrix_linear_eq_lem_5256 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem core_arithmetic_eq_of_finrank_matrix_lem {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    lin_indep_eq_lem b (matrixLinearDef_18 g) = matrixMatrixDef_262 ℚ (IsMatrixMatrixEqPred12 ω g) := by
  funext k i
  simp only [lin_indep_eq_lem, matrixLinearDef_18, matrixMatrixDef_262, IsMatrixMatrixEqPred12, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    matrix_linear_eq_lem_5256 ω hb]

omit [NumberField 𝔽] in
theorem sum_eq_of_matrix_lem_132 (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (IsMatrixMatrixEqPred12 ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have core_arithmetic_eq_lem_15176 : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [core_arithmetic_eq_lem_15176] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, IsMatrixMatrixEqPred12]

omit [NumberField 𝔽] in
theorem inj_prop_of_matrix_lem_22 {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (IsMatrixMatrixEqPred12 ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← sum_eq_of_matrix_lem_132, ← sum_eq_of_matrix_lem_132, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem log_card_le_of_matrix_lem_4 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    matrixLogPrimeDef g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold matrixLogPrimeDef
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem log_le_lem_1174 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

theorem discr_abs_le_lem_26 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ discrFinrankLogDef_4 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : FinrankExpStruct2 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

end Bounds

section Main
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : CoreArithmeticNs2482 A 𝔽} (good : FinrankExpStruct2 𝔽 ω) (val_fld_4966 : FinrankStruct64 (ω := ω) B)

theorem finrank_matrix_lt_lem : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

end Main

end MatrixLinearRegularNs4

end Arithmetic2.AllDegreesForm
