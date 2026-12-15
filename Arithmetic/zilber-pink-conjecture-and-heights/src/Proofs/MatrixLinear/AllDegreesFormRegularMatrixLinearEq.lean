import Proofs.WittSubspace.AllDegreesFormLinIndepEq
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingMatrixLt2Part2
import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIffPart2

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

theorem matrix_eq_lem_1330 (e : ι ≃ κ) : lin_indep_eq_lem b (matrixDef_274 𝔽 e) = matrixDef_274 ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← matrix_linear_eq_lem_12564, core_arithmetic_eq_of_matrix_lem_664, matrix_lt_lem_134, matrix_linear_eq_lem_12564]
end Regular

section Stable
variable {A : MatrixLinearNs110} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : ConvexMeasureNs826.{0} 𝔽} (st : MatrixLinearStableNs b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem matrix_linear_eq_of_matrix_lem_1086 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matrixMatrixDef_262 𝔽 t)) = MatrixLinearNs110.IsAbsExistsPred156 (matrixMatrixDef_176 n t) (st.e ι S) := by
  rw [st.map, core_arithmetic_eq_of_matrix_lem_664]

theorem matrix_linear_eq_lem_13216 (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (matrixDef_274 𝔽 e)) = MatrixLinearNs110.combinatoricsGraphDef_24 (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, matrix_eq_lem_1330]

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

theorem matrix_linear_eq_lem_13006 (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 (matrixDef_774 ι κ))) = MatrixLinearNs110.flat (MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, core_arithmetic_eq_of_matrix_lem_664]
  refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => ?_
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_of_matrix_lem_1092, CombinatoricsGraphNs838.abs_lt_lem_460, CombinatoricsGraphNs838.matrix_linear_iff_lem_1054]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

theorem matrix_linear_eq_lem_432 (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (matrixMatrixDef_262 𝔽 (matrixDef_212 ι κ))) = MatrixLinearNs110.core_arithmetic_eq_lem_20108 (MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, core_arithmetic_eq_of_matrix_lem_664]
  refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => ?_
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), CombinatoricsGraphNs838.matrix_linear_iff_lem_1054.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [matrix_linear_eq_of_matrix_lem_1092, CombinatoricsGraphNs838.matrix_linear_eq_lem_9434]
  · rintro ⟨x, hx, rfl⟩
    rw [CombinatoricsGraphNs838.matrix_linear_iff_lem_1054] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [matrix_linear_eq_of_matrix_lem_1092, CombinatoricsGraphNs838.matrix_linear_eq_lem_9434]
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

theorem finrank_eq_of_matrix_lem_2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.tau_2 (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (val_fld_4966.st.e ι S) = finrank ℚ 𝔽 * B.tau_2 t S := by
  simp only [MatrixLinearNs110.tau_2, MatrixLinearNs110.matrix_ne_lem_22, ← val_fld_4966.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, CoreArithmeticNs2482.tau_2,
    ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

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

omit [Fintype ι] [Fintype κ] in
theorem exp_abs_le_of_finrank_matrix_lem (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(IsMatrixMatrixEqPred12 ω g k i : ℝ)| ≤ finrankLogExpDef 𝔽 ^ 2 * Real.exp (discrFinrankLogDef_4 𝔽) * Real.exp (logHeightFinrankDef_2 (g k.1 i.1)) := by
  simp only [IsMatrixMatrixEqPred12, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.abs_le_fld_16 _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.inf_place_exp_le_lem_6 i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (logHeightFinrankDef_2 (g k.1 i.1)) := by
    rw [logHeightFinrankDef_2, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ finrankLogExpDef 𝔽 := (Real.exp_pos _).le
  calc finrankLogExpDef 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ finrankLogExpDef 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ ≤ finrankLogExpDef 𝔽 * (Real.exp (logHeightFinrankDef_2 (g k.1 i.1)) * (finrankLogExpDef 𝔽 * Real.exp (discrFinrankLogDef_4 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring

theorem log_le_of_matrix_lem_4 [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, logHeightFinrankDef_2 (g k i) ≤ c) :
    Real.log (matrixMatrixDef_2 (IsMatrixMatrixEqPred12 ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + discrFinrankLogDef_4 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (log_le_lem_1174 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + discrFinrankLogDef_4 𝔽 := by
    have := discr_abs_le_lem_26 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (IsMatrixMatrixEqPred12 ω g p.1 p.2).natAbs)
  rw [matrixMatrixDef_2, hp]
  rcases Nat.eq_zero_or_pos (IsMatrixMatrixEqPred12 ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (exp_abs_le_of_finrank_matrix_lem good g p.1 p.2).trans ?_
  rw [finrankLogExpDef, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds

section Main
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : CoreArithmeticNs2482 A 𝔽} (good : FinrankExpStruct2 𝔽 ω) (val_fld_4966 : FinrankStruct64 (ω := ω) B)

theorem finrank_matrix_lt_lem : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

include val_fld_4966 in
theorem matrix_linear_eq_of_matrix_lem_1232 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    val_fld_4966.st.e ι (S.map (matrixLinearDef_18 g)) = MatrixLinearNs110.IsAbsExistsPred156 (IsMatrixMatrixEqPred12 ω g) (val_fld_4966.st.e ι S) := by
  rw [val_fld_4966.st.map, core_arithmetic_eq_of_finrank_matrix_lem ω val_fld_4966.b_eq]

include d good val_fld_4966 in
theorem finrank_log_le_of_matrix_inj_lem_2 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.ConvexMeasureNs104 S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, logHeightFinrankDef_2 (g k i) ≤ c) :
    d.deg (val_fld_4966.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + finrankLogDef_16 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (val_fld_4966.st.e ι (S.map (matrixLinearDef_18 g))) / finrank ℚ 𝔽 := by
  have hD := finrank_matrix_lt_lem (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (matrixLinearDef_18 g) : B.M.Sub ι) = S := CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := val_fld_4966.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := val_fld_4966.word ι S hS
  have h := d.IsAbsExistsPred156 (IsMatrixMatrixEqPred12 ω g) X hX (inj_prop_of_matrix_lem_22 ω hg)
  rw [← matrix_linear_eq_of_matrix_lem_1232 val_fld_4966] at h
  have h_eq_hyp_2368 := CoreArithmeticNs3200.matrix_le_lem_216 (IsMatrixMatrixEqPred12 ω g) hX
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 X ≤ m * D := by
    refine (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top).trans_eq ?_
    rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_log_le_hyp_998 : 0 ≤ Real.log (matrixMatrixDef_2 (IsMatrixMatrixEqPred12 ω g)) := Real.log_natCast_nonneg _
  have diff_on_diff_exists_lem_8 := log_le_of_matrix_lem_4 good g c hc
  have ideal_iff_lem_88 := log_card_le_of_matrix_lem_4 (IsMatrixMatrixEqPred12 ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at ideal_iff_lem_88
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have mvpoly_poly_tot_deg_le_lem_206 : ConvexMeasureNs826.matrixLinearDef_900 X * Real.log (matrixMatrixDef_2 (IsMatrixMatrixEqPred12 ω g)) ≤
      m * D * (c + 8 * s + discrFinrankLogDef_4 𝔽) :=
    mul_le_mul hlg diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
  have h_le_hyp_6494 : 0 ≤ m * D := by positivity
  have h_step_hyp_51514 : matrixLogPrimeDef (IsMatrixMatrixEqPred12 ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact ideal_iff_lem_88.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) h_le_hyp_6494)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold finrankLogDef_16
  nlinarith

include d good val_fld_4966 in
def matrixLinearDef_782 : MatrixStruct10 d B where
  deg S := d.deg (val_fld_4966.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := matrix_linear_ne_of_matrix_lem val_fld_4966 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (val_fld_4966.word _ S hS)) (Nat.cast_nonneg _)
  convex_measure_eq_lem_4092 S S' hS hS' := by
    rw [matrix_linear_eq_lem_3066 val_fld_4966.st, d.reindex _ _ (MatrixLinearNs110.convex_measure_eq_lem_7706 (val_fld_4966.word _ S hS) (val_fld_4966.word _ S' hS')),
      d.convex_measure_eq_lem_4092 _ _ (val_fld_4966.word _ S hS) (val_fld_4966.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [matrix_linear_eq_lem_13216 val_fld_4966.st, d.reindex _ _ (val_fld_4966.word _ S hS)]
  act g := fun S hS => by
    rw [val_fld_4966.act, d.act _ _ (val_fld_4966.word _ S hS)]
  IsAbsExistsPred156 g S hS hg := by
    have hD := finrank_matrix_lt_lem (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.IsAbsExistsPred156 (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) g) (val_fld_4966.st.e _ S) (val_fld_4966.word _ S hS) (inj_prop_of_matrix_lem_30 hg)
    rw [← matrix_linear_eq_of_matrix_lem_1086 val_fld_4966.st, matrix_eq_lem_510, card_ne_zero_of_matrix_lem_4, finrank_eq_of_matrix_lem_2 val_fld_4966, val_fld_4966.st.matrixLinearDef_900, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := finrank_matrix_lt_lem (𝔽 := 𝔽)
    have hX := val_fld_4966.word _ S hS
    have h := d.cut _ (MatrixLinearNs110.matrix_eq_lem_2464 (matrixDef_274 ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, matrix_linear_eq_lem_6900, finrank_eq_of_matrix_lem_2 val_fld_4966, ← matrix_linear_eq_lem_13006 val_fld_4966.st, ← matrix_linear_eq_lem_432 val_fld_4966.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  matrix_inj_fld g S c hS hg hc := finrank_log_le_of_matrix_inj_lem_2 d good val_fld_4966 g S c hS hg hc
  prop_fld_1498 U hU := by
    rw [val_fld_4966.matrix_linear_eq_lem_2918, CombinatoricsGraphNs838.sum_eq_lem_538 d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(finrank_matrix_lt_lem (𝔽 := 𝔽)).ne']
end Main

end MatrixLinearRegularNs4

theorem matrix_linear_eq_lem_6912 : IsFinrankEqPred12 := fun _A d h_step_hyp_12888 _ _ _ω _B good val_fld_4966 =>
  ⟨MatrixLinearRegularNs4.matrixLinearDef_782 d good val_fld_4966⟩

end Arithmetic2.AllDegreesForm
