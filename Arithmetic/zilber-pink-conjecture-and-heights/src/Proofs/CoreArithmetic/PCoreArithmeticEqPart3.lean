import Proofs.CoreArithmetic.PNatDegExists

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g : ℕ}

theorem core_arithmetic_eq_lem_4058 (v : complexAnalyticDef_90 g) (i j : Fin g) : sym v j i = sym v i j := by
  simp only [sym, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem core_arithmetic_eq_lem_16472 (v : complexAnalyticDef_90 g) : (sym v)ᵀ = sym v := by ext i j; exact core_arithmetic_eq_lem_4058 v i j
theorem matrix_eq_lem_2478 {X : ArtinGaloisNs1088 g} (h : Xᵀ = X) : sym (mvpolyPolySuppDef_10 X) = X := by
  ext i j; simp only [sym, mvpolyPolySuppDef_10, of_apply]; split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem cont_lt_lem_4 (i j : Fin g) (v : complexAnalyticDef_90 g) : AnalyticAt ℂ (fun u => sym u i j) v := by
  simp only [sym, of_apply]; split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : complexAnalyticDef_106 g => ℂ) _).analyticAt v

def MatrixLinearNs78 (v Δ : complexAnalyticDef_90 g) (f : complexAnalyticDef_90 g → ℂ) (f' : ℂ) : Prop := AnalyticAt ℂ f v ∧ fderiv ℂ f v Δ = f'
namespace MatrixLinearNs78
variable {v Δ : complexAnalyticDef_90 g} {f h : complexAnalyticDef_90 g → ℂ} {f' h' : ℂ}
theorem const (z : ℂ) : MatrixLinearNs78 v Δ (fun _ => z) 0 := ⟨analyticAt_const, by simp⟩
theorem eq (a : MatrixLinearNs78 v Δ f f') (e : f' = h') : MatrixLinearNs78 v Δ f h' := e ▸ a
theorem congr (a : MatrixLinearNs78 v Δ f f') (e : f =ᶠ[𝓝 v] h) : MatrixLinearNs78 v Δ h f' := ⟨a.1.congr e, by rw [← e.fderiv_eq]; exact a.2⟩
theorem add (a : MatrixLinearNs78 v Δ f f') (b : MatrixLinearNs78 v Δ h h') : MatrixLinearNs78 v Δ (fun u => f u + h u) (f' + h') :=
  ⟨a.1.fun_add b.1, by rw [fderiv_fun_add a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]⟩
theorem mul (a : MatrixLinearNs78 v Δ f f') (b : MatrixLinearNs78 v Δ h h') : MatrixLinearNs78 v Δ (fun u => f u * h u) (f' * h v + f v * h') :=
  ⟨a.1.fun_mul b.1, by rw [fderiv_fun_mul a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]; ring⟩
theorem core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {F : ι → complexAnalyticDef_90 g → ℂ} {F' : ι → ℂ} (a : ∀ i, MatrixLinearNs78 v Δ (F i) (F' i)) :
    MatrixLinearNs78 v Δ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, F' i) :=
  ⟨Finset.analyticAt_fun_sum _ fun i _ => (a i).1, by
    rw [fderiv_fun_sum fun i _ => (a i).1.differentiableAt]; simp [fun i => (a i).2]⟩
theorem comp (a : MatrixLinearNs78 v Δ f f') {k : ℂ → ℂ} {k' : ℂ} (hk : AnalyticAt ℂ k (f v)) (d : HasDerivAt k k' (f v)) :
    MatrixLinearNs78 v Δ (fun u => k (f u)) (k' * f') :=
  ⟨hk.comp a.1, by
    have := (d.comp_hasFDerivAt v a.1.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun u => k (f u)) = k ∘ f from rfl, this]; simp [a.2]⟩
theorem core_arithmetic_eq_lem_300 (a : MatrixLinearNs78 v Δ f f') (b : MatrixLinearNs78 v Δ h h') (n : h v ≠ 0) :
    MatrixLinearNs78 v Δ (fun u => f u / h u) (f' / h v - f v / h v * (h' / h v)) := by
  simp only [div_eq_mul_inv]
  exact (a.mul (b.comp (analyticAt_inv n) (hasDerivAt_inv n))).eq (by ring)
end MatrixLinearNs78
def CoreArithmeticNs3762 {m n : Type} (v Δ : complexAnalyticDef_90 g) (F : complexAnalyticDef_90 g → Matrix m n ℂ) (F' : Matrix m n ℂ) : Prop :=
  ∀ i j, MatrixLinearNs78 v Δ (fun u => F u i j) (F' i j)
theorem CoreArithmeticNs3762.mul {m n k : Type} [Fintype n] {v Δ : complexAnalyticDef_90 g} {F : complexAnalyticDef_90 g → Matrix m n ℂ} {H : complexAnalyticDef_90 g → Matrix n k ℂ} {F' H'}
    (a : CoreArithmeticNs3762 v Δ F F') (b : CoreArithmeticNs3762 v Δ H H') : CoreArithmeticNs3762 v Δ (fun u => F u * H u) (F' * H v + F v * H') := fun i j =>
  (MatrixLinearNs78.core_arithmetic_prop_lem_8 _ fun l => (a i l).mul (b l j)).eq (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
theorem CoreArithmeticNs3762.const {m n : Type} {v Δ : complexAnalyticDef_90 g} (A : Matrix m n ℂ) : CoreArithmeticNs3762 v Δ (fun _ => A) 0 := fun _ _ => MatrixLinearNs78.const _
theorem CoreArithmeticNs3762.disjointDef {v Δ : complexAnalyticDef_90 g} {A B C D : complexAnalyticDef_90 g → ArtinGaloisNs1088 g} {A' B' C' D'} (a : CoreArithmeticNs3762 v Δ A A') (b : CoreArithmeticNs3762 v Δ B B') (c : CoreArithmeticNs3762 v Δ C C')
    (d : CoreArithmeticNs3762 v Δ D D') : CoreArithmeticNs3762 v Δ (fun u => fromBlocks (A u) (B u) (C u) (D u)) (fromBlocks A' B' C' D') := by
  rintro (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]
theorem det_eq_of_matrix_lem_14 {n : Type} [Fintype n] [DecidableEq n] {v : complexAnalyticDef_90 g} {F : complexAnalyticDef_90 g → Matrix n n ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun u => F u i j) v) : AnalyticAt ℂ (fun u => (F u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
theorem det_eq_of_matrix_lem_104 {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (i j : n) :
    B⁻¹ i j = B.det⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
theorem CoreArithmeticNs3762.core_arithmetic_eq_lem_90 {v Δ : complexAnalyticDef_90 g} {B : complexAnalyticDef_90 g → ArtinGaloisNs1088 g} {B'} (b : CoreArithmeticNs3762 v Δ B B') (n : (B v).det ≠ 0) :
    CoreArithmeticNs3762 v Δ (fun u => (B u)⁻¹) (-((B v)⁻¹ * B' * (B v)⁻¹)) := by
  have d := det_eq_of_matrix_lem_14 fun i j => (b i j).1
  have a : CoreArithmeticNs3762 v Δ (fun u => (B u)⁻¹) (of fun i j => fderiv ℂ (fun u => (B u)⁻¹ i j) v Δ) := fun i j => ⟨by
    refine ((d.fun_inv n).fun_mul (det_eq_of_matrix_lem_14 (F := fun u => (B u).updateRow j (Pi.single i 1)) fun k l => ?_)).congr
      (Eventually.of_forall fun u => (det_eq_of_matrix_lem_104 (B u) i j).symm)
    simp only [updateRow_apply]; split_ifs
    exacts [analyticAt_const, (b k l).1], rfl⟩
  have e : _ = (0 : ArtinGaloisNs1088 g) := Matrix.ext fun i j => ((a.mul b i j).congr (h := fun _ => (1 : ArtinGaloisNs1088 g) i j)
    ((d.continuousAt.eventually_ne n).mono fun u hu => by simp only [nonsing_inv_mul _ hu.isUnit])).2.symm.trans (MatrixLinearNs78.const _).2
  convert a using 1
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc, mul_nonsing_inv _ n.isUnit, Matrix.mul_one]

theorem core_arithmetic_eq_lem_8168 {τ A B A' B' h E ρ ρ' β : ArtinGaloisNs1088 g} (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A' * B' = 1) :
    ((fromBlocks 0 (A * E * A') 0 0 : AbelianHeightsNs14 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : AbelianHeightsNs14 g ℂ) + (fromBlocks 1 τ 0 1 : AbelianHeightsNs14 g ℂ) *
      (fromBlocks 0 0 (B' * (β + h * E * h) * B) 0 : AbelianHeightsNs14 g ℂ)) * (fromBlocks A 0 0 B' : AbelianHeightsNs14 g ℂ) +
      (fromBlocks 1 τ 0 1 : AbelianHeightsNs14 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : AbelianHeightsNs14 g ℂ) *
        (fromBlocks (-(A * (ρ + E * h))) 0 0 (B' * (ρ' + h * E)) : AbelianHeightsNs14 g ℂ) =
    (fromBlocks 1 τ 0 1 : AbelianHeightsNs14 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : AbelianHeightsNs14 g ℂ) * (fromBlocks A 0 0 B' : AbelianHeightsNs14 g ℂ) *
      (fromBlocks (-ρ) E β ρ' : AbelianHeightsNs14 g ℂ) := by
  have linear_recurrence_eq_lem_500 : ∀ X : ArtinGaloisNs1088 g, B * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have linear_recurrence_eq_lem_320 : ∀ X : ArtinGaloisNs1088 g, A' * (B' * X) = X := fun X => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, mul_add, add_mul, mul_neg, neg_add, Matrix.mul_assoc, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, h2, h3, fromBlocks_inj]
  refine ⟨by abel, by abel, by abel, by abel⟩

variable {M : ℕ}
structure ConvexMeasureNs280 (M : ℕ) (μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) : Prop where
  f : CombinatoricsGraphNs120 μ
  mvpolyPolyDef_950 : ∀ i, CoreArithmeticNs226 (absDef_232 M) 1 fun v => μ (complexAnalyticDef_140 M v i) v / MatrixLinearNs2180 M v
  core_arithmetic_eq_lem_9840 : ∀ i j, CoreArithmeticNs226 (absDef_232 M) 90 fun v => μ (complexAnalyticDef_38 M v i j) v / MatrixLinearNs2180 M v
  prop_fld_68 : ∀ i j k, CoreArithmeticNs226 (absDef_232 M) 90 fun v => μ (complexAnalyticDef_128 M v i j k) v / MatrixLinearNs2180 M v
  prop_fld_1064 : ∀ i j k l, CoreArithmeticNs226 (absDef_232 M) 90 fun v => μ (complexAnalyticDef_66 M v i j k l) v / MatrixLinearNs2180 M v
section
variable (core_arithmetic_iff_lem_726 : IsConvexLtPred)
include core_arithmetic_iff_lem_726
theorem core_arithmetic_eq_lem_7850 (v : complexAnalyticDef_90 g) (i j : Fin g) : ConvexMeasureDynNs (complexAnalyticDef_38 M v i j) :=
  combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v i) (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v j)) (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _)
theorem core_arithmetic_eq_lem_15346 (v : complexAnalyticDef_90 g) (i j k : Fin g) : ConvexMeasureDynNs (complexAnalyticDef_128 M v i j k) :=
  have c := fun z i => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 z) (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v i)
  combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v i) (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v j)) (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v k))
    (combinatorics_graph_eq_lem_3012 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_3012 core_arithmetic_iff_lem_726 (c _ _) (c _ _)) (c _ _))
theorem core_arithmetic_eq_lem_18694 (v : complexAnalyticDef_90 g) (i j k l : Fin g) : ConvexMeasureDynNs (complexAnalyticDef_66 M v i j k l) :=
  have c := fun z i j => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 z) (core_arithmetic_eq_lem_7850 (M := M) core_arithmetic_iff_lem_726 v i j)
  combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v i j) (core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v k l))
    (combinatorics_graph_eq_lem_3012 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_3012 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_3012 core_arithmetic_iff_lem_726 (c _ _ _) (c _ _ _)) (c _ _ _)) (c _ _ _))) (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _)
theorem core_arithmetic_eq_lem_15322 (idealSubmoduleDef : IsComplexAnalyticEqPred252) (hM : MatrixLinearNs1324 g M) (c : MatrixLinearNs1568 g M) : ConvexMeasureNs280 M (sumDef_210 M c) :=
  ⟨combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c, fun i => CoreArithmeticNs226.polynomialRingsDef_42 (φ := absDef_232 M) (.inr (.inl (c, i))), fun i j => (idealSubmoduleDef g M hM c i j i i).1,
    fun i j k => (idealSubmoduleDef g M hM c i j k i).2.1, fun i j k l => (idealSubmoduleDef g M hM c i j k l).2.2⟩
theorem core_arithmetic_eq_lem_2692 (matrix_linear_mem_lem_244 : IsSumExistsPred40) (idealSubmoduleDef : IsComplexAnalyticEqPred252) (hM : MatrixLinearNs1324 g M) (k : Fin g → ℤ) (c : artinGaloisDef_1040 g → ℕ) : ConvexMeasureNs280 M (CoreArithmeticNs1748 M k c) := by
  obtain ⟨z, -, hz⟩ := matrix_linear_mem_lem_244 g M k c hM.nat_deg_exists_lem_2 hM.IsCoreArithmeticEqPred2
  have t : ∀ {b} {F : complexAnalyticDef_90 g → MatrixLinearNs774 g → ℂ}, (∀ v, ConvexMeasureDynNs (F v)) → (∀ d, CoreArithmeticNs226 (absDef_232 M) b fun v => sumDef_210 M d (F v) v / MatrixLinearNs2180 M v) →
      CoreArithmeticNs226 (absDef_232 M) b fun v => CoreArithmeticNs1748 M k c (F v) v / MatrixLinearNs2180 M v := fun h1 h2 =>
    (CoreArithmeticNs226.core_arithmetic_prop_lem_8 Finset.univ fun d => (h2 d).matrix_det_eq_zero_lem_2 (z d)).congr fun v core_arithmetic_eq_lem_15176 => by
      rw [hz _ (h1 v) v (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176), Finset.sum_div]; simp only [mul_div_assoc]
  have J := core_arithmetic_eq_lem_15322 core_arithmetic_iff_lem_726 idealSubmoduleDef hM
  exact ⟨combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM k c, fun i => t (fun v => combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v i) fun d => (J d).mvpolyPolyDef_950 i,
    fun i j => t (fun v => core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v i j) fun d => (J d).core_arithmetic_eq_lem_9840 i j,
    fun i j k => t (fun v => core_arithmetic_eq_lem_15346 core_arithmetic_iff_lem_726 v i j k) fun d => (J d).prop_fld_68 i j k,
    fun i j k l => t (fun v => core_arithmetic_eq_lem_18694 core_arithmetic_iff_lem_726 v i j k l) fun d => (J d).prop_fld_1064 i j k l⟩

variable {μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (f : CombinatoricsGraphNs120 μ) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g)
include f core_arithmetic_eq_lem_15176
theorem norm_le_lem_46 {F : MatrixLinearNs774 g → ℂ} (hF : ConvexMeasureDynNs F) (k : Fin g) :
    μ (fun u => F u * complexAnalyticDef_140 M v k u) v = ∑ j, μ (fun u => F u * u j) v * (complexAnalyticDef_78 M v)⁻¹ j k := by
  simp only [mul_comm (μ _ v)]
  rw [← f.core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) _ _ fun j => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 hF (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 j)]
  congr 1; funext u
  simp only [complexAnalyticDef_140, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
omit f in
theorem core_arithmetic_eq_zero_lem_1060 (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M) (i j : Fin g) : CoreArithmeticNs1748 M 0 0 (complexAnalyticDef_38 M v i j) v = 0 := by
  have := (combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM 0 0).core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) Finset.univ ![1 / 4, -1 / 4]
    fun r => abs_eq_lem_968 (M := M) core_arithmetic_iff_lem_726 (![Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1] r) v 2
  simp only [core_arithmetic_eq_zero_lem_288 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM _ core_arithmetic_eq_lem_15176, mul_zero, Finset.sum_const_zero] at this
  rw [← this]; congr 1; funext u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, MatrixLinearNs2648, sum_ne_zero_lem_56, abs_prod_le_lem, complexAnalyticDef_38, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Pi.single_apply, combinatorics_graph_eq_lem_4488 M v i j]; ring
theorem sum_eq_lem_1970 (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M) (p : complexAnalyticDef_106 g) {F : MatrixLinearNs774 g → ℂ} (hF : ConvexMeasureDynNs F) :
    MatrixLinearNs78 v (matrixDef_688 M p v) (fun u => μ F u / MatrixLinearNs2180 M u) (∑ q : Fin g × Fin g, Real.pi * I * sym (Pi.single p 1) q.1 q.2 *
      (μ (fun u => complexAnalyticDef_38 M v q.1 q.2 u * F u) v / MatrixLinearNs2180 M v)) := by
  have hH := combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176
  have e : ∀ u : MatrixLinearNs774 g, u ⬝ᵥ sym (matrixDef_688 M p v) *ᵥ u = ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * complexAnalyticDef_38 M v q.1 q.2 u +
      ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * complexAnalyticDef_2 M v q.1 q.2 := fun u => by
    rw [matrixDef_688, matrix_eq_lem_2478 (by simp [transpose_mul, core_arithmetic_eq_lem_16472, Matrix.mul_assoc]), ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u, mulVec_transpose, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum, complexAnalyticDef_38, complexAnalyticDef_140]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∀ {μ}, CombinatoricsGraphNs120 μ → ∀ {F}, ConvexMeasureDynNs F → MatrixLinearNs78 v (matrixDef_688 M p v) (μ F) (Real.pi * I * (∑ q : Fin g × Fin g,
      sym (Pi.single p 1) q.1 q.2 * μ (fun u => complexAnalyticDef_38 M v q.1 q.2 u * F u) v +
      (∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * complexAnalyticDef_2 M v q.1 q.2) * μ F v)) := fun f F hF =>
    ⟨f.matrix_linear_eq_lem_6810 F hF v hH, by
      have t := fun q : Fin g × Fin g => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (core_arithmetic_eq_lem_7850 (M := M) core_arithmetic_iff_lem_726 v q.1 q.2) hF
      rw [f.deriv_mem_fld F hF v hH, ← f.core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 hH _ _ t, ← f.matrix_det_eq_zero_lem_2 _ F,
        ← f.add' hH (sum_mem_lem_1500 core_arithmetic_iff_lem_726 _ fun q => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (t q)) (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) hF)]
      simp only [e, add_mul, Finset.sum_mul _ _ (F _), mul_assoc]⟩
  have h0 : MatrixLinearNs2180 M v ≠ 0 := core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176 0
  refine ((d f hF).core_arithmetic_eq_lem_300 (d (combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM 0 0) (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726)) h0).eq ?_
  have z := core_arithmetic_eq_zero_lem_1060 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176 sum_eq_lem_1098 hM
  simp only [Pi.one_apply, mul_one, z, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  change _ / MatrixLinearNs2180 M v - _ * (_ * (_ * (_ * MatrixLinearNs2180 M v))) / MatrixLinearNs2180 M v = _
  change _ - _ / MatrixLinearNs2180 M v * _ / _ = _
  field_simp; ring
end

end CoreArithmeticNs1418.P
