import Proofs.MatrixLinear.MatrixLinearNs568MatrixLinearEventually
import Proofs.TensorLiouville.TensorLiouvilleNs40TensorLiouvilleEq
import Proofs.MatrixLinear.MatrixLinearNs1054SumEq1630
import Proofs.TensorLiouville.TensorLiouvilleJoinNsJoinTendstoEq416
import Proofs.ComplexAnalytic.DFrameMvpolyPolyEventually

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2372.Count2.ArtinGaloisNs1316

noncomputable section

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.MatrixLinearNs218 TensorLiouvilleNs66.MatrixLinearNs218.MatrixLinearNs568 TensorLiouvilleNs66.F.TensorLiouvilleJoinNs TensorLiouvilleNs66.GL.TensorLiouvilleNs40

def core_arithmetic_eq_lem_218 {n s : ℕ} (κ : Fin n → Fin s → ℚ) : (Fin s → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := ∑ i, ((κ j i : ℚ) : ℂ) * v i
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_le_lem_1066 {n s : ℕ} (κ : Fin n → Fin s → ℚ) (v : Fin s → ℂ) (j : Fin n) :
    core_arithmetic_eq_lem_218 κ v j = ∑ i, ((κ j i : ℚ) : ℂ) * v i := rfl

theorem tensor_liouville_eq_of_tendsto_lem_10 {N ℓ : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ} (hT : Tendsto T PolynomialRingsNs2228 atTop) (a : ℕ → ℂ)
    (L : ℕ → (Fin N → ℂ) →ₗ[ℂ] ℂ) : IsCoreArithmeticExistsPred364 T S (fun m y => a m + L m y.1) := by
  classical
  refine matrix_linear_eq_of_tendsto_lem_14 norm_eventually_lem_24 hT (matrix_linear_eq_of_tendsto_lem_4 tensor_liouville_eventually_lem_78 tensor_liouville_eq_lem_406 hT a) ?_
  refine tendsto_eq_lem_192 (sum_mem_of_tendsto_lem_2 norm_eventually_lem_24 tensor_liouville_eventually_lem_78 tensor_liouville_eq_lem_406 hT Finset.univ
    (fun i m y => L m (fun j => if i = j then 1 else 0) * y.1 i)
    fun i _ => matrix_linear_eq_of_tendsto_lem_2 tensor_liouville_eventually_lem_78 hT _ (matrix_linear_eq_of_tendsto_lem tensor_liouville_eq_lem_406 hT i)) ?_
  funext m y
  rw [LinearMap.pi_apply_eq_sum_univ (L m) y.1]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem tensor_liouville_prop_of_tendsto_lem_8 {N ℓ K : ℕ} {T : ℕ → ℝ} (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T) {S : ArtinGaloisNs56 N ℓ} (hB : Base T S)
    (h_step_hyp_4124 : ℕ → Fin K → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin K → ℂ)) (κ' : Fin K → Fin ℓ → ℚ)
    (φ : (Fin K → ℂ) → ℂ) (qs : Fin K → ℂ) (hφ : AnalyticAt ℂ φ qs) (P : Fin K → Prop)
    (h1 : ∀ j, ¬ P j → κ' j = 0 ∧ Tendsto (fun m => complexAnalyticDef_42 (h_step_hyp_4124 m j)) PolynomialRingsNs2228 (𝓝 (qs j)))
    (h2 : ∀ j, P j → qs j = 0 ∧
      ArtinGaloisNs2186 S (fun m x => MatrixLinearNs1324 T m < ((h_step_hyp_4124 m + (L x.1 + core_arithmetic_eq_lem_218 κ' x.2)) j).im)) :
    IsCoreArithmeticExistsPred364 T S (fun m x => φ (polynomial_rings_eq_lem_5644 (h_step_hyp_4124 m + (L x.1 + core_arithmetic_eq_lem_218 κ' x.2)))) := by
  classical
  let e := Fintype.equivFin {j // P j}
  let π : ConvexMeasureNs1122 ℓ :=
    { r := K
      p := Fintype.card {j // P j}
      lam := fun m j => if P j then 0 else complexAnalyticDef_42 (h_step_hyp_4124 m j) - qs j
      c := fun m i => complexAnalyticDef_42 (h_step_hyp_4124 m (e.symm i).1)
      κ := fun i => κ' (e.symm i).1
      coprime_ne_zero_lem_8 := fun _ _ => Complex.exp_ne_zero _
      tendsto_eventually_lem_16 := tendsto_pi_nhds.mpr fun j => by
        by_cases h : P j
        · simp [h]
        · simpa [h] using (h1 j h).2.sub_const (qs j) }
  let G : (Fin K → ℂ) × (Fin (Fintype.card {j // P j}) → ℂ) × (Fin N → ℂ) → Fin K → ℂ :=
    fun w j => (if h : P j then w.2.1 (e ⟨j, h⟩) else qs j + w.1 j) * complexAnalyticDef_42 (L w.2.2 j)
  refine ⟨π, fun w => φ (G w), ?_, ?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  · intro C
    obtain ⟨η, hη, h_step_hyp_15360⟩ := hB
    have diff_on_diff_exists_lem_8 : Tendsto (fun m => Real.log (T m)) PolynomialRingsNs2228 atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [h_step_hyp_15360, Filter.eventually_all.2 (fun j : {j // P j} => (h2 j.1 j.2).2),
      diff_on_diff_exists_lem_8.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m val_fld_3706 hIm h_log_supp_eq_hyp
    intro x hx
    have val_fld_5822 : 1 ≤ T m := hT.2 m
    have h_lt_hyp_1728 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_lt_hyp_1728.le _)]
    intro i
    show ‖complexAnalyticDef_42 (h_step_hyp_4124 m (e.symm i).1) * complexAnalyticDef_42 (core_arithmetic_eq_lem_218 κ' x.2 (e.symm i).1)‖ ≤ _
    rw [← tensor_liouville_eq_lem_242, exp_norm_eq_lem_42, Real.rpow_def_of_pos h_lt_hyp_1728, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (val_fld_3706 x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by linarith))
    have h_le_hyp_12380 : (L x.1 (e.symm i).1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1 (e.symm i).1).im ≤ |(L x.1 (e.symm i).1).im| := le_abs_self _
        _ ≤ ‖L x.1 (e.symm i).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(LinearMap.toContinuousLinearMap L) x.1‖ := norm_le_pi_norm (L x.1) _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have h_eq_hyp_9140 := hIm (e.symm i) x hx
    simp only [Pi.add_apply, Complex.add_im, MatrixLinearNs1324] at h_eq_hyp_9140
    exact tensor_liouville_le_of_abs_lem_6 _ _ _ _ _ _ (norm_nonneg _) h_le_hyp_12380 h_log_supp_eq_hyp (by linarith)
  · have h0 : G 0 = qs := by
      funext j
      by_cases h : P j
      · simp [G, h, (h2 j h).1]
      · simp [G, h, exp_norm_eq_lem_52]
    refine AnalyticAt.comp_of_eq hφ (AnalyticAt.pi fun j => ?_) h0
    refine AnalyticAt.mul ?_ (tensor_liouville_eq_lem_464 ((LinearMap.proj j).comp L) 0)
    by_cases h : P j
    · simp only [dif_pos h]
      exact tensor_liouville_eq_lem_46 _ _
    · simp only [dif_neg h]
      exact analyticAt_const.add (tensor_liouville_eq_lem_44 _ _)
  · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [one_mul]
    congr 1
    funext j
    show complexAnalyticDef_42 (h_step_hyp_4124 m j + (L y.1 j + core_arithmetic_eq_lem_218 κ' y.2 j)) =
      (if h : P j then π.nu_2 m y.2 (e ⟨j, h⟩) else qs j + π.lam m j) * complexAnalyticDef_42 (L y.1 j)
    rw [tensor_liouville_eq_lem_242, tensor_liouville_eq_lem_242]
    by_cases h : P j
    · rw [dif_pos h]
      simp only [ConvexMeasureNs1122.nu_2, π, Equiv.symm_apply_apply, norm_le_lem_1066]
      ring
    · rw [dif_neg h]
      simp [π, h, norm_le_lem_1066, (h1 j h).1, exp_norm_eq_lem_52]

structure MatrixLinearNs1998 (M : ArtinGaloisNs80) (β L : Type) where
  T : ℕ → ℝ
  g : MatrixLinearNs920 M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  CoreArithmeticNs3162 : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
  s' : ℕ
  ℓ : ℕ
  r : ℕ
  μ : Fin s' → Fin M.K → ℚ
  μ' : Fin ℓ → Fin M.K → ℚ
  κ : Fin M.K → Fin s' → ℚ
  κ' : Fin M.K → Fin ℓ → ℚ
  B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)
  Pm : M.ι → ℕ → MvPolynomial M.ι ℂ

namespace MatrixLinearNs1998

variable {M : ArtinGaloisNs80} {β L : Type} [Fintype β] [Fintype L] (cd : MatrixLinearNs1998 M β L) (x0 : ℕ → X M.K 0)

abbrev MatrixLinearNs1568 : Type := M.ι ⊕ Fin cd.s' ⊕ Fin cd.r

def PolynomialRingsNs1072 : ℕ := Fintype.card cd.MatrixLinearNs1568

def matrixLinearDef_1608 : cd.MatrixLinearNs1568 ≃ Fin cd.PolynomialRingsNs1072 := Fintype.equivFin _

def absDef_232 : cd.MatrixLinearNs1568 → ℕ → X M.K 0 → ℂ
  | Sum.inl e, m, x => ((cd.g m x e : ℤ) : ℂ) / ((cd.T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => core_arithmetic_eq_lem_218 cd.μ x.1 i
  | Sum.inr (Sum.inr l), m, x => cd.B m (core_arithmetic_eq_lem_218 cd.μ' x.1) l

def IsCoreArithmeticEqPred10 (m : ℕ) (x : X M.K 0) : X cd.PolynomialRingsNs1072 cd.ℓ :=
  (fun q => cd.absDef_232 (cd.matrixLinearDef_1608.symm q) m x - cd.absDef_232 (cd.matrixLinearDef_1608.symm q) m (x0 m), core_arithmetic_eq_lem_218 cd.μ' x.1)

def matrix_det_eq_lem : (Fin cd.PolynomialRingsNs1072 → ℂ) →ₗ[ℂ] (Fin cd.s' → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.matrixLinearDef_1608 (Sum.inr (Sum.inl i))

def mvpolyPolyIdealDef_138 : (Fin cd.PolynomialRingsNs1072 → ℂ) →ₗ[ℂ] (Fin cd.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.matrixLinearDef_1608 (Sum.inr (Sum.inr i))

def matrixLinearDef_490 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (e : M.ι) : ℂ :=
  ((cd.g m (x0 m) e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.matrixLinearDef_1608 (Sum.inl e))

def sumDef_334 (m : ℕ) : Fin M.K → ℂ := core_arithmetic_eq_lem_218 cd.κ (core_arithmetic_eq_lem_218 cd.μ (x0 m).1)

def submoduleZmodSubmoduleDef : X cd.PolynomialRingsNs1072 cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ) :=
  ((core_arithmetic_eq_lem_218 cd.κ).comp cd.matrix_det_eq_lem).comp (LinearMap.fst ℂ _ _) + (core_arithmetic_eq_lem_218 cd.κ').comp (LinearMap.snd ℂ _ _)

def zeta (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) : Fin M.K → ℂ :=
  cd.sumDef_334 x0 m + (core_arithmetic_eq_lem_218 cd.κ (cd.matrix_det_eq_lem y.1) + core_arithmetic_eq_lem_218 cd.κ' y.2)

def matrixLinearDef_1242 (m : ℕ) : X cd.PolynomialRingsNs1072 cd.ℓ →ₗ[ℂ] (Fin cd.r → ℂ) :=
  (cd.B m).comp (LinearMap.snd ℂ _ _) - cd.mvpolyPolyIdealDef_138.comp (LinearMap.fst ℂ _ _)

def tensorLiouvilleDef_12 (m : ℕ) : Fin cd.r → ℂ := cd.B m (core_arithmetic_eq_lem_218 cd.μ' (x0 m).1)

def sumDef_46 (m : ℕ) (t : Fin cd.PolynomialRingsNs1072 → ℂ) : Fin M.K → ℂ :=
  cd.sumDef_334 x0 m + core_arithmetic_eq_lem_218 cd.κ' (cd.ρ m (cd.tensorLiouvilleDef_12 x0 m)) +
    (core_arithmetic_eq_lem_218 cd.κ (cd.matrix_det_eq_lem t) + core_arithmetic_eq_lem_218 cd.κ' (cd.ρ m (cd.mvpolyPolyIdealDef_138 t)))

def mvpolyPolyAbsDef_50 : M.ι ⊕ β ⊕ L → ℕ → X cd.PolynomialRingsNs1072 cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.matrixLinearDef_490 x0 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl i), m, y => cd.G m i (cd.zeta x0 m y)
  | Sum.inr (Sum.inr l), m, y =>
      MvPolynomial.eval (Sum.elim (cd.matrixLinearDef_490 x0 m y) (cd.sumDef_46 x0 m y.1)) (cd.CoreArithmeticNs3162 m l)

def MatrixLinearNs718 : MatrixLinearNs70 M where
  PolynomialRingsNs1072 := cd.PolynomialRingsNs1072
  ℓ := cd.ℓ
  val_fld_2394 := cd.r
  sum_le_lem_288 := Fintype.card (M.ι ⊕ β ⊕ L)
  emb := cd.IsCoreArithmeticEqPred10 x0
  combinatoricsGraphDef_260 := cd.matrixLinearDef_490 x0
  zeta := cd.zeta x0
  f := fun q => cd.mvpolyPolyAbsDef_50 x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm q)
  h := cd.matrixLinearDef_1242
  eg := fun e => cd.matrixLinearDef_1608 (Sum.inl e)
  matrixLinearDef_936 := fun m => cd.g m (x0 m)
  MatrixLinearNs898 := cd.μ'

omit [Fintype β] [Fintype L]

theorem tensor_liouville_le_lem_190 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) : cd.matrixLinearDef_1242 m y = cd.B m y.2 - cd.mvpolyPolyIdealDef_138 y.1 := rfl

theorem matrix_linear_eq_lem_9870 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X M.K 0) :
    cd.matrixLinearDef_490 x0 m (cd.IsCoreArithmeticEqPred10 x0 m x) = matrixLinearDef_836 (cd.g m x) := by
  funext e
  have val_fld_2864 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  simp only [matrixLinearDef_490, IsCoreArithmeticEqPred10, Equiv.symm_apply_apply, absDef_232, matrixLinearDef_836]
  field_simp
  ring

theorem tensor_liouville_eq_lem_186 (m : ℕ) (x : X M.K 0) :
    cd.matrix_det_eq_lem (cd.IsCoreArithmeticEqPred10 x0 m x).1 = core_arithmetic_eq_lem_218 cd.μ x.1 - core_arithmetic_eq_lem_218 cd.μ (x0 m).1 := by
  funext i
  simp [matrix_det_eq_lem, IsCoreArithmeticEqPred10, absDef_232, LinearMap.funLeft_apply]

theorem tensor_liouville_eq_lem_460 (m : ℕ) (x : X M.K 0) :
    cd.mvpolyPolyIdealDef_138 (cd.IsCoreArithmeticEqPred10 x0 m x).1 = cd.B m (core_arithmetic_eq_lem_218 cd.μ' x.1) - cd.tensorLiouvilleDef_12 x0 m := by
  funext i
  simp [mvpolyPolyIdealDef_138, IsCoreArithmeticEqPred10, absDef_232, tensorLiouvilleDef_12, LinearMap.funLeft_apply]

theorem matrix_linear_eq_of_sum_lem_42 (h_exists_hyp_268 : ∀ z, core_arithmetic_eq_lem_218 cd.κ (core_arithmetic_eq_lem_218 cd.μ z) + core_arithmetic_eq_lem_218 cd.κ' (core_arithmetic_eq_lem_218 cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : cd.zeta x0 m (cd.IsCoreArithmeticEqPred10 x0 m x) = x.1 := by
  rw [zeta, tensor_liouville_eq_lem_186, sumDef_334, map_sub]
  conv_rhs => rw [← h_exists_hyp_268 x.1]
  show _ + (_ + core_arithmetic_eq_lem_218 cd.κ' (core_arithmetic_eq_lem_218 cd.μ' x.1)) = _
  abel

theorem matrix_linear_eq_lem_778 (m : ℕ) (x : X M.K 0) : cd.matrixLinearDef_1242 m (cd.IsCoreArithmeticEqPred10 x0 m x) = cd.tensorLiouvilleDef_12 x0 m := by
  rw [tensor_liouville_le_lem_190, tensor_liouville_eq_lem_460]
  show cd.B m (core_arithmetic_eq_lem_218 cd.μ' x.1) - _ = _
  abel

theorem matrix_linear_eq_lem_7438 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (hh : cd.matrixLinearDef_1242 m y = cd.tensorLiouvilleDef_12 x0 m) :
    cd.zeta x0 m y = cd.sumDef_46 x0 m y.1 + core_arithmetic_eq_lem_218 cd.κ' (y.2 - cd.ρ m (cd.B m y.2)) := by
  rw [sumDef_46, zeta, ← hh, tensor_liouville_le_lem_190]
  simp only [map_sub]
  abel

theorem matrix_linear_eq_of_sum_lem_56 (h_exists_hyp_268 : ∀ z, core_arithmetic_eq_lem_218 cd.κ (core_arithmetic_eq_lem_218 cd.μ z) + core_arithmetic_eq_lem_218 cd.κ' (core_arithmetic_eq_lem_218 cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : ∃ E, cd.sumDef_46 x0 m (cd.IsCoreArithmeticEqPred10 x0 m x).1 = x.1 + core_arithmetic_eq_lem_218 cd.κ' (E - cd.ρ m (cd.B m E)) := by
  have e1 := cd.matrix_linear_eq_lem_7438 x0 m _ (cd.matrix_linear_eq_lem_778 x0 m x)
  rw [cd.matrix_linear_eq_of_sum_lem_42 x0 h_exists_hyp_268] at e1
  generalize cd.IsCoreArithmeticEqPred10 x0 m x = y at e1
  refine ⟨-y.2, ?_⟩
  rw [e1]
  simp only [map_neg, map_sub]
  abel

theorem tensor_liouville_eq_of_tendsto_lem_14 (hT : Tendsto cd.T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 cd.PolynomialRingsNs1072 cd.ℓ) (e : M.ι) :
    IsCoreArithmeticExistsPred364 cd.T S (fun m y => cd.matrixLinearDef_490 x0 m y e) :=
  matrix_linear_eq_of_tendsto_lem_14 norm_eventually_lem_24 hT (matrix_linear_eq_of_tendsto_lem_4 tensor_liouville_eventually_lem_78 tensor_liouville_eq_lem_406 hT _)
    (matrix_linear_eq_of_tendsto_lem_2 tensor_liouville_eventually_lem_78 hT _ (matrix_linear_eq_of_tendsto_lem tensor_liouville_eq_lem_406 hT _))

theorem tensor_liouville_eq_of_tendsto_lem_6 (hT : Tendsto cd.T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 cd.PolynomialRingsNs1072 cd.ℓ) (j : Fin M.K) :
    IsCoreArithmeticExistsPred364 cd.T S (fun m y => cd.sumDef_46 x0 m y.1 j) := by
  refine tendsto_eq_lem_192 (tensor_liouville_eq_of_tendsto_lem_10 hT (fun m => (cd.sumDef_334 x0 m + core_arithmetic_eq_lem_218 cd.κ' (cd.ρ m (cd.tensorLiouvilleDef_12 x0 m))) j)
    (fun m => (LinearMap.proj j).comp
      ((core_arithmetic_eq_lem_218 cd.κ).comp cd.matrix_det_eq_lem + ((core_arithmetic_eq_lem_218 cd.κ').comp (cd.ρ m)).comp cd.mvpolyPolyIdealDef_138))) ?_
  funext m y
  simp only [sumDef_46, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply]

theorem tensor_liouville_prop_of_tendsto_tot_deg_lem (hT : Tendsto cd.T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 cd.PolynomialRingsNs1072 cd.ℓ) (δ : ℕ)
    (h : ∀ m l, (cd.CoreArithmeticNs3162 m l).totalDegree ≤ δ) (l : L) :
    IsCoreArithmeticExistsPred364 cd.T S (cd.mvpolyPolyAbsDef_50 x0 (Sum.inr (Sum.inr l))) := by
  refine tendsto_eq_lem_192 (mvpoly_poly_eq_lem_1338 norm_eventually_lem_24 tendsto_eq_lem_418 tensor_liouville_eventually_lem_78 tensor_liouville_eq_lem_406 hT
    (fun k m y => Sum.elim (cd.matrixLinearDef_490 x0 m y) (cd.sumDef_46 x0 m y.1) k) ?_ (fun m => cd.CoreArithmeticNs3162 m l) δ
    (fun m => h m l)) rfl
  rintro (e | j)
  · exact cd.tensor_liouville_eq_of_tendsto_lem_14 x0 hT S e
  · exact cd.tensor_liouville_eq_of_tendsto_lem_6 x0 hT S j

theorem mvpolyPolyIdealDef_66 (hT : Tendsto cd.T PolynomialRingsNs2228 atTop) : ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ (h_step_hyp_4124 : Fin M.K → ℂ)
    (abelianHeightsDef_72 : X cd.PolynomialRingsNs1072 cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ)), (∀ x, cd.zeta x0 m x = h_step_hyp_4124 + abelianHeightsDef_72 x) ∧
      ∀ x, ‖abelianHeightsDef_72 x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hT.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap cd.submoduleZmodSubmoduleDef‖] with m hm
  refine ⟨cd.sumDef_334 x0 m, cd.submoduleZmodSubmoduleDef, fun x => by simp [zeta, submoduleZmodSubmoduleDef], fun x => ?_⟩
  rw [Real.rpow_one]
  exact ((LinearMap.toContinuousLinearMap cd.submoduleZmodSubmoduleDef).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem core_arithmetic_eq_lem_5498 (val_fld_5822 : ∀ m, 1 ≤ cd.T m)
    (hinj : ∀ u E u' E', core_arithmetic_eq_lem_218 cd.κ u + core_arithmetic_eq_lem_218 cd.κ' E = core_arithmetic_eq_lem_218 cd.κ u' + core_arithmetic_eq_lem_218 cd.κ' E' → u = u' ∧ E = E')
    (m : ℕ) (y y₀ : X cd.PolynomialRingsNs1072 cd.ℓ) (hh : cd.matrixLinearDef_1242 m y = cd.matrixLinearDef_1242 m y₀)
    (hg : cd.matrixLinearDef_490 x0 m y = cd.matrixLinearDef_490 x0 m y₀) (hz : cd.zeta x0 m y = cd.zeta x0 m y₀) : y = y₀ := by
  have val_fld_2864 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := val_fld_5822 m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  unfold zeta at hz
  obtain ⟨hu, h2⟩ := hinj _ _ _ _ (add_left_cancel hz)
  refine Prod.ext ?_ h2
  funext q
  obtain ⟨p, rfl⟩ := cd.matrixLinearDef_1608.surjective q
  rcases p with e | i | l
  · have := congrFun hg e
    unfold matrixLinearDef_490 at this
    exact mul_left_cancel₀ val_fld_2864 (add_left_cancel this)
  · exact congrFun hu i
  · rw [cd.tensor_liouville_le_lem_190, cd.tensor_liouville_le_lem_190, h2] at hh
    exact congrFun (sub_right_injective hh) l

theorem hb (m : ℕ) (y y' : X cd.PolynomialRingsNs1072 cd.ℓ) :
    ‖cd.B m (y.2 - y'.2)‖ ≤ ‖y.1 - y'.1‖ + ‖cd.matrixLinearDef_1242 m y - cd.matrixLinearDef_1242 m y'‖ := by
  have e : cd.B m (y.2 - y'.2) = cd.mvpolyPolyIdealDef_138 (y.1 - y'.1) + (cd.matrixLinearDef_1242 m y - cd.matrixLinearDef_1242 m y') := by
    rw [cd.tensor_liouville_le_lem_190, cd.tensor_liouville_le_lem_190, map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => norm_le_pi_norm (y.1 - y'.1) _

theorem tensor_liouville_eq_lem_22 (h_sum_hyp_218 : ∀ u E, core_arithmetic_eq_lem_218 cd.μ' (core_arithmetic_eq_lem_218 cd.κ u + core_arithmetic_eq_lem_218 cd.κ' E) = E) (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) :
    y.2 = core_arithmetic_eq_lem_218 cd.μ' (cd.zeta x0 m y) := by
  have := h_sum_hyp_218 (core_arithmetic_eq_lem_218 cd.μ (x0 m).1 + cd.matrix_det_eq_lem y.1) y.2
  rw [map_add (core_arithmetic_eq_lem_218 cd.κ), add_assoc] at this
  exact this.symm

theorem tensor_liouville_prop_lem_200 (h_step_hyp_26376 : TensorLiouvilleNs66.GL.MatrixLinearNs1090 cd.T) (h_exists_hyp_268 : ∀ z, core_arithmetic_eq_lem_218 cd.κ (core_arithmetic_eq_lem_218 cd.μ z) + core_arithmetic_eq_lem_218 cd.κ' (core_arithmetic_eq_lem_218 cd.μ' z) = z)
    (S : ArtinGaloisNs56 cd.PolynomialRingsNs1072 cd.ℓ) (hbase : Base cd.T S) (𝔉 : Set (Fin M.K → ℂ))
    (h_step_hyp_54000 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im) (h_eventually_hyp_190 : ∀ᶠ m in PolynomialRingsNs2228, (x0 m).1 ∈ 𝔉) (P : Fin M.K → Prop)
    (h1 : ∀ j, ¬ P j → cd.κ' j = 0)
    (h2 : ∀ j, P j → (∀ᶠ m in PolynomialRingsNs2228, MatrixLinearNs1324 cd.T m < ((x0 m).1 j).im) ∧
      ArtinGaloisNs2186 S (fun m y => MatrixLinearNs1324 cd.T m < (cd.zeta x0 m y j).im))
    (φ : (Fin M.K → ℂ) → ℂ) (hφ : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉), AnalyticAt ℂ φ q) :
    IsCoreArithmeticExistsPred364 cd.T S (fun m y => φ (polynomial_rings_eq_lem_5644 (cd.zeta x0 m y))) := by
  obtain ⟨qs, hqs⟩ : ∃ qs, Tendsto (fun m => polynomial_rings_eq_lem_5644 (x0 m).1) PolynomialRingsNs2228 (𝓝 qs) := by
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in PolynomialRingsNs2228, polynomial_rings_eq_lem_5644 (x0 m).1 ∈ Metric.closedBall (0 : Fin M.K → ℂ) 1 := by
      filter_upwards [h_eventually_hyp_190] with m hm
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      show ‖complexAnalyticDef_42 ((x0 m).1 j)‖ ≤ 1
      rw [exp_norm_eq_lem_42, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le (h_step_hyp_54000 _ hm j)
      linarith
    obtain ⟨qs, -, hlim⟩ := (isCompact_closedBall (0 : Fin M.K → ℂ) 1).ultrafilter_le_nhds
      (Ultrafilter.map (fun m => polynomial_rings_eq_lem_5644 (x0 m).1) (hyperfilter ℕ))
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr matrix_linear_eq_of_mvpoly_poly_lem_12))
    rw [Ultrafilter.coe_map] at hlim
    exact ⟨qs, hlim⟩
  have hqc : qs ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉) :=
    mem_closure_of_tendsto hqs (h_eventually_hyp_190.mono fun m hm => ⟨_, hm, rfl⟩)
  refine tensor_liouville_prop_of_tendsto_lem_8 h_step_hyp_26376 hbase (cd.sumDef_334 x0) ((core_arithmetic_eq_lem_218 cd.κ).comp cd.matrix_det_eq_lem) cd.κ' φ qs (hφ qs hqc) P
    (fun j hj => ?_) (fun j hj => ⟨?_, (h2 j hj).2⟩)
  · have hk := h1 j hj
    refine ⟨hk, (tendsto_pi_nhds.1 hqs j).congr fun m => ?_⟩
    have := congrFun (h_exists_hyp_268 (x0 m).1) j
    rw [Pi.add_apply, norm_le_lem_1066 cd.κ', hk] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    show complexAnalyticDef_42 ((x0 m).1 j) = complexAnalyticDef_42 (core_arithmetic_eq_lem_218 cd.κ (core_arithmetic_eq_lem_218 cd.μ (x0 m).1) j)
    rw [this]
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 hqs j) ?_
    have diff_on_diff_exists_lem_8 : Tendsto (fun m => MatrixLinearNs1324 cd.T m) PolynomialRingsNs2228 atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp h_step_hyp_26376.1)
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp diff_on_diff_exists_lem_8)
    filter_upwards [(h2 j hj).1] with m h3
    show ‖complexAnalyticDef_42 ((x0 m).1 j)‖ ≤ Real.exp (-MatrixLinearNs1324 cd.T m)
    rw [exp_norm_eq_lem_42, Real.exp_le_exp]
    nlinarith [matrix_linear_le_lem_524 cd.T m, Real.pi_gt_three]

end MatrixLinearNs1998

theorem norm_sum_le_of_abs_lem {K : ℕ} {T : ℕ → ℝ} (val_fld_5822 : ∀ m, 1 ≤ T m) {S : ArtinGaloisNs56 K 0} {c : ℝ}
    (core_arithmetic_eq_of_has_deriv_lem_2 : ArtinGaloisNs2186 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c)) (μ : Fin K → ℚ) (hμ : μ ∈ TensorLiouvilleNs66.GL.Loc T S)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖∑ j, ((μ j : ℚ) : ℂ) * x.1 j - c0‖ ≤ C * T m ^ η := by
  have h_le_hyp_342 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (val_fld_5822 m) hη.le
  have hL : μ ∈ TensorLiouvilleNs66.GL.IsSubmoduleAbsSumEventuallyPred T S := hμ
  obtain ⟨C, hC⟩ := hL η hη
  refine ⟨(∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|, ?_⟩
  filter_upwards [hC, core_arithmetic_eq_of_has_deriv_lem_2] with m hc hr
  obtain ⟨c0, hc0⟩ := hc
  refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
  set w : ℂ := ∑ j, ((μ j : ℚ) : ℂ) * x.1 j with hw
  have core_arithmetic_eq_of_has_deriv_lem_2 : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re := by
    simp [hw, Complex.re_sum, Complex.mul_re]
  have core_arithmetic_eq_of_has_deriv_lem : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).im - c0 := by
    simp [hw, Complex.im_sum, Complex.mul_im]
  have h1 : |∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hr x hx j).trans (le_abs_self c)) (abs_nonneg _)
  have h2 := hc0 x hx
  have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [h_le_hyp_342 m])
  calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
        |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C| * T m ^ η := by
        rw [core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem]
        exact add_le_add h1 (h2.trans h3)
    _ ≤ ((∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|) * T m ^ η := by
        have := h_le_hyp_342 m
        have hB : 0 ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith

theorem tensor_liouville_lt_lem_44 {K : ℕ} {T : ℕ → ℝ} (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T) {S : ArtinGaloisNs56 K 0} (val_fld_6034 : ContainsSpecialLinear T S)
    (hMax : TensorLiouvilleNs66.GL.IsMatrixLinearEqPred986 T S) (core_arithmetic_eq_of_has_deriv_lem : ArtinGaloisNs2186 S (fun _ x => ∀ j, 0 ≤ (x.1 j).im)) :
    ∃ S' : ArtinGaloisNs56 K 0, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ ∀ j : Fin K,
      (Pi.single j (1 : ℚ) : Fin K → ℚ) ∉ TensorLiouvilleNs66.GL.Loc T S →
        ArtinGaloisNs2186 S' (fun m x => MatrixLinearNs1324 T m < (x.1 j).im) := by
  classical
  let PolynomialRingsStruct202 : ℕ → X K 0 → Fin K → Bool := fun m x j => decide (MatrixLinearNs1324 T m < (x.1 j).im)
  obtain ⟨P, S', hs, hb, hsF⟩ := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_214 (X K 0) T hT.1 S (Fin K → Bool)
    (fun P m => (S m).filter (fun x => PolynomialRingsStruct202 m x = P)) val_fld_6034
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, PolynomialRingsStruct202 m x = P := fun m x hx => (Finset.mem_filter.mp (hsF m hx)).2
  refine ⟨S', hs, hb, fun j hj => ?_⟩
  have hP : P j = true := by
    by_contra h2
    apply hj
    rw [← hMax S' hs hb]
    show _ ∈ TensorLiouvilleNs66.GL.IsSubmoduleAbsSumEventuallyPred T S'
    intro η hη
    refine ⟨4 / η ^ 2, ?_⟩
    filter_upwards [core_arithmetic_eq_of_has_deriv_lem] with m hm
    refine ⟨0, fun y hy => ?_⟩
    have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
        (y.1 j).im := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb'
        simp [Pi.single_eq_of_ne hb']
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    rw [← hpat m y hy] at h2
    have h3 : (y.1 j).im ≤ MatrixLinearNs1324 T m := by simpa [PolynomialRingsStruct202] using h2
    rw [hsum, sub_zero, abs_of_nonneg (hm y (hs m hy) j)]
    exact h3.trans (log_le_lem_1204 η hη (T m) (hT.2 m))
  refine Filter.Eventually.of_forall fun m x hx => ?_
  rw [← hpat m x hx] at hP
  simpa [PolynomialRingsStruct202] using hP

def IsCoreArithmeticExistsPred10 {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : ArtinGaloisNs56 K 0) (CoreArithmeticNs3162 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)
    (Q : Prop) : Prop :=
  ∀ (s' ℓ : ℕ) (μ : Fin s' → Fin K → ℚ) (μ' : Fin ℓ → Fin K → ℚ) (κ : Fin K → Fin s' → ℚ)
    (κ' : Fin K → Fin ℓ → ℚ), (∀ z, core_arithmetic_eq_lem_218 κ (core_arithmetic_eq_lem_218 μ z) + core_arithmetic_eq_lem_218 κ' (core_arithmetic_eq_lem_218 μ' z) = z) →
    (∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ c0, ∀ x ∈ S m, ‖core_arithmetic_eq_lem_218 μ x.1 - c0‖ ≤ C * T m) →
    ∃ (r : ℕ) (B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)),
      r ≤ ℓ ∧ (∀ᶠ m in PolynomialRingsNs2228, ∃ c0, ∀ x ∈ S m, ‖B m (core_arithmetic_eq_lem_218 μ' x.1) - c0‖ ≤ 1) ∧
      (∀ᶠ m in PolynomialRingsNs2228, ∀ d ζ E, MatrixLinearNs100 (CoreArithmeticNs3162 m) d ζ → MatrixLinearNs100 (CoreArithmeticNs3162 m) d (ζ + core_arithmetic_eq_lem_218 κ' (E - ρ m (B m E)))) ∧
      (Q → r = ℓ → ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∀ E, ‖E‖ ≤ T m ^ C * ‖B m E‖)

theorem tensor_liouville_prop_of_mvpoly_poly_lem_8 (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (h_step_hyp_26376 : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T)
    (val_fld_6034 : ContainsSpecialLinear T S) (hMax : TensorLiouvilleNs66.GL.IsMatrixLinearEqPred986 T S) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (F : α → (Fin M.K → ℂ) → ℂ) (a : ℕ → β → α → ℂ) (𝔉 : Set (Fin M.K → ℂ)) (c : ℝ)
    (CoreArithmeticNs3162 : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ) (abelianHeightsDef_376 : ℕ)
    (h_step_hyp_54000 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q)
    (h_deg_hyp_20 : ∀ m l, (CoreArithmeticNs3162 m l).totalDegree ≤ abelianHeightsDef_376)
    (h_step_hyp_27298 : ∀ m d ζ, M.PolynomialRingsNs756 m d ζ ↔ ComplexAnalyticNs60 F (a m) ζ ∧ MatrixLinearNs100 (CoreArithmeticNs3162 m) d ζ)
    (hS : ArtinGaloisNs2186 S (fun m x => x.1 ∈ 𝔉 ∧ M.PolynomialRingsNs756 m (matrixLinearDef_836 (g m x)) x.1 ∧ ∀ e, |((g m x e : ℤ) : ℝ)| ≤ T m))
    (Q : Prop) (h_step_hyp_61474 : IsCoreArithmeticExistsPred10 T S CoreArithmeticNs3162 Q)
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ) (IsPolyCoeffNatDegLePred6 : ∀ e m, (Pm e m).totalDegree ≤ δ)
    (h_step_hyp_1450 : ∀ e, ArtinGaloisNs2186 S (fun m x => MvPolynomial.eval (matrixLinearDef_836 (g m x)) (Pm e m) = 0)) :
    ∃ (S' : ArtinGaloisNs56 M.K 0) (MatrixLinearNs718 : MatrixLinearNs70 M), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧
      D.MvpolyPolyStruct326 MatrixLinearNs718 T S' g (TensorLiouvilleNs66.GL.Loc T S) Pm ∧
      (Q → MatrixLinearNs718.val_fld_2394 = MatrixLinearNs718.ℓ → ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∀ x x' : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ,
        ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖MatrixLinearNs718.h m x - MatrixLinearNs718.h m x'‖)) := by
  classical
  obtain ⟨s', ℓ, μ, μ', κ, κ', polynomial_rings_eq_lem_5442, hli, mvpoly_poly_submodule_exists_lem_6, h_step_hyp_52606, h_le_hyp_8318, hcomp, h_inj_hyp_122⟩ :=
    TensorLiouvilleNs66.GL.MatrixLinearNs1054.matrix_linear_eq_lem_7906 M.K (TensorLiouvilleNs66.GL.Loc T S)
  have val_fld_5822 : ∀ m, 1 ≤ T m := h_step_hyp_26376.2
  have h_tendsto_hyp_58 : Tendsto T PolynomialRingsNs2228 atTop := h_step_hyp_26376.1
  have hμ : ∀ i, μ i ∈ TensorLiouvilleNs66.GL.Loc T S := fun i => mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_exists_hyp_268 : ∀ z, core_arithmetic_eq_lem_218 κ (core_arithmetic_eq_lem_218 μ z) + core_arithmetic_eq_lem_218 κ' (core_arithmetic_eq_lem_218 μ' z) = z := fun z =>
    funext fun j => sum_eq_lem_672 μ μ' κ κ' h_step_hyp_52606 z j
  have hinj : ∀ u E u' E', core_arithmetic_eq_lem_218 κ u + core_arithmetic_eq_lem_218 κ' E = core_arithmetic_eq_lem_218 κ u' + core_arithmetic_eq_lem_218 κ' E' → u = u' ∧ E = E' := by
    intro u E u' E' h
    have := @h_inj_hyp_122 0 (u, E) (u', E') (by
      funext j
      have := congrFun h j
      simpa [norm_le_lem_1066] using this)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have h_sum_hyp_218 : ∀ u E, core_arithmetic_eq_lem_218 μ' (core_arithmetic_eq_lem_218 κ u + core_arithmetic_eq_lem_218 κ' E) = E := fun u E => (hinj _ _ _ _ (h_exists_hyp_268 _)).2
  have core_arithmetic_eq_of_has_deriv_lem_2 : ArtinGaloisNs2186 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c) :=
    combinatorics_graph_eq_lem_1574 hS fun m x h j => (h_step_hyp_54000 _ h.1 j).2
  obtain ⟨r, B, ρ, hr, h_step_hyp_18248, hinv, hQ⟩ := h_step_hyp_61474 s' ℓ μ μ' κ κ' h_exists_hyp_268 (by
    choose C hC using fun i => norm_sum_le_of_abs_lem val_fld_5822 core_arithmetic_eq_of_has_deriv_lem_2 (μ i) (hμ i) 1 one_pos
    refine ⟨∑ i, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.2 hC] with m hm
    choose c0 hc0 using hm
    have val_fld_2864 : 0 ≤ T m := by linarith [val_fld_5822 m]
    refine ⟨c0, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    refine (hc0 i x hx).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) val_fld_2864)
  obtain ⟨S1, hs1, hb1, h_step_hyp_54720⟩ := tensor_liouville_lt_lem_44 h_step_hyp_26376 val_fld_6034 hMax (combinatorics_graph_eq_lem_1574 hS fun m x h j => (h_step_hyp_54000 _ h.1 j).1)
  let cd : MatrixLinearNs1998 M β L := ⟨T, g, fun m k ζ => ∑ i, a m k i * F i (polynomial_rings_eq_lem_5644 ζ), CoreArithmeticNs3162, s', ℓ, r, μ, μ', κ, κ', B, ρ, Pm⟩
  obtain ⟨S', x0, η', h_subset_hyp_82, h_step_hyp_33912, val_fld_128, hx0, hcb⟩ := TensorLiouvilleNs66.GL.MatrixLinearNs1054.matrix_linear_eq_lem_1466
    TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_214 TensorLiouvilleNs66.F.TensorLiouvilleNs196.card_exists_lem_110 (X M.K 0) T h_step_hyp_26376 S1 cd.PolynomialRingsNs1072
    (fun q => cd.absDef_232 (cd.matrixLinearDef_1608.symm q)) (by
      intro q η hη
      have h_le_hyp_342 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (val_fld_5822 m) hη.le
      generalize cd.matrixLinearDef_1608.symm q = p
      rcases p with e | i | l
      · refine ⟨1, ?_⟩
        filter_upwards [hS] with m hm
        refine ⟨0, fun x hx => ?_⟩
        have hb := (hm x (hs1 m hx)).2.2 e
        have h_prime_mem_hyp_6 : 0 < T m := by linarith [val_fld_5822 m]
        show ‖((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ) - 0‖ ≤ _
        rw [sub_zero, one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h_prime_mem_hyp_6]
        exact ((div_le_one h_prime_mem_hyp_6).2 hb).trans (h_le_hyp_342 m)
      · obtain ⟨C, hC⟩ := norm_sum_le_of_abs_lem val_fld_5822 core_arithmetic_eq_of_has_deriv_lem_2 (μ i) (hμ i) η hη
        exact ⟨C, hC.mono fun m ⟨c0, h⟩ => ⟨c0, fun x hx => h x (hs1 m hx)⟩⟩
      · refine ⟨1, h_step_hyp_18248.mono fun m ⟨c0, h⟩ => ⟨c0 l, fun x hx => ?_⟩⟩
        rw [one_mul]
        exact ((norm_le_pi_norm (B m (core_arithmetic_eq_lem_218 μ' x.1) - c0) l).trans (h x (hs1 m hx))).trans (h_le_hyp_342 m))
    hb1
  have hsub : ArtinGaloisNs1778 S' S := fun m => (h_subset_hyp_82 m).trans (hs1 m)
  have hS' := core_arithmetic_prop_lem_3008 hS hsub
  have h_step_hyp_37040 : ∀ {m : ℕ} {y : X cd.PolynomialRingsNs1072 cd.ℓ}, y ∈ (cd.MatrixLinearNs718 x0).CombinatoricsGraphNs800 S' m ↔ ∃ x ∈ S' m, cd.IsCoreArithmeticEqPred10 x0 m x = y :=
    fun {m y} => TensorLiouvilleNs66.MatrixLinearNs218.MatrixLinearFrameNs2.card_iff_lem_30 (MatrixLinearNs718 := cd.MatrixLinearNs718 x0)
  have h_step_hyp_55946 : ∀ {P : ℕ → X cd.PolynomialRingsNs1072 cd.ℓ → Prop}, ArtinGaloisNs2186 S' (fun m x => P m (cd.IsCoreArithmeticEqPred10 x0 m x)) →
      ArtinGaloisNs2186 ((cd.MatrixLinearNs718 x0).CombinatoricsGraphNs800 S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := h_step_hyp_37040.1 hy
    exact hm x hx
  have hbase : Base T ((cd.MatrixLinearNs718 x0).CombinatoricsGraphNs800 S') := by
    refine ⟨η', val_fld_128, h_step_hyp_55946 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [val_fld_5822 m]) _)).2
      fun q => hm q x hx
  have h_eventually_hyp_190 : ∀ᶠ m in PolynomialRingsNs2228, (x0 m).1 ∈ 𝔉 := by
    filter_upwards [hx0, hS'] with m h1 h2 using (h2 _ h1).1
  have polynomial_rings_le_lem_80 : ∀ G, IsCoreArithmeticExistsPred364 T ((cd.MatrixLinearNs718 x0).CombinatoricsGraphNs800 S') (cd.mvpolyPolyAbsDef_50 x0 G) := by
    rintro (e | k | l)
    · exact mvpoly_poly_eq_lem_1338 norm_eventually_lem_24 tendsto_eq_lem_418 tensor_liouville_eventually_lem_78 tensor_liouville_eq_lem_406 h_tendsto_hyp_58 _ (cd.tensor_liouville_eq_of_tendsto_lem_14 x0 h_tendsto_hyp_58 _) (Pm e) δ
        (IsPolyCoeffNatDegLePred6 e)
    · refine sum_mem_of_tendsto_lem_2 norm_eventually_lem_24 tensor_liouville_eventually_lem_78 tensor_liouville_eq_lem_406 h_tendsto_hyp_58 Finset.univ
        (fun i m y => a m k i * F i (polynomial_rings_eq_lem_5644 (cd.zeta x0 m y)))
        fun i _ => matrix_linear_eq_of_tendsto_lem_2 tensor_liouville_eventually_lem_78 h_tendsto_hyp_58 (fun m => a m k i) ?_
      refine cd.tensor_liouville_prop_lem_200 x0 h_step_hyp_26376 h_exists_hyp_268 _ hbase 𝔉 (fun ζ h j => (h_step_hyp_54000 ζ h j).1) h_eventually_hyp_190
        (fun j => (Pi.single j (1 : ℚ) : Fin M.K → ℚ) ∉ TensorLiouvilleNs66.GL.Loc T S)
        (fun j hj => (h_le_hyp_8318 j).1 (not_not.1 hj)) (fun j hj => ⟨?_, h_step_hyp_55946 ?_⟩) (F i)
        (fun q hq => hF q hq i)
      · filter_upwards [hx0, h_step_hyp_54720 j hj] with m h1 h2 using h2 _ (h_subset_hyp_82 m h1)
      · filter_upwards [h_step_hyp_54720 j hj] with m hm x hx
        rw [cd.matrix_linear_eq_of_sum_lem_42 x0 h_exists_hyp_268]
        exact hm x (h_subset_hyp_82 m hx)
    · exact cd.tensor_liouville_prop_of_tendsto_tot_deg_lem x0 h_tendsto_hyp_58 _ abelianHeightsDef_376 h_deg_hyp_20 l
  have IsMatrixLinearExistsPred640 : ∀ G, ArtinGaloisNs2186 S' (fun m x => cd.mvpolyPolyAbsDef_50 x0 G m (cd.IsCoreArithmeticEqPred10 x0 m x) = 0) := by
    intro G
    filter_upwards [hS', Filter.eventually_all.2 h_step_hyp_1450, hinv] with m h1 h2 h3 x hx
    have h4 := (h_step_hyp_27298 _ _ _).1 (h1 x hx).2.1
    rcases G with e | i | l
    · show MvPolynomial.eval (cd.matrixLinearDef_490 x0 m _) _ = 0
      rw [cd.matrix_linear_eq_lem_9870 x0 val_fld_5822]
      exact h2 e x (hsub m hx)
    · show cd.G m i (cd.zeta x0 m _) = 0
      rw [cd.matrix_linear_eq_of_sum_lem_42 x0 h_exists_hyp_268]
      exact h4.1 i
    · show MvPolynomial.eval (Sum.elim (cd.matrixLinearDef_490 x0 m _) (cd.sumDef_46 x0 m _)) (CoreArithmeticNs3162 m l) = 0
      obtain ⟨E, e2⟩ := cd.matrix_linear_eq_of_sum_lem_56 x0 h_exists_hyp_268 m x
      rw [cd.matrix_linear_eq_lem_9870 x0 val_fld_5822, e2]
      exact h3 _ _ _ h4.2 l
  have hfG : ∀ {m : ℕ} {y : X cd.PolynomialRingsNs1072 cd.ℓ}, (∀ i, (cd.MatrixLinearNs718 x0).f i m y = 0) →
      ∀ G, cd.mvpolyPolyAbsDef_50 x0 G m y = 0 := by
    intro m y hf G
    have := hf (Fintype.equivFin (M.ι ⊕ β ⊕ L) G)
    simpa [MatrixLinearNs1998.MatrixLinearNs718] using this
  refine ⟨S', cd.MatrixLinearNs718 x0, hsub, h_step_hyp_33912, ?_, ?_⟩
  · exact {
      inj := fun m x _ x' _ h => by
        have h' : cd.IsCoreArithmeticEqPred10 x0 m x = cd.IsCoreArithmeticEqPred10 x0 m x' := h
        have h1 : x.1 = x'.1 := by
          rw [← cd.matrix_linear_eq_of_sum_lem_42 x0 h_exists_hyp_268 m x, ← cd.matrix_linear_eq_of_sum_lem_42 x0 h_exists_hyp_268 m x', h']
        exact Prod.ext h1 (Subsingleton.elim _ _)
      base := hbase
      prop_fld_596 := fun q => polynomial_rings_le_lem_80 _
      prop_fld_484 := fun q => h_step_hyp_55946 (IsMatrixLinearExistsPred640 _)
      prop_fld_1592 := fun e => ⟨Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e), fun m x => by
        show cd.mvpolyPolyAbsDef_50 x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm
          (Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      prop_fld_654 := fun m x _ => cd.matrix_linear_eq_lem_9870 x0 val_fld_5822 m x
      prop_fld_1870 := fun m x _ => cd.matrix_linear_eq_of_sum_lem_42 x0 h_exists_hyp_268 m x
      inj_fld := fun e e' h => Sum.inl_injective (cd.matrixLinearDef_1608.injective h)
      prop_fld_564 := fun m x e => rfl
      prop_fld_524 := cd.mvpolyPolyIdealDef_66 x0 h_tendsto_hyp_58
      deriv_coeff_nat_deg_eq_lem_10 := fun m x => cd.tensor_liouville_eq_lem_22 x0 h_sum_hyp_218 m x
      convex_measure_eq_lem_6880 := by
        show ℓ + Module.finrank ℚ (TensorLiouvilleNs66.GL.Loc T S) = M.K
        rw [← mvpoly_poly_submodule_exists_lem_6, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      prop_fld_1978 := fun h_ne_zero_hyp_520 hκ hm => hκ (hcomp h_ne_zero_hyp_520 hm)
      prop_fld_2002 := hr
      prop_fld_1166 := Filter.Eventually.of_forall fun m y hy y' hy' => by
        obtain ⟨x, -, rfl⟩ := h_step_hyp_37040.1 hy
        obtain ⟨x', -, rfl⟩ := h_step_hyp_37040.1 hy'
        exact (cd.matrix_linear_eq_lem_778 x0 m x).trans (cd.matrix_linear_eq_lem_778 x0 m x').symm
      encode := by
        filter_upwards [hinv] with m h3 sumDef_200 hy0
        obtain ⟨x, -, rfl⟩ := h_step_hyp_37040.1 hy0
        refine Filter.Eventually.of_forall fun y hf hh => ?_
        have hh' : cd.matrixLinearDef_1242 m y = cd.tensorLiouvilleDef_12 x0 m := hh.trans (cd.matrix_linear_eq_lem_778 x0 m x)
        refine (h_step_hyp_27298 _ _ _).2 ⟨fun i => hfG hf (Sum.inr (Sum.inl i)), ?_⟩
        show MatrixLinearNs100 (CoreArithmeticNs3162 m) (cd.matrixLinearDef_490 x0 m y) (cd.zeta x0 m y)
        rw [cd.matrix_linear_eq_lem_7438 x0 m y hh']
        exact h3 _ _ _ fun l => hfG hf (Sum.inr (Sum.inr l))
      core_arithmetic_eq_lem_5498 := Filter.Eventually.of_forall fun m y₀ _ =>
        Filter.Eventually.of_forall fun y _ hh hg hz => cd.core_arithmetic_eq_lem_5498 x0 val_fld_5822 hinj m y y₀ hh hg hz }
  · intro hq hl
    obtain ⟨C, hC⟩ := hQ hq hl
    refine ⟨C, hC.mono fun m hm y y' => (hm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (cd.hb m y y') (Real.rpow_nonneg (by linarith [val_fld_5822 m]) _)

end

end MatrixLinearNs2372.Count2.ArtinGaloisNs1316
