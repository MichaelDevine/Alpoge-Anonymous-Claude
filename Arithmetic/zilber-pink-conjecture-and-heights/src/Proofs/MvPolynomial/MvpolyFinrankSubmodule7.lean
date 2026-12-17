import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe4
import Proofs.LinearMap.LinearMapComplexAnalyticEq
import Proofs.Matrix.MatrixDetFinrankEq2
import Proofs.LinearMap.LinearMapComplexAnalyticExists
import Proofs.MvPolynomial.MvpolyPolyFinrank4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_9078.AuxNs20.AuxStruct153

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.AuxNs667 aux_sym_2662.AuxNs667.MvpolyFinrankNs4 aux_sym_2662.F.LinearMapComplexNs2 aux_sym_2662.GL.LinearMapComplexNs

def aux_sym_274 {n s : ℕ} (κ : Fin n → Fin s → ℚ) : (Fin s → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := ∑ i, ((κ j i : ℚ) : ℂ) * v i
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem aux_eq_lem_14665 {n s : ℕ} (κ : Fin n → Fin s → ℚ) (v : Fin s → ℂ) (j : Fin n) :
    aux_sym_274 κ v j = ∑ i, ((κ j i : ℚ) : ℂ) * v i := rfl

theorem of_linear_map_complex_lem_8 {N ℓ : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ} (hT : Tendsto T aux_sym_10496 atTop) (a : ℕ → ℂ)
    (L : ℕ → (Fin N → ℂ) →ₗ[ℂ] ℂ) : complexDef_440 T S (fun m y => a m + L m y.1) := by
  classical
  refine of_complex_tendsto_lem_8 aux_lem_24073 hT (of_complex_tendsto_lem_2 aux_lem_27964 aux_lem_14090 hT a) ?_
  refine of_complex_lem_268 (sum_mem_of_complex_tendsto_lem aux_lem_24073 aux_lem_27964 aux_lem_14090 hT Finset.univ
    (fun i m y => L m (fun j => if i = j then 1 else 0) * y.1 i)
    fun i _ => of_complex_tendsto_lem aux_lem_27964 hT _ (of_tendsto_filter_lem_3 aux_lem_14090 hT i)) ?_
  funext m y
  rw [LinearMap.pi_apply_eq_sum_univ (L m) y.1]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem of_linear_map_complex_lem_13 {N ℓ K : ℕ} {T : ℕ → ℝ} (hT : aux_sym_2662.GL.aux_sym_4230 T) {S : AuxNs274 N ℓ} (hB : Base T S)
    (h_step_3633 : ℕ → Fin K → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin K → ℂ)) (κ' : Fin K → Fin ℓ → ℚ)
    (φ : (Fin K → ℂ) → ℂ) (qs : Fin K → ℂ) (hφ : AnalyticAt ℂ φ qs) (P : Fin K → Prop)
    (h1 : ∀ j, ¬ P j → κ' j = 0 ∧ Tendsto (fun m => aux_sym_2758 (h_step_3633 m j)) aux_sym_10496 (𝓝 (qs j)))
    (h2 : ∀ j, P j → qs j = 0 ∧
      aux_sym_7508 S (fun m x => aux_sym_5128 T m < ((h_step_3633 m + (L x.1 + aux_sym_274 κ' x.2)) j).im)) :
    complexDef_440 T S (fun m x => φ (aux_sym_8398 (h_step_3633 m + (L x.1 + aux_sym_274 κ' x.2)))) := by
  classical
  let e := Fintype.equivFin {j // P j}
  let π : aux_sym_5591 ℓ :=
    { r := K
      p := Fintype.card {j // P j}
      lam := fun m j => if P j then 0 else aux_sym_2758 (h_step_3633 m j) - qs j
      c := fun m i => aux_sym_2758 (h_step_3633 m (e.symm i).1)
      κ := fun i => κ' (e.symm i).1
      aux_sym_5045 := fun _ _ => Complex.exp_ne_zero _
      aux_sym_4491 := tendsto_pi_nhds.mpr fun j => by
        by_cases h : P j
        · simp [h]
        · simpa [h] using (h1 j h).2.sub_const (qs j) }
  let G : (Fin K → ℂ) × (Fin (Fintype.card {j // P j}) → ℂ) × (Fin N → ℂ) → Fin K → ℂ :=
    fun w j => (if h : P j then w.2.1 (e ⟨j, h⟩) else qs j + w.1 j) * aux_sym_2758 (L w.2.2 j)
  refine ⟨π, fun w => φ (G w), ?_, ?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  · intro C
    obtain ⟨η, hη, h_step_13568⟩ := hB
    have aux_sym_5417 : Tendsto (fun m => Real.log (T m)) aux_sym_10496 atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [h_step_13568, Filter.eventually_all.2 (fun j : {j // P j} => (h2 j.1 j.2).2),
      aux_sym_5417.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m aux_sym_6184 hIm h_step_9496
    intro x hx
    have aux_sym_9572 : 1 ≤ T m := hT.2 m
    have h_step_41466 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_step_41466.le _)]
    intro i
    show ‖aux_sym_2758 (h_step_3633 m (e.symm i).1) * aux_sym_2758 (aux_sym_274 κ' x.2 (e.symm i).1)‖ ≤ _
    rw [← aux_eq_lem_4171, norm_eq_lem_101, Real.rpow_def_of_pos h_step_41466, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (aux_sym_6184 x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by linarith))
    have h_step_44441 : (L x.1 (e.symm i).1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1 (e.symm i).1).im ≤ |(L x.1 (e.symm i).1).im| := le_abs_self _
        _ ≤ ‖L x.1 (e.symm i).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(LinearMap.toContinuousLinearMap L) x.1‖ := norm_le_pi_norm (L x.1) _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have h_step_52395 := hIm (e.symm i) x hx
    simp only [Pi.add_apply, Complex.add_im, aux_sym_5128] at h_step_52395
    exact aux_le_lem_7341 _ _ _ _ _ _ (norm_nonneg _) h_step_44441 h_step_9496 (by linarith)
  · have h0 : G 0 = qs := by
      funext j
      by_cases h : P j
      · simp [G, h, (h2 j h).1]
      · simp [G, h, aux_eq_lem_14222]
    refine AnalyticAt.comp_of_eq hφ (AnalyticAt.pi fun j => ?_) h0
    refine AnalyticAt.mul ?_ (complex_analytic_of_linear_map_lem_4 ((LinearMap.proj j).comp L) 0)
    by_cases h : P j
    · simp only [dif_pos h]
      exact complex_analytic_lem_7 _ _
    · simp only [dif_neg h]
      exact analyticAt_const.add (complex_analytic_lem_6 _ _)
  · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [one_mul]
    congr 1
    funext j
    show aux_sym_2758 (h_step_3633 m j + (L y.1 j + aux_sym_274 κ' y.2 j)) =
      (if h : P j then π.aux_sym_344 m y.2 (e ⟨j, h⟩) else qs j + π.lam m j) * aux_sym_2758 (L y.1 j)
    rw [aux_eq_lem_4171, aux_eq_lem_4171]
    by_cases h : P j
    · rw [dif_pos h]
      simp only [aux_sym_5591.aux_sym_344, π, Equiv.symm_apply_apply, aux_eq_lem_14665]
      ring
    · rw [dif_neg h]
      simp [π, h, aux_eq_lem_14665, (h1 j h).1, aux_eq_lem_14222]

structure AuxStruct245 (M : AuxNs400) (β L : Type) where
  T : ℕ → ℝ
  g : AuxNs2351 M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  aux_sym_8586 : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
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

namespace AuxStruct245

variable {M : AuxNs400} {β L : Type} [Fintype β] [Fintype L] (cd : AuxStruct245 M β L) (x0 : ℕ → X M.K 0)

abbrev aux_sym_6119 : Type := M.ι ⊕ Fin cd.s' ⊕ Fin cd.r

def aux_sym_4937 : ℕ := Fintype.card cd.aux_sym_6119

def aux_sym_10903 : cd.aux_sym_6119 ≃ Fin cd.aux_sym_4937 := Fintype.equivFin _

def aux_sym_4184 : cd.aux_sym_6119 → ℕ → X M.K 0 → ℂ
  | Sum.inl e, m, x => ((cd.g m x e : ℤ) : ℂ) / ((cd.T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => aux_sym_274 cd.μ x.1 i
  | Sum.inr (Sum.inr l), m, x => cd.B m (aux_sym_274 cd.μ' x.1) l

def aux_sym_240 (m : ℕ) (x : X M.K 0) : X cd.aux_sym_4937 cd.ℓ :=
  (fun q => cd.aux_sym_4184 (cd.aux_sym_10903.symm q) m x - cd.aux_sym_4184 (cd.aux_sym_10903.symm q) m (x0 m), aux_sym_274 cd.μ' x.1)

def aux_decl_220 : (Fin cd.aux_sym_4937 → ℂ) →ₗ[ℂ] (Fin cd.s' → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.aux_sym_10903 (Sum.inr (Sum.inl i))

def aux_sym_6886 : (Fin cd.aux_sym_4937 → ℂ) →ₗ[ℂ] (Fin cd.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.aux_sym_10903 (Sum.inr (Sum.inr i))

def complexDef_185 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (e : M.ι) : ℂ :=
  ((cd.g m (x0 m) e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.aux_sym_10903 (Sum.inl e))

def complexDef_311 (m : ℕ) : Fin M.K → ℂ := aux_sym_274 cd.κ (aux_sym_274 cd.μ (x0 m).1)

def aux_sym_10856 : X cd.aux_sym_4937 cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ) :=
  ((aux_sym_274 cd.κ).comp cd.aux_decl_220).comp (LinearMap.fst ℂ _ _) + (aux_sym_274 cd.κ').comp (LinearMap.snd ℂ _ _)

def zeta (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) : Fin M.K → ℂ :=
  cd.complexDef_311 x0 m + (aux_sym_274 cd.κ (cd.aux_decl_220 y.1) + aux_sym_274 cd.κ' y.2)

def aux_sym_8385 (m : ℕ) : X cd.aux_sym_4937 cd.ℓ →ₗ[ℂ] (Fin cd.r → ℂ) :=
  (cd.B m).comp (LinearMap.snd ℂ _ _) - cd.aux_sym_6886.comp (LinearMap.fst ℂ _ _)

def aux_sym_284 (m : ℕ) : Fin cd.r → ℂ := cd.B m (aux_sym_274 cd.μ' (x0 m).1)

def complexDef_25 (m : ℕ) (t : Fin cd.aux_sym_4937 → ℂ) : Fin M.K → ℂ :=
  cd.complexDef_311 x0 m + aux_sym_274 cd.κ' (cd.ρ m (cd.aux_sym_284 x0 m)) +
    (aux_sym_274 cd.κ (cd.aux_decl_220 t) + aux_sym_274 cd.κ' (cd.ρ m (cd.aux_sym_6886 t)))

def aux_sym_6904 : M.ι ⊕ β ⊕ L → ℕ → X cd.aux_sym_4937 cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.complexDef_185 x0 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl i), m, y => cd.G m i (cd.zeta x0 m y)
  | Sum.inr (Sum.inr l), m, y =>
      MvPolynomial.eval (Sum.elim (cd.complexDef_185 x0 m y) (cd.complexDef_25 x0 m y.1)) (cd.aux_sym_8586 m l)

def aux_sym_2504 : AuxNs223 M where
  aux_sym_4937 := cd.aux_sym_4937
  ℓ := cd.ℓ
  aux_sym_4054 := cd.r
  aux_sym_2268 := Fintype.card (M.ι ⊕ β ⊕ L)
  emb := cd.aux_sym_240 x0
  aux_sym_3966 := cd.complexDef_185 x0
  zeta := cd.zeta x0
  f := fun q => cd.aux_sym_6904 x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm q)
  h := cd.aux_sym_8385
  eg := fun e => cd.aux_sym_10903 (Sum.inl e)
  aux_sym_6713 := fun m => cd.g m (x0 m)
  aux_sym_3340 := cd.μ'

omit [Fintype β] [Fintype L]

theorem aux_eq_lem_11038 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) : cd.aux_sym_8385 m y = cd.B m y.2 - cd.aux_sym_6886 y.1 := rfl

theorem aux_eq_lem_11658 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X M.K 0) :
    cd.complexDef_185 x0 m (cd.aux_sym_240 x0 m x) = aux_sym_6010 (cd.g m x) := by
  funext e
  have aux_sym_4786 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  simp only [complexDef_185, aux_sym_240, Equiv.symm_apply_apply, aux_sym_4184, aux_sym_6010]
  field_simp
  ring

theorem aux_eq_lem_3249 (m : ℕ) (x : X M.K 0) :
    cd.aux_decl_220 (cd.aux_sym_240 x0 m x).1 = aux_sym_274 cd.μ x.1 - aux_sym_274 cd.μ (x0 m).1 := by
  funext i
  simp [aux_decl_220, aux_sym_240, aux_sym_4184, LinearMap.funLeft_apply]

theorem aux_eq_lem_7947 (m : ℕ) (x : X M.K 0) :
    cd.aux_sym_6886 (cd.aux_sym_240 x0 m x).1 = cd.B m (aux_sym_274 cd.μ' x.1) - cd.aux_sym_284 x0 m := by
  funext i
  simp [aux_sym_6886, aux_sym_240, aux_sym_4184, aux_sym_284, LinearMap.funLeft_apply]

theorem aux_eq_lem_9331 (h_step_31253 : ∀ z, aux_sym_274 cd.κ (aux_sym_274 cd.μ z) + aux_sym_274 cd.κ' (aux_sym_274 cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : cd.zeta x0 m (cd.aux_sym_240 x0 m x) = x.1 := by
  rw [zeta, aux_eq_lem_3249, complexDef_311, map_sub]
  conv_rhs => rw [← h_step_31253 x.1]
  show _ + (_ + aux_sym_274 cd.κ' (aux_sym_274 cd.μ' x.1)) = _
  abel

theorem aux_eq_lem_991 (m : ℕ) (x : X M.K 0) : cd.aux_sym_8385 m (cd.aux_sym_240 x0 m x) = cd.aux_sym_284 x0 m := by
  rw [aux_eq_lem_11038, aux_eq_lem_7947]
  show cd.B m (aux_sym_274 cd.μ' x.1) - _ = _
  abel

theorem aux_eq_lem_8670 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (hh : cd.aux_sym_8385 m y = cd.aux_sym_284 x0 m) :
    cd.zeta x0 m y = cd.complexDef_25 x0 m y.1 + aux_sym_274 cd.κ' (y.2 - cd.ρ m (cd.B m y.2)) := by
  rw [complexDef_25, zeta, ← hh, aux_eq_lem_11038]
  simp only [map_sub]
  abel

theorem aux_eq_lem_12935 (h_step_31253 : ∀ z, aux_sym_274 cd.κ (aux_sym_274 cd.μ z) + aux_sym_274 cd.κ' (aux_sym_274 cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : ∃ E, cd.complexDef_25 x0 m (cd.aux_sym_240 x0 m x).1 = x.1 + aux_sym_274 cd.κ' (E - cd.ρ m (cd.B m E)) := by
  have e1 := cd.aux_eq_lem_8670 x0 m _ (cd.aux_eq_lem_991 x0 m x)
  rw [cd.aux_eq_lem_9331 x0 h_step_31253] at e1
  generalize cd.aux_sym_240 x0 m x = y at e1
  refine ⟨-y.2, ?_⟩
  rw [e1]
  simp only [map_neg, map_sub]
  abel

theorem of_tendsto_filter_lem_7 (hT : Tendsto cd.T aux_sym_10496 atTop) (S : AuxNs274 cd.aux_sym_4937 cd.ℓ) (e : M.ι) :
    complexDef_440 cd.T S (fun m y => cd.complexDef_185 x0 m y e) :=
  of_complex_tendsto_lem_8 aux_lem_24073 hT (of_complex_tendsto_lem_2 aux_lem_27964 aux_lem_14090 hT _)
    (of_complex_tendsto_lem aux_lem_27964 hT _ (of_tendsto_filter_lem_3 aux_lem_14090 hT _))

theorem of_tendsto_filter_lem_4 (hT : Tendsto cd.T aux_sym_10496 atTop) (S : AuxNs274 cd.aux_sym_4937 cd.ℓ) (j : Fin M.K) :
    complexDef_440 cd.T S (fun m y => cd.complexDef_25 x0 m y.1 j) := by
  refine of_complex_lem_268 (of_linear_map_complex_lem_8 hT (fun m => (cd.complexDef_311 x0 m + aux_sym_274 cd.κ' (cd.ρ m (cd.aux_sym_284 x0 m))) j)
    (fun m => (LinearMap.proj j).comp
      ((aux_sym_274 cd.κ).comp cd.aux_decl_220 + ((aux_sym_274 cd.κ').comp (cd.ρ m)).comp cd.aux_sym_6886))) ?_
  funext m y
  simp only [complexDef_25, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply]

theorem of_mvpoly_tendsto_lem (hT : Tendsto cd.T aux_sym_10496 atTop) (S : AuxNs274 cd.aux_sym_4937 cd.ℓ) (δ : ℕ)
    (h : ∀ m l, (cd.aux_sym_8586 m l).totalDegree ≤ δ) (l : L) :
    complexDef_440 cd.T S (cd.aux_sym_6904 x0 (Sum.inr (Sum.inr l))) := by
  refine of_complex_lem_268 (mvpoly_eval_of_complex_lem_13 aux_lem_24073 aux_lem_22050 aux_lem_27964 aux_lem_14090 hT
    (fun k m y => Sum.elim (cd.complexDef_185 x0 m y) (cd.complexDef_25 x0 m y.1) k) ?_ (fun m => cd.aux_sym_8586 m l) δ
    (fun m => h m l)) rfl
  rintro (e | j)
  · exact cd.of_tendsto_filter_lem_7 x0 hT S e
  · exact cd.of_tendsto_filter_lem_4 x0 hT S j

theorem aux_sym_3151 (hT : Tendsto cd.T aux_sym_10496 atTop) : ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ (h_step_3633 : Fin M.K → ℂ)
    (aux_sym_1056 : X cd.aux_sym_4937 cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ)), (∀ x, cd.zeta x0 m x = h_step_3633 + aux_sym_1056 x) ∧
      ∀ x, ‖aux_sym_1056 x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hT.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap cd.aux_sym_10856‖] with m hm
  refine ⟨cd.complexDef_311 x0 m, cd.aux_sym_10856, fun x => by simp [zeta, aux_sym_10856], fun x => ?_⟩
  rw [Real.rpow_one]
  exact ((LinearMap.toContinuousLinearMap cd.aux_sym_10856).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem aux_sym_2534 (aux_sym_9572 : ∀ m, 1 ≤ cd.T m)
    (hinj : ∀ u E u' E', aux_sym_274 cd.κ u + aux_sym_274 cd.κ' E = aux_sym_274 cd.κ u' + aux_sym_274 cd.κ' E' → u = u' ∧ E = E')
    (m : ℕ) (y y₀ : X cd.aux_sym_4937 cd.ℓ) (hh : cd.aux_sym_8385 m y = cd.aux_sym_8385 m y₀)
    (hg : cd.complexDef_185 x0 m y = cd.complexDef_185 x0 m y₀) (hz : cd.zeta x0 m y = cd.zeta x0 m y₀) : y = y₀ := by
  have aux_sym_4786 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := aux_sym_9572 m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  unfold zeta at hz
  obtain ⟨hu, h2⟩ := hinj _ _ _ _ (add_left_cancel hz)
  refine Prod.ext ?_ h2
  funext q
  obtain ⟨p, rfl⟩ := cd.aux_sym_10903.surjective q
  rcases p with e | i | l
  · have := congrFun hg e
    unfold complexDef_185 at this
    exact mul_left_cancel₀ aux_sym_4786 (add_left_cancel this)
  · exact congrFun hu i
  · rw [cd.aux_eq_lem_11038, cd.aux_eq_lem_11038, h2] at hh
    exact congrFun (sub_right_injective hh) l

theorem hb (m : ℕ) (y y' : X cd.aux_sym_4937 cd.ℓ) :
    ‖cd.B m (y.2 - y'.2)‖ ≤ ‖y.1 - y'.1‖ + ‖cd.aux_sym_8385 m y - cd.aux_sym_8385 m y'‖ := by
  have e : cd.B m (y.2 - y'.2) = cd.aux_sym_6886 (y.1 - y'.1) + (cd.aux_sym_8385 m y - cd.aux_sym_8385 m y') := by
    rw [cd.aux_eq_lem_11038, cd.aux_eq_lem_11038, map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => norm_le_pi_norm (y.1 - y'.1) _

theorem aux_lem_613 (h_step_35907 : ∀ u E, aux_sym_274 cd.μ' (aux_sym_274 cd.κ u + aux_sym_274 cd.κ' E) = E) (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) :
    y.2 = aux_sym_274 cd.μ' (cd.zeta x0 m y) := by
  have := h_step_35907 (aux_sym_274 cd.μ (x0 m).1 + cd.aux_decl_220 y.1) y.2
  rw [map_add (aux_sym_274 cd.κ), add_assoc] at this
  exact this.symm

theorem of_complex_analytic_lem_17 (h_step_23329 : aux_sym_2662.GL.aux_sym_4230 cd.T) (h_step_31253 : ∀ z, aux_sym_274 cd.κ (aux_sym_274 cd.μ z) + aux_sym_274 cd.κ' (aux_sym_274 cd.μ' z) = z)
    (S : AuxNs274 cd.aux_sym_4937 cd.ℓ) (hbase : Base cd.T S) (𝔉 : Set (Fin M.K → ℂ))
    (h_step_47793 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im) (h_step_46671 : ∀ᶠ m in aux_sym_10496, (x0 m).1 ∈ 𝔉) (P : Fin M.K → Prop)
    (h1 : ∀ j, ¬ P j → cd.κ' j = 0)
    (h2 : ∀ j, P j → (∀ᶠ m in aux_sym_10496, aux_sym_5128 cd.T m < ((x0 m).1 j).im) ∧
      aux_sym_7508 S (fun m y => aux_sym_5128 cd.T m < (cd.zeta x0 m y j).im))
    (φ : (Fin M.K → ℂ) → ℂ) (hφ : ∀ q ∈ closure (aux_sym_8398 '' 𝔉), AnalyticAt ℂ φ q) :
    complexDef_440 cd.T S (fun m y => φ (aux_sym_8398 (cd.zeta x0 m y))) := by
  obtain ⟨qs, hqs⟩ : ∃ qs, Tendsto (fun m => aux_sym_8398 (x0 m).1) aux_sym_10496 (𝓝 qs) := by
    have aux_sym_398 : ∀ᶠ m in aux_sym_10496, aux_sym_8398 (x0 m).1 ∈ Metric.closedBall (0 : Fin M.K → ℂ) 1 := by
      filter_upwards [h_step_46671] with m hm
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      show ‖aux_sym_2758 ((x0 m).1 j)‖ ≤ 1
      rw [norm_eq_lem_101, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le (h_step_47793 _ hm j)
      linarith
    obtain ⟨qs, -, hlim⟩ := (isCompact_closedBall (0 : Fin M.K → ℂ) 1).ultrafilter_le_nhds
      (Ultrafilter.map (fun m => aux_sym_8398 (x0 m).1) (hyperfilter ℕ))
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr aux_sym_398))
    rw [Ultrafilter.coe_map] at hlim
    exact ⟨qs, hlim⟩
  have hqc : qs ∈ closure (aux_sym_8398 '' 𝔉) :=
    mem_closure_of_tendsto hqs (h_step_46671.mono fun m hm => ⟨_, hm, rfl⟩)
  refine of_linear_map_complex_lem_13 h_step_23329 hbase (cd.complexDef_311 x0) ((aux_sym_274 cd.κ).comp cd.aux_decl_220) cd.κ' φ qs (hφ qs hqc) P
    (fun j hj => ?_) (fun j hj => ⟨?_, (h2 j hj).2⟩)
  · have hk := h1 j hj
    refine ⟨hk, (tendsto_pi_nhds.1 hqs j).congr fun m => ?_⟩
    have := congrFun (h_step_31253 (x0 m).1) j
    rw [Pi.add_apply, aux_eq_lem_14665 cd.κ', hk] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    show aux_sym_2758 ((x0 m).1 j) = aux_sym_2758 (aux_sym_274 cd.κ (aux_sym_274 cd.μ (x0 m).1) j)
    rw [this]
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 hqs j) ?_
    have aux_sym_5417 : Tendsto (fun m => aux_sym_5128 cd.T m) aux_sym_10496 atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp h_step_23329.1)
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp aux_sym_5417)
    filter_upwards [(h2 j hj).1] with m h3
    show ‖aux_sym_2758 ((x0 m).1 j)‖ ≤ Real.exp (-aux_sym_5128 cd.T m)
    rw [norm_eq_lem_101, Real.exp_le_exp]
    nlinarith [aux_le_lem_2127 cd.T m, Real.pi_gt_three]

end AuxStruct245

theorem complex_eventually_le_lem_3 {K : ℕ} {T : ℕ → ℝ} (aux_sym_9572 : ∀ m, 1 ≤ T m) {S : AuxNs274 K 0} {c : ℝ}
    (aux_sym_8919 : aux_sym_7508 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c)) (μ : Fin K → ℚ) (hμ : μ ∈ aux_sym_2662.GL.Loc T S)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖∑ j, ((μ j : ℚ) : ℂ) * x.1 j - c0‖ ≤ C * T m ^ η := by
  have h_step_1213 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (aux_sym_9572 m) hη.le
  have hL : μ ∈ aux_sym_2662.GL.eventuallySumDef T S := hμ
  obtain ⟨C, hC⟩ := hL η hη
  refine ⟨(∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|, ?_⟩
  filter_upwards [hC, aux_sym_8919] with m hc hr
  obtain ⟨c0, hc0⟩ := hc
  refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
  set w : ℂ := ∑ j, ((μ j : ℚ) : ℂ) * x.1 j with hw
  have aux_sym_8919 : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re := by
    simp [hw, Complex.re_sum, Complex.mul_re]
  have aux_sym_6739 : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).im - c0 := by
    simp [hw, Complex.im_sum, Complex.mul_im]
  have h1 : |∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hr x hx j).trans (le_abs_self c)) (abs_nonneg _)
  have h2 := hc0 x hx
  have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [h_step_1213 m])
  calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
        |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C| * T m ^ η := by
        rw [aux_sym_8919, aux_sym_6739]
        exact add_le_add h1 (h2.trans h3)
    _ ≤ ((∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|) * T m ^ η := by
        have := h_step_1213 m
        have hB : 0 ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith

theorem aux_lt_lem_1245 {K : ℕ} {T : ℕ → ℝ} (hT : aux_sym_2662.GL.aux_sym_4230 T) {S : AuxNs274 K 0} (aux_sym_9862 : aux_sym_6058 T S)
    (hMax : aux_sym_2662.GL.auxDef_7164 T S) (aux_sym_6739 : aux_sym_7508 S (fun _ x => ∀ j, 0 ≤ (x.1 j).im)) :
    ∃ S' : AuxNs274 K 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ ∀ j : Fin K,
      (Pi.single j (1 : ℚ) : Fin K → ℚ) ∉ aux_sym_2662.GL.Loc T S →
        aux_sym_7508 S' (fun m x => aux_sym_5128 T m < (x.1 j).im) := by
  classical
  let aux_sym_5058 : ℕ → X K 0 → Fin K → Bool := fun m x j => decide (aux_sym_5128 T m < (x.1 j).im)
  obtain ⟨P, S', hs, hb, hsF⟩ := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_7374 (X K 0) T hT.1 S (Fin K → Bool)
    (fun P m => (S m).filter (fun x => aux_sym_5058 m x = P)) aux_sym_9862
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, aux_sym_5058 m x = P := fun m x hx => (Finset.mem_filter.mp (hsF m hx)).2
  refine ⟨S', hs, hb, fun j hj => ?_⟩
  have hP : P j = true := by
    by_contra h2
    apply hj
    rw [← hMax S' hs hb]
    show _ ∈ aux_sym_2662.GL.eventuallySumDef T S'
    intro η hη
    refine ⟨4 / η ^ 2, ?_⟩
    filter_upwards [aux_sym_6739] with m hm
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
    have h3 : (y.1 j).im ≤ aux_sym_5128 T m := by simpa [aux_sym_5058] using h2
    rw [hsum, sub_zero, abs_of_nonneg (hm y (hs m hy) j)]
    exact h3.trans (log_le_lem_650 η hη (T m) (hT.2 m))
  refine Filter.Eventually.of_forall fun m x hx => ?_
  rw [← hpat m x hx] at hP
  simpa [aux_sym_5058] using hP

def auxDef_104 {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : AuxNs274 K 0) (aux_sym_8586 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)
    (Q : Prop) : Prop :=
  ∀ (s' ℓ : ℕ) (μ : Fin s' → Fin K → ℚ) (μ' : Fin ℓ → Fin K → ℚ) (κ : Fin K → Fin s' → ℚ)
    (κ' : Fin K → Fin ℓ → ℚ), (∀ z, aux_sym_274 κ (aux_sym_274 μ z) + aux_sym_274 κ' (aux_sym_274 μ' z) = z) →
    (∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ c0, ∀ x ∈ S m, ‖aux_sym_274 μ x.1 - c0‖ ≤ C * T m) →
    ∃ (r : ℕ) (B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)),
      r ≤ ℓ ∧ (∀ᶠ m in aux_sym_10496, ∃ c0, ∀ x ∈ S m, ‖B m (aux_sym_274 μ' x.1) - c0‖ ≤ 1) ∧
      (∀ᶠ m in aux_sym_10496, ∀ d ζ E, AuxNs297 (aux_sym_8586 m) d ζ → AuxNs297 (aux_sym_8586 m) d (ζ + aux_sym_274 κ' (E - ρ m (B m E)))) ∧
      (Q → r = ℓ → ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∀ E, ‖E‖ ≤ T m ^ C * ‖B m E‖)

theorem aux_le_lem_8305 (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (h_step_23329 : aux_sym_2662.GL.aux_sym_4230 T)
    (aux_sym_9862 : aux_sym_6058 T S) (hMax : aux_sym_2662.GL.auxDef_7164 T S) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (F : α → (Fin M.K → ℂ) → ℂ) (a : ℕ → β → α → ℂ) (𝔉 : Set (Fin M.K → ℂ)) (c : ℝ)
    (aux_sym_8586 : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ) (aux_sym_4526 : ℕ)
    (h_step_47793 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (aux_sym_8398 '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q)
    (h_step_51560 : ∀ m l, (aux_sym_8586 m l).totalDegree ≤ aux_sym_4526)
    (h_step_24145 : ∀ m d ζ, M.aux_sym_3505 m d ζ ↔ AuxNs2290 F (a m) ζ ∧ AuxNs297 (aux_sym_8586 m) d ζ)
    (hS : aux_sym_7508 S (fun m x => x.1 ∈ 𝔉 ∧ M.aux_sym_3505 m (aux_sym_6010 (g m x)) x.1 ∧ ∀ e, |((g m x e : ℤ) : ℝ)| ≤ T m))
    (Q : Prop) (h_step_54397 : auxDef_104 T S aux_sym_8586 Q)
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ) (aux_sym_8921 : ∀ e m, (Pm e m).totalDegree ≤ δ)
    (h_step_1237 : ∀ e, aux_sym_7508 S (fun m x => MvPolynomial.eval (aux_sym_6010 (g m x)) (Pm e m) = 0)) :
    ∃ (S' : AuxNs274 M.K 0) (aux_sym_2504 : AuxNs223 M), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧
      D.MvpolyFinrankSubmoduleStruct aux_sym_2504 T S' g (aux_sym_2662.GL.Loc T S) Pm ∧
      (Q → aux_sym_2504.aux_sym_4054 = aux_sym_2504.ℓ → ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∀ x x' : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ,
        ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖aux_sym_2504.h m x - aux_sym_2504.h m x'‖)) := by
  classical
  obtain ⟨s', ℓ, μ, μ', κ, κ', aux_sym_8119, hli, aux_sym_2720, h_step_46572, h_step_29808, hcomp, h_step_20685⟩ :=
    aux_sym_2662.GL.MatrixDetNs22.aux_lem_18592 M.K (aux_sym_2662.GL.Loc T S)
  have aux_sym_9572 : ∀ m, 1 ≤ T m := h_step_23329.2
  have h_step_23726 : Tendsto T aux_sym_10496 atTop := h_step_23329.1
  have hμ : ∀ i, μ i ∈ aux_sym_2662.GL.Loc T S := fun i => aux_sym_2720 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_step_31253 : ∀ z, aux_sym_274 κ (aux_sym_274 μ z) + aux_sym_274 κ' (aux_sym_274 μ' z) = z := fun z =>
    funext fun j => complex_sum_lem_11 μ μ' κ κ' h_step_46572 z j
  have hinj : ∀ u E u' E', aux_sym_274 κ u + aux_sym_274 κ' E = aux_sym_274 κ u' + aux_sym_274 κ' E' → u = u' ∧ E = E' := by
    intro u E u' E' h
    have := @h_step_20685 0 (u, E) (u', E') (by
      funext j
      have := congrFun h j
      simpa [aux_eq_lem_14665] using this)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have h_step_35907 : ∀ u E, aux_sym_274 μ' (aux_sym_274 κ u + aux_sym_274 κ' E) = E := fun u E => (hinj _ _ _ _ (h_step_31253 _)).2
  have aux_sym_8919 : aux_sym_7508 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c) :=
    aux_lem_8854 hS fun m x h j => (h_step_47793 _ h.1 j).2
  obtain ⟨r, B, ρ, hr, h_step_16121, hinv, hQ⟩ := h_step_54397 s' ℓ μ μ' κ κ' h_step_31253 (by
    choose C hC using fun i => complex_eventually_le_lem_3 aux_sym_9572 aux_sym_8919 (μ i) (hμ i) 1 one_pos
    refine ⟨∑ i, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.2 hC] with m hm
    choose c0 hc0 using hm
    have aux_sym_4786 : 0 ≤ T m := by linarith [aux_sym_9572 m]
    refine ⟨c0, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    refine (hc0 i x hx).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) aux_sym_4786)
  obtain ⟨S1, hs1, hb1, h_step_48459⟩ := aux_lt_lem_1245 h_step_23329 aux_sym_9862 hMax (aux_lem_8854 hS fun m x h j => (h_step_47793 _ h.1 j).1)
  let cd : AuxStruct245 M β L := ⟨T, g, fun m k ζ => ∑ i, a m k i * F i (aux_sym_8398 ζ), aux_sym_8586, s', ℓ, r, μ, μ', κ, κ', B, ρ, Pm⟩
  obtain ⟨S', x0, η', h_step_14298, h_step_29876, aux_sym_600, hx0, hcb⟩ := aux_sym_2662.GL.MatrixDetNs22.aux_lem_3495
    aux_sym_2662.F.LinearMapComplexNs6.aux_lem_7374 aux_sym_2662.F.LinearMapComplexNs6.aux_lem_29290 (X M.K 0) T h_step_23329 S1 cd.aux_sym_4937
    (fun q => cd.aux_sym_4184 (cd.aux_sym_10903.symm q)) (by
      intro q η hη
      have h_step_1213 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (aux_sym_9572 m) hη.le
      generalize cd.aux_sym_10903.symm q = p
      rcases p with e | i | l
      · refine ⟨1, ?_⟩
        filter_upwards [hS] with m hm
        refine ⟨0, fun x hx => ?_⟩
        have hb := (hm x (hs1 m hx)).2.2 e
        have h_step_18917 : 0 < T m := by linarith [aux_sym_9572 m]
        show ‖((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ) - 0‖ ≤ _
        rw [sub_zero, one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h_step_18917]
        exact ((div_le_one h_step_18917).2 hb).trans (h_step_1213 m)
      · obtain ⟨C, hC⟩ := complex_eventually_le_lem_3 aux_sym_9572 aux_sym_8919 (μ i) (hμ i) η hη
        exact ⟨C, hC.mono fun m ⟨c0, h⟩ => ⟨c0, fun x hx => h x (hs1 m hx)⟩⟩
      · refine ⟨1, h_step_16121.mono fun m ⟨c0, h⟩ => ⟨c0 l, fun x hx => ?_⟩⟩
        rw [one_mul]
        exact ((norm_le_pi_norm (B m (aux_sym_274 μ' x.1) - c0) l).trans (h x (hs1 m hx))).trans (h_step_1213 m))
    hb1
  have hsub : AuxNs3941 S' S := fun m => (h_step_14298 m).trans (hs1 m)
  have hS' := aux_lem_25635 hS hsub
  have h_step_32726 : ∀ {m : ℕ} {y : X cd.aux_sym_4937 cd.ℓ}, y ∈ (cd.aux_sym_2504 x0).aux_sym_8053 S' m ↔ ∃ x ∈ S' m, cd.aux_sym_240 x0 m x = y :=
    fun {m y} => aux_sym_2662.AuxNs667.SchemeMvpolyNs2.aux_iff_lem_1061 (aux_sym_2504 := cd.aux_sym_2504 x0)
  have h_step_49545 : ∀ {P : ℕ → X cd.aux_sym_4937 cd.ℓ → Prop}, aux_sym_7508 S' (fun m x => P m (cd.aux_sym_240 x0 m x)) →
      aux_sym_7508 ((cd.aux_sym_2504 x0).aux_sym_8053 S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := h_step_32726.1 hy
    exact hm x hx
  have hbase : Base T ((cd.aux_sym_2504 x0).aux_sym_8053 S') := by
    refine ⟨η', aux_sym_600, h_step_49545 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [aux_sym_9572 m]) _)).2
      fun q => hm q x hx
  have h_step_46671 : ∀ᶠ m in aux_sym_10496, (x0 m).1 ∈ 𝔉 := by
    filter_upwards [hx0, hS'] with m h1 h2 using (h2 _ h1).1
  have aux_sym_624 : ∀ G, complexDef_440 T ((cd.aux_sym_2504 x0).aux_sym_8053 S') (cd.aux_sym_6904 x0 G) := by
    rintro (e | k | l)
    · exact mvpoly_eval_of_complex_lem_13 aux_lem_24073 aux_lem_22050 aux_lem_27964 aux_lem_14090 h_step_23726 _ (cd.of_tendsto_filter_lem_7 x0 h_step_23726 _) (Pm e) δ
        (aux_sym_8921 e)
    · refine sum_mem_of_complex_tendsto_lem aux_lem_24073 aux_lem_27964 aux_lem_14090 h_step_23726 Finset.univ
        (fun i m y => a m k i * F i (aux_sym_8398 (cd.zeta x0 m y)))
        fun i _ => of_complex_tendsto_lem aux_lem_27964 h_step_23726 (fun m => a m k i) ?_
      refine cd.of_complex_analytic_lem_17 x0 h_step_23329 h_step_31253 _ hbase 𝔉 (fun ζ h j => (h_step_47793 ζ h j).1) h_step_46671
        (fun j => (Pi.single j (1 : ℚ) : Fin M.K → ℚ) ∉ aux_sym_2662.GL.Loc T S)
        (fun j hj => (h_step_29808 j).1 (not_not.1 hj)) (fun j hj => ⟨?_, h_step_49545 ?_⟩) (F i)
        (fun q hq => hF q hq i)
      · filter_upwards [hx0, h_step_48459 j hj] with m h1 h2 using h2 _ (h_step_14298 m h1)
      · filter_upwards [h_step_48459 j hj] with m hm x hx
        rw [cd.aux_eq_lem_9331 x0 h_step_31253]
        exact hm x (h_step_14298 m hx)
    · exact cd.of_mvpoly_tendsto_lem x0 h_step_23726 _ aux_sym_4526 h_step_51560 l
  have aux_sym_10777 : ∀ G, aux_sym_7508 S' (fun m x => cd.aux_sym_6904 x0 G m (cd.aux_sym_240 x0 m x) = 0) := by
    intro G
    filter_upwards [hS', Filter.eventually_all.2 h_step_1237, hinv] with m h1 h2 h3 x hx
    have h4 := (h_step_24145 _ _ _).1 (h1 x hx).2.1
    rcases G with e | i | l
    · show MvPolynomial.eval (cd.complexDef_185 x0 m _) _ = 0
      rw [cd.aux_eq_lem_11658 x0 aux_sym_9572]
      exact h2 e x (hsub m hx)
    · show cd.G m i (cd.zeta x0 m _) = 0
      rw [cd.aux_eq_lem_9331 x0 h_step_31253]
      exact h4.1 i
    · show MvPolynomial.eval (Sum.elim (cd.complexDef_185 x0 m _) (cd.complexDef_25 x0 m _)) (aux_sym_8586 m l) = 0
      obtain ⟨E, e2⟩ := cd.aux_eq_lem_12935 x0 h_step_31253 m x
      rw [cd.aux_eq_lem_11658 x0 aux_sym_9572, e2]
      exact h3 _ _ _ h4.2 l
  have hfG : ∀ {m : ℕ} {y : X cd.aux_sym_4937 cd.ℓ}, (∀ i, (cd.aux_sym_2504 x0).f i m y = 0) →
      ∀ G, cd.aux_sym_6904 x0 G m y = 0 := by
    intro m y hf G
    have := hf (Fintype.equivFin (M.ι ⊕ β ⊕ L) G)
    simpa [AuxStruct245.aux_sym_2504] using this
  refine ⟨S', cd.aux_sym_2504 x0, hsub, h_step_29876, ?_, ?_⟩
  · exact {
      inj := fun m x _ x' _ h => by
        have h' : cd.aux_sym_240 x0 m x = cd.aux_sym_240 x0 m x' := h
        have h1 : x.1 = x'.1 := by
          rw [← cd.aux_eq_lem_9331 x0 h_step_31253 m x, ← cd.aux_eq_lem_9331 x0 h_step_31253 m x', h']
        exact Prod.ext h1 (Subsingleton.elim _ _)
      base := hbase
      fld_811 := fun q => aux_sym_624 _
      fld_662 := fun q => h_step_49545 (aux_sym_10777 _)
      mvpoly_eval_fld_2 := fun e => ⟨Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e), fun m x => by
        show cd.aux_sym_6904 x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm
          (Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      fld_887 := fun m x _ => cd.aux_eq_lem_11658 x0 aux_sym_9572 m x
      fld_2360 := fun m x _ => cd.aux_eq_lem_9331 x0 h_step_31253 m x
      fld_936 := fun e e' h => Sum.inl_injective (cd.aux_sym_10903.injective h)
      fld_787 := fun m x e => rfl
      linear_map_complex_fld := cd.aux_sym_3151 x0 h_step_23726
      aux_sym_7816 := fun m x => cd.aux_lem_613 x0 h_step_35907 m x
      aux_sym_9886 := by
        show ℓ + Module.finrank ℚ (aux_sym_2662.GL.Loc T S) = M.K
        rw [← aux_sym_2720, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      sum_fld_8 := fun h_step_15108 hκ hm => hκ (hcomp h_step_15108 hm)
      fld_2504 := hr
      eventually_fld_2 := Filter.Eventually.of_forall fun m y hy y' hy' => by
        obtain ⟨x, -, rfl⟩ := h_step_32726.1 hy
        obtain ⟨x', -, rfl⟩ := h_step_32726.1 hy'
        exact (cd.aux_eq_lem_991 x0 m x).trans (cd.aux_eq_lem_991 x0 m x').symm
      encode := by
        filter_upwards [hinv] with m h3 aux_sym_3129 hy0
        obtain ⟨x, -, rfl⟩ := h_step_32726.1 hy0
        refine Filter.Eventually.of_forall fun y hf hh => ?_
        have hh' : cd.aux_sym_8385 m y = cd.aux_sym_284 x0 m := hh.trans (cd.aux_eq_lem_991 x0 m x)
        refine (h_step_24145 _ _ _).2 ⟨fun i => hfG hf (Sum.inr (Sum.inl i)), ?_⟩
        show AuxNs297 (aux_sym_8586 m) (cd.complexDef_185 x0 m y) (cd.zeta x0 m y)
        rw [cd.aux_eq_lem_8670 x0 m y hh']
        exact h3 _ _ _ fun l => hfG hf (Sum.inr (Sum.inr l))
      aux_sym_2534 := Filter.Eventually.of_forall fun m y₀ _ =>
        Filter.Eventually.of_forall fun y _ hh hg hz => cd.aux_sym_2534 x0 aux_sym_9572 hinj m y y₀ hh hg hz }
  · intro hq hl
    obtain ⟨C, hC⟩ := hQ hq hl
    refine ⟨C, hC.mono fun m hm y y' => (hm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (cd.hb m y y') (Real.rpow_nonneg (by linarith [aux_sym_9572 m]) _)

end

end aux_sym_9078.AuxNs20.AuxStruct153
