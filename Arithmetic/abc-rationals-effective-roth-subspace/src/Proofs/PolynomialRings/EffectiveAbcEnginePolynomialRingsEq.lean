import Proofs.PolynomialRings.PolynomialRingsNs1642PolynomialRingsStruct158Part2

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170 Arithmetic2.EffectiveAbcEngine.PolynomialRingsNs1642
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 MatrixLinearNs1280 InjSurjStruct)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 matrixLinearDef_1512 wittSubspaceDef_564)

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine

section CoreArithmeticNs2216
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : ConvexMeasureBlocksNs2 p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem polynomial_rings_eq_lem_5906 {V : Type} [AddCommGroup V] (wt : ConvexMeasureNs106 dep → V) (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem polynomial_rings_eq_lem_1056 {V : Type} [AddCommGroup V] (wt : ConvexMeasureNs106 dep → V)
    (S : Finset (ConvexMeasureNs106 dep)) (t : ConvexMeasureNs106 dep → ℕ) :
    sumDef_222 (fun β => -wt β) S t = -sumDef_222 wt S t := by
  simp [sumDef_222]

omit [Fact p.Prime] [Fintype ι] in
private theorem polynomial_rings_eq_lem_1388 (a : CombinatoricsGraphNs4 dep) (l : ι) :
    Finsupp.weight (IsSuppLePred2 p) a l = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, IsSuppLePred2, matrixLinearDef_1512, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem sum_mem_lem_106 (t : ConvexMeasureNs106 dep → ℕ) (l : ι) :
    sumDef_222 (IsSuppLePred2 p) ∅ t l = ∑ β ∈ InjSurjStruct dep {l}, convexMeasureDef_572 p t β := by
  simp only [sumDef_222, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, IsSuppLePred2, InjSurjStruct,
    Finset.sum_filter, convexMeasureDef_572, wittSubspaceDef_564]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem polynomial_rings_eq_of_supp_lem_10 {β : ConvexMeasureNs106 dep} {s : CombinatoricsGraphNs4 dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (IsSuppLePred2 p) s = IsSuppLePred2 p β := by
  funext l
  rw [polynomial_rings_eq_lem_1388]
  have hb := (Z.supp_mem_fld β s hs).2
  simp only [matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [IsSuppLePred2, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.supp_mem_fld β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem prime_le_lem_108 (β : ConvexMeasureNs106 dep) : 0 ≤ IsSuppLePred2 p β := fun l =>
  div_nonneg (by unfold wittSubspaceDef_564; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem prime_le_lem_96 (a : CombinatoricsGraphNs4 dep) : 0 ≤ Finsupp.weight (IsSuppLePred2 p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (prime_le_lem_108 β) _

omit [Fact p.Prime] in
private theorem polynomial_rings_le_lem_1740 (S : Finset (ConvexMeasureNs106 dep)) (t : ConvexMeasureNs106 dep → ℕ) :
    0 ≤ sumDef_222 (IsSuppLePred2 p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (prime_le_lem_108 β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem coeff_sum_ne_zero_lem_2 (a : CombinatoricsGraphNs4 dep) (l : ι) : matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a ≤ matrixLinearDef_1512 p 1 a := by
  simp only [matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold wittSubspaceDef_564; split_ifs <;> simp

private theorem sum_mem_of_coeff_lem_4 (a : CombinatoricsGraphNs4 dep) (t : ConvexMeasureNs106 dep → ℕ)
    (coeff_ne_zero_of_val_lem : (polynomialRingsDef_258 Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a = ∑ β ∈ InjSurjStruct dep {l}, convexMeasureDef_572 p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (polynomialRingsDef_258 Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    exact coeff_ne_zero_of_val_lem (matrix_linear_eq_zero_lem_910 Z.G fun t' => not_not.1 fun h' => core_arithmetic_eq_lem_7230 ⟨t', h'⟩)
  have h₁ := polynomial_rings_prop_of_supp_lem_14 Z h (IsSuppLePred2 p)
    (fun β s hs => (polynomial_rings_eq_of_supp_lem_10 Z hs).ge) a t t' ht'
  have h₂ := polynomial_rings_prop_of_supp_lem_14 Z h (fun β => -IsSuppLePred2 p β)
    (fun β s hs => by rw [polynomial_rings_eq_lem_5906, polynomial_rings_eq_of_supp_lem_10 Z hs]) a t t' ht'
  rw [matrix_linear_eq_zero_lem_1154, add_zero, add_zero] at h₁ h₂
  rw [polynomial_rings_eq_lem_1056, polynomial_rings_eq_lem_5906, neg_le_neg_iff] at h₂
  rw [← polynomial_rings_eq_lem_1388, ← sum_mem_lem_106]
  exact congrFun (le_antisymm h₂ h₁) l

private theorem mvpoly_poly_coeff_eq_zero_lem_28 (β : ConvexMeasureNs106 dep) (a : CombinatoricsGraphNs4 dep) (ha : matrixLinearDef_1512 p 1 a ≤ h) :
    (polynomialRingsDef_258 Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (polynomialRingsDef_258 Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (polynomial_rings_le_lem_1498 β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ polynomial_rings_mem_lem_556
  have h_mvpoly_poly_le_hyp_2 : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ polynomial_rings_le_lem_1266
  have h_step_hyp_410 := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at h_step_hyp_410
  have hdisj := List.disjoint_of_nodup_append h_step_hyp_410.2
  have hl₂ : l₂.Nodup := h_step_hyp_410.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at h_mvpoly_poly_le_hyp_2
  have h_le_hyp_6082 : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => h_mvpoly_poly_le_hyp_2.2.2 j hj β (by simp)
  set T := polynomialRingsDef_1226 p h β
  set F := sumDef_156 Z h
  have hcomm : Commute (linear_recurrence_eq_of_computable_lem_4 Z F l₁) (polynomialRingsDef_706 Z (Z.ϱ (MvPolynomial.X β))) :=
    polynomial_rings_prop_lem_52 Z _ _ l₁ fun j hj =>
      mvpoly_poly_prop_lem_256 Z h (fun e => h_step_hyp_410.1.1 (e ▸ hj)) (h_le_hyp_6082 j hj)
  have h_eq_hyp_1326 : polynomialRingsDef_258 Z h * polynomialRingsDef_706 Z (Z.ϱ (MvPolynomial.X β)) =
      polynomialRingsDef_902 Z β * polynomialRingsDef_258 Z h - linear_recurrence_eq_of_computable_lem_4 Z F l₂ *
        ((polynomialRingsDef_902 Z β - polynomialRingsDef_706 Z (suppSumDef_6 Z β)) ^ (T + 1) *
          (polynomialRingsDef_706 Z (slice Z β T) * linear_recurrence_eq_of_computable_lem_4 Z F l₁)) := by
    have mvpoly_poly_tot_deg_le_lem_206 : polynomialRingsDef_258 Z h = linear_recurrence_eq_of_computable_lem_4 Z F l₂ * F β * linear_recurrence_eq_of_computable_lem_4 Z F l₁ := by
      rw [polynomialRingsDef_258, hL, polynomial_rings_eq_lem_4118]; rfl
    rw [mvpoly_poly_tot_deg_le_lem_206, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (linear_recurrence_eq_of_computable_lem_4 Z F l₂), mvpoly_poly_eq_lem_1612,
      mul_sub, sub_mul, ← mul_assoc (linear_recurrence_eq_of_computable_lem_4 Z F l₂) (polynomialRingsDef_902 Z β),
      ← (mvpoly_poly_ne_lem_12 Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (linear_recurrence_eq_of_computable_lem_4 Z F l₂ * ((polynomialRingsDef_902 Z β - polynomialRingsDef_706 Z (suppSumDef_6 Z β)) ^ (T + 1) *
      (polynomialRingsDef_706 Z (slice Z β T) * linear_recurrence_eq_of_computable_lem_4 Z F l₁))).coeff a = 0 := by
    refine matrix_linear_eq_zero_lem_62 Z.G fun t t' => not_not.1 fun coeff_ne_zero_of_val_lem => ?_
    set S' := insert β l₁.toFinset
    have h_le_hyp_7022 : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => h_le_hyp_6082 γ (by simpa using hγ)
    have hd := fun s hs => supp_mem_lem Z h_le_hyp_7022 (β := β) (s := s) hs
    have hA := (polynomial_rings_prop_lem_720 Z (IsSuppLePred2 p) β S').core_arithmetic_prop_lem_12
      (polynomial_rings_prop_of_supp_lem_12 Z (IsSuppLePred2 p) hd fun s hs => (polynomial_rings_eq_of_supp_lem_10 Z hs).ge)
    have hG := matrix_linear_eq_lem_10728 (G := Z.G) (prime_le_lem_96 (p := p))
      (polynomial_rings_le_lem_1740 (p := p) S') (polynomialRingsDef_706 Z (slice Z β T) * linear_recurrence_eq_of_computable_lem_4 Z F l₁)
    have hL₂ := polynomial_rings_le_lem_872 Z (IsSuppLePred2 p) F
      (fun γ _ hγ hS => polynomial_rings_prop_of_supp_lem_10 Z h _ (fun s hs => (polynomial_rings_eq_of_supp_lem_10 Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [h_step_hyp_410.1.2 hγ, hdisj (by simpa using hmem) hγ])
      h_mvpoly_poly_le_hyp_2.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [h_mvpoly_poly_le_hyp_2.2.1.1 b hb, h_mvpoly_poly_le_hyp_2.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' coeff_ne_zero_of_val_lem
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := polynomial_rings_le_lem_1498 γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, matrix_linear_eq_zero_lem_1154] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, polynomial_rings_eq_lem_1388, IsSuppLePred2] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have zmodDef_48 : ((T + 1) • (wittSubspaceDef_564 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, polynomialRingsDef_1226, wittSubspaceDef_564, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [zmodDef_48] at hl
    have := (coeff_sum_ne_zero_lem_2 a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) h_eq_hyp_1326
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [polynomial_rings_eq_lem_1368, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, polynomialRingsDef_902]
  split_ifs with h_step_hyp_41164
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [h_step_hyp_41164] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h_step_hyp_41164)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
private theorem polynomial_rings_le_of_supp_lem_2 {β : ConvexMeasureNs106 dep} {s : CombinatoricsGraphNs4 dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : ConvexMeasureNs106 dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : matrixLinearDef_1512 p 1 s ≤
      Finsupp.weight (fun _ : ConvexMeasureNs106 dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (polynomial_rings_lt_of_supp_lem_2 Z hs hγ))
  rw [(Z.supp_mem_fld β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem sum_eq_lem_2146 (t : ConvexMeasureNs106 dep → ℕ) :
    sumDef_222 (fun _ : ConvexMeasureNs106 dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [sumDef_222]

private theorem polynomial_rings_eq_lem_2802 :
    MatrixLinearGradingNs2 Z.G (fun _ : ConvexMeasureNs106 dep => (1 : ℝ)) (sumDef_222 (fun _ => (1 : ℝ)) ∅)
      (sumDef_222 (fun _ => (1 : ℝ)) Finset.univ)
      (polynomialRingsDef_258 Z h - linear_recurrence_eq_of_computable_lem_4 Z (mvpolyPolyAbsDef_36 Z h) (disjointDef dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : ConvexMeasureNs106 dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (polynomial_rings_le_of_supp_lem_2 Z hs)
  have := polynomial_rings_prop_lem_1924 Z (fun _ => (1 : ℝ)) (sumDef_156 Z h) (mvpolyPolyAbsDef_36 Z h)
    (fun β _ hβ hS => polynomial_rings_prop_of_supp_lem_10 Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => polynomial_rings_prop_lem_1968 Z h _ β hβ)
    (fun β _ hβ hS => polynomial_rings_prop_of_supp_lem_4 Z h _ zero_le_one
      (fun s hs => polynomial_rings_le_of_supp_lem_2 Z hs) hβ hS)
    (disjointDef dep) ∅ polynomial_rings_mem_lem_556 (by simp) polynomial_rings_le_lem_1266 (by simp)
  rwa [Finset.empty_union, polynomial_rings_eq_lem_1058] at this

omit [DecidableEq ι] in
private theorem polynomial_rings_eq_lem_7370 (u : ConvexMeasureNs106 dep → ℕ) :
    prodDef_62 (disjointDef dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [prodDef_62, ← List.sum_toFinset _ polynomial_rings_mem_lem_556, polynomial_rings_eq_lem_1058,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem coeff_eq_of_sum_lem_26 {a u : ConvexMeasureNs106 dep → ℕ} (hu : ∀ β, u β ≤ polynomialRingsDef_1226 p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (polynomialRingsDef_258 Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then polynomialRingsDef_652 Z (disjointDef dep) (fun β => polynomialRingsDef_1226 p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (polynomialRingsDef_258 Z h - linear_recurrence_eq_of_computable_lem_4 Z (mvpolyPolyAbsDef_36 Z h) (disjointDef dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine matrix_linear_eq_zero_lem_910 Z.G fun t' => not_not.1 fun coeff_ne_zero_of_val_lem => ?_
    have key := polynomial_rings_eq_lem_2802 Z h _ u t' coeff_ne_zero_of_val_lem
    rw [matrix_linear_eq_zero_lem_1154, add_zero, Finsupp.weight_eq_sum, sum_eq_lem_2146] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (linear_recurrence_eq_of_computable_lem_4 Z (mvpolyPolyAbsDef_36 Z h) (disjointDef dep)) (polynomialRingsDef_258 Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← polynomial_rings_eq_lem_1368,
    polynomial_rings_le_lem_972 Z h u _ polynomial_rings_mem_lem_556, ite_eq_left (fun β _ => hu β),
    polynomial_rings_eq_lem_1368, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, polynomial_rings_eq_lem_7370]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem polynomial_rings_eq_lem_6998 :
    Z.kernel h = Sub.IsMatrixLinearIffPred130 (polynomialRingsDef_652 Z (disjointDef dep) (polynomialRingsDef_1226 p h)) ⊥ := by
  rw [polynomial_rings_eq_lem_3678 Z polynomial_rings_eq_lem_1176]; rfl

private theorem polynomial_rings_eq_lem_3494 : Z.G.MatrixLinearNs130 (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := polynomial_rings_exists_lem_400 Z (disjointDef dep) (polynomialRingsDef_1226 p h)
  rw [polynomial_rings_eq_lem_6998]
  exact Z.G.convex_measure_eq_lem_4630 (φ := fun i => i + δ) hδ

omit [DecidableEq ι] [Fintype ι] in
private theorem polynomial_rings_le_lem_554 {t : ConvexMeasureNs106 dep → ℕ} (ht : ∀ β, convexMeasureDef_572 p t β ≤ h) (β : ConvexMeasureNs106 dep) :
    t β ≤ polynomialRingsDef_1226 p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [convexMeasureDef_572, div_le_iff₀ hk] at this
  rw [polynomialRingsDef_1226]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem coeff_sum_le_lem (F : Finset (ConvexMeasureNs106 dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ polynomialRingsDef_1226 p h β) → ∀ S : Z.N.Sub Unit, S ≤ Z.G.core_arithmetic_prop_lem_12 ↑F →
    (∀ t ∈ F, S.matrixLinearDef_58 ((polynomialRingsDef_258 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    matrixLinearDef_900 S ≤ ∑ t ∈ F, matrixLinearDef_900 (Z.kernel h ⊓ Z.G.core_arithmetic_prop_lem_12 {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.matrix_linear_eq_lem_134, le_bot_iff] at hS
    rw [hS, convex_measure_eq_zero_lem_754, Finset.sum_empty]
  intro a s ha artin_galois_exists_of_submodule_matrix_lem ih prod_prop_lem S hS h_step_hyp_14332
  set x := (polynomialRingsDef_258 Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have h_mem_hyp_2722 : Z.G.card_abs_prod_le_lem ↑(insert a s) = Z.G.π a + Z.G.card_abs_prod_le_lem ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.matrix_linear_lt_of_disjoint_lem (by simpa using ha), Z.G.supp_eq_lem_60]
  have hxs : x * Z.G.card_abs_prod_le_lem ↑s = 0 := by
    rw [supp_abs_sum_mem_lem, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [coeff_eq_of_sum_lem_26 Z h (prod_prop_lem u (Finset.mem_insert_of_mem hu)) (artin_galois_exists_of_submodule_matrix_lem u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      polynomialRingsDef_652 Z (disjointDef dep) (fun β => polynomialRingsDef_1226 p h β - a β) * Z.G.π a := by
    rw [coeff_eq_of_sum_lem_26 Z h (prod_prop_lem a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : polynomialRingsDef_652 Z (disjointDef dep) (polynomialRingsDef_1226 p h) = polynomialRingsDef_652 Z (disjointDef dep) a *
      polynomialRingsDef_652 Z (disjointDef dep) (fun β => polynomialRingsDef_1226 p h β - a β) := by
    rw [← polynomial_rings_eq_lem_4106]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (prod_prop_lem a (Finset.mem_insert_self a s) β)]
  have complex_analytic_eq_lem_858 : polynomialRingsDef_652 Z (disjointDef dep) (polynomialRingsDef_1226 p h) * Z.G.π a =
      polynomialRingsDef_652 Z (disjointDef dep) a * (x * Z.G.card_abs_prod_le_lem ↑(insert a s)) := by
    rw [h_mem_hyp_2722, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (Z.G.card_abs_prod_le_lem ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (matrix_linear_iff_lem_884 Z.G).1 (hS hy)
  have witt_subspace_eq_zero_lem_174 : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.matrixLinearDef_58 x).1 := ⟨y, hy, rfl⟩
    rw [h_step_hyp_14332 a (Finset.mem_insert_self a s), submodule_iff_lem_32] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, convex_measure_eq_lem_1664 (Z.G.π a) S]
  refine add_le_add (tendsto_mono_exists_lem_2.monotone (le_inf ?_ ?_))
    (ih (fun t ht => prod_prop_lem t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [polynomial_rings_eq_lem_6998, Sub.matrix_linear_iff_lem_148, submodule_iff_lem_32]
    funext i
    change (polynomialRingsDef_652 Z (disjointDef dep) (polynomialRingsDef_1226 p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← matrix_linear_eq_lem_3748, complex_analytic_eq_lem_858, matrix_linear_eq_lem_3748, matrix_linear_eq_lem_3748, hfix y hy i, witt_subspace_eq_zero_lem_174 y hy i, map_zero]
  · rw [MatrixLinearNs1280.core_arithmetic_prop_lem_12, Z.G.supp_eq_lem_60]
    exact (Sub.submodule_eq_lem_330 _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [matrix_linear_iff_lem_884]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (submodule_iff_lem_32.1 (Sub.matrix_linear_iff_lem_148.1 hyk)) i
    rw [h_mem_hyp_2722] at h₁
    change (Z.G.π a).1 (y i) + (Z.G.card_abs_prod_le_lem ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.submodule_eq_lem_330 _).monotone_l inf_le_left).trans
      (h_step_hyp_14332 t (Finset.mem_insert_of_mem ht)).le)

private theorem polynomial_rings_le_of_coeff_lem_8 (H : Set (ConvexMeasureNs106 dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, convexMeasureDef_572 p t β ≤ h) (hS : S ≤ Z.G.core_arithmetic_prop_lem_12 H)
    (h_step_hyp_14332 : ∀ t ∈ H, S.matrixLinearDef_58 ((polynomialRingsDef_258 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    matrixLinearDef_900 S ≤ matrixLinearDef_900 (Z.G.core_arithmetic_prop_lem_12 H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (polynomialRingsDef_1226 p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (ConvexMeasureNs106 dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (polynomial_rings_le_lem_554 h (hH t ht) β), ht⟩⟩
  have prod_prop_lem : ∀ t ∈ F, ∀ β, t β ≤ polynomialRingsDef_1226 p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS h_step_hyp_14332 ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (ConvexMeasureNs106 dep → ℕ))) = ↑F := by ext; simp
  calc matrixLinearDef_900 S ≤ ∑ t ∈ F, matrixLinearDef_900 (Z.kernel h ⊓ Z.G.core_arithmetic_prop_lem_12 {t}) := coeff_sum_le_lem Z h F prod_prop_lem S hS h_step_hyp_14332
    _ = matrixLinearDef_900 (Z.kernel h ⊓ Z.G.core_arithmetic_prop_lem_12 ↑F) := by
      rw [← hU, (polynomial_rings_eq_lem_3494 Z h).sum_mem_of_disjoint_lem_2 F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = matrixLinearDef_900 (Z.G.core_arithmetic_prop_lem_12 ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end CoreArithmeticNs2216

theorem polynomial_rings_eq_lem_2270 : IsPrimeEqPred28 := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (polynomialRingsDef_258 Z h).coeff
     degree := sum_mem_of_coeff_lem_4 Z h
     linear := mvpoly_poly_coeff_eq_zero_lem_28 Z h
     short := polynomial_rings_le_of_coeff_lem_8 Z h }⟩

end Arithmetic2.EffectiveAbcEngine
