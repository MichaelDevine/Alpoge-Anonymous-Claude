import Proofs.ArtinGalois.KCombinatoricsGraphNs618
import Proofs.ArtinGalois.EIffPred16
import Proofs.ArtinGalois.AArtinGaloisExistsPart2
import Proofs.MatrixLinear.UMatrixLinearNonempty

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LT.A.K
open Matrix PureShimura.L PureShimura.Lie Complex Module
open PureShimura.PolynomialRingsNs606 (CoreArithmeticNs2466 wt abs_exists_lem matrix_linear_prop_lem_2132 PolynomialRingsNs1070 matrix_linear_eq_lem_3254 WittSubspaceNs20 IsPrimeExistsPred16)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ}

section
variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K') {U V : CoreArithmeticNs2466 n K} {a h x y : IsPolynomialRingsEqPred490 n K}
def CombinatoricsGraphNs800 : IsPolynomialRingsEqPred490 n K →ₛₗ[τ.toRingHom] IsPolynomialRingsEqPred490 n K' :=
  ⟨⟨fun x => τ ∘ x, fun _ _ => funext fun _ => map_add τ _ _⟩, fun _ _ => funext fun _ => map_mul τ _ _⟩
theorem linear_recurrence_eq_lem_830 (x : IsPolynomialRingsEqPred490 n K) : CombinatoricsGraphNs800 τ.symm (CombinatoricsGraphNs800 τ x) = x := funext fun _ => τ.symm_apply_apply _
theorem surj_eq_lem_64 (x : IsPolynomialRingsEqPred490 n K') : CombinatoricsGraphNs800 τ (CombinatoricsGraphNs800 τ.symm x) = x := funext fun _ => τ.apply_symm_apply _
theorem surj_iff_lem_16 : Function.Surjective (CombinatoricsGraphNs800 (n := n) τ) := fun x => ⟨_, surj_eq_lem_64 τ x⟩
theorem linear_recurrence_iff_lem_62 : CombinatoricsGraphNs800 τ x = 0 ↔ x = 0 := ⟨fun e => by rw [← linear_recurrence_eq_lem_830 τ x, e, map_zero], fun e => by rw [e, map_zero]⟩
theorem linear_recurrence_eq_lem_882 (M : CoreArithmeticNs1920 n K) (x : IsPolynomialRingsEqPred490 n K) : CombinatoricsGraphNs800 τ (M *ᵥ x) = M.map τ *ᵥ CombinatoricsGraphNs800 τ x := funext fun i =>
  show τ ((M *ᵥ x) i) = (M.map τ *ᵥ τ ∘ x) i by simp [mulVec, dotProduct]
theorem matrix_eq_lem_112 (x : IsPolynomialRingsEqPred490 n K) : ad L K' (CombinatoricsGraphNs800 τ x) = (ad L K x).map τ := Matrix.ext fun i j =>
  show ad L K' (τ ∘ x) i j = _ by simp [ad, Matrix.sum_apply]
theorem linear_recurrence_eq_lem_452 (x y : IsPolynomialRingsEqPred490 n K) : ad L K' (CombinatoricsGraphNs800 τ x) *ᵥ CombinatoricsGraphNs800 τ y = CombinatoricsGraphNs800 τ (ad L K x *ᵥ y) := by rw [linear_recurrence_eq_lem_882, matrix_eq_lem_112]
theorem linear_recurrence_mem_lem_76 (x y : IsPolynomialRingsEqPred490 n K) : absSumDef_12 L (CombinatoricsGraphNs800 τ x) (CombinatoricsGraphNs800 τ y) = τ (absSumDef_12 L x y) :=
  show (τ ∘ x) ⬝ᵥ matrix_linear_mem_lem_2370 L K' *ᵥ (τ ∘ y) = τ (x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y) by simp [matrix_linear_mem_lem_2370, mulVec, dotProduct]
theorem submodule_mem_lem_310 (m : x ∈ abs_exists_lem L h) : CombinatoricsGraphNs800 τ x ∈ abs_exists_lem L (CombinatoricsGraphNs800 τ h) := Submodule.mem_comap.1 (linear_recurrence_le_lem_38 _ (fun i _ v e => Submodule.mem_comap.2
  (linear_recurrence_iff_lem_2.2 (submodule_mem_lem_198 (i := i) trivial (by rw [linear_recurrence_eq_lem_452, e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])))) (linear_recurrence_iff_lem_2.1 m))
theorem linear_recurrence_iff_lem_38 : CombinatoricsGraphNs800 τ x ∈ abs_exists_lem L (CombinatoricsGraphNs800 τ h) ↔ x ∈ abs_exists_lem L h := ⟨fun m => by simpa only [linear_recurrence_eq_lem_830] using submodule_mem_lem_310 τ.symm m, submodule_mem_lem_310 τ⟩
theorem CoreArithmeticNs1194.map (e : CoreArithmeticNs1194 L x y) : CoreArithmeticNs1194 L (CombinatoricsGraphNs800 τ x) (CombinatoricsGraphNs800 τ y) := fun m ρ k => by
  obtain ⟨φ, f⟩ : ∃ φ : IsPolynomialRingsEqPred490 n K →ₗ[K] CoreArithmeticNs1920 m K, ∀ v, φ v = τ.symm.toRingHom.mapMatrix (ρ (CombinatoricsGraphNs800 τ v)) :=
    ⟨⟨⟨fun v => τ.symm.toRingHom.mapMatrix (ρ (CombinatoricsGraphNs800 τ v)), fun u v => by simp only [map_add]⟩, fun c v => Matrix.ext fun i j =>
      show τ.symm (ρ (CombinatoricsGraphNs800 τ (c • v)) i j) = c * τ.symm (ρ (CombinatoricsGraphNs800 τ v) i j) by
        rw [map_smulₛₗ, map_smul]; exact (map_mul τ.symm _ _).trans (congrArg (· * _) (τ.symm_apply_apply c))⟩, fun _ => rfl⟩
  have := e m φ fun u v => by rw [f, f, f, matrix_linear_le_of_matrix_lem_2, ← linear_recurrence_eq_lem_452, ← matrix_linear_le_of_matrix_lem_2, k, map_sub, map_mul, map_mul]
  rw [f, f, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, charpoly_map, charpoly_map] at this
  exact Polynomial.map_injective _ τ.symm.injective this
variable (L U V a) in
structure CoreArithmeticNs1482 (ε : CoreArithmeticNs1920 n K) : Prop where
  pr : ∀ x, ε *ᵥ x ∈ U ∧ (x ∈ U → ε *ᵥ x = x) ∧ ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y
  min : ∀ W : CoreArithmeticNs2466 n K, (∀ x y, y ∈ W → ad L K x *ᵥ y ∈ W) → ∀ w, w ∈ W → w ∈ U → w = 0 ∨ ∀ x, x ∈ U → x ∈ W
  le : (∀ x, x ∈ V → x ∈ U) ∧ (¬ ∀ x, x ∈ U → x ∈ V) ∧ a ∈ U ∧ ∀ x y, x ∈ V → y ∈ V → ad L K x *ᵥ y ∈ V
  nd : ∀ x, x ∈ V → (∀ y, y ∈ V → absSumDef_12 L x y = 0) → x = 0
  matrixLinearDef_184 : ∀ x, (ad L K a *ᵥ ad L K a *ᵥ x = 0 → ad L K a *ᵥ x = 0) ∧
    ∀ y, x ∈ U → ad L K a *ᵥ x = 0 → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0
  IsMatrixLinearLePred76 : ∀ x, x ∈ V → (∀ y, y ∈ V → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0) → ad L K a *ᵥ x = 0
  sp : ∀ W : CoreArithmeticNs2466 n K, (∀ s, s ∈ V → ad L K a *ᵥ s = 0 → (∀ v, v ∈ abs_exists_lem L s) → s ∈ W) → ∀ x, x ∈ V → ad L K a *ᵥ x = 0 → x ∈ W
theorem CoreArithmeticNs1482.map {ε : CoreArithmeticNs1920 n K} (p : CoreArithmeticNs1482 L U V a ε) : CoreArithmeticNs1482 L (U.comap (CombinatoricsGraphNs800 τ.symm)) (V.comap (CombinatoricsGraphNs800 τ.symm)) (CombinatoricsGraphNs800 τ a) (ε.map τ) := by
  refine ⟨?_, fun W => ?_, ?_, ?_, ?_, ?_, fun W => ?_⟩ <;>
    simp only [(surj_iff_lem_16 τ).forall, Submodule.mem_comap, linear_recurrence_eq_lem_452, ← linear_recurrence_eq_lem_882 τ ε, linear_recurrence_eq_lem_830, linear_recurrence_iff_lem_62, linear_recurrence_mem_lem_76, linear_recurrence_iff_lem_38, map_eq_zero]
  exacts [fun x => ⟨(p.pr x).1, fun m => congrArg _ ((p.pr x).2.1 m), fun y => congrArg _ ((p.pr x).2.2 y)⟩,
    p.min (W.comap (CombinatoricsGraphNs800 τ)), p.le, p.nd, p.matrixLinearDef_184, p.IsMatrixLinearLePred76, p.sp (W.comap (CombinatoricsGraphNs800 τ))]
theorem CoreArithmeticNs1482.matrix_linear_le_of_matrix_lem_2 {ε : CoreArithmeticNs1920 n K} (p : CoreArithmeticNs1482 L U V a ε) (x y : IsPolynomialRingsEqPred490 n K) : ad L K (ε *ᵥ x) *ᵥ y = ε *ᵥ ad L K x *ᵥ y := by
  rw [matrix_eq_lem_1910, ← (p.pr y).2.2, matrix_eq_lem_1910 x, mulVec_neg]
theorem CoreArithmeticNs1482.artinGaloisDef_8 {ε : CoreArithmeticNs1920 n K} (p : CoreArithmeticNs1482 L U V a ε) (x y : IsPolynomialRingsEqPred490 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K (ε *ᵥ x) *ᵥ ε *ᵥ y := by
  rw [p.matrix_linear_le_of_matrix_lem_2, (p.pr x).2.2, (p.pr x).2.2, (p.pr _).2.1 (p.pr y).1]
theorem CoreArithmeticNs1482.polynomial_rings_eq_lem_6 {ε : CoreArithmeticNs1920 n K} (p : CoreArithmeticNs1482 L U V a ε) : CoreArithmeticNs90 L U := fun x y m => by rw [← (p.pr y).2.1 m, ← (p.pr x).2.2]; exact (p.pr _).1
variable (L U V a) in
def CoreArithmeticNs96 : Prop := ∃ x, x ∈ V ∧ ad L K a *ᵥ x = 0 ∧ (¬ ∀ v, v ∈ U → v ∈ abs_exists_lem L x) ∧ ∃ W : CoreArithmeticNs2466 n K, (∀ v, v ∈ W → v ∈ U ∧ v ∈ abs_exists_lem L x) ∧
  (∀ u v, u ∈ V → v ∈ W → ad L K u *ᵥ v ∈ W) ∧ ∃ z, z ∈ W ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z)
theorem CoreArithmeticNs96.map (o : CoreArithmeticNs96 L (U.comap (CombinatoricsGraphNs800 τ.symm)) (V.comap (CombinatoricsGraphNs800 τ.symm)) (CombinatoricsGraphNs800 τ a)) : CoreArithmeticNs96 L U V a := by
  simp only [CoreArithmeticNs96, (surj_iff_lem_16 τ).forall, (surj_iff_lem_16 τ).exists, Submodule.mem_comap, linear_recurrence_eq_lem_452, linear_recurrence_eq_lem_830, linear_recurrence_iff_lem_62, linear_recurrence_iff_lem_38] at o
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, W, abelianHeightsDef_260, complexAnalyticDef_38, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := o
  exact ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, W.comap (CombinatoricsGraphNs800 τ), abelianHeightsDef_260, complexAnalyticDef_38, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, (IsNilpotent.map_iff τ.mapMatrix.injective).1 (by rwa [matrix_eq_lem_112] at matrix_linear_mem_lem_616)⟩
variable [CharZero K] [IsAlgClosed K] (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
include matrix_eq_zero_lem_168
theorem linear_recurrence_exists_lem_50 (s : ∀ v ∈ V, ad L K x *ᵥ v ∈ V) (m : x ∈ V) (m' : y ∈ V) (d : ad L K x *ᵥ y ≠ 0) :
    ∃ z, z ∈ V ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z) := by
  have IsMvpolyPolyCoeffNeZeroPred : ∀ (w v : IsPolynomialRingsEqPred490 n K) (μ : K), μ ≠ 0 → ad L K w *ᵥ v = μ • v → IsNilpotent (ad L K v) := fun w v μ m e =>
    linear_recurrence_eq_zero_lem_30 (h := μ⁻¹ • w) (submodule_mem_lem_198 (i := 1) one_pos (by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, e, inv_smul_smul₀ m, Int.cast_one, one_smul]))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, μ, e⟩ := linear_recurrence_eq_lem_468 (A := ad L K x) (W := V.map (ad L K x).mulVecLin)
    (by rintro _ ⟨u, g, rfl⟩; exact ⟨_, s u g, rfl⟩) ⟨y, m', rfl⟩ d
  rw [mulVecLin_apply] at u0 e
  by_cases k : IsNilpotent (ad L K x)
  · exact ⟨x, m, fun z => d (by rw [z, sum_eq_zero_lem_176, zero_mulVec]), k⟩
  refine ⟨_, s u u1, u0, (eq_or_ne μ 0).elim (fun z => matrix_linear_prop_lem_1802 matrix_eq_zero_lem_168 (N := K ∙ x) (fun v f => ?_) fun w f => ?_) fun z => IsMvpolyPolyCoeffNeZeroPred x _ μ z e⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [mulVec_smul, linear_recurrence_eq_zero_lem_76 (e.trans (by rw [z, zero_smul])), smul_zero]; exact zero_mem _
  · obtain ⟨t, g⟩ := Submodule.mem_span_singleton.1 (f x (Submodule.mem_span_singleton_self x))
    obtain rfl : t = 0 := by_contra fun z => k (IsMvpolyPolyCoeffNeZeroPred w x t z g.symm)
    rw [← neg_eq_zero, ← matrix_eq_lem_1636, linear_recurrence_eq_zero_lem_76 (g.symm.trans (zero_smul K x)), zero_dotProduct]
theorem linear_recurrence_iff_lem_4 {ε : CoreArithmeticNs1920 n K} (e1 : ε * ε = ε) (e2 : ∀ a, ε * ad L K a = ad L K a * ε) (matrix_linear_eq_lem_9940 : PolynomialRingsNs1070 L (LinearMap.range ε.mulVecLin))
    (matrix_eq_lem_2602 : a ∈ LinearMap.range ε.mulVecLin) (H : WittSubspaceNs20 L (LinearMap.range ε.mulVecLin) U a h V) :
    ∃ c, CoreArithmeticNs1482 L (LinearMap.range ε.mulVecLin) V c ε ∧ ∀ x, x ∈ matrix_linear_eq_lem_3254 L (LinearMap.range ε.mulVecLin) a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := by
  classical
  have pr : ∀ x, ε *ᵥ x ∈ LinearMap.range ε.mulVecLin ∧ (x ∈ LinearMap.range ε.mulVecLin → ε *ᵥ x = x) ∧
      ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := fun x => ⟨⟨x, rfl⟩, fun ⟨y, e⟩ => by
    rw [← e, mulVecLin_apply, mulVec_mulVec, e1], fun y => by rw [mulVec_mulVec, e2, mulVec_mulVec]⟩
  generalize LinearMap.range ε.mulVecLin = I at *
  obtain ⟨⟨-, -, v1, v2, s⟩, -, nd, sp, tor, it⟩ := H
  have i := submodule_iff_lem_182.1 matrix_linear_eq_lem_9940.prop.2
  obtain ⟨_, ⟨b, mvpoly_poly_eq_lem_1986, rfl⟩, IsMatrixLinearLePred76⟩ := Set.exists_max_image ((fun b => (spectrum K (ad L K b)).ncard) '' (I ⊓ LinearMap.ker (MatrixLinearNs2220 L a) : CoreArithmeticNs2466 n K))
    id ((Set.finite_le_nat (Fintype.card (Fin n))).subset (by
      rintro _ ⟨b, -, rfl⟩
      refine (Set.ncard_le_ncard (t := (ad L K b).charpoly.roots.toFinset) fun μ f => Multiset.mem_toFinset.2 ((Polynomial.mem_roots
        (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 f))).trans ?_
      rw [Set.ncard_coe_finset, ← charpoly_natDegree_eq_dim (ad L K b)]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))) ⟨_, 0, zero_mem _, rfl⟩
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := linear_recurrence_exists_lem_88 matrix_eq_zero_lem_168 b
  have matrix_deriv_coeff_eq_lem : ad L K c *ᵥ a = 0 := linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 c1 (linear_recurrence_eq_zero_lem_76 mvpoly_poly_eq_lem_1986.2)
  have artinGaloisDef_324 := has_deriv_norm_le_of_abs_lem matrix_eq_zero_lem_168 i mvpoly_poly_eq_lem_1986.1 c1
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := (linear_recurrence_exists_of_separable_lem sp).prod_mem_of_submodule_lem_12
  have k : ∀ x ∈ I, ad L K a *ᵥ x = 0 → ad L K c *ᵥ x = 0 → x ∈ sumDef_210 L I c := fun x f g g' => by
    obtain ⟨t, t1, -, t2⟩ := linear_recurrence_exists_lem_106 matrix_eq_zero_lem_168 i c2 (h_step_hyp_13098 := I ⊓ LinearMap.ker (MatrixLinearNs2220 L a)) inf_le_left ⟨artinGaloisDef_324, linear_recurrence_eq_zero_lem_76 matrix_deriv_coeff_eq_lem⟩ (fun y f =>
      (IsMatrixLinearLePred76 _ ⟨y, f, rfl⟩).trans_eq (congrArg Set.ncard (Set.ext fun μ => by
        simp only [mem_spectrum_iff_isRoot_charpoly, (linear_recurrence_eq_zero_lem_60 matrix_eq_zero_lem_168 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 c1 (matrix_linear_eq_zero_lem_986 b)) matrix_linear_eq_lem_12938).ad]))) (fun y f => ⟨i c y f.1,
      show ad L K a *ᵥ ad L K c *ᵥ y = 0 by
        rw [matrix_linear_eq_lem_128, linear_recurrence_eq_zero_lem_76 matrix_deriv_coeff_eq_lem, show ad L K a *ᵥ y = 0 from f.2, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]⟩) x
      (Submodule.mem_sup_left ⟨f, g⟩) g'
    rwa [sub_eq_zero.1 (linear_recurrence_exists_lem_98 matrix_eq_zero_lem_168 i _ (sub_mem f t1.1) fun y o => ?_)]
    rw [linear_recurrence_eq_lem_432, ← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), map_add, LinearMap.add_apply, t2 _ (Submodule.mem_sup_left
      ⟨sub_mem o (artin_galois_exists_of_submodule_lem m1 (i a) _ (i a y o)), (log_sum_prod_exists_lem y).1⟩), (log_sum_prod_exists_lem y).2, matrix_linear_eq_lem_1504, mulVec_sub, g, linear_recurrence_eq_zero_lem_76 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 t1.2 matrix_deriv_coeff_eq_lem)]
    simp
  have ac : ∀ x, ad L K c *ᵥ x = 0 → ad L K a *ᵥ x = 0 := fun x => linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 (k a matrix_eq_lem_2602 (matrix_linear_eq_zero_lem_986 a) matrix_deriv_coeff_eq_lem).2
  have q : ∀ x, x ∈ matrix_linear_eq_lem_3254 L I a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := fun x => ⟨fun f => ⟨((tor x).1 f).1, linear_recurrence_eq_zero_lem_76 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 f.2 (linear_recurrence_eq_zero_lem_76 matrix_deriv_coeff_eq_lem))⟩,
    fun f => (tor x).2 ⟨f.1, ac x f.2⟩⟩
  obtain ⟨N, -, polynomial_rings_not_lem_24⟩ := c2.core_arithmetic_eq_lem_90 0
  simp only [zero_smul, sub_zero] at polynomial_rings_not_lem_24
  exact ⟨c, ⟨pr, fun W f w g g' => (em _).imp_right fun z x o => (matrix_linear_eq_lem_9940.le_of_le (y := W ⊓ I) ⟨fun e => z (e.le ⟨g, g'⟩),
    submodule_iff_lem_182.2 fun x y e => ⟨f x y e.1, i x y e.2⟩⟩ inf_le_right o).1, ⟨fun x f => (v1 f).1, fun f => v2 (le_antisymm
      (v1.trans inf_le_left) f), artinGaloisDef_324, fun x y f g => s x f y g⟩, nd, fun x => ⟨fun f => by rw [← polynomial_rings_not_lem_24, f, mulVec_zero],
    fun y f g => linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 (k x f (ac x g) g).2⟩, fun x f g => ((q x).1 ((tor x).2 ⟨f, linear_recurrence_eq_zero_lem_76 (g a
      ((tor a).1 ⟨matrix_eq_lem_2602, Algebra.self_mem_adjoin_singleton K _⟩).1 matrix_deriv_coeff_eq_lem)⟩)).2, fun W f x g g' => Submodule.span_le.2
    (fun t o => f t ((q t).1 o.1).1 ((q t).1 o.1).2 (Submodule.eq_top_iff'.1 o.2)) (it ((q x).2 ⟨g, g'⟩))⟩, q⟩
end

section
open LieAlgebra
variable (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {U V : CoreArithmeticNs2466 n ℂ} {a : IsPolynomialRingsEqPred490 n ℂ} {ε : CoreArithmeticNs1920 n ℂ} (p : CoreArithmeticNs1482 L U V a ε)
include matrix_eq_zero_lem_168 p
theorem LinearRecurrenceStruct12 {w : IsPolynomialRingsEqPred490 n ℂ} (ne : ε *ᵥ w ≠ 0) : ∃ (G : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G) (_ : FiniteDimensional ℂ G)
    (_ : IsSimple ℂ G) (_ : IsKilling ℂ G) (j : G →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ) (π : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] G), (∀ x, π (j x) = x) ∧ (∀ v, j (π v) = ε *ᵥ v) ∧
      (∀ x y, j ⁅x, y⁆ = PureShimura.ad L ℂ (j x) *ᵥ j y) ∧ ∀ x y, killingForm ℂ G x y = absSumDef_12 L (j x) (j y) := by
  letI := LT.primeDef_224 L ℂ
  letI := LT.la L ℂ
  have := matrix_linear_eq_lem_12496 L ℂ matrix_eq_zero_lem_168
  let G : LieIdeal ℂ (IsPolynomialRingsEqPred490 n ℂ) := ⟨U, fun {x y} => p.polynomial_rings_eq_lem_6 x y⟩
  let π : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] G := ε.mulVecLin.codRestrict U fun x => (p.pr x).1
  have h_step_hyp_35446 : ∀ x : G, π x = x := fun x => Subtype.ext ((p.pr _).2.1 x.2)
  have h_eq_hyp_3556 : ∀ x y, π (PureShimura.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => Subtype.ext (p.artinGaloisDef_8 x y)
  have cen : ∀ x : G, (∀ y : G, ⁅x, y⁆ = 0) → x.1 = 0 := fun x f => linear_recurrence_eq_zero_lem_22 matrix_eq_zero_lem_168 p.polynomial_rings_eq_lem_6 x.2 fun y g => congrArg Subtype.val (f ⟨y, g⟩)
  have : IsSimple ℂ G := ⟨fun N => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, abelianHeightsDef_260, polynomial_rings_lt_lem_158⟩ : ∃ w ∈ N, w ≠ 0 := by simpa [LieSubmodule.eq_bot_iff] using z
    refine eq_top_iff.2 fun x _ => h_step_hyp_35446 x ▸ (p.min (N.toSubmodule.comap π) (fun x y f => show π _ ∈ N by
      rw [h_eq_hyp_3556]; exact N.lie_mem f) w (show π _ ∈ N by rwa [h_step_hyp_35446]) w.2).resolve_left (fun f => polynomial_rings_lt_lem_158 (Subtype.ext f)) x x.2,
    fun f => ne (cen (π _) (f.trivial _))⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, this, Top.U.ideal_submodule_eq_lem_14 G, U.subtype, π, h_step_hyp_35446, fun _ => rfl, fun _ _ => rfl,
    fun x y => (LinearMap.congr_fun₂ (G.killingForm_eq ℂ _) x y).trans (matrix_linear_eq_lem_9486 L ℂ _ _)⟩
theorem polyDef_8 (σ : LinearRecurrenceNs94) {c : ℂ} (e : c ∈ spectrum ℂ (PureShimura.ad L ℂ (ε *ᵥ S σ (-I • mvpoly_poly_eq_lem_10 J)))) : c ^ 3 = c := by
  obtain ⟨v, v0, g⟩ := combinatorics_graph_iff_lem_154.1 e
  have t : ∀ v, B L (-I • mvpoly_poly_eq_lem_10 J) (B L (-I • mvpoly_poly_eq_lem_10 J) (B L (-I • mvpoly_poly_eq_lem_10 J) v)) = B L (-I • mvpoly_poly_eq_lem_10 J) v := fun v => by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec, mulVec_mulVec, ← pow_three' (PureShimura.ad L ℂ _), matrix_linear_eq_lem_2648 matrix_eq_zero_lem_168, neg_mulVec, neg_mul_neg, I_mul_I]; module
  have t := congrArg (fun w => ε *ᵥ S σ w) (t (S σ.symm v))
  simp only [matrix_eq_lem_1498, artin_galois_eq_lem_2548] at t
  rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, p.artinGaloisDef_8, p.artinGaloisDef_8, ← p.matrix_linear_le_of_matrix_lem_2, g, mulVec_smul, g, mulVec_smul, mulVec_smul, g, smul_smul, smul_smul] at t
  exact (pow_three' c).trans (smul_left_injective ℂ v0 t)
theorem linear_recurrence_prop_of_matrix_lem_2 (primeDef_224 : IsSubmoduleExistsPred80) (finrankDef_12 : ArtinGaloisStruct8) {E r} {A : Matrix (Fin r) (Fin r) ℤ} (P : MatrixLinearNs946 L J E A ⊤) (cm : CombinatoricsGraphNs366 E)
    (sum_le_lem_288 : ¬ Ab A (Set.range P.μ)) {σ₀ : LinearRecurrenceNs94} (u : P.μ σ₀ ≠ 0) (ne : ∀ i, ε *ᵥ P.e i ≠ 0)
    (e : ∀ σ, ∃ x, x ∈ V ∧ PureShimura.ad L ℂ a *ᵥ x = 0 ∧ CoreArithmeticNs1194 L (ε *ᵥ S σ (-I • mvpoly_poly_eq_lem_10 J)) x) : CoreArithmeticNs96 L U V a := by
  obtain ⟨G, _, _, _, _, _, j, π, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := LinearRecurrenceStruct12 matrix_eq_zero_lem_168 p (ne ⟨0, P.matrix_linear_le_lem_378.2⟩)
  have inj : Function.Injective j := Function.LeftInverse.injective mvpolyPolyDef_950
  have ideal_zmod_eventually_lem : ∀ x, j x = 0 ↔ x = 0 := fun x => map_eq_zero_iff j inj
  have convexMeasureDef_432 : ∀ x, j x ∈ U := fun x => by rw [← mvpolyPolyDef_950 x, core_arithmetic_eq_lem_9840]; exact (p.pr _).1
  have mvpoly_poly_ideal_mem_lem_34 : ∀ v ∈ U, ∃ x, j x = v := fun v f => ⟨π v, (core_arithmetic_eq_lem_9840 v).trans ((p.pr v).2.1 f)⟩
  have h_eq_hyp_3556 : ∀ x y, π (PureShimura.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => inj (by rw [prop_fld_68, core_arithmetic_eq_lem_9840, core_arithmetic_eq_lem_9840, core_arithmetic_eq_lem_9840, p.artinGaloisDef_8])
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ G, ∀ x, x ∈ H ↔ PureShimura.ad L ℂ a *ᵥ j x = 0 := ⟨⟨LinearMap.ker (MatrixLinearNs2220 L a ∘ₗ j), fun {x y} f g =>
    show PureShimura.ad L ℂ a *ᵥ j ⁅x, y⁆ = 0 by rw [prop_fld_68, (p.matrixLinearDef_184 (j x)).2 (j y) (convexMeasureDef_432 x) f g, mulVec_zero]⟩, fun _ => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LieSubalgebra ℂ G, ∀ x, x ∈ W ↔ j x ∈ V := ⟨⟨V.comap j, fun {x y} f g =>
    show j ⁅x, y⁆ ∈ V by rw [prop_fld_68]; exact p.le.2.2.2 _ _ f g⟩, fun _ => Iff.rfl⟩
  have hi : ∀ x, x ∈ W ⊓ H ↔ j x ∈ V ∧ PureShimura.ad L ℂ a *ᵥ j x = 0 := fun x => by rw [LieSubalgebra.mem_inf, hW, hH]
  obtain ⟨k, ⟨b⟩⟩ := artin_galois_exists_lem_346 (H := H) (fun x f y g => (ideal_zmod_eventually_lem _).1 ((prop_fld_68 x y).trans ((p.matrixLinearDef_184 _).2 _ (convexMeasureDef_432 x) ((hH x).1 f) ((hH y).1 g))))
    fun y f => by
      obtain ⟨c, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 a p.le.2.2.1
      exact (hH y).2 ((p.matrixLinearDef_184 _).1 (by rw [← prop_fld_68, ← prop_fld_68, f c ((hH c).2 (matrix_linear_eq_zero_lem_986 _)), map_zero]))
  have artin_galois_mem_lem_526 : ∀ x v, v ∈ polynomial_rings_exists_lem x ↔ j v ∈ abs_exists_lem L (j x) := fun x v => ⟨fun f => Submodule.mem_comap.1 (iSup_le (a := (abs_exists_lem L (j x)).comap j)
    (fun i w g => Submodule.mem_comap.2 (linear_recurrence_iff_lem_2.2 (submodule_mem_lem_198 (i := i) trivial (by
      rw [← prop_fld_68, ← map_smul]; exact congrArg j (End.mem_eigenspace_iff.1 g))))) f), fun f => by
    rw [← mvpolyPolyDef_950 v]
    exact Submodule.mem_comap.1 (linear_recurrence_le_lem_38 _ (fun i _ w g => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i
      (End.mem_eigenspace_iff.2 (by rw [ad_apply, ← mvpolyPolyDef_950 x, ← h_eq_hyp_3556, g, map_smul])))) (linear_recurrence_iff_lem_2.1 f))⟩
  have e' : ∀ σ, ∃ x ∈ W ⊓ H, CoreArithmeticNs1194 L (ε *ᵥ S σ (-I • mvpoly_poly_eq_lem_10 J)) (j x) := fun σ => by
    obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := e σ
    obtain ⟨x, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 x (p.le.1 x x1)
    exact ⟨x, (hi x).2 ⟨x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩
  choose x x1 core_arithmetic_le_lem_5916 using e'
  have sp : ∀ σ c, c ∈ spectrum ℂ (PureShimura.ad L ℂ (j (x σ))) ↔ c ∈ spectrum ℂ (PureShimura.ad L ℂ (ε *ᵥ S σ (-I • mvpoly_poly_eq_lem_10 J))) := fun σ c => by
    simp only [mem_spectrum_iff_isRoot_charpoly, (core_arithmetic_le_lem_5916 σ).ad]
  choose μ m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 using fun σ => coreArithmeticDef_22 b ⟨x σ, (x1 σ).2⟩ fun c y sumDef_200 f =>
    polyDef_8 matrix_eq_zero_lem_168 p σ ((sp σ c).1 (combinatorics_graph_iff_lem_154.2 ⟨j y, mt (ideal_zmod_eventually_lem y).1 sumDef_200, by rw [← prop_fld_68, f, map_smul]⟩))
  have nd : ∀ σ, μ σ ∈ convexMeasureDef_14 b W := fun σ => ⟨m1 σ, _, x1 σ, log_sum_prod_exists_lem σ⟩
  have red : PolynomialRingsNs6 H W := by
    refine ⟨fun y f g => (ideal_zmod_eventually_lem y).1 (p.nd _ ((hW y).1 f) fun z o => ?_), fun y f g => (hH y).2 (p.IsMatrixLinearLePred76 _ ((hW y).1 f) fun z o o' => ?_),
      fun y f => ?_⟩
    · obtain ⟨z, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z (p.le.1 z o)
      exact (prop_fld_1064 y z).symm.trans (g z ((hW z).2 o))
    · obtain ⟨z, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z (p.le.1 z o)
      rw [← prop_fld_68, g z ((hi z).2 ⟨o, o'⟩), map_zero]
    · rw [← mvpolyPolyDef_950 y]
      refine Submodule.mem_comap.1 (p.sp _ (fun z o o' g => ?_) _ ((hi y).1 f).1 ((hi y).1 f).2)
      obtain ⟨z, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z (p.le.1 z o)
      rw [Submodule.mem_comap, mvpolyPolyDef_950]
      exact Submodule.subset_span ⟨(hi z).2 ⟨o, o'⟩, Submodule.eq_top_iff'.2 fun v => (artin_galois_mem_lem_526 z v).2 (g _)⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, h_val_hyp_172, s, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := primeDef_224 G H k b W red (fun z => p.le.2.1 fun y f => by
      obtain ⟨y, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 y f
      exact (hW y).1 (z.ge (LieSubalgebra.mem_top y))) ⟨_, nd σ₀.symm, fun z => u (funext fun i => by
      obtain ⟨v, v0, g⟩ := combinatorics_graph_iff_lem_154.1 ((sp σ₀.symm (P.μ σ₀ i)).2 (combinatorics_graph_iff_lem_154.2 ⟨_, ne i, by
        rw [← p.artinGaloisDef_8, ← artin_galois_eq_lem_5694, (IsAbsPropPred42 P cm σ₀ i).1, mulVec_smul]⟩))
      rw [← mvpolyPolyDef_950 (x _), core_arithmetic_eq_lem_9840, p.matrix_linear_le_of_matrix_lem_2, ← core_arithmetic_eq_lem_9840, h_eq_hyp_3556, mvpolyPolyDef_950, abelian_heights_eq_lem_2914 _ z, map_zero] at g
      exact Int.cast_eq_zero.1 ((smul_eq_zero.1 g.symm).resolve_right v0))⟩ fun ⟨ϖ, w, t⟩ => by
      obtain ⟨l, ρ, r1, r2, matrix_linear_le_lem_238⟩ := artin_galois_eq_lem_1150 b finrankDef_12 w
      have matrix_linear_le_lem_1950 : ∀ u v, (ρ ∘ₗ π) (PureShimura.ad L ℂ u *ᵥ v) = (ρ ∘ₗ π) u * (ρ ∘ₗ π) v - (ρ ∘ₗ π) v * (ρ ∘ₗ π) u := fun u v =>
        (congrArg ρ (h_eq_hyp_3556 u v)).trans (r1 _ _)
      refine sum_le_lem_288 (prime_spectrum_ideal_norm_ideal_iff_lem_2 P cm (ρ ∘ₗ π) (fun u v => (matrix_linear_le_lem_1950 u v).symm) (fun i z => ne i ((core_arithmetic_eq_lem_9840 _).symm.trans ((ideal_zmod_eventually_lem _).2 (r2 _ z)))) u fun σ => ?_)
      have f := matrix_linear_le_lem_238 _ (x1 σ).2 _ (log_sum_prod_exists_lem σ) (t _ (nd σ))
      have g := core_arithmetic_le_lem_5916 σ l _ matrix_linear_le_lem_1950
      rw [← core_arithmetic_eq_lem_9840, LinearMap.comp_apply, LinearMap.comp_apply, mvpolyPolyDef_950, mvpolyPolyDef_950] at g
      simpa only [CombinatoricsGraphNs618, mem_spectrum_iff_isRoot_charpoly, ← g, LinearMap.comp_apply] using f
  obtain ⟨z, w, d⟩ : ∃ z w : s, ⁅z, w⁆ ≠ 0 := by
    by_contra! c
    exact s1 ((LieSubalgebra.eq_bot_iff s).2 fun z f => congrArg Subtype.val ((IsKilling.ker_killingForm_eq_bot ℂ s).le
      (x := ⟨z, f⟩) (LinearMap.ext fun w => by
        rw [killingForm_apply_apply, show LieAlgebra.ad ℂ s _ = 0 from LinearMap.ext (c _)]; simp)))
  refine ⟨j y, ((hi y).1 core_arithmetic_le_lem_1694).1, ((hi y).1 core_arithmetic_le_lem_1694).2, fun f => h_val_hyp_172 (Submodule.eq_top_iff'.2 fun v => (artin_galois_mem_lem_526 y v).2 (f _ (convexMeasureDef_432 v))),
    s.toSubmodule.map j, ?_, ?_, linear_recurrence_exists_lem_50 matrix_eq_zero_lem_168 ?_ ⟨_, z.2, rfl⟩ ⟨_, w.2, rfl⟩ fun f => d (Subtype.ext ((ideal_zmod_eventually_lem _).1 ((prop_fld_68 _ _).trans f)))⟩
  · rintro _ ⟨v, f, rfl⟩
    exact ⟨convexMeasureDef_432 v, (artin_galois_mem_lem_526 y v).1 (witt_subspace_eq_lem_3180 f)⟩
  · rintro u _ f ⟨v, g, rfl⟩
    obtain ⟨u, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u (p.le.1 u f)
    exact ⟨_, (s.mem_normalizer_iff _).1 (witt_subspace_eq_lem_2272 ((hW u).2 f)) v g, prop_fld_68 u v⟩
  · rintro _ ⟨v, g, rfl⟩
    exact ⟨_, s.lie_mem z.2 g, prop_fld_68 _ v⟩
end

variable {D : PolynomialRingsNs280}
open scoped Matrix.Norms.Operator in
theorem linear_recurrence_eq_zero_lem_14 {Z : IsPolynomialRingsEqPred490 D.n ℂ} (e : ad D.L ℂ Z ^ 3 = 0) (v : IsPolynomialRingsEqPred490 D.n ℂ) : CoreArithmeticNs1194 D.L (D.e2 Z *ᵥ v) v := fun m ρ k => by
  have z : matrix_linear_le_of_matrix_lem_2 D.L ℂ Z (matrix_linear_le_of_matrix_lem_2 D.L ℂ Z (matrix_linear_le_of_matrix_lem_2 D.L ℂ Z v)) = 0 := by
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, mulVec_mulVec, ← pow_three', e, zero_mulVec]
  have := has_deriv_eq_lem_8 (ρ Z) (φ := fun t : ℂ => ρ v + t • ρ (matrix_linear_le_of_matrix_lem_2 D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • ρ (matrix_linear_le_of_matrix_lem_2 D.L ℂ Z (matrix_linear_le_of_matrix_lem_2 D.L ℂ Z v))) fun t =>
    ((((hasDerivAt_id' t).smul_const _).const_add _).fun_add (((hasDerivAt_pow 2 t).const_mul (2 : ℂ)⁻¹).smul_const _)).congr_deriv (by
      have a := k Z (matrix_linear_le_of_matrix_lem_2 D.L ℂ Z (matrix_linear_le_of_matrix_lem_2 D.L ℂ Z v))
      rw [z, map_zero] at a
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) k Z v + t • k Z (matrix_linear_le_of_matrix_lem_2 D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • a)
  simp only [one_smul, one_pow, mul_one, zero_smul, zero_pow two_ne_zero, mul_zero, add_zero] at this
  rw [← this, charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (core_arithmetic_eq_lem_1180 ℂ (ρ Z)), one_mul, PolynomialRingsNs280.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, map_add, map_add, map_smul]; rfl
theorem linear_recurrence_eq_lem_794 {x y : IsPolynomialRingsEqPred490 D.n ℝ} (a : x ∈ D.X) (b : y ∈ D.X) : CoreArithmeticNs1194 D.L (-I • mvpoly_poly_eq_lem_10 y) (-I • mvpoly_poly_eq_lem_10 x) := by
  obtain ⟨v, c, rfl⟩ := (closed_eq_lem_2 (matrix_linear_mem_lem_2604 b)).1.le ((matrix_linear_iff_lem_1008 b).ge a)
  refine (submodule_exists_lem_46 (y := -I • (mvpoly_poly_eq_lem_10 y + I • IsMvpolyPolyMvpolyLePred2 D.L y v)) (h := I • mvpoly_poly_eq_lem_10 y) (submodule_mem_lem_292 le_rfl (by
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, matrix_linear_eq_zero_lem_986, smul_zero, smul_zero])) ?_).symm.trans (submodule_exists_lem_46 (submodule_mem_lem_292 le_rfl (matrix_linear_eq_zero_lem_986 _)) ?_)
  · rw [← smul_sub, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (submodule_mem_lem_198 (i := 1) one_pos ?_))
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ _ = _ from matrix_linear_eq_lem_12942 c.1, smul_smul]; simp
  · rw [← smul_sub, ← neg_sub]
    refine Submodule.smul_mem _ _ (neg_mem (submodule_mem_lem_198 (i := 1) one_pos ?_))
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, show ad D.L ℂ (mvpoly_poly_eq_lem_10 _) *ᵥ _ = _ from matrix_linear_eq_lem_302 (matrix_linear_mem_lem_2604 b) c, smul_smul]; simp

theorem linear_recurrence_eq_lem_758 (l1 : MatrixLinearNs2372.coefficientNorm) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (core_arithmetic_eq_lem_13896 : IsMatrixLinearExistsPred480) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (finrankDef_12 : ArtinGaloisStruct8) (primeDef_224 : IsSubmoduleExistsPred80) : IsPrimeExistsPred16 := by
  intro D l _ ε U a matrix_eq_lem_2602 h V y hy matrix_linear_le_lem_2338 core_arithmetic_le_lem_4224 ⟨e1, e2, matrix_linear_eq_lem_9940⟩ H ht
  obtain ⟨J, mvpolyPolyDef_950, E, r, A, cm, P, -⟩ := core_arithmetic_eq_lem_13896 D.n D.L D.y₀ D.mem ⟨Nat.pos_of_ne_zero fun z => matrix_linear_le_lem_2338.1
    (funext fun i => (Fin.cast z i).elim0), matrix_linear_le_lem_2338.2⟩
  have matrix_eq_zero_lem_168 := matrix_linear_mem_lem_2604 mvpolyPolyDef_950
  obtain ⟨ConvexMeasureNs1902, sum_le_lem_288⟩ := not_or.1 fun f => core_arithmetic_le_lem_4224 (((polynomial_rings_iff_lem_290 _ _ J matrix_eq_zero_lem_168 E r A P cm).1 f).imp fun g => Exists.imp fun m ⟨c⟩ =>
    Top.U.matrix_linear_nonempty_lem_10 l1 on c ((matrix_linear_iff_lem_1008 mvpolyPolyDef_950).ge (mem_connectedComponentIn D.mem)))
  obtain ⟨σ₀, u⟩ := Top.U.matrix_linear_exists_lem_1004 P matrix_eq_zero_lem_168 ConvexMeasureNs1902
  obtain ⟨c, p, q⟩ := linear_recurrence_iff_lem_4 matrix_eq_zero_lem_168 e1 e2 matrix_linear_eq_lem_9940 matrix_eq_lem_2602 H
  obtain ⟨τ, i, ne⟩ : ∃ (τ : PolynomialRingsNs606.IsAbsIffPred30 l ≃+* ℂ) (i : Fin r), ε.map τ *ᵥ P.e i ≠ 0 := by
    obtain ⟨τ⟩ := PureShimura.E.ArtinGaloisNs2094.schemes_curves_eq_lem_1428 (p := l)
    by_contra! z
    have p' := p.map τ.symm
    refine p'.le.2.1 fun x f => ?_
    rw [← (p'.pr x).2.1 f, show ε.map τ.symm *ᵥ x = 0 from gen P (W := LinearMap.ker (ε.map τ.symm).mulVecLin)
      (fun v _ w (g : ε.map τ.symm *ᵥ w = 0) => ((p'.pr v).2.2 w).trans (by rw [g, mulVec_zero])) (fun σ i =>
        (linear_recurrence_iff_lem_62 σ.symm).1 ((artin_galois_eq_of_matrix_lem_80 σ.symm _ _).trans (by rw [artin_galois_eq_lem_2466]; exact z (τ.symm.trans σ.symm) i))) (Top.U.submodule_eq_lem_112 x)]
    exact zero_mem _
  have p' := p.map τ
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, W, abelianHeightsDef_260, complexAnalyticDef_38, z, complexAnalyticDef_128⟩ := (linear_recurrence_prop_of_matrix_lem_2 matrix_eq_zero_lem_168 p' primeDef_224 finrankDef_12 P cm sum_le_lem_288 u (Set.eq_univ_iff_forall.1 (P.matrix_linear_le_lem_378.1.con
    {i | ε.map τ *ᵥ P.e i ≠ 0} ⟨i, ne⟩ fun i f j g z => smul_ne_zero (Int.cast_ne_zero (α := ℂ).2 g) f (by
      rw [← mulVec_smul, ← (det_eq_lem_342 P).he, artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, ← p'.matrix_linear_le_of_matrix_lem_2, ← p'.matrix_linear_le_of_matrix_lem_2, z, sum_eq_zero_lem_176, zero_mulVec, sum_eq_zero_lem_176, zero_mulVec]))) fun σ => by
    obtain ⟨s, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ht (σ.trans τ.symm)
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := matrix_linear_eq_lem_7754 _ D.L _ _ ⟨J, matrix_eq_zero_lem_168⟩ matrix_linear_eq_lem_9940 U a matrix_eq_lem_2602 h V H _ matrix_linear_ne_zero_lem_38
    have k : ∀ t : List (CoreArithmeticNs1920 D.n ℂ), (∀ M ∈ t, ∀ v, CoreArithmeticNs1194 D.L (M *ᵥ v) v) → CoreArithmeticNs1194 D.L (t.prod *ᵥ (-I • mvpoly_poly_eq_lem_10 y)) (-I • mvpoly_poly_eq_lem_10 J) := fun t => by
      induction t with
      | nil => exact fun _ => by rw [List.prod_nil, one_mulVec]; exact linear_recurrence_eq_lem_794 mvpolyPolyDef_950 hy
      | cons M t ih =>
        intro f
        rw [List.prod_cons, ← mulVec_mulVec]
        exact (f M List.mem_cons_self _).trans (ih fun N g => f N (List.mem_cons_of_mem _ g))
    have f := CoreArithmeticNs1194.map τ core_arithmetic_le_lem_5742
    rw [linear_recurrence_eq_lem_882, show ∀ v : IsPolynomialRingsEqPred490 D.n ℂ, CombinatoricsGraphNs800 τ (σ.trans τ.symm ∘ v) = CombinatoricsGraphNs800 σ v from fun v => surj_eq_lem_64 τ _] at f
    exact ⟨CombinatoricsGraphNs800 τ x, Submodule.mem_comap.2 (by rw [linear_recurrence_eq_lem_830]; exact ((q x).1 x1).1), by rw [linear_recurrence_eq_lem_452, ((q x).1 x1).2, map_zero],
      CoreArithmeticNs1194.trans (fun m ρ g => (((k _ (List.forall_mem_ofFn_iff.2 fun i => linear_recurrence_eq_zero_lem_14 (matrix_linear_mem_lem_1776 i))).map σ) m (ρ ∘ₗ (ε.map τ).mulVecLin)
        fun v w => (congrArg ρ (p'.artinGaloisDef_8 v w)).trans (g _ _)).symm) f⟩).map τ
  exact ⟨x, (q x).2 ⟨x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916, W, abelianHeightsDef_260, fun v f => submodule_iff_lem_76.2 fun w => complexAnalyticDef_38 v w f, z, complexAnalyticDef_128⟩

end PureShimura.LT.A.K
