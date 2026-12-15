import Proofs.CoreArithmetic.ACoreArithmeticMemPart2
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.A
open Matrix PureShimura.L Filter Topology
open NormedSpace (exp)
open W (CoreArithmeticNs4008)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open N (MatrixLinearNs34)
open Z.PolynomialRingsNs1000 (det_eq_lem_216)

lemma matrix_linear_eventually_lem_94 {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (l : 𝔸 →ₗ[ℝ] F)
    (q : 𝔸 →ₗ[ℝ] 𝔸 →ₗ[ℝ] F) (k : ∀ w, l w = 0 → w ∈ LinearMap.range a) {O : Set E} (hO : O ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1 : 𝔸), ∃ x ∈ O, ∃ w, g = exp (a x) * (1 + w) ∧ (l w = q w w → w = 0) := by
  obtain ⟨W, hW⟩ := (LinearMap.range a).exists_isCompl
  have := FiniteDimensional.complete ℝ (E × W)
  obtain ⟨K, -, hK⟩ := (l ∘ₗ W.subtype).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun w h =>
    Subtype.ext (Submodule.disjoint_def.1 hW.1 w (k w h) w.2))
  let Q := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ q)
  have d := (N.MatrixLinearNs1484.sum_eq_lem_20 (a ∘ₗ LinearMap.fst ℝ E W) LinearMap.id).fun_mul' ((W.subtypeL.comp
    (ContinuousLinearMap.snd ℝ E W)).hasStrictFDerivAt.const_add 1)
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun g => by
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.2.eq_top.ge (Submodule.mem_top (x := g)))
    exact ⟨(x, ⟨w, hw⟩), by simp [add_comm]⟩)
  simp only [map_zero, NormedSpace.exp_zero, LinearMap.id_apply, add_zero, mul_one] at e
  rw [← e, eventually_map]
  filter_upwards [continuousAt_fst.eventually hO, ((continuous_snd.norm.const_mul (K * ‖Q‖)).tendsto (0 : E × W)).eventually_lt_const
    (show _ < (1 : ℝ) by simp)] with p p1 p2
  refine ⟨p.1, p1, p.2, rfl, fun h => norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))⟩
  have b := (hK.le_mul_norm (map_zero _) p.2).trans (mul_le_mul_of_nonneg_left ((congrArg norm h).trans_le (Q.le_opNorm₂ p.2 p.2)) K.2)
  change ‖p.2.1‖ ≤ _ at b
  change _ * ‖p.2.1‖ < 1 at p2
  nlinarith [norm_nonneg p.2.1]
lemma matrix_linear_eq_zero_lem_1580 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ContinuousAt exp (0 : 𝔸) ∧ ∃ s : 𝔸 → 𝔸, ∀ᶠ x in 𝓝 0, s (exp x) = x :=
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  ⟨h.continuousAt, _, h.eventually_left_inverse⟩
lemma matrix_linear_eq_lem_1270 {n : ℕ} {Q s s' : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) (a : sᵀ * Q = Q * s) (a' : s'ᵀ * Q = Q * s') (p : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s *ᵥ v)
    (p' : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s' *ᵥ v) (e : s * s = s' * s') : s = s' := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 h a
  have z : ∀ w, w ⬝ᵥ Q *ᵥ w ≤ 0 → w = 0 := fun w k => by_contra fun o => (h.dotProduct_mulVec_pos o).not_ge k
  refine c.ext' fun t _ v k => by_contra fun o => ?_
  have linear_recurrence_eq_lem_500 : s' *ᵥ s' *ᵥ v = (t * t) • v := by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, k, mulVec_smul, k, smul_smul]
  rcases lt_trichotomy t 0 with l | l | l
  · have := p v
    rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
    exact o (by rw [z v (nonpos_of_mul_nonneg_right this l), mulVec_zero, mulVec_zero])
  · rw [l, mul_zero, zero_smul] at linear_recurrence_eq_lem_500
    rw [l, zero_smul] at k
    refine o (k.trans (z (s' *ᵥ v) (Eq.le ?_)).symm)
    have := congrArg (fun M => v ⬝ᵥ M *ᵥ s' *ᵥ v) a'
    simpa only [← mulVec_mulVec, dotProduct_mulVec v s'ᵀ, vecMul_transpose, linear_recurrence_eq_lem_500, mulVec_zero, dotProduct_zero] using this
  have := p' (s' *ᵥ v - t • v)
  rw [show s' *ᵥ (s' *ᵥ v - t • v) = -t • (s' *ᵥ v - t • v) by rw [mulVec_sub, linear_recurrence_eq_lem_500, mulVec_smul]; module, mulVec_smul,
    dotProduct_smul, smul_eq_mul] at this
  exact o (k.trans (sub_eq_zero.1 (z _ (nonpos_of_mul_nonneg_right this (neg_neg_of_pos l)))).symm)

variable {D : PolynomialRingsNs280} {g h t : CoreArithmeticNs1920 D.n ℝ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
lemma cont_eq_lem_186 : Continuous (ad D.L ℝ) := (matrixDef_478 D.L ℝ).continuous_of_finiteDimensional
lemma closed_tendsto_abs_eq_lem : Tendsto (ad D.L ℝ) (𝓝 0) (𝓝 0) := cont_eq_lem_186.tendsto' _ _ sum_eq_zero_lem_176
lemma closed_det_abs_mem_lem : IsClosed {g | CoreArithmeticNs1730 D g} := by
  rw [show {g | CoreArithmeticNs1730 D g} = {g | gᵀ * matrix_linear_mem_lem_2370 D.L ℝ * g = matrix_linear_mem_lem_2370 D.L ℝ} ∩ ((⋂ x, {g | g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g}) ∩
    ⋂ y ∈ D.X, (· *ᵥ y) ⁻¹' D.X) from Set.ext fun g => ⟨fun h => ⟨N.CoreArithmeticNs322.core_arithmetic_mem_lem_822 h.1, Set.mem_iInter.2 h.1.2, Set.mem_iInter₂.2 h.2⟩,
      fun h => ⟨⟨(right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne ((congrArg det h.1).trans_ne (det_ne_zero_lem_14 D.mem)))).isUnit,
        Set.mem_iInter.1 h.2.1⟩, Set.mem_iInter₂.1 h.2.2⟩⟩]
  have c := fun y : IsPolynomialRingsEqPred490 D.n ℝ => (continuous_id (X := CoreArithmeticNs1920 D.n ℝ)).matrix_mulVec (continuous_const (y := y))
  exact (isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const).inter
    ((isClosed_iInter fun x => isClosed_eq (continuous_id.matrix_mul continuous_const) ((cont_eq_lem_186.comp (c x)).matrix_mul continuous_id)).inter
      (isClosed_biInter fun y _ => (closed_eq_lem_2 D.mem).2.preimage (c y)))
lemma matrix_linear_mem_lem_1212 : 1 ∈ CoreArithmeticNs4008 D := mem_connectedComponentIn ⟨N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90, fun y h => (one_mulVec y).symm ▸ h⟩
lemma closed_abs_eq_lem_4 (a : g ∈ CoreArithmeticNs4008 D) : CoreArithmeticNs1730 D g := connectedComponentIn_subset {g | CoreArithmeticNs1730 D g} 1 a
lemma closed_mem_lem_8 : IsClosed (CoreArithmeticNs4008 D) := isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
  (subset_closure matrix_linear_mem_lem_1212) (closure_minimal (connectedComponentIn_subset _ _) closed_det_abs_mem_lem))
lemma matrix_linear_mem_lem_1518 (x : IsPolynomialRingsEqPred490 D.n ℝ) : exp (ad D.L ℝ x) ∈ CoreArithmeticNs4008 D :=
  (isPreconnected_range (core_arithmetic_eq_of_cont_lem_30 (ad D.L ℝ x))).subset_connectedComponentIn (x := 1) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← matrix_linear_eq_zero_lem_1314]
    exact det_mem_lem_16 D _) ⟨1, by simp⟩
lemma matrix_linear_mem_lem_1626 (r : CoreArithmeticNs1730 D g) (a : t ∈ CoreArithmeticNs4008 D) (b : g * t ∈ CoreArithmeticNs4008 D) (k : h ∈ CoreArithmeticNs4008 D) : g * h ∈ CoreArithmeticNs4008 D := by
  rw [CoreArithmeticNs4008, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (g * ·) (continuous_const.matrix_mul continuous_id).continuousOn).subset_connectedComponentIn
    ⟨t, a, rfl⟩ (by rintro _ ⟨_, c, rfl⟩; exact det_eq_lem_216 r (closed_abs_eq_lem_4 c)) ⟨h, k, rfl⟩
lemma matrix_linear_mem_lem_2124 (a : g ∈ CoreArithmeticNs4008 D) (k : h ∈ CoreArithmeticNs4008 D) : g * h ∈ CoreArithmeticNs4008 D := matrix_linear_mem_lem_1626 (closed_abs_eq_lem_4 a) matrix_linear_mem_lem_1212 ((mul_one g).symm ▸ a) k
lemma matrix_eventually_lem (a : g ∈ CoreArithmeticNs4008 D) : g⁻¹ ∈ CoreArithmeticNs4008 D :=
  mul_one g⁻¹ ▸ matrix_linear_mem_lem_1626 (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 (closed_abs_eq_lem_4 a)) a ((nonsing_inv_mul g (closed_abs_eq_lem_4 a).1.1).symm ▸ matrix_linear_mem_lem_1212) matrix_linear_mem_lem_1212
open scoped Matrix.Norms.Operator in
lemma sum_ne_zero_of_abs_lem {O : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (hO : O ∈ 𝓝 0) : ∀ᶠ g in 𝓝 (1 : CoreArithmeticNs1920 D.n ℝ), MatrixLinearNs34 D g → ∃ x ∈ O, exp (ad D.L ℝ x) = g := by
  let e := fun i : Fin D.n => matrixDef_478 D.L ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (Pi.single i 1)
  refine (matrix_linear_eventually_lem_94 (matrixDef_478 D.L ℝ) (LinearMap.pi fun i => LinearMap.mulRight ℝ (ad D.L ℝ (Pi.single i 1)) -
    LinearMap.mulLeft ℝ (ad D.L ℝ (Pi.single i 1)) - e i) (LinearMap.mk₂ ℝ (fun w w' i => e i w * w') (fun _ _ _ => funext fun _ => by
      simp [add_mul]) (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => mul_add _ _ _) fun _ _ _ =>
        funext fun _ => mul_smul_comm _ _ _) (fun w k => ?_) hO).mono fun g ⟨x, hx, w, e1, e2⟩ a => ⟨x, hx, ?_⟩
  · obtain ⟨y, rfl⟩ := matrix_linear_exists_of_matrix_lem_38 D.mem (δ := w) fun x => by
      have linear_recurrence_eq_lem_486 : ∀ i, ad D.L ℝ (w *ᵥ Pi.single i 1) = w * ad D.L ℝ (Pi.single i 1) - ad D.L ℝ (Pi.single i 1) * w := fun i =>
        (sub_eq_zero.1 (congrFun k i)).symm
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, linear_recurrence_eq_lem_486, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
    exact ⟨y, rfl⟩
  have m := MatrixLinearNs2814.mul (core_arithmetic_mem_lem_320 (L := D.L) (-x)) a.2
  rw [show exp (ad D.L ℝ (-x)) * g = 1 + w from (congrArg _ e1).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * (1 + w))
    (matrix_linear_eq_lem_11984 x ▸ mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _))).trans (one_mul _)))] at m
  rw [e2 (funext fun i => ?_), add_zero, mul_one] at e1
  · exact e1.symm
  have := m (Pi.single i 1)
  rw [add_mulVec, one_mulVec, matrix_linear_eq_lem_7480] at this
  change w * _ - _ * w - ad D.L ℝ (w *ᵥ _) = ad D.L ℝ (w *ᵥ _) * w
  linear_combination (norm := noncomm_ring) this
lemma cont_compact_abs_le_lem (hy : y ∈ D.X) (R : ℝ) : IsCompact {g ∈ CoreArithmeticNs4008 D | derivDef_10 D y (g *ᵥ y) ≤ R} := by
  have c : Continuous (euclid_norm_eq_lem_8 D y) := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨B, hB⟩ := (matrix_linear_exists_lem_198 (matrix_linear_mem_lem_2604 hy).2 R (isClosed_le c continuous_const) fun _ => id).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_le_lem_104 (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy)
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := -(|C| * (1 + (B + ‖y‖))))
    (b := |C| * (1 + (B + ‖y‖)))).of_isClosed_subset (closed_mem_lem_8.inter (isClosed_le (c.comp ((continuous_id.matrix_mulVec
      continuous_const).sub continuous_const)) continuous_const)) fun g a i _ j _ => abs_le.1 ((hC g (closed_abs_eq_lem_4 a.1).1 i j).1.trans ?_)
  have := (norm_le_norm_sub_add (g *ᵥ y) y).trans (add_le_add_left (hB _ a.2) _)
  exact mul_le_mul (le_abs_self C) (add_le_add_right this 1) (by positivity) (abs_nonneg C)
lemma combinatorics_graph_exists_lem_98 (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ v, MatrixLinearNs2128 D.L y v ∧ x = exp (ad D.L ℝ v) *ᵥ y ∧
    ∀ t, CoreArithmeticNs1730 D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v := by
  let V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) := ⟨⟨⟨{v | ∀ t, CoreArithmeticNs1730 D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v}, fun a b t r p q => by
    rw [mulVec_add, a t r p q, b t r p q]⟩, fun t _ _ _ => mulVec_zero t⟩, fun c v a t r p q => by rw [mulVec_smul, a t r p q]⟩
  have s : Lie.Sub D.L V := fun u a v b t r p q => (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 r.1.2 u v).trans (by rw [a t r p q, b t r p q]; rfl)
  obtain ⟨Y, a, b, c⟩ := MatrixLinearNs806.MatrixLinearNs2232.matrix_linear_exists_of_submodule_lem_46 hy s (s y fun _ _ _ => id) hx (V.sub_mem (fun _ _ p _ => p) fun _ _ _ => id)
  exact ⟨Y, b, c, a⟩
lemma artin_galois_exists_of_submodule_lem (hy : y ∈ D.X) : IsPreconnected {g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y} := by
  have Q := (matrix_linear_mem_lem_2604 hy).2
  change (D.exp_norm_exists_lem_6 y).PosDef at Q
  have u := Q.det_pos.ne'.isUnit
  have K : IsCompact {g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y} := (cont_compact_abs_le_lem hy 0).of_isClosed_subset (closed_mem_lem_8.inter (isClosed_eq
    (continuous_id.matrix_mulVec continuous_const) continuous_const)) fun g a => ⟨a.1, by simp [derivDef_10, euclid_norm_eq_lem_8, a.2]⟩
  have o : ∀ k ∈ {g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y}, kᵀ * D.exp_norm_exists_lem_6 y * k = D.exp_norm_exists_lem_6 y := fun k a => by
    have := CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 (closed_abs_eq_lem_4 (matrix_eventually_lem a.1)).1 (k *ᵥ y)
    rw [(core_arithmetic_eq_lem_15496 (closed_abs_eq_lem_4 a.1)).core_arithmetic_mem_lem_6, a.2, nonsing_inv_nonsing_inv _ (closed_abs_eq_lem_4 a.1).1.1] at this
    exact (mul_assoc _ _ _).trans this.symm
  let S := fun A : Set (CoreArithmeticNs1920 D.n ℝ) => Prod.fst '' {p : CoreArithmeticNs1920 D.n ℝ × ↥({g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y} ∩ A) |
    (p.2.1 * p.1)ᵀ * D.exp_norm_exists_lem_6 y = D.exp_norm_exists_lem_6 y * (p.2.1 * p.1) ∧ ∀ v, 0 ≤ v ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (p.2.1 * p.1) *ᵥ v}
  have cl : ∀ A, IsClosed A → IsClosed (S A) := fun A a => by
    have := isCompact_iff_compactSpace.1 (K.inter_right a)
    have c : Continuous fun p : CoreArithmeticNs1920 D.n ℝ × ↥({g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y} ∩ A) => p.2.1 * p.1 :=
      (continuous_subtype_val.comp continuous_snd).matrix_mul continuous_fst
    refine isClosedMap_fst_of_compactSpace _ (IsClosed.and (isClosed_eq (c.matrix_transpose.matrix_mul continuous_const)
      (continuous_const.matrix_mul c)) ?_)
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_const.dotProduct
      (continuous_const.matrix_mulVec (c.matrix_mulVec continuous_const)))
  have ne : ∀ A, ({g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y} ∩ A).Nonempty → (CoreArithmeticNs4008 D ∩ S A).Nonempty := fun A ⟨k, a⟩ =>
    ⟨k⁻¹, matrix_eventually_lem a.1.1, (k⁻¹, ⟨k, a⟩), by
      simp only [Set.mem_setOf_eq, (core_arithmetic_eq_lem_15496 (closed_abs_eq_lem_4 a.1.1)).e, transpose_one, one_mul, mul_one, one_mulVec, true_and]
      exact Q.posSemidef.dotProduct_mulVec_nonneg, rfl⟩
  refine isPreconnected_closed_iff.2 fun A B a b polynomial_rings_iff_lem_290 norm_le_lem matrix_linear_le_lem_1332 => ?_
  obtain ⟨g, m, ⟨⟨_, k⟩, p, rfl⟩, ⟨_, k'⟩, p', rfl⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _ (cl A a) (cl B b)
    (fun g (m : g ∈ CoreArithmeticNs4008 D) => by
      obtain ⟨v, p, e, -⟩ := combinatorics_graph_exists_lem_98 hy ((closed_abs_eq_lem_4 (matrix_eventually_lem m)).2 y hy)
      have s : (D.exp_norm_exists_lem_6 y * exp (-ad D.L ℝ v)).PosDef := (p.ex (matrix_linear_mem_lem_2604 hy)).2.2.1
      have k : exp (-ad D.L ℝ v) * g⁻¹ ∈ {g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y} := ⟨matrix_linear_mem_lem_2124 (matrix_linear_eq_lem_11984 v ▸ matrix_linear_mem_lem_1518 (-v)) (matrix_eventually_lem m), by
        rw [← mulVec_mulVec, e, mulVec_mulVec, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _), one_mulVec]⟩
      have z : ∀ A (c : _ ∈ A), g ∈ S A := fun A c => ⟨(g, ⟨_, k, c⟩), by
        simp only [Set.mem_setOf_eq, mul_assoc, (core_arithmetic_eq_lem_15496 (closed_abs_eq_lem_4 m)).e', mul_one, mulVec_mulVec]
        exact ⟨by simpa [Q.1.eq, show (D.exp_norm_exists_lem_6 y)ᵀ = _ from Q.1.eq] using s.1.eq, s.posSemidef.dotProduct_mulVec_nonneg⟩, rfl⟩
      exact (polynomial_rings_iff_lem_290 k).imp (z A) (z B)) (ne A norm_le_lem) (ne B matrix_linear_le_lem_1332)
  have z : ∀ k g, k ∈ {g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y} → (k * g)ᵀ * D.exp_norm_exists_lem_6 y = D.exp_norm_exists_lem_6 y * (k * g) →
      D.exp_norm_exists_lem_6 y * (k * g * (k * g)) = gᵀ * D.exp_norm_exists_lem_6 y * g := fun k g a e => by
    rw [← mul_assoc, ← e, transpose_mul, mul_assoc gᵀ, mul_assoc gᵀ, ← mul_assoc _ k, o k a, mul_assoc]
  have e := ((isUnit_iff_isUnit_det _).2 (closed_abs_eq_lem_4 m).1.1).mul_right_cancel (matrix_linear_eq_lem_1270 Q p.1 p'.1 p.2 p'.2
    (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel ((z _ _ k.2.1 p.1).trans (z _ _ k'.2.1 p'.1).symm)))
  exact ⟨k, k.2.1, k.2.2, (show k.1 = k'.1 from e) ▸ k'.2.2⟩
open scoped Matrix.Norms.Operator in
lemma matrix_linear_eventually_lem_72 (a : CoreArithmeticNs1730 D t) (tt : t * t = 1) {O : Set (CoreArithmeticNs1920 D.n ℝ)} (hO : O ∈ 𝓝 1) :
    ∀ᶠ l in 𝓝 t, MatrixLinearNs34 D l → l * l = 1 → ∃ u ∈ CoreArithmeticNs4008 D ∩ O, l * u = u * t := by
  obtain ⟨c, s, hs⟩ := matrix_linear_eq_zero_lem_1580 (𝔸 := CoreArithmeticNs1920 D.n ℝ)
  have t0 : ∀ f : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ, Tendsto (fun x => ad D.L ℝ (f x)) (𝓝 0) (𝓝 0) := fun f =>
    closed_tendsto_abs_eq_lem.comp (f.continuous_of_finiteDimensional.tendsto' _ _ f.map_zero)
  have val_lt_lem_128 : ∀ x, exp (ad D.L ℝ (t *ᵥ x)) = t * exp (ad D.L ℝ x) * t := fun x => by
    rw [(core_arithmetic_eq_lem_15496 a).ad, Matrix.exp_conj _ _ ((isUnit_iff_isUnit_det t).2 a.1.1), inv_eq_right_inv tt]
  filter_upwards [((continuous_id.matrix_mul continuous_const).tendsto' t 1 tt).eventually (sum_ne_zero_of_abs_lem (((t0 t.mulVecLin).eventually hs).and
    (((t0 (-LinearMap.id)).eventually hs).and ((c.tendsto.comp (t0 ((2⁻¹ : ℝ) • LinearMap.id))).eventually
      (NormedSpace.exp_zero (𝔸 := CoreArithmeticNs1920 D.n ℝ) ▸ hO :)))))] with l k b matrix_linear_eq_lem_6526
  obtain ⟨x, ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩, e⟩ := k (N.CoreArithmeticNs322.matrix_linear_eq_lem_2506 b a.1)
  replace e : exp (ad D.L ℝ x) = l * t := e
  have e1 : exp (ad D.L ℝ (t *ᵥ x)) = exp (ad D.L ℝ (-x)) := by
    rw [val_lt_lem_128, matrix_linear_eq_lem_11984, e, mul_assoc, mul_assoc, tt, mul_one]
    exact left_inv_eq_right_inv (a := l * t) (by rw [mul_assoc, ← mul_assoc l, matrix_linear_eq_lem_6526, one_mul, tt]) (e ▸ core_arithmetic_eq_lem_19690 _)
  have e2 : t *ᵥ x = -x := matrix_inj_exists_lem D.mem (x1.symm.trans ((congrArg s e1).trans core_arithmetic_le_lem_5742))
  have matrix_linear_eq_lem_9940 := val_lt_lem_128 ((2⁻¹ : ℝ) • x)
  have matrix_linear_eq_lem_662 : exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) * exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = l * t := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← matrix_linear_eq_lem_7480, ← add_smul, ← e]; norm_num
  rw [mulVec_smul, e2, smul_neg, matrix_linear_eq_lem_11984] at matrix_linear_eq_lem_9940
  refine ⟨_, ⟨matrix_linear_mem_lem_1518 ((2⁻¹ : ℝ) • x), core_arithmetic_le_lem_5916⟩, ?_⟩
  have matrix_linear_eq_lem_8308 := core_arithmetic_eq_lem_19690 (ad D.L ℝ ((2⁻¹ : ℝ) • x))
  rw [matrix_linear_eq_lem_9940] at matrix_linear_eq_lem_8308
  generalize exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = u at matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308
  calc l * u = l * t * (t * u * t) * t := by rw [mul_assoc, mul_assoc (t * u), tt, mul_one, mul_assoc, ← mul_assoc t, tt, one_mul]
    _ = u * t := by rw [← matrix_linear_eq_lem_662, mul_assoc u, matrix_linear_eq_lem_8308, mul_one]

theorem mvpolyPolySumDef : IsPolynomialRingsIffPred := fun _ => ⟨closed_mem_lem_8, matrix_linear_mem_lem_1518, fun _ a => ⟨closed_abs_eq_lem_4 a, matrix_eventually_lem a, fun _ => matrix_linear_mem_lem_2124 a⟩,
  fun _ hO => eventually_nhdsWithin_iff.2 (sum_ne_zero_of_abs_lem hO), fun _ hy => ⟨cont_compact_abs_le_lem hy, artin_galois_exists_of_submodule_lem hy,
    fun _ hx => (combinatorics_graph_exists_lem_98 hy hx).imp fun _ h => ⟨(matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 hy)).2 h.1, h.2⟩, fun _ i _ => matrix_linear_eventually_lem_72 i.1 i.2.1⟩⟩

end PureShimura.CoreArithmeticNs3740.A
