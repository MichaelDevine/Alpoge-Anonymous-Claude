import Proofs.Matrix.MatrixSubgroupComplex10
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixComplexFilter22
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.H
open Matrix Complex Filter Topology
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364 auxDef_10560 aux_sym_4497 aux_sym_5701 aux_sym_9538)
open N (AuxNs120 complexDef_122)
open N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4)
open aux_sym_10665.Y (aux_sym_489 aux_lem_340 aux_sym_8472 aux_lem_30529 aux_lem_12298 of_complex_lem_42 norm_eq_of_complex_lem_15 aux_eq_lem_1009 mem_of_subalgebra_complex_lem_2 aux_eq_lem_5899 complex_analytic_of_eventually_lem_3 aux_sym_9676)
open aux_sym_10665.P (aux_sym_8275 aux_eq_lem_10405 aux_sym_4150)
open U
open scoped N.aux_sym_10325
theorem aux_lem_15102 (u : AuxNs3390) (aux_sym_783 : AuxNs4740) (qx : complexDerivTendstoDef) : AuxNs5200 := fun n => by
  obtain ⟨c₂, -, aux_sym_783⟩ := aux_sym_783 n
  obtain ⟨c₃, -, ry⟩ := aux_lem_10301 n
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u (c₂ + (c₃ + 4)) n
  refine ⟨c, fun D X l s d Γ Y t B k κ f v a tt ⟨q, q0, aux_sym_1323, aux_sym_9054⟩ aux_sym_5270 hf b y m aux_sym_4826 => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + Y + B + k + κ) l s (d.trans (by exact_mod_cast (by omega : X ≤ X + Y + B + k + κ))) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := aux_lem_29334 a
  have aux_sym_3391 : matrixDef_334 T t := ⟨q, q0, by omega, aux_sym_9054⟩
  have e := aux_eq_lem_15580 (by omega) S r.1 aux_sym_3391 m.2
  obtain ⟨P, b', ψ, -, K, aux_sym_5223⟩ := log_eq_lem_75 S
  have ex : aux_sym_1372 t *ᵥ x = x := by
    have := aux_eq_lem_1221 (h := -h) r.1 (by rw [mulVec_neg, e]) m.2
    rwa [aux_sym_5223, aux_decl_16] at this
  obtain ⟨s', τ, κ', F, -⟩ := L.aux_lem_14089 _ D.L x (L.aux_sym_10142 K.1) h ((L.aux_lem_31058 D x K.1).2.1.ge S.pt.2.2.1)
  have s0 : 0 < s' := Nat.pos_of_ne_zero fun z => aux_sym_4826 (by
    subst z
    rw [S.pt.2.2.2, F.sum.trans (Fin.sum_univ_zero _), L.aux_eq_zero_lem_1359, NormedSpace.exp_zero, one_mulVec]
    exact K.aux_sym_8070 (by exact_mod_cast t2))
  obtain ⟨a', j, n1, aux_sym_6544⟩ := (aux_sym_783 D l T _ y x h s' τ κ' (by omega) S F).2.2.2 t s0 r tt aux_sym_3391 ex e
  have aux_sym_1183 := K.2.1
  have aux_sym_8380 : (0 : ℝ) < T ^ 2 := by positivity
  obtain ⟨β, p, p1, p2, -, aux_sym_2364⟩ := ry D l a' j (T ^ 2) y m.1 aux_sym_8380 (by
    rw [pow_add, mul_assoc, mul_le_iff_le_one_right (by positivity), pow_add] at aux_sym_6544
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (aux_le_lem_5953 le_rfl aux_sym_1183) (by positivity))
      (aux_eq_lem_9594 y _ ▸ (aux_sym_1771 m.1).aux_sym_4426 _)).trans aux_sym_6544)
  replace aux_sym_2364 : ∀ z : ℂ, -2 * T ^ 2 < z.im → complexDef_122 D (G a' (Pi.single j 1) z) y (β z) ∧
      aux_decl_156 D (β z) * ‖D.aux_sym_9256 (G a' (Pi.single j 1) z) y‖ ^ 2 = p z.im * aux_decl_156 D y := fun z h => by rw [aux_lem_22086]; exact aux_sym_2364 z h
  clear aux_sym_783 ry u
  obtain ⟨γ, g1, aux_sym_8244⟩ := aux_lem_13516 a' j
  obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero v.2.1.ne' g1
  have cm : ∀ z, Commute ((aux_sym_1372 t).map ofReal) (G a' (Pi.single j 1) z) := fun z => by
    have k : Commute ((aux_sym_1372 t).map ofReal) (D.aux_sym_905 (aux_sym_3459 (a'.N j))) := by
      rw [Commute, SemiconjBy, N.MatrixDetNs5.aux_eq_lem_5369, ← aux_decl_370, ← aux_decl_370, r.1.2, show aux_sym_1372 t *ᵥ _ = _ from n1]
    rw [aux_sym_6103, aux_eq_lem_2294]
    exact ((Commute.one_right _).add_right (k.smul_right _)).add_right (((k.pow_right 2).smul_right _).smul_right _)
  have fx : ∀ z : ℂ, -2 * T ^ 2 < z.im → β z ∈ aux_sym_4831 D (aux_sym_1372 t) := fun z hz => ⟨(aux_sym_2364 z hz).1.1, by
    have k := ((aux_decl_458 D).2.1 _ r).2
    have A := (aux_lem_12298 aux_sym_1524 m.1 (aux_lem_22736 _ _ z) (aux_sym_2364 z hz).1 (aux_lem_24750 r.1)).1 (k _ (aux_sym_2364 z hz).1.1)
    have B := k y m.1
    rw [m.2] at B
    rw [cm, ← aux_lem_12298 aux_sym_1524 m.1 (aux_lem_24750 r.1) B (aux_lem_22736 _ _ z)] at A
    exact (aux_lem_30529 aux_sym_1524 m.1 (aux_lem_22736 _ _ z) A).symm.trans (aux_lem_30529 aux_sym_1524 m.1 (aux_lem_22736 _ _ z) (aux_sym_2364 z hz).1)⟩
  have aux_sym_8218 : aux_sym_3395 (γ ^ w) * t = t * aux_sym_3395 (γ ^ w) := Matrix.ext fun i i' => by
    have := congrFun₂ (aux_sym_8244 w ▸ cm _ : Commute ((aux_sym_1372 t).map ofReal) (aux_sym_364 D (γ ^ w))).eq i i'
    simp only [mul_apply, map_apply, aux_sym_1372, aux_sym_364, aux_sym_3395, ofReal_ratCast] at this ⊢
    refine Rat.cast_injective (α := ℂ) ?_
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this.symm
  have aux_sym_6713 := pow_nonneg (aux_lt_lem_1105 m.1).le k
  have key : ∀ z : ℂ, -2 * T ^ 2 < z.im → ‖aux_sym_1963 a' (Pi.single j 1) k f y z * √(aux_decl_156 D y ^ k)‖ ^ 2 * p z.im ^ k ≤ 1 := fun z hz => by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt aux_sym_6713, mul_assoc, ← mul_pow, mul_comm (aux_decl_156 D y),
      ← (aux_sym_2364 z hz).2, aux_sym_10146 m.1 (aux_sym_2364 z hz).1, norm_eq_lem_86 m.1 (aux_sym_2364 z hz).1]
    exact pow_le_one₀ aux_le_lem_9931 (b _ (fx z hz))
  have w' : (0 : ℝ) < 6 * w := by positivity
  have Q := qx (fun z => aux_sym_1963 a' (Pi.single j 1) k f y z * √(aux_decl_156 D y ^ k)) (T ^ 2) (6 * w) (Real.exp k) aux_sym_8380 w'
    (fun z hz => ((complex_analytic_lem_136 m.1 (aux_sym_2364 z hz).1 hf.1.1).differentiableAt.mul_const _).differentiableWithinAt)
    (fun z hz => congrArg (· * _) (eq_of_complex_lem_89 m.1 (aux_sym_2364 z hz).1 (aux_lem_7335 aux_sym_9490) (aux_sym_8244 w) (hf.2 _ aux_sym_2416 aux_sym_8218 _ (fx z hz))))
    (fun z hz => by
      have aux_sym_5336 := key z (by linarith)
      rw [hz] at aux_sym_5336
      have aux_sym_5555 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p2 k) (sq_nonneg _)).trans aux_sym_5336
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at aux_sym_5555
      refine (abs_le_of_sq_le_sq' (aux_sym_5555.trans ?_) (Real.exp_pos _).le).2
      rw [← Real.exp_one_pow, pow_right_comm]
      exact pow_le_pow_left₀ zero_le_two (by nlinarith [Real.add_one_le_exp 1]) k)
    (by
      have l1 : Tendsto (fun z : ℂ => p z.im ^ k) (comap im atTop) atTop := (tendsto_pow_atTop aux_sym_5270.ne').comp (p1.comp tendsto_comap)
      refine squeeze_zero_norm' (a := fun z : ℂ => √((p z.im ^ k)⁻¹)) ?_ (by
        simpa only [Real.sqrt_zero, Pi.inv_apply] using l1.inv_tendsto_atTop.sqrt)
      filter_upwards [l1.eventually_gt_atTop 0, (tendsto_comap (f := im)).eventually_gt_atTop (-2 * T ^ 2)] with z aux_sym_7014 aux_sym_619
      exact Real.le_sqrt_of_sq_le (by rw [inv_eq_one_div, le_div_iff₀ aux_sym_7014]; exact key z aux_sym_619))
  rw [aux_eq_lem_14725 _ _ m.1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_add] at Q
  refine Q.trans (Real.exp_le_exp.2 ?_)
  have aux_sym_5336 : (k : ℝ) + κ ≤ T := by exact_mod_cast (by omega : k + κ ≤ T)
  have aux_sym_5555 : (w : ℝ) ≤ T := by exact_mod_cast (by have := aux_sym_3055.trans v.2.2; omega : w ≤ T)
  have : (k : ℝ) + κ ≤ 2 * Real.pi * T ^ 2 / (6 * w) := (le_div_iff₀ w').2 (by
    nlinarith [mul_le_mul aux_sym_5336 aux_sym_5555 w.cast_nonneg T.cast_nonneg, mul_le_mul_of_nonneg_right Real.pi_gt_three.le aux_sym_8380.le])
  linarith
theorem aux_lem_14205 : auxDef_1004 := fun _ u _ r q _ => aux_lem_15102 u r q
end aux_sym_6671.aux_sym_10278.H
