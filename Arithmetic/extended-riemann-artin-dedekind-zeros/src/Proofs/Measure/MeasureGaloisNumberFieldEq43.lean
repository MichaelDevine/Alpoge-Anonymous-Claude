module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Matrix.MatrixDetIdealLe
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Metric.DistNnrealEq8

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs316.AuxNs1797

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833 aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p} (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S)

theorem aux_eq_lem_2711 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (h : AuxStruct209 M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.aux_sym_347 (a • q) = h.aux_sym_347 q := by
  apply aux_sym_6440.ext
  funext b
  simp only [aux_sym_10033.AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
  exact aux_sym_10033.AuxNs4727.aux_eq_lem_6979 _ q ha

theorem aux_lem_30311 (a k n Or X : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    (a⁻¹ * (k⁻¹ * n)) ^ 2 + (n / (k * a)) ^ 2 - 2 * ((n ^ 2 / k - Or - 0 * X) / (k * a ^ 2)) =
      (2 * Or / k) / a ^ 2 := by
  field_simp
  ring

theorem dist_le_lem_279 {Or : ℝ}
    (hOr : ∀ q, 2 * auxDef_5197 sc g ≤ q → S.res.aux_sym_83 D.cur.D.aux_sym_228 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc (D.aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.aux_sym_7877.τ) (some (.inr ()), D.aux_sym_7877.τ))
      D.aux_sym_7877.V x) :
    dist (D.auxDef_261.aux_sym_347 OnePoint.infty) (S.aux_sym_27 x) ≤ D.aux_sym_2174 + √(2 * Or / D.cur.k) / D.aux_sym_7877.aux_sym_998 := by
  set Z := S.res with aux_sym_5944
  set h := D.cur.D.aux_sym_228 with hh
  set k := D.cur.k with h_step_4589
  set a : ℝ≥0 := D.aux_sym_7877.aux_sym_998.toNNReal with h_step_39045
  have hβ := g.fld_2271
  have h_step_5902 : g.β ≤ D.aux_sym_7877.aux_sym_998 := D.aux_sym_7877.fld_529
  have h_step_47831 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ h_step_5902
  have h_step_19706 : (a : ℝ) = D.aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_47831.le
  have ha : 0 < a := by rw [← NNReal.coe_pos, h_step_19706]; exact h_step_47831
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_969 : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
      calc (2 : ℝ) ≤ 100 := by norm_num
        _ ≤ sc.T := hT
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ (⌈sc.T ^ 60⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    rw [h_step_4589, D.cur.hk]
    exact_mod_cast h2
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set aux_sym_3479 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with h_step_56129
  have h_step_47234 : aux_sym_3479.det = 1 := by simp [h_step_56129, Matrix.det_fin_two]
  have hgx : aux_sym_3479.map p.1.ι = aux_sym_439 (OnePoint.infty : OnePoint (aux_sym_7243 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_step_56129, aux_sym_439]
  have aux_sym_6647 : aux_sym_1536 (toF aux_sym_3479 : Matrix (Fin 2) (Fin 2) L) = (-1 : L) • ((1, 0) : L × L) := by
    simp [h_step_56129, aux_sym_1536, toF]
  have hoff : D.cur.D.aux_sym_10349 (aux_sym_1536 (toF aux_sym_3479 : Matrix (Fin 2) (Fin 2) L)) := by
    rw [aux_sym_6647]
    refine ⟨by simp, fun v => ?_⟩
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, D.cur.hg v, auxDef_653, toF]
  have h_step_23817 : h.aux_sym_347 (aux_sym_1536 (toF aux_sym_3479 : Matrix (Fin 2) (Fin 2) L)) = h.aux_sym_347 (1, 0) := by
    rw [aux_sym_6647]; exact aux_eq_lem_2711 h _ (by norm_num)
  have hR : ∀ v, D.cur.D.R v ≤ D.aux_sym_7877.R₀ := fun v => (D.cur.hR v).le
  have h_step_8652 : Z.aux_sym_83 h OnePoint.infty (max (2 * (D.aux_sym_7877.R₀ + 3)) (2 * auxDef_5197 sc g)) ≤ Or :=
    hOr _ (le_max_right _ _)
  set u : w.W.M.F := (k : ℝ≥0)⁻¹ • h.aux_sym_347 (1, 0) with hu
  set Φ := a⁻¹ • Z.auxDef_6224 u with hΦ
  have h_step_21578 : a • Φ = Z.auxDef_6224 u := by rw [hΦ, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he : dist (Z.auxDef_6224 ((k : ℝ≥0)⁻¹ • h.aux_sym_347 (aux_sym_1536 (toF aux_sym_3479 : Matrix (Fin 2) (Fin 2) L)))) (a • Φ) ≤ 0 := by
    rw [h_step_23817, h_step_21578, dist_self]
  have key := aux_sym_5890.dist_le_of_matrix_det_lem Z D.cur.D aux_sym_969 hR ha h_step_47234 hgx hoff (le_max_left _ _) h_step_8652 he
  rw [h_step_23817] at key
  have h_step_52423 : aux_sym_2804 Φ = (a : ℝ)⁻¹ * ((k : ℝ)⁻¹ * aux_sym_2804 (h.aux_sym_347 (1, 0))) := by
    rw [hΦ, aux_sym_10020.aux_eq_lem_14871, (aux_sym_5890.aux_eq_lem_3563 Z u).2, hu, aux_sym_10020.aux_eq_lem_14871]
    simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_16964 : aux_sym_2804 (Z.aux_decl_713 h k a) = aux_sym_2804 (h.aux_sym_347 (1, 0)) / ((k : ℝ) * a) := by
    rw [aux_sym_5890.eq_of_nnreal_lem_68, aux_sym_5890.aux_eq_lem_10174 Z h (p := ((1, 0) : L × L)) (by simp)]
  rw [h_step_52423, h_step_16964] at key
  have aux_sym_4918 : dist ((Z.aux_decl_713 h k a).aux_sym_347 OnePoint.infty) Φ ^ 2 ≤ (2 * Or / k) / (a : ℝ) ^ 2 := by
    exact key.trans (le_of_eq (aux_lem_30311 (a : ℝ) (k : ℝ) (aux_sym_2804 (h.aux_sym_347 (1, 0))) Or (aux_sym_2804 (Z.auxDef_9229 h))
      (NNReal.coe_pos.2 ha).ne' h_step_17142.ne'))
  have aux_sym_1538 : dist ((Z.aux_decl_713 h k a).aux_sym_347 OnePoint.infty) Φ ≤ √(2 * Or / k) / a := by
    have hs : √((2 * Or / k) / (a : ℝ) ^ 2) = √(2 * Or / k) / a := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg a)]
    rw [← hs, ← abs_of_nonneg (dist_nonneg (x := (Z.aux_decl_713 h k a).aux_sym_347 OnePoint.infty) (y := Φ))]
    exact Real.abs_le_sqrt aux_sym_4918
  have hfi : dist ((k : ℝ≥0)⁻¹ • (h.aux_sym_347 (1, 0)).aux_sym_2728) (a • x) ≤ g.β / sc.T ^ 9 := D.cur.fld_2814 x hx
  have h_step_47938 : |(h.aux_sym_347 (1, 0)).aux_sym_181| ≤ k * g.β / sc.T ^ 100 := D.cur.mean (1, 0) (by simp)
  have h_step_46732 : dist u ((k : ℝ≥0)⁻¹ • (h.aux_sym_347 (1, 0)).aux_sym_2728) = (k : ℝ)⁻¹ * |(h.aux_sym_347 (1, 0)).aux_sym_181| := by
    rw [hu, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, AuxNs57.dist_eq_lem_154]
    simp
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_5649 : 0 < sc.T ^ 9 := pow_pos aux_sym_4786 9
  have h_step_49552 : sc.T ^ 9 ≤ sc.T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_54074 : dist u (a • x) ≤ 2 * g.β / sc.T ^ 9 := by
    have h1 := dist_triangle u ((k : ℝ≥0)⁻¹ • (h.aux_sym_347 (1, 0)).aux_sym_2728) (a • x)
    have h2 : (k : ℝ)⁻¹ * |(h.aux_sym_347 (1, 0)).aux_sym_181| ≤ g.β / sc.T ^ 9 := by
      calc (k : ℝ)⁻¹ * |(h.aux_sym_347 (1, 0)).aux_sym_181| ≤ (k : ℝ)⁻¹ * (k * g.β / sc.T ^ 100) :=
            mul_le_mul_of_nonneg_left h_step_47938 (inv_nonneg.2 h_step_17142.le)
        _ = g.β / sc.T ^ 100 := by field_simp
        _ ≤ g.β / sc.T ^ 9 := div_le_div_of_nonneg_left hβ.le h_step_5649 h_step_49552
    rw [h_step_46732] at h1
    have : 2 * g.β / sc.T ^ 9 = g.β / sc.T ^ 9 + g.β / sc.T ^ 9 := by ring
    linarith
  have aux_sym_5488 : dist Φ (Z.auxDef_6224 x) ≤ D.aux_sym_2174 := by
    have h1 : (a : ℝ) * dist Φ (Z.auxDef_6224 x) ≤ 2 * g.β / sc.T ^ 9 := by
      rw [← aux_sym_10020.dist_eq_of_nnreal_lem, h_step_21578, ← aux_sym_5890.eq_of_nnreal_lem_449]
      exact (aux_sym_5890.dist_le_lem_162 Z _ _).trans h_step_54074
    have h2 : (a : ℝ) * dist Φ (Z.auxDef_6224 x) ≤ (a : ℝ) * (2 / sc.T ^ 9) := by
      refine h1.trans ?_
      rw [mul_div_assoc', mul_comm (a : ℝ) 2]
      exact div_le_div_of_nonneg_right (by rw [h_step_19706]; linarith) h_step_5649.le
    have h3 := le_of_mul_le_mul_left h2 (NNReal.coe_pos.2 ha)
    refine h3.trans (le_of_eq_of_le rfl ?_)
    unfold aux_sym_2505.aux_sym_2174
    have hz : sc.T ^ (-9 : ℤ) = (sc.T ^ 9)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz]
    have : 0 < (sc.T ^ 9)⁻¹ := inv_pos.2 h_step_5649
    rw [div_eq_mul_inv]
    linarith
  have hξ : D.auxDef_261 = Z.aux_decl_713 h k a := rfl
  have h_step_23599 : S.aux_sym_27 x = Z.auxDef_6224 x := rfl
  rw [hξ, h_step_23599, ← h_step_19706]
  calc dist ((Z.aux_decl_713 h k a).aux_sym_347 OnePoint.infty) (Z.auxDef_6224 x)
      ≤ dist ((Z.aux_decl_713 h k a).aux_sym_347 OnePoint.infty) Φ + dist Φ (Z.auxDef_6224 x) := dist_triangle _ _ _
    _ ≤ √(2 * Or / k) / a + D.aux_sym_2174 := add_le_add aux_sym_1538 aux_sym_5488
    _ = D.aux_sym_2174 + √(2 * Or / k) / a := add_comm _ _

end aux_sym_10207.AuxNs316.AuxNs1797
