module
public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasureMatrixPrime12
public import Proofs.WittVector.MeasurableMeasureWitt2
public import Proofs.WittVector.MeasureWittMatrix10
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasurableMeasureZmod32
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurePolyFilterEq5
public import Proofs.Measure.MeasurePrimeFilterEq10
public import Proofs.Topology.FilterContinuousDistEqZero2
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Proofs.Measure.MeasureSubmoduleLinIndepLe5
import Proofs.Submodule.SubmoduleLinearMapZmod19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

namespace MeasureMatrixNs50

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

omit [W.IsDense] in
theorem aux_eq_lem_16602 (v : ℤ) : AuxNs269.aux_sym_283 p (some v) = ((v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  show ((algebraMap (ZMod p) (aux_sym_7932 p) (v : ZMod p) : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = _
  rw [map_intCast]

omit [W.IsDense] in
theorem aux_eq_lem_3397 : AuxNs269.aux_sym_283 p none = (OnePoint.infty : OnePoint (aux_sym_7932 p)) := rfl

omit [W.IsDense] in
theorem aux_eq_lem_14814 [DecidableEq (aux_sym_7932 p)] (v s : aux_sym_7932 p) :
    matrixDef_34 v • (s : OnePoint (aux_sym_7932 p)) = ((s + v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [matrixDef_34, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem aux_eq_lem_11857 {R : Type*} [CommRing R] (v : R) (y : Fin (r + 1) → R) : aux_sym_8814 (0 : R) (aux_sym_8814 v y) = aux_sym_8814 v y := by
  simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, zero_add]

variable {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
theorem zmod_eq_lem_107 (a : aux_decl_584 r) (v : ℤ) :
    zmodDef_34 S n a (fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω)) 0 = zmodDef_34 S n a Z v := by
  unfold zmodDef_34
  congr 1
  funext ω
  rw [Int.cast_zero, aux_eq_lem_11857]

theorem eq_of_nnreal_lem_541 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (t : ℝ≥0) (v : ℤ) :
    zmodDef_34 S n (t • a) Z v = t • zmodDef_34 S n a Z v := by
  unfold zmodDef_34
  exact aux_sym_9833.Cone.eq_of_nnreal_lem_142 S ha t (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)

theorem eq_of_nnreal_lem_108 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (t : ℝ≥0) :
    zmodDef_173 S n (t • a) Z = t • zmodDef_173 S n a Z := by
  unfold zmodDef_173
  exact aux_sym_9833.Cone.eq_of_nnreal_lem_142 S (fun i => ha (Fin.rev i)) t aux_sym_5944

theorem aux_eq_lem_10950 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (g : auxDef_4947) (v : ℤ) :
    g • zmodDef_34 S n a Z v = zmodDef_34 S n a (aux_decl_574 g Z) v := by
  unfold zmodDef_34
  rw [(aux_sym_9833.Cone.aux_lem_11819 S ha).eqv g _ (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)]
  rfl

omit [W.IsDense] in
theorem aux_eq_lem_3271 (g : auxDef_4947) (η : aux_sym_3096 p W.M) (s : OnePoint (aux_sym_7932 p)) :
    (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η).aux_sym_347 s = g • η.aux_sym_347 s := by
  rw [AuxNs4528.aux_eq_lem_14799]
  rfl

omit [W.IsDense] in
theorem aux_eq_lem_9781 (g : auxDef_4947) (η : aux_sym_3096 p W.M) (s : OnePoint (aux_sym_7932 p)) (z : W.M.F) :
    AuxNs4528.aux_sym_281 s (g • z) (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η) = AuxNs4528.aux_sym_281 s z η :=
  AuxNs4528.aux_eq_lem_3652 η s z (W.act.hom g) (W.fld_1840 g Unit)

omit [W.IsDense] in
theorem aux_eq_lem_1502 {η : aux_sym_3096 p W.M} {s : OnePoint (aux_sym_7932 p)} {z : W.M.F} {t : ℝ≥0} (ht : 0 < t)
    (hz : aux_sym_2804 z ^ 2 = aux_sym_2804 η ^ 2) (h : (t : ℝ) * aux_sym_2804 z ^ 2 ≤ AuxNs4528.aux_sym_281 s (t • z) η) : η.aux_sym_347 s = z := by
  have h2 := AuxNs4528.aux_le_lem_9326 η s (t • z)
  rw [aux_sym_1725] at h2
  have h3 : aux_sym_2804 z ^ 2 ≤ aux_sym_6129 z (η.aux_sym_347 s) :=
    le_of_mul_le_mul_left (h.trans h2) (by exact_mod_cast ht)
  apply aux_sym_10020.AuxNs3948.aux_eq_lem_10541
  rw [AuxNs4528.aux_eq_lem_8989, ← hz, aux_sym_876]
  linarith

end MeasureMatrixNs50

open MeasureMatrixNs50

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem aux_le_lem_8897 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    {η : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) (hic : auxDef_13596 p (aux_sym_10075 c U)) :
    (∀ v : AuxNs269, η.aux_sym_347 (AuxNs269.aux_sym_283 p v) = zmodDef_159 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) v) ∧
    ∀ (v : ℤ) y, nnrealDef_51 (m + 1) y → nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U) →
      primeSumDef p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) ≤
        AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) (zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) v) η := by
  classical
  obtain ⟨h_step_24159, -, h_step_14260, -, -, -⟩ := aux_le_lem_2634 S ι hφ hU hUI ok hξ hX hc hη
  obtain ⟨-, -, h_step_39157, -⟩ := nnreal_le_lem_35 S ι hφ hU hUI ok hξ hX hc hη hic.1
  have aux_sym_5944 : AuxNs2909 fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω := by
    have h := aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
        fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω := by
      funext ω l
      simp only [aux_sym_2772]
      rw [AuxNs1518.aux_lem_32901]
    rwa [e] at h
  set Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => aux_sym_2772 (m := m) ι r α ω with h_step_28647
  have hT : auxDef_3059 (m + 1) (aux_sym_10075 c U) := AuxNs6437.of_measurable_nnreal_lem_25 hc hU.measurableSet hUI
  set C : ℝ≥0 := ∑ i, c i 0 with hC
  set t : ℝ≥0 := (1 + C)⁻¹ with ht
  have aux_sym_9197 : (1 + C) ≠ 0 := by positivity
  have aux_sym_9449 : 0 < t := by rw [ht]; exact inv_pos.2 (pos_iff_ne_zero.2 aux_sym_9197)
  have hle : ∀ i j, t * c i j ≤ 1 := by
    intro i j
    calc t * c i j ≤ t * (1 + C) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc c i j ≤ c i 0 := hc.1 i (Nat.zero_le j)
            _ ≤ C := Finset.single_le_sum (f := fun i => c i 0) (fun _ _ => by positivity) (Finset.mem_univ i)
            _ ≤ 1 + C := le_add_self
      _ = 1 := by rw [ht]; exact inv_mul_cancel₀ aux_sym_9197
  have aux_sym_1270 : nnrealDef_51 (m + 1) (t • c) :=
    ⟨fun i a b hab => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hc.1 i hab) (by positivity),
      fun i j hj => by simp only [Pi.smul_apply, smul_eq_mul, hc.2 i j hj, mul_zero]⟩
  have h_step_19080 : aux_sym_10075 (t • c) U = t • aux_sym_10075 c U := by
    funext i j
    simp only [aux_sym_10075, Pi.smul_apply, smul_eq_mul, smul_smul]
  have h_step_31001 : nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 (t • c) U) := by
    intro i j μ _
    simp only [aux_sym_10075, Pi.smul_apply, smul_eq_mul]
    calc t * c i.castSucc j * aux_sym_9676 U μ ≤ 1 * aux_sym_9676 U μ := mul_le_mul_of_nonneg_right (hle _ _) (by positivity)
      _ = aux_sym_9676 U μ := one_mul _
      _ ≤ t * c i.succ j * aux_sym_9676 U μ + aux_sym_9676 U μ := le_add_self
  have h_step_23726 : auxDef_3059 (m + 1) (t • aux_sym_10075 c U) := h_step_19080 ▸ AuxNs6437.of_measurable_nnreal_lem_25 aux_sym_1270 hU.measurableSet hUI
  have h_step_11699 : η.aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = zmodDef_34 S (m + 1) (aux_sym_10075 c U) Z 0 := by
    have hnz : aux_sym_2804 (zmodDef_34 S (m + 1) (aux_sym_10075 c U) Z 0) ^ 2 = aux_sym_2804 η ^ 2 := by
      rw [h_step_14260, ← aux_sym_2604]
      exact aux_eq_lem_2989 S hT hT aux_sym_5944 (some 0)
    refine aux_eq_lem_1502 aux_sym_9449 hnz ?_
    have h := h_step_24159 (t • c) aux_sym_1270 h_step_31001
    have e : aux_sym_6129 (zmodDef_34 S (m + 1) (t • aux_sym_10075 c U) Z 0) (zmodDef_34 S (m + 1) (aux_sym_10075 c U) Z 0) =
        primeSumDef p (m + 1) (t • aux_sym_10075 c U) (aux_sym_10075 c U) := aux_eq_lem_2989 S h_step_23726 hT aux_sym_5944 (some 0)
    rw [h_step_19080, ← e, eq_of_nnreal_lem_541 S hT aux_sym_5944, aux_sym_1725, aux_sym_2604] at h
    exact h
  have h_step_51019 : η.aux_sym_347 OnePoint.infty = zmodDef_173 S (m + 1) (aux_sym_10075 c U) Z := by
    have hnz : aux_sym_2804 (zmodDef_173 S (m + 1) (aux_sym_10075 c U) Z) ^ 2 = aux_sym_2804 η ^ 2 := by
      rw [h_step_14260, ← aux_sym_2604]
      exact aux_eq_lem_2989 S hT hT aux_sym_5944 none
    refine aux_eq_lem_1502 aux_sym_9449 hnz ?_
    have hf : AuxNs3837 p (aux_sym_10075 (t • c) U) := by
      rw [h_step_19080]
      intro i j μ hμ
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hic.1 i j μ hμ) (by positivity)
    have h := h_step_39157 (t • c) aux_sym_1270 hf h_step_31001
    have e : aux_sym_6129 (zmodDef_173 S (m + 1) (t • aux_sym_10075 c U) Z) (zmodDef_173 S (m + 1) (aux_sym_10075 c U) Z) =
        primeSumDef p (m + 1) (t • aux_sym_10075 c U) (aux_sym_10075 c U) := aux_eq_lem_2989 S h_step_23726 hT aux_sym_5944 none
    rw [h_step_19080, ← e, eq_of_nnreal_lem_108 S hT aux_sym_5944, aux_sym_1725, aux_sym_2604] at h
    exact h
  have aux_sym_6778 : ∀ v : ℤ, ∃ g : auxDef_4947, aux_decl_574 g Z = fun ω => aux_sym_8814 (v : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v => AuxNs2796.aux_lem_28708 aux_sym_5944 (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)
  have h_step_142 : ∀ v : ℤ, η.aux_sym_347 ((v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = zmodDef_34 S (m + 1) (aux_sym_10075 c U) Z v := by
    intro v
    obtain ⟨g, hg⟩ := aux_sym_6778 v
    have h_step_27897 := eq_of_zmod_lem_387 S ι hφ hic hU hUI ok hξ hX hc hη hg
    have e1 : η.aux_sym_347 ((v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
        (AuxNs4528.aux_sym_1354 (matrixDef_34 (v : aux_sym_7932 p)) η).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
      rw [AuxNs4528.aux_eq_lem_2935, aux_eq_lem_14814, zero_add]
    rw [e1, ← h_step_27897, aux_eq_lem_3271, h_step_11699, aux_eq_lem_10950 S hT aux_sym_5944, hg, zmod_eq_lem_107]
  refine ⟨fun v => ?_, fun v y hy hgy => ?_⟩
  · cases v with
    | none => rw [aux_eq_lem_3397]; exact h_step_51019
    | some v => rw [aux_eq_lem_16602]; exact h_step_142 v
  · obtain ⟨g, hg⟩ := aux_sym_6778 v
    have h_step_27897 := eq_of_zmod_lem_387 S ι hφ hic hU hUI ok hξ hX hc hη hg
    have h_step_4636 : auxDef_3059 (m + 1) (aux_sym_10075 y U) := AuxNs6437.of_measurable_nnreal_lem_25 hy hU.measurableSet hUI
    have aux_sym_3994 : zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z v = g • zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z 0 := by
      rw [aux_eq_lem_10950 S h_step_4636 aux_sym_5944, hg, zmod_eq_lem_107]
    have e2 : AuxNs4528.aux_sym_281 ((v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (g • zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z 0) η =
        AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (g • zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z 0)
          (AuxNs4528.aux_sym_1354 (matrixDef_34 (v : aux_sym_7932 p)) η) := by
      rw [(AuxNs4528.aux_eq_lem_14563 (ξ := η) (η := η) (s := ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
        (z := g • zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z 0) (matrixDef_34 (v : aux_sym_7932 p))).2.2, aux_eq_lem_14814, zero_add]
    rw [aux_eq_lem_16602, aux_sym_3994, e2, ← h_step_27897, aux_eq_lem_9781]
    exact h_step_24159 y hy hgy

end aux_sym_10207.AuxNs829.AuxNs2881
