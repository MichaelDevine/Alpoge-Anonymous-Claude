module

public import Proofs.Measure.MeasurableMeasureIntegral92
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Polynomial.PolyMatrixDet56
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasureZmodPrime65
import Proofs.Measure.MeasureMatrixDet30
import Proofs.Measure.MeasurableMeasureFilter10
import Proofs.Matrix.MatrixLinIndepLinearMap4
import Proofs.Measure.MeasureFilterDistEq10
import Proofs.Measure.MeasureMatrixRingHom4
import Proofs.Measure.MeasureMatrixDetEq8
import Proofs.Measure.MeasurableAlgHomZmod
import Proofs.Measure.MeasureFilterDistLe15
import Proofs.ZMod.ZmodPrimeNnreal35
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFilterDist22
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureFilterDistLe16
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Matrix.MatrixZmodPrimeEq28
import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1257

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

section Digits

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)

theorem aux_lem_30377 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {F : aux_sym_1797 → σ → Γ} (hF : AuxNs2909 F)
    (α : σ) : AuxNs2909 fun ω => F ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α

theorem zmod_eq_lem_51 {r m n : ℕ} (hmn : m ≤ n) (v : ℤ) (x : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    aux_sym_27 p m (aux_sym_8814 (v : ZMod (p ^ n)) x i) = aux_sym_8814 (v : ZMod (p ^ m)) (fun l => aux_sym_27 p m (x l)) i := by
  simp only [zmod_eq_lem_170 hmn, aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_natCast,
    map_intCast]

theorem eq_of_zmod_lem_185 {r m n : ℕ} (hmn : m ≤ n) {a : aux_decl_584 r} (ha : auxDef_3059 m a) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) :
    zmodDef_159 S n a Z v = zmodDef_159 S m a (fun ω i => aux_sym_27 p m (Z ω i)) v := by
  cases v with
  | none =>
    simp only [zmodDef_159, zmodDef_173, aux_sym_9833.Cone.aux_decl_413]
    refine aux_eq_lem_11186 fun α _ => ?_
    exact (aux_sym_9833.Cone.aux_eq_lem_12799 S (ha (Fin.rev α)) hmn (aux_lem_30377 aux_sym_5944 α)).2
  | some u =>
    simp only [zmodDef_159, zmodDef_34, aux_sym_9833.Cone.aux_decl_413]
    refine aux_eq_lem_11186 fun α _ => ?_
    rw [(aux_sym_9833.Cone.aux_eq_lem_12799 S (ha α) hmn (aux_lem_30377 (aux_sym_10207.AuxNs829.AuxNs1417.of_zmod_lem_269 aux_sym_5944 _) α)).2]
    congr 1
    funext ω
    exact zmod_eq_lem_51 hmn u (Z ω) α

theorem of_nnreal_lem_57 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (k : ℕ) : AuxNs5949 n (k • a) := by
  have h := aux_sym_10207.AuxNs3354.of_nnreal_lem_244 ha (k : ℝ≥0)
  rwa [Nat.cast_smul_eq_nsmul] at h

theorem nnreal_indicator_of_measurable_lem {m : ℕ} {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥) :
    auxDef_3059 m (auxDef_280 m m (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i =>
  of_nnreal_lem_57 (aux_sym_10207.Filter.MeasurableMeasureNs29.aux_lem_15404 h_step_6528 m) _

theorem eq_of_nnreal_lem_439 {r n : ℕ} {a : aux_decl_584 r} (ha : auxDef_3059 n a) (c : ℝ≥0) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) : zmodDef_159 S n (c • a) Z v = c • zmodDef_159 S n a Z v := by
  cases v with
  | none => exact aux_sym_9833.Cone.eq_of_nnreal_lem_142 S (fun i => ha (Fin.rev i)) c aux_sym_5944
  | some u => exact aux_sym_9833.Cone.eq_of_nnreal_lem_142 S ha c (aux_sym_10207.AuxNs829.AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)

theorem of_finset_lem_70 {Γ : Type} {Z : aux_sym_1797 → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, aux_sym_34 Z (u i)) : aux_sym_34 Z (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have hl : ∀ i ∈ s.toList, aux_sym_34 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fun g _ => aux_sym_9332 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact AuxNs5947.aux_sym_459 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem of_measurable_zmod_lem_10 {κ r n : ℕ} (aux_sym_5807 : ℝ≥0) {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥)
    {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (hrn : r ≤ n) :
    aux_sym_34 Z (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) := by
  unfold zmodNnrealFinsetDef_6
  refine aux_sym_4249.AuxNs4096.AuxNs148.of_zmod_finset_lem_13 (fun x _ => of_finset_lem_70 _ _ fun k _ => ?_) _
  refine aux_sym_34.mono (aux_sym_10207.AuxNs829.aux_lem_4526 S (fun i => ?_) (aux_lem_30377 aux_sym_5944 k) _) fun ω ω' h => by rw [h]
  exact aux_sym_10207.AuxNs3354.of_nnreal_lem_244 (aux_sym_9833.Cone.MeasureZmodNs46.of_nnreal_lem_328 (nnreal_indicator_of_measurable_lem h_step_6528 i) hrn) _

theorem eq_of_measurable_zmod_lem {κ r n : ℕ} (hrn : r ≤ n) (aux_sym_5807 : ℝ≥0) {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥)
    {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z = zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 (fun ω k i => aux_sym_27 p r (Z ω k i)) := by
  unfold zmodNnrealFinsetDef_6
  congr 1
  funext x
  refine aux_eq_lem_11186 fun k _ => ?_
  exact eq_of_zmod_lem_185 S hrn (fun i => aux_sym_10207.AuxNs3354.of_nnreal_lem_244 (nnreal_indicator_of_measurable_lem h_step_6528 i) _) (aux_lem_30377 aux_sym_5944 k) _

theorem aux_eq_lem_5274 (v : Fin 3) : aux_sym_4323 (aux_sym_115 v) = 5 * (aux_decl_274 v).toNNReal := by
  apply NNReal.coe_injective
  fin_cases v <;> simp [aux_sym_4323, aux_sym_115, aux_decl_274, A, Real.coe_toNNReal'] <;> norm_num

theorem nnreal_finset_eq_of_measurable_lem {κ m : ℕ} (ϖ : ℝ≥0) {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥)
    {E : aux_sym_1797 → Fin κ → Fin (m + 1) → ZMod (p ^ m)} (hE : AuxNs2909 E) :
    aux_sym_312 p (zmodFinsetDef_21 p) (fun x => (ϖ * aux_sym_4323 (aux_sym_115 (zmodDef_246 p x))) • aux_sym_4518 Finset.univ fun k : Fin κ =>
      zmodDef_159 S m (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • aux_sym_9833.Cone.auxDef_5939 m (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun o => E o k) (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0)) = zmodNnrealFinsetDef_6 S (5 * ϖ) 𝒥 E := by
  unfold zmodNnrealFinsetDef_6
  congr 1
  funext x
  rw [aux_sym_670]
  refine aux_eq_lem_11186 fun k _ => ?_
  rw [show (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • aux_sym_9833.Cone.auxDef_5939 m (𝒥.indicator fun _ => (1 : ℝ≥0))) =
      auxDef_280 m m (𝒥.indicator fun _ => (1 : ℝ≥0)) from rfl,
    ← eq_of_nnreal_lem_439 S (nnreal_indicator_of_measurable_lem h_step_6528) _ (aux_lem_30377 hE k), aux_eq_lem_5274]
  congr 2
  ring

end Digits

section h_step_42027

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} [Fintype Γ]

theorem eq_of_nnreal_lem_410 (Z : aux_sym_1797 → Γ) (c : ℝ≥0) (z : W.M.F) : aux_decl_921 Z (c • z) = c • aux_decl_921 Z z := by
  have hp := dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 z
  have hp1 : aux_sym_34 Z (aux_decl_921 Z z) := hp.1
  have hp2 : aux_sym_6129 z (aux_decl_921 Z z) = aux_sym_2804 (aux_decl_921 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, aux_sym_34 Z u → aux_sym_6129 z u ≤ aux_sym_6129 (aux_decl_921 Z z) u := fun u hu => hp.2.2.1 u hu
  refine AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 ((aux_lem_5172 Z).1.smul c _ hp1)
    (fun v aux_sym_6589 => ?_) ?_
  · rw [aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_1725]
    exact mul_le_mul_of_nonneg_left (hp3 v aux_sym_6589) (NNReal.coe_nonneg c)
  · rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_3973, hp2]
    exact le_of_eq (by ring)

theorem eq_of_nnreal_lem_472 [W.IsDense] {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {u : W.M.F} (hu : aux_sym_34 X u) (θ c : ℝ≥0) :
    aux_sym_23 W (c * θ) (c • u) = c • aux_sym_23 W θ u := by
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have hcu : aux_sym_34 X (c • u) := (aux_lem_5172 X).1.smul c _ hu
  rw [aux_eq_lem_11924 hB hcu (c * θ), aux_eq_lem_11924 hB hu θ, mul_smul, ← aux_sym_10020.aux_sym_7451, eq_of_nnreal_lem_410]

end h_step_42027

section AuxNs1163

theorem of_zmod_prime_lem_15 {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) {τ : ℝ}
    {E : σ → aux_sym_1797 → ZMod (p ^ n)} {V : σ → aux_sym_1797 → ℤ} (h : AuxNs1163 τ E V) :
    AuxNs1163 τ (fun α ω => aux_sym_27 p m (E α ω)) V := by
  refine ⟨?_, fun α => le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun ω hω => ?_) (h.2 α)⟩
  · refine aux_sym_4249.AuxNs1028.AuxNs2364.aux_lem_15813 h.1 (fun x α => aux_sym_27 p m (x α)) (fun a b => ?_) (fun y => ?_)
    · funext α
      exact aux_sym_3771 hmn (a α) (b α)
    · refine ⟨fun α => ((y α).val : ZMod (p ^ n)), funext fun α => ?_⟩
      show aux_sym_27 p m (((y α).val : ℕ) : ZMod (p ^ n)) = y α
      rw [zmod_eq_lem_170 hmn, map_natCast, ZMod.natCast_zmod_val]
  · intro he
    apply hω
    show aux_sym_27 p m (E α ω) = aux_sym_4713 (p ^ m) (V α) ω
    rw [he]
    simp only [aux_sym_4713, zmod_eq_lem_170 hmn, map_intCast]

end AuxNs1163

end aux_sym_10207.Filter.AuxNs1257
