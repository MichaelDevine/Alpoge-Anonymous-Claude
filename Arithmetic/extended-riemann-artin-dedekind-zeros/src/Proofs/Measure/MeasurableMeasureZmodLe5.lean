module
public import Proofs.Measure.MeasureZmodPrime74
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasurePolyFilterEq5
public import Proofs.Measure.MeasurePolyTendstoEq
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasureIntegrableIntegralEq68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

theorem nnreal_le_lem_83 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (μ : ℝ) : aux_sym_9676 U μ ≤ (p : ℝ≥0) := by
  unfold aux_sym_9676
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

theorem of_nnreal_lem_302 {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) : aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · show t • a m μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB m μ)
  · show t • a (m + 1) μ ≤ t • a m μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd m μ)
  · show t • a m = 0
    rw [hz m hm', _root_.smul_zero]

theorem of_measurable_nnreal_lem_32 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : nnrealDef_51 n y) : auxDef_3059 n (aux_sym_10075 y U) := by
  intro i
  refine ⟨fun m => (measurable_real_toNNReal.indicator hU).const_smul (y i m),
    ⟨y i 0 * p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show y i m • aux_sym_9676 U μ ≤ y i 0 * p
    rw [smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.zero_le m)) (nnreal_le_lem_83 hUI μ)
  · show y i (m + 1) • aux_sym_9676 U μ ≤ y i m • aux_sym_9676 U μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.le_succ m)) le_rfl
  · show y i m • aux_sym_9676 U = 0
    rw [hy.2 i m hm, _root_.zero_smul]

theorem of_measurable_lem_28 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) : auxDef_3059 n (auxDef_280 r n (aux_sym_9676 U)) := by
  intro i
  have hb : aux_sym_9833.AuxNs5949 n (aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) :=
    aux_sym_9833.Cone.aux_lem_15404 (measurable_real_toNNReal.indicator hU) ⟨p, nnreal_le_lem_83 hUI⟩ le_rfl
  show aux_sym_9833.AuxNs5949 n ((r - (i : ℕ)) • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U))
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  exact of_nnreal_lem_302 hb _

variable {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem aux_eq_lem_14643 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (g : auxDef_4947) (v : ℤ) :
    g • zmodDef_34 S n a Z v = zmodDef_34 S n a (aux_decl_574 g Z) v := by
  unfold zmodDef_34
  rw [(aux_sym_9833.Cone.aux_lem_11819 S ha).eqv g _ (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)]
  rfl

theorem aux_eq_lem_5904 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (g : auxDef_4947) :
    g • zmodDef_173 S n a Z = zmodDef_173 S n a (aux_decl_574 g Z) := by
  unfold zmodDef_173
  exact (aux_sym_9833.Cone.aux_lem_11819 S fun i => ha (Fin.rev i)).eqv g Z aux_sym_5944

theorem aux_eq_lem_5785 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (g : auxDef_4947) (v : AuxNs269) :
    g • zmodDef_159 S n a Z v = zmodDef_159 S n a (aux_decl_574 g Z) v := by
  cases v with
  | none => exact aux_eq_lem_5904 S ha aux_sym_5944 g
  | some v => exact aux_eq_lem_14643 S ha aux_sym_5944 g v

theorem aux_eq_lem_3557 (g : auxDef_4947) (η : aux_sym_3096 p W.M) (s : OnePoint (aux_sym_7932 p)) :
    (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η).aux_sym_347 s = g • η.aux_sym_347 s := by
  rw [AuxNs4528.aux_eq_lem_14799]
  rfl

theorem aux_eq_lem_1437 (g : auxDef_4947) (η : aux_sym_3096 p W.M) (s : OnePoint (aux_sym_7932 p)) (z : W.M.F) :
    AuxNs4528.aux_sym_281 s (g • z) (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η) = AuxNs4528.aux_sym_281 s z η :=
  AuxNs4528.aux_eq_lem_3652 η s z (W.act.hom g) (W.fld_1840 g Unit)

theorem aux_eq_lem_4617 (g : auxDef_4947) (z : W.M.F) :
    AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) (AuxNs4528.aux_sym_2745 _ z : aux_sym_3096 p W.M) = (AuxNs4528.aux_sym_2745 _ (g • z) : aux_sym_3096 p W.M) :=
  AuxNs4528.aux_eq_lem_763 _ _ fun s => by rw [aux_eq_lem_3557, AuxNs4528.aux_eq_lem_12057, AuxNs4528.aux_eq_lem_12057]

theorem aux_eq_lem_15366 (g : auxDef_4947) (η η' : aux_sym_3096 p W.M) :
    aux_sym_6129 (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η) (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η') = aux_sym_6129 η η' := by
  unfold AuxNs4528.hom
  exact aux_sym_6440.aux_eq_lem_433 _ _ _ (aux_sym_8690.aux_eq_lem_10960 _ _) η η'

theorem aux_eq_lem_7403 (g : auxDef_4947) (η : aux_sym_3096 p W.M) : aux_sym_2804 (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η) = aux_sym_2804 η := by
  unfold AuxNs4528.hom
  exact (aux_sym_6440.aux_le_lem_396 _ _ _ η η).2

theorem aux_eq_lem_631 (g : auxDef_4947) (z : W.M.F) (η : aux_sym_3096 p W.M) :
    aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (g • z) : aux_sym_3096 p W.M) (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η) = aux_sym_6129 (AuxNs4528.aux_sym_2745 _ z) η := by
  rw [← aux_eq_lem_4617, aux_eq_lem_15366]

theorem aux_eq_lem_13201 (g : auxDef_4947) (u : W.M.F) (η : aux_sym_3096 p W.M) :
    aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u : aux_sym_3096 p W.M) (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η) = aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (g⁻¹ • u)) η := by
  rw [← aux_eq_lem_631 g (g⁻¹ • u) η, smul_inv_smul]

theorem aux_le_lem_1842 (g : auxDef_4947) (η : aux_sym_3096 p W.M) : (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η).aux_sym_235 ≤ η.aux_sym_235 := by
  unfold AuxNs4528.aux_sym_235 AuxNs4528.hom
  refine lintegral_mono fun a => ?_
  rw [aux_sym_6440.aux_sym_824]
  exact aux_sym_8690.aux_le_lem_6986 _ _ _

theorem of_measurable_zmod_lem_6 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {Z Z' : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) {g : auxDef_4947}
    (hg : aux_decl_574 g Z = Z') {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 n c) {η : aux_sym_3096 p W.M}
    (hη : ZmodNnrealStruct2 S n U Z v₀ c η) : ZmodNnrealStruct2 S n U Z' v₀ c (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η) := by
  subst hg
  have h_step_14040 : ∀ {y : Fin (r + 1) → ℕ → ℝ≥0}, nnrealDef_51 n y → auxDef_3059 n (aux_sym_10075 y U) := fun hy => of_measurable_nnreal_lem_32 hU hUI hy
  have hD := aux_le_lem_1842 g η
  refine ⟨ne_top_of_le_ne_top hη.aux_sym_4288 hD, fun s => ?_, fun u hu => ?_, fun B => ?_, ?_, fun y hy hgy => ?_,
    fun aux_sym_3898 => ?_, fun hf => ?_, fun hf x hx => ?_, fun hf y hy hfy hgy => ?_, fun hf y hy hfy v => ?_,
    fun hi v => ?_, fun hi v y hy hgy => ?_⟩
  · rw [aux_eq_lem_3557]
    exact (hη.fix s).smul g
  · rw [aux_eq_lem_13201 g]
    obtain ⟨I, hI⟩ := hu
    exact hη.pos _ ((hI.smul g⁻¹).aux_lem_32935 ((aux_sym_1069.of_finset_lem_390 I).aux_decl_574 g⁻¹))
  · rw [aux_eq_lem_13201 g, show g⁻¹ • B.aux_sym_191 W = (B.move g⁻¹).aux_sym_191 W from (mul_smul g⁻¹ B.g _).symm]
    exact hη.neg _
  · rw [aux_eq_lem_7403]
    exact hη.aux_sym_9005
  · rw [← aux_eq_lem_14643 S (h_step_14040 hy) aux_sym_5944, aux_eq_lem_1437]
    exact hη.con y hy hgy
  · rw [aux_eq_lem_3557, hη.fib aux_sym_3898, aux_eq_lem_14643 S (h_step_14040 hc) aux_sym_5944]
  · exact (ENNReal.toReal_mono hη.aux_sym_4288 hD).trans (hη.dg hf)
  · rw [← aux_eq_lem_5904 S (of_measurable_lem_28 hU hUI) aux_sym_5944, ← smul_comm g x, aux_eq_lem_1437]
    exact hη.nnreal_fld_6 hf x hx
  · rw [← aux_eq_lem_5904 S (h_step_14040 hy) aux_sym_5944, aux_eq_lem_1437]
    exact hη.fld_543 hf y hy hfy hgy
  · rw [← aux_eq_lem_5785 S (h_step_14040 hy) aux_sym_5944, aux_eq_lem_631]
    exact hη.gen hf y hy hfy v
  · rw [aux_eq_lem_3557, hη.fld_2704 hi v, aux_eq_lem_5785 S (h_step_14040 hc) aux_sym_5944]
  · rw [← aux_eq_lem_14643 S (h_step_14040 hy) aux_sym_5944, aux_eq_lem_1437]
    exact hη.fld_1273 hi v y hy hgy

end aux_sym_10207.AuxNs829.AuxNs2881
