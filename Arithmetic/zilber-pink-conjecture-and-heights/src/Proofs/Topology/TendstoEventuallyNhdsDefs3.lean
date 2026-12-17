module

public import Proofs.Measure.MeasurePrimeTendsto2
public import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Topology.TendstoEventuallyNhds20

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs472
open AuxNs2793

structure AuxNs3481 (A : aux_sym_279) : Type 1 where
  P : Type
  [aux_sym_8069 : MetricSpace P]
  [aux_sym_6792 : AuxNs355 P]
  [aux_sym_7430 : MulAction aux_sym_4202 P]
  [h_step_20903 : IsIsometricSMul aux_sym_4202 P]
  o : P
  fld_1359 : ∀ g : aux_sym_4202, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] AuxNs3481.aux_sym_8069 AuxNs3481.aux_sym_6792 AuxNs3481.aux_sym_7430 AuxNs3481.h_step_20903

structure AuxNs3481.AuxNs263 {A : aux_sym_279} (T : AuxNs3481 A) : Prop where
  fld_1903 : ∀ (g : aux_sym_4202) y, T.ν (g • y) = g • T.ν y
  dist_fld_9 : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  dist_fld_11 : ∀ y, dist (T.ν y) T.o = aux_sym_10020.aux_sym_2804 y.aux_sym_2728
  aux_sym_1938 : ∀ y, AuxNs355.auxDef_7301 (T.b y)
  aux_sym_5405 : ∀ y, T.b y T.o = 0
  aux_sym_1544 : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  fld_1775 : ∀ (g : aux_sym_4202) y p, T.b (g • y) (g • p) = T.b y p
  aux_sym_2541 : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  aux_sym_10076 : ∀ y z, aux_sym_10020.aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ T.b y (T.ν z)
  dist_fld_8 : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + aux_sym_10020.aux_sym_2804 y ^ 2 - 2 * T.b y p

namespace AuxNs3481.AuxNs263
variable {A : aux_sym_279} {T : AuxNs3481 A} (h : T.AuxNs263)
include h

theorem aux_eq_lem_6797 : T.ν 0 = T.o := by
  have e := h.dist_fld_8 0 T.o
  simp only [dist_self, h.aux_sym_5405, aux_sym_10020.aux_eq_zero_lem_2150] at e
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := T.o) (y := T.ν 0)])).symm

theorem aux_sym_4556 (p : T.P) : T.b 0 p = 0 := by
  simpa [aux_sym_10020.nnreal_eq_zero_lem_2] using h.aux_sym_1544 0 0 p

theorem dist_le_lem_43 (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have e₁ := h.aux_sym_2541 y y' p T.o
  have e₂ := h.aux_sym_2541 y' y p T.o
  have e₃ := h.aux_sym_2541 y' 0 p q
  have e₄ := h.aux_sym_2541 y' 0 q p
  simp only [h.aux_sym_5405, h.aux_sym_4556, sub_zero, dist_comm y' y, dist_comm q p] at e₁ e₂ e₃ e₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dist_le_lem_175 (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.aux_sym_4556] using h.dist_le_lem_43 y 0 p p

end AuxNs3481.AuxNs263

variable {R : AuxNs6363} (S : AuxStruct10 R) (T : ℕ → AuxNs3481 S.A)

abbrev auxDef_12053 := AuxNs5997 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev AuxStruct28 := AuxNs5997 R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev AuxNs6770 := aux_sym_8508 R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}

theorem AuxStruct28.eventually_filter_le_lem_67 (g : aux_sym_7646) (p : AuxStruct28 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨C, hC.mono fun i hi => ?_⟩
  rwa [← (T i).fld_1359 (g i), dist_smul]

def AuxStruct28.aux_sym_192 (g : aux_sym_7646) (p : AuxStruct28 S T) : AuxStruct28 S T := ⟨fun i => g i • p.val i, p.eventually_filter_le_lem_67 g⟩
def AuxStruct28.aux_sym_363 : AuxStruct28 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem aux_eq_lem_7233 (g : aux_sym_7646) :
    ∃ F : AuxNs6770 S T → AuxNs6770 S T, ∀ p : AuxStruct28 S T, F (aux_sym_8508.mk p) = aux_sym_8508.mk (p.aux_sym_192 g) := by
  refine (aux_sym_8508.aux_lem_12589 (fun i (x : (T i).P) => g i • x) 1
    (fun i => (isometry_smul _ (g i)).lipschitzWith) ⟨0, .of_forall fun i => ?_⟩).imp
    fun F hF p => hF.2 p (p.aux_sym_192 g) fun _ => rfl
  simp [(T i).fld_1359]

def auxDef_9838 (g : aux_sym_7646) : AuxNs6770 S T → AuxNs6770 S T := (aux_eq_lem_7233 g).choose

theorem aux_eq_lem_534 (g : aux_sym_7646) (p : AuxStruct28 S T) : auxDef_9838 g (aux_sym_8508.mk p) = aux_sym_8508.mk (p.aux_sym_192 g) :=
  (aux_eq_lem_7233 g).choose_spec p

theorem aux_eq_lem_11838 (p : AuxNs6770 S T) : auxDef_9838 1 p = p := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  rw [aux_eq_lem_534]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => one_smul _ (p.val i))

theorem aux_eq_lem_13335 (g h : aux_sym_7646) (p : AuxNs6770 S T) : auxDef_9838 (g * h) p = auxDef_9838 g (auxDef_9838 h p) := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  rw [aux_eq_lem_534, aux_eq_lem_534, aux_eq_lem_534]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))

theorem aux_lem_23062 (g : aux_sym_7646) : Isometry (auxDef_9838 g : AuxNs6770 S T → AuxNs6770 S T) := by
  refine Isometry.of_dist_eq fun p q => ?_
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 q
  rw [aux_eq_lem_534, aux_eq_lem_534, aux_sym_8508.dist_eq_lem_2, aux_sym_8508.dist_eq_lem_2]
  congr 1
  funext i
  exact congrArg _ (dist_smul (g i) (p.val i) (q.val i))

instance : MulAction aux_sym_7646 (AuxNs6770 S T) where
  smul := auxDef_9838
  one_smul := aux_eq_lem_11838
  mul_smul := aux_eq_lem_13335
instance : IsIsometricSMul aux_sym_7646 (AuxNs6770 S T) := ⟨aux_lem_23062⟩

theorem aux_eq_lem_191 (g : aux_sym_7646) (p : AuxStruct28 S T) : g • aux_sym_8508.mk p = aux_sym_8508.mk (p.aux_sym_192 g) := aux_eq_lem_534 g p

def auxDef_10202 (x : S.auxDef_11078) (p : AuxNs6770 S T) : ℝ := aux_sym_10758 R.U fun i =>
  (T i).b ((aux_sym_8508.aux_sym_11 x).choose.val i) ((aux_sym_8508.aux_sym_11 p).choose.val i) /
    (S.lam i : ℝ) ^ 2

private theorem aux_eq_lem_1438 (i : ℕ) (a c : ℝ) :
    |1 / (S.lam i : ℝ)| * a * (|1 / (S.lam i : ℝ)| * c) = a * c / (S.lam i : ℝ) ^ 2 := by
  rw [mul_mul_mul_comm, ← sq, sq_abs]
  ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).AuxNs263)
include H

theorem eventually_filter_eq_lem_8 : ∃ F : S.auxDef_11078 → AuxNs6770 S T, LipschitzWith 1 F ∧
    (∀ y : auxDef_12053 S, ∃ p : AuxStruct28 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : auxDef_12053 S) (p : AuxStruct28 S T),
      (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (aux_sym_8508.mk y) = aux_sym_8508.mk p := by
  refine aux_sym_8508.eventually_filter_eq_of_dist_lem (fun i => (T i).ν) 1 (H.mono fun i hi a b => ?_)
    ⟨0, H.mono fun i hi => ?_⟩
  · rw [NNReal.coe_one, one_mul]
    exact mul_le_mul_of_nonneg_left (hi.dist_fld_9 a b) (abs_nonneg _)
  · simp [hi.aux_eq_lem_6797]

def auxDef_10354 : S.auxDef_11078 → AuxNs6770 S T := (eventually_filter_eq_lem_8 H).choose

theorem eventually_filter_le_lem_106 (y : auxDef_12053 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := y.bdd
  refine ⟨C, (H.and hC).mono fun i hi => le_trans ?_ hi.2⟩
  gcongr
  simpa [hi.1.aux_eq_lem_6797] using hi.1.dist_fld_9 (y.val i) 0

def auxDef_12825 (y : auxDef_12053 S) : AuxStruct28 S T := ⟨fun i => (T i).ν (y.val i), eventually_filter_le_lem_106 H y⟩

theorem aux_eq_lem_3591 (y : auxDef_12053 S) : auxDef_10354 H (aux_sym_8508.mk y) = aux_sym_8508.mk (auxDef_12825 H y) :=
  (eventually_filter_eq_lem_8 H).choose_spec.2.2 y (auxDef_12825 H y) (.of_forall fun _ => rfl)

theorem aux_eq_lem_988 : auxDef_10354 H 0 = aux_sym_8508.mk AuxStruct28.aux_sym_363 := by
  rw [show (0 : S.auxDef_11078) = aux_sym_8508.mk (⟨fun _ => 0, 0, by simp⟩ : auxDef_12053 S) from rfl, aux_eq_lem_3591]
  exact aux_sym_8508.aux_eq_lem_217 (H.mono fun i hi => hi.aux_eq_lem_6797)

theorem tendsto_nhds_lem_187 (y : auxDef_12053 S) (q : AuxStruct28 S T) :
    Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (auxDef_10202 (aux_sym_8508.mk y) (aux_sym_8508.mk q))) := by
  obtain ⟨hy, hq⟩ := And.intro (aux_sym_8508.aux_sym_11 (aux_sym_8508.mk y : S.auxDef_11078)).choose_spec
    (aux_sym_8508.aux_sym_11 (aux_sym_8508.mk q : AuxNs6770 S T)).choose_spec
  unfold auxDef_10202
  generalize (aux_sym_8508.aux_sym_11 (aux_sym_8508.mk y : S.auxDef_11078)).choose = y' at hy ⊢
  generalize (aux_sym_8508.aux_sym_11 (aux_sym_8508.mk q : AuxNs6770 S T)).choose = q' at hq ⊢
  let z : auxDef_12053 S := ⟨fun _ => 0, 0, by simp⟩
  have hP := ((aux_sym_8508.tendsto_nhds_lem_268 y' z).mul (aux_sym_8508.tendsto_nhds_lem_268 q' AuxStruct28.aux_sym_363)).eventually_le_const
    (lt_add_one _)
  have hlim := ((aux_sym_8508.aux_lem_77.1 hy).mul (aux_sym_8508.tendsto_nhds_lem_268 q' AuxStruct28.aux_sym_363)).add
    ((aux_sym_8508.tendsto_nhds_lem_268 y z).mul (aux_sym_8508.aux_lem_77.1 hq))
  rw [zero_mul, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_dist
    (tendsto_nhds_lem_109 R.U ((H.and hP).mono fun i hi => le_trans ?_ hi.2))
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) hlim)
  · rw [abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), aux_eq_lem_1438]
    exact div_le_div_of_nonneg_right (hi.1.dist_le_lem_175 _ _) (sq_nonneg _)
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), aux_eq_lem_1438,
      aux_eq_lem_1438, ← add_div]
    exact div_le_div_of_nonneg_right (hi.dist_le_lem_43 _ _ _ _) (sq_nonneg _)

def auxDef_13732 : S.AuxNs3926 := { B := AuxNs6770 S T, ν := fun x => auxDef_10354 H x.1, aux_sym_5047 := fun x => auxDef_10202 x.1 }

end aux_sym_4249.AuxNs1028.AuxNs472
