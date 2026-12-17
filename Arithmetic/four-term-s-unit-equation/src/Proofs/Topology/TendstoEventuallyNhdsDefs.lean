module

public import Proofs.Measure.MeasurePrimeTendsto
public import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegrableIntegralDefs
import Proofs.Topology.TendstoEventuallyNhds2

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

theorem aux_eq_lem_6797 : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.dist_fld_11, aux_sym_6440.aux_eq_zero_lem_1335, aux_sym_10020.aux_eq_zero_lem_2150])

theorem aux_sym_4556 (p : T.P) : T.b 0 p = 0 := by simpa using h.aux_sym_1544 0 0 p

theorem dist_le_lem_43 (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.aux_sym_2541 y y' p T.o
  have h₂ := h.aux_sym_2541 y' y p T.o
  have h₃ := h.aux_sym_2541 y' 0 p q
  have h₄ := h.aux_sym_2541 y' 0 q p
  simp only [h.aux_sym_5405, h.aux_sym_4556] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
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
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).fld_1359 (g i), dist_smul]
def AuxStruct28.aux_sym_192 (g : aux_sym_7646) (p : AuxStruct28 S T) : AuxStruct28 S T := ⟨fun i => g i • p.val i, p.eventually_filter_le_lem_67 g⟩
def AuxStruct28.aux_sym_363 : AuxStruct28 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem aux_eq_lem_7233 (g : aux_sym_7646) : ∃ F : AuxNs6770 S T → AuxNs6770 S T, ∀ p : AuxStruct28 S T, F (aux_sym_8508.mk p) = aux_sym_8508.mk (p.aux_sym_192 g) :=
  (aux_sym_8508.aux_lem_12589 (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (AuxStruct28.aux_sym_363.eventually_filter_le_lem_67 g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def auxDef_9838 (g : aux_sym_7646) : AuxNs6770 S T → AuxNs6770 S T := (aux_eq_lem_7233 g).choose
theorem aux_eq_lem_534 (g : aux_sym_7646) (p : AuxStruct28 S T) : auxDef_9838 g (aux_sym_8508.mk p) = aux_sym_8508.mk (p.aux_sym_192 g) := (aux_eq_lem_7233 g).choose_spec p
theorem aux_eq_lem_11838 (p : AuxNs6770 S T) : auxDef_9838 1 p = p := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  exact (aux_eq_lem_534 1 p).trans (aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => one_smul _ (p.val i)))
theorem aux_eq_lem_13335 (g h : aux_sym_7646) (p : AuxNs6770 S T) : auxDef_9838 (g * h) p = auxDef_9838 g (auxDef_9838 h p) := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  rw [aux_eq_lem_534, aux_eq_lem_534, aux_eq_lem_534]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem aux_lem_23062 (g : aux_sym_7646) : Isometry (auxDef_9838 g : AuxNs6770 S T → AuxNs6770 S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 q
  rw [aux_eq_lem_534, aux_eq_lem_534, aux_sym_8508.dist_eq_lem_2, aux_sym_8508.dist_eq_lem_2]
  simp only [AuxStruct28.aux_sym_192, dist_smul]
instance : MulAction aux_sym_7646 (AuxNs6770 S T) where
  smul := auxDef_9838
  one_smul := aux_eq_lem_11838
  mul_smul := aux_eq_lem_13335
instance : IsIsometricSMul aux_sym_7646 (AuxNs6770 S T) := ⟨aux_lem_23062⟩
theorem aux_eq_lem_191 (g : aux_sym_7646) (p : AuxStruct28 S T) : g • aux_sym_8508.mk p = aux_sym_8508.mk (p.aux_sym_192 g) := aux_eq_lem_534 g p

def auxDef_10202 (x : S.auxDef_11078) (p : AuxNs6770 S T) : ℝ := aux_sym_10758 R.U fun i =>
  (T i).b ((aux_sym_8508.aux_sym_11 x).choose.val i) ((aux_sym_8508.aux_sym_11 p).choose.val i) / (S.lam i : ℝ) ^ 2

private theorem aux_le_lem_8011 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [aux_eq_lem_4088, aux_eq_lem_4088, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).AuxNs263)
include H

theorem eventually_filter_eq_lem_8 : ∃ F : S.auxDef_11078 → AuxNs6770 S T, LipschitzWith 1 F ∧
    (∀ y : auxDef_12053 S, ∃ p : AuxStruct28 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : auxDef_12053 S) (p : AuxStruct28 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (aux_sym_8508.mk y) = aux_sym_8508.mk p :=
  aux_sym_8508.eventually_filter_eq_of_dist_lem (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.dist_fld_9 a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.aux_eq_lem_6797, dist_self, mul_zero]⟩
def auxDef_10354 : S.auxDef_11078 → AuxNs6770 S T := (eventually_filter_eq_lem_8 H).choose
theorem eventually_filter_le_lem_106 (y : auxDef_12053 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (eventually_filter_eq_lem_8 H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def auxDef_12825 (y : auxDef_12053 S) : AuxStruct28 S T := ⟨fun i => (T i).ν (y.val i), eventually_filter_le_lem_106 H y⟩
theorem aux_eq_lem_3591 (y : auxDef_12053 S) : auxDef_10354 H (aux_sym_8508.mk y) = aux_sym_8508.mk (auxDef_12825 H y) :=
  (eventually_filter_eq_lem_8 H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem aux_eq_lem_988 : auxDef_10354 H 0 = aux_sym_8508.mk AuxStruct28.aux_sym_363 :=
  (eventually_filter_eq_lem_8 H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.aux_eq_lem_6797.symm)

theorem tendsto_nhds_lem_187 (y : auxDef_12053 S) (q : AuxStruct28 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (auxDef_10202 (aux_sym_8508.mk y) (aux_sym_8508.mk q))) := by
  set y' := (aux_sym_8508.aux_sym_11 (aux_sym_8508.mk y)).choose
  set q' := (aux_sym_8508.aux_sym_11 (aux_sym_8508.mk q)).choose
  have aux_sym_5223 : aux_sym_8508.mk y' = aux_sym_8508.mk y := (aux_sym_8508.aux_sym_11 (aux_sym_8508.mk y)).choose_spec
  have eq : aux_sym_8508.mk q' = aux_sym_8508.mk q := (aux_sym_8508.aux_sym_11 (aux_sym_8508.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (auxDef_10202 (aux_sym_8508.mk y) (aux_sym_8508.mk q))) := by
    refine tendsto_nhds_lem_109 R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (aux_le_lem_8011 i (hi.dist_le_lem_175 _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((aux_sym_8508.aux_lem_77.1 aux_sym_5223).mul (aux_sym_8508.tendsto_nhds_lem_268 q' AuxStruct28.aux_sym_363)).add
    ((aux_sym_8508.tendsto_nhds_lem_254 y).mul (aux_sym_8508.aux_lem_77.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.dist_le_lem_43 _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (aux_le_lem_8011 i le_rfl) (aux_le_lem_8011 i le_rfl)

def auxDef_13732 : S.AuxNs3926 := { B := AuxNs6770 S T, ν := fun x => auxDef_10354 H x.1, aux_sym_5047 := fun x => auxDef_10202 x.1 }

end aux_sym_4249.AuxNs1028.AuxNs472
