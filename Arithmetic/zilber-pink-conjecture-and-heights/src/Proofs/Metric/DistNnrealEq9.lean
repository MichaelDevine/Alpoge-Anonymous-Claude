module

public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020

theorem aux_eq_lem_15004 {A : aux_sym_279} (P : Nat.Primes) (y : A.M.F) : (A.auxDef_6224 P y).aux_sym_2728 = A.auxDef_6224 P y.aux_sym_2728 := by
  simp only [aux_sym_6440.aux_sym_2728, aux_sym_279.aux_eq_lem_3563, aux_sym_279.aux_eq_lem_16622]

theorem dist_le_lem_84 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) (y : aux_sym_6440 𝔏) {n n' : v.T.toAuxStruct262.X}
    (hn : v.aux_sym_10069 n = 0) (hn' : v.aux_sym_10069 n' = 0) : v.b y n ≤ v.b y n' + aux_sym_2804 y.aux_sym_2728 * dist n n' := by
  have aux_sym_989 : ∀ m, v.b 0 m = 0 := by
    intro m
    have h := v.dist_le_lem_175 0 m
    rw [aux_sym_6440.aux_eq_zero_lem_1335] at h
    have h0 : aux_sym_2804 (0 : aux_sym_6440 𝔏) = 0 := by simp [aux_sym_2804]
    rw [h0, zero_mul] at h
    exact abs_nonpos_iff.mp h
  have h := ((v.dist_nnreal_eq_zero_lem y 0).2.2.2.2) n n' hn hn'
  rw [aux_sym_989, aux_sym_989, sub_zero, sub_zero, aux_sym_6440.aux_eq_zero_lem_1335] at h
  have h' : dist y.aux_sym_2728 0 = aux_sym_2804 y.aux_sym_2728 := rfl
  rw [h'] at h
  linarith [(abs_le.mp h).2]

theorem le_of_nnreal_lem_92 {A : aux_sym_279} (h : AuxNs943 A) (P : Nat.Primes) (y z : A.M.F)
    (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).aux_sym_344 (s • z)) ≤
      s * aux_sym_6129 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z).aux_sym_2728 + 2 * aux_sym_2804 y.aux_sym_2728 := by
  set v := A.pl P with aux_sym_6589
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := v.aux_sym_1852
  set w : A.M.F := s • z with hw
  set z' : A.M.F := w.aux_decl_82 1 0 one_pos with hz'
  have h_step_44836 : (Set.range w.step).Finite := aux_sym_6440.of_nnreal_lem_266 hz s
  have h_step_46979 : (Set.range z'.step).Finite := by
    refine h_step_44836.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (aux_sym_6440.aux_eq_lem_12189 1 0 one_pos w a).symm⟩
  have h_step_31173 : ∀ a : ℝ, z'.step a = z'.step ((⌈a⌉ : ℤ) : ℝ) := by
    intro a
    simp [hz', aux_sym_6440.aux_eq_lem_12189]
  have hd : dist w z' ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos w
    rwa [hm, Real.sqrt_one, one_mul] at h1
  have h_step_13830 : dist (v.aux_sym_344 w) (v.aux_sym_344 z') ≤ 1 :=
    ((v.dist_nnreal_eq_zero_lem w z').1).trans ((aux_sym_6440.dist_le_lem_184 hm w z').trans hd)
  have h1 := dist_le_lem_84 v y (v.dist_nnreal_eq_zero_lem w w).2.1 (v.dist_nnreal_eq_zero_lem z' z').2.1
  have hy0 : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
  have h_step_48525 : v.b y (v.aux_sym_344 w) ≤ v.b y (v.aux_sym_344 z') + aux_sym_2804 y.aux_sym_2728 := by nlinarith
  have h2 : v.b y (v.aux_sym_344 z') ≤ aux_sym_6129 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z').aux_sym_2728 := h P y z' h_step_46979 h_step_31173
  have h3 := dist_le_lem_5 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z').aux_sym_2728 (A.auxDef_6224 P w).aux_sym_2728
  have hdr : dist (A.auxDef_6224 P z').aux_sym_2728 (A.auxDef_6224 P w).aux_sym_2728 ≤ 1 := by
    rw [aux_eq_lem_15004, aux_eq_lem_15004]
    have h4 := (aux_sym_279.aux_lem_20003 P).dist_le_mul z'.aux_sym_2728 w.aux_sym_2728
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((aux_sym_6440.dist_le_lem_184 hm z' w).trans ?_)
    rw [dist_comm]
    exact hd
  have hnr : aux_sym_2804 (A.auxDef_6224 P y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
    rw [aux_eq_lem_15004, aux_sym_279.aux_eq_lem_7953]
  have h_step_12413 : (A.auxDef_6224 P w).aux_sym_2728 = s • (A.auxDef_6224 P z).aux_sym_2728 := by
    rw [hw, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_6440.eq_of_nnreal_lem_268]
  rw [h_step_12413, eq_of_nnreal_lem_359, hnr] at h3
  rw [h_step_12413] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

end aux_sym_9833
