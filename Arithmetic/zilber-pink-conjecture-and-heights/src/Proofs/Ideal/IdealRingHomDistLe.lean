module

public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Measure.MeasureIntegrableIntegralLe39
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249 aux_sym_10020
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}

theorem dist_le_lem_167 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) (y : aux_sym_6440 𝔏) {n n' : v.T.toAuxStruct262.X}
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

theorem dist_le_lem_34 (Z : aux_sym_5890 B ι R) (y y' : M.F) :
    dist (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 y').aux_sym_2728 ≤ dist y y' := by
  rw [← Z.aux_eq_lem_12875, ← Z.aux_eq_lem_12875]
  exact (Z.dist_le_lem_162 _ _).trans (aux_sym_6440.dist_le_lem_184 B.aux_sym_195.aux_sym_1852 y y')

theorem aux_eq_lem_13495 (Z : aux_sym_5890 B ι R) (y : M.F) : aux_sym_2804 (Z.auxDef_6224 y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
  rw [← Z.aux_eq_lem_12875]
  exact (Z.aux_eq_lem_3563 _).2

theorem le_of_nnreal_lem_173 (Z : aux_sym_5890 B ι R) (y z : M.F) (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 (s • z)) ≤ s * aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 + 2 * aux_sym_2804 y.aux_sym_2728 := by
  set v := B.aux_sym_195 with aux_sym_6589
  have hm : aux_sym_127 (M.Sub Unit) = 1 := v.aux_sym_1852
  set w : M.F := s • z with hw
  set z' : M.F := w.aux_decl_82 1 0 one_pos with hz'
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
  have h1 := dist_le_lem_167 v y (v.dist_nnreal_eq_zero_lem w w).2.1 (v.dist_nnreal_eq_zero_lem z' z').2.1
  have hy0 : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
  have h_step_48525 : v.b y (v.aux_sym_344 w) ≤ v.b y (v.aux_sym_344 z') + aux_sym_2804 y.aux_sym_2728 := by nlinarith
  have h2 : v.b y (v.aux_sym_344 z') ≤ aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z').aux_sym_2728 := aux_le_lem_10465 Z y h_step_46979 h_step_31173
  have h3 := dist_le_lem_5 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z').aux_sym_2728 (Z.auxDef_6224 w).aux_sym_2728
  have hdr : dist (Z.auxDef_6224 z').aux_sym_2728 (Z.auxDef_6224 w).aux_sym_2728 ≤ 1 := by
    refine (dist_le_lem_34 Z z' w).trans ?_
    rw [dist_comm]
    exact hd
  have h_step_12413 : (Z.auxDef_6224 w).aux_sym_2728 = s • (Z.auxDef_6224 z).aux_sym_2728 := by
    rw [hw, Z.eq_of_nnreal_lem_449, aux_sym_6440.eq_of_nnreal_lem_268]
  rw [h_step_12413, eq_of_nnreal_lem_359, aux_eq_lem_13495] at h3
  rw [h_step_12413] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

theorem le_of_nnreal_lem_67 (Z : aux_sym_5890 B ι R) (y z : M.F) (s : ℝ≥0) :
    B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 (s • z)) ≤ s * aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 + 2 * aux_sym_2804 y.aux_sym_2728 := by
  set v := B.aux_sym_195 with aux_sym_6589
  have hm : aux_sym_127 (M.Sub Unit) = 1 := v.aux_sym_1852
  have hy0 : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * aux_sym_2804 y.aux_sym_2728 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp aux_sym_6440.aux_lem_17952 z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have aux_sym_6653 : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := le_of_nnreal_lem_173 Z y z₀ hfin s
  have h_step_13830 : dist (v.aux_sym_344 (s • z)) (v.aux_sym_344 (s • z₀)) ≤ s * dist z z₀ :=
    ((v.dist_nnreal_eq_zero_lem _ _).1).trans ((aux_sym_6440.dist_le_lem_184 hm _ _).trans (le_of_eq (aux_sym_10020.aux_sym_9889 s z z₀)))
  have h1 := dist_le_lem_167 v y (v.dist_nnreal_eq_zero_lem (s • z) (s • z)).2.1 (v.dist_nnreal_eq_zero_lem (s • z₀) (s • z₀)).2.1
  have h_step_48525 : v.b y (v.aux_sym_344 (s • z)) ≤ v.b y (v.aux_sym_344 (s • z₀)) + aux_sym_2804 y.aux_sym_2728 * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left h_step_13830 hy0]
  have h3 := dist_le_lem_5 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z₀).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728
  have hdr : dist (Z.auxDef_6224 z₀).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 ≤ dist z z₀ := by
    refine (dist_le_lem_34 Z z₀ z).trans (le_of_eq (dist_comm _ _))
  rw [aux_eq_lem_13495] at h3
  have h5 : aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z₀).aux_sym_2728 ≤ aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 + aux_sym_2804 y.aux_sym_2728 * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have aux_sym_10106 : (s : ℝ) * aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z₀).aux_sym_2728 ≤
      s * aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 + s * (aux_sym_2804 y.aux_sym_2728 * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * aux_sym_2804 y.aux_sym_2728 * dist z z₀ ≤ ε := by
    have h_step_21241 : 2 * s * aux_sym_2804 y.aux_sym_2728 * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) aux_sym_6653
    have h_step_256 : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h_step_48525, aux_sym_10106, h7]

end aux_sym_9833.Field.AuxNs281
