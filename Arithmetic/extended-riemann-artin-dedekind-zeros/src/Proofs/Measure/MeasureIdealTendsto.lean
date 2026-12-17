module
public import Proofs.Matrix.MatrixIdealFilterEq
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Measure.MeasurableMeasureIntegrableLe48
public import Proofs.Measure.MeasureIdealFilterExists
public import Proofs.Measure.MeasureTendstoNhds12
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasurableMeasureIntegralEq38

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

open Classical in
def aux_sym_7026 (n : B.T.toAuxStruct262.X) (z : M.F) : B.T.toAuxStruct262.X :=
  if h : AuxNs311 B.T n.pt.1 then aux_sym_79 h ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z) else n

variable {B} {n : B.T.toAuxStruct262.X}

theorem aux_eq_lem_1595 (h : AuxNs311 B.T n.pt.1) (z : M.F) :
    aux_sym_7026 B n z = aux_sym_79 h ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z) := by
  unfold aux_sym_7026
  rw [dif_pos h]

theorem aux_eq_zero_lem_382 (h : AuxNs311 B.T n.pt.1) (hn : B.aux_sym_195.aux_sym_10069 n = 0) {m : B.T.toAuxStruct262.X}
    (hm : B.aux_sym_195.aux_sym_10069 m = 0) : (B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_10069 ((aux_sym_79 h).symm m) = 0 := by
  have h1 := aux_sym_223.card_eq_lem_6 h ((aux_sym_79 h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toAuxStruct262.aux_sym_10069 ((aux_sym_79 h).symm m).pt.1 = B.T.toAuxStruct262.aux_sym_10069 m.pt.1 :=
    congrArg B.T.toAuxStruct262.aux_sym_10069 (aux_eq_lem_16575 h m)
  have h3 : B.T.toAuxStruct262.aux_sym_10069 m.pt.1 = 0 := hm
  have h4 : B.T.toAuxStruct262.aux_sym_10069 n.pt.1 = 0 := hn
  show (B.T.aux_sym_4025 n.pt.1 h).toAuxStruct262.aux_sym_10069 ((aux_sym_79 h).symm m).pt.1 = 0
  linarith

theorem aux_lem_1371 (h : AuxNs311 B.T n.pt.1) (S : M.Sub Unit) (m : B.T.toAuxStruct262.X) :
    (B.aux_sym_4025 n.pt.1 h).aux_sym_195.T.aux_sym_6907 ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_2528 S) ((aux_sym_79 h).symm m).pt.1 =
      B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 S) m.pt.1 - B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 S) n.pt.1 := by
  have e := aux_eq_lem_13762 h (B.fld_288 S).1 m.pt.2
  have e2 : ((aux_sym_79 h).symm m).pt.1 = m.pt.1 := aux_eq_lem_16575 h m
  rw [e2]
  exact e

theorem continuous_lem_209 (v : aux_sym_9762 (M.Sub Unit)) {k : v.T.toAuxStruct262.X} (hk : v.aux_sym_10069 k = 0) :
    Continuous fun y : M.F => v.b y k := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * dist k AuxNs423.o, by positivity⟩)
    fun y y' => ?_).continuous
  have l := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 k AuxNs423.o hk v.aux_eq_zero_lem_1065
  rw [v.aux_eq_zero_lem_492, v.aux_eq_zero_lem_492, sub_self, sub_zero] at l
  have aux_sym_1247 := aux_sym_6440.dist_le_lem_362 v.aux_sym_1852 y y'
  rw [Real.dist_eq]
  show |v.b y k - v.b y' k| ≤ 2 * dist k AuxNs423.o * dist y y'
  calc |v.b y k - v.b y' k| ≤ dist y.aux_sym_2728 y'.aux_sym_2728 * dist k AuxNs423.o := l
    _ ≤ (2 * dist y y') * dist k AuxNs423.o := mul_le_mul_of_nonneg_right aux_sym_1247 dist_nonneg
    _ = 2 * dist k AuxNs423.o * dist y y' := by ring

theorem aux_eq_lem_2845 (h : AuxNs311 B.T n.pt.1) (hn : B.aux_sym_195.aux_sym_10069 n = 0) (y : M.F) {m : B.T.toAuxStruct262.X}
    (hm : B.aux_sym_195.aux_sym_10069 m = 0) :
    (B.aux_sym_4025 n.pt.1 h).aux_sym_195.b y ((aux_sym_79 h).symm m) = B.aux_sym_195.b y m - B.aux_sym_195.b y n := by
  have hm' := aux_eq_zero_lem_382 h hn hm
  have hfin : ∀ y : M.F, (Set.range y.step).Finite →
      (B.aux_sym_4025 n.pt.1 h).aux_sym_195.b y ((aux_sym_79 h).symm m) = B.aux_sym_195.b y m - B.aux_sym_195.b y n := by
    intro y hy
    rw [aux_sym_9762.integral_eq_lem_105 _ y hy _ hm', aux_sym_9762.integral_eq_lem_105 _ y hy _ hm,
      aux_sym_9762.integral_eq_lem_105 _ y hy _ hn, ← MeasureTheory.integral_sub
        (MeasurableMeasureNs119.integrable_lem_71 _ hy hm) (MeasurableMeasureNs119.integrable_lem_71 _ hy hn)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun β =>
      aux_lem_1371 h (y.step β) m)
  have key := Continuous.ext_on aux_sym_6440.aux_lem_30340 (continuous_lem_209 _ hm')
    ((continuous_lem_209 _ hm).sub (continuous_lem_209 _ hn)) fun y hy => hfin y hy
  exact congrFun key y

theorem tendsto_nhds_lem_70 (h : AuxNs311 B.T n.pt.1) (z : M.F) (hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ => aux_sym_79 h ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 (z.aux_decl_82 (1 / ((k : ℝ) + 1)) 0 (hδ k))))
      atTop (𝓝 (aux_sym_79 h ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z))) := by
  have h_step_42243 : aux_sym_127 (M.Sub Unit) = 1 := B.aux_sym_195.aux_sym_1852
  have hc : Tendsto (fun k : ℕ => (B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 (z.aux_decl_82 (1 / ((k : ℝ) + 1)) 0 (hδ k)))
      atTop (𝓝 ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg)
      (fun k => ?_) ?_
    · have l1 := ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.dist_nnreal_eq_zero_lem (z.aux_decl_82 (1 / ((k : ℝ) + 1)) 0 (hδ k)) z).1
      have aux_sym_1247 := aux_sym_6440.dist_le_lem_362 B.aux_sym_195.aux_sym_1852 (z.aux_decl_82 (1 / ((k : ℝ) + 1)) 0 (hδ k)) z
      have aux_sym_2187 := aux_sym_6440.dist_le_lem_299 (θ := 0) (hδ k) z
      rw [h_step_42243, Real.sqrt_one, mul_one, dist_comm] at aux_sym_2187
      linarith
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rwa [mul_zero] at this
  exact ((aux_sym_79 h).continuous.tendsto _).comp hc

theorem aux_lem_4752 (h : AuxNs311 B.T n.pt.1) {z : M.F} {a : ℝ} (hz : aux_sym_740 z a) :
    AuxNs311 B.T (aux_sym_7026 B n z).pt.1 := by
  rw [aux_eq_lem_1595 h]
  obtain ⟨φ, hφ⟩ := MeasureIdealNs.aux_exists_lem_472 B h (a + 1)
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hδ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb := MeasureTendstoNs2.of_tendsto_nhds_lem_3 (tendsto_nhds_lem_70 h z hδ) fun k =>
    (congrArg (fun p => B.T.aux_sym_388 p φ) (aux_eq_lem_5090 h _)).mpr
      (hφ _ (aux_sym_740.aux_lem_13000 hz (hδ k))
        (aux_sym_740.aux_sym_1710 (aux_sym_740.aux_decl_82 hz (hδ k)) (by linarith [hδ1 k])))
  exact ⟨(aux_sym_79 h ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z)).pt.2, φ, hb⟩

theorem aux_eq_lem_2056 (h : AuxNs311 B.T n.pt.1) (z : M.F) : B.aux_sym_195.aux_sym_10069 (aux_sym_7026 B n z) = B.aux_sym_195.aux_sym_10069 n := by
  rw [aux_eq_lem_1595 h]
  have h0 : (B.T.aux_sym_4025 n.pt.1 h).toAuxStruct262.aux_sym_10069 ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z).pt.1 = 0 :=
    ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.dist_nnreal_eq_zero_lem z z).2.1
  have h1 := aux_sym_223.card_eq_lem_6 h ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toAuxStruct262.aux_sym_10069 (aux_sym_79 h ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z)).pt.1 =
      B.T.toAuxStruct262.aux_sym_10069 ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z).pt.1 :=
    congrArg B.T.toAuxStruct262.aux_sym_10069 (aux_eq_lem_5090 h _)
  show B.T.toAuxStruct262.aux_sym_10069 (aux_sym_79 h ((B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_344 z)).pt.1 = B.T.toAuxStruct262.aux_sym_10069 n.pt.1
  linarith

end aux_sym_10207.AuxNs1824
