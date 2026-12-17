module

public import Proofs.Measure.MeasureTendstoEventuallyDefs2
public import Proofs.Measure.MeasurePrimeTendstoLe3
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Topology.TendstoEventuallyNhds2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020 AuxNs2793
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
abbrev auxDef_11078 := aux_sym_4249.AuxNs1028.auxDef_11078 R S.lam S.A
abbrev aux_sym_7570 := aux_sym_4249.AuxNs1028.aux_sym_7570 S.d R S.lam
abbrev aux_sym_96 := aux_sym_4249.AuxNs1028.aux_sym_96 S.d R S.lam
abbrev AuxNs1071 := aux_sym_4249.AuxNs1028.AuxNs1071 S.d R S.lam
abbrev AuxNs5212 := aux_sym_4249.AuxNs1028.AuxNs5212 S.d R S.lam
abbrev auxDef_2486 := aux_sym_4249.AuxNs1028.auxDef_2486 S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := aux_sym_10758 R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem aux_lem_1888 (g : aux_sym_7646) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toAuxStruct53.aux_lem_11934 (g i)).lipschitzWith
theorem aux_sym_4690 (g : aux_sym_7646) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4690, dist_self, mul_zero]⟩
def auxDef_6148 (g : aux_sym_7646) : S.auxDef_11078 → S.auxDef_11078 := (aux_sym_8508.aux_lem_12589 (fun i y => g i • y) 1 (S.aux_lem_1888 g) (S.aux_sym_4690 g)).choose
theorem of_nnreal_lem_366 (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.aux_decl_133 (a * S.lam i)).aux_sym_2728 :=
  .of_dist_le_mul fun y z => (aux_sym_6440.dist_le_lem_184 (aux_sym_1852 S.A) _ _).trans ((aux_sym_6440.of_nnreal_lem_366 _).dist_le_mul y z)
theorem of_nnreal_lem_143 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).aux_decl_133 (a * S.lam i)).aux_sym_2728) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [AuxNs2793.of_nnreal_lem_143, aux_sym_6440.aux_eq_zero_lem_1335, dist_self, mul_zero]⟩
def nnrealDef_37 (a : ℝ≥0) : S.auxDef_11078 → S.auxDef_11078 :=
  (aux_sym_8508.aux_lem_12589 (fun i y => (y.aux_decl_133 (a * S.lam i)).aux_sym_2728) 1 (S.of_nnreal_lem_366 a) (S.of_nnreal_lem_143 a)).choose

private abbrev AuxStruct28 := AuxNs5997 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem aux_lem_656 (g : aux_sym_7646) : LipschitzWith 1 (S.auxDef_6148 g) :=
  (aux_sym_8508.aux_lem_12589 _ 1 (S.aux_lem_1888 g) (S.aux_sym_4690 g)).choose_spec.1

private def AuxStruct28.map {S : AuxStruct10 R} (f : ℕ → S.A.M.F → S.A.M.F) (aux_sym_10973 : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.AuxStruct28) : S.AuxStruct28 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (aux_sym_10973 i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def AuxStruct28.aux_sym_192 {S : AuxStruct10 R} (g : aux_sym_7646) : S.AuxStruct28 → S.AuxStruct28 :=
  AuxStruct28.map (fun i y => g i • y) (S.aux_lem_1888 g) fun i => S.A.toAuxStruct53.aux_sym_4690 (g i)
private def AuxStruct28.aux_decl_133 {S : AuxStruct10 R} (a : ℝ≥0) : S.AuxStruct28 → S.AuxStruct28 :=
  AuxStruct28.map (fun i y => (y.aux_decl_133 (a * S.lam i)).aux_sym_2728) (S.of_nnreal_lem_366 a) fun i => by rw [AuxNs2793.of_nnreal_lem_143, aux_sym_6440.aux_eq_zero_lem_1335]

private theorem aux_eq_lem_7084 (g : aux_sym_7646) (p : S.AuxStruct28) : S.auxDef_6148 g (aux_sym_8508.mk p) = aux_sym_8508.mk (p.aux_sym_192 g) :=
  (aux_sym_8508.aux_lem_12589 _ 1 (S.aux_lem_1888 g) (S.aux_sym_4690 g)).choose_spec.2 p _ fun _ => rfl
private theorem eq_of_nnreal_lem_45 (a : ℝ≥0) (p : S.AuxStruct28) : S.nnrealDef_37 a (aux_sym_8508.mk p) = aux_sym_8508.mk (p.aux_decl_133 a) :=
  (aux_sym_8508.aux_lem_12589 _ 1 (S.of_nnreal_lem_366 a) (S.of_nnreal_lem_143 a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.auxDef_11078} {y y' : ℕ → S.A.M.F}
private theorem AuxStruct28.tendsto_nhds_lem_268 (p q : S.AuxStruct28) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (aux_sym_8508.mk p) (aux_sym_8508.mk q))) :=
  (aux_sym_8508.tendsto_nhds_lem_268 p q).congr fun i => aux_eq_lem_4088 S i _

private theorem AuxStruct28.rep (p : S.AuxStruct28) (h : S.aux_sym_7570 y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.aux_sym_96 y (aux_sym_8508.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, aux_sym_8508.aux_lem_77.2 (e.congr fun i => (aux_eq_lem_4088 S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [aux_eq_lem_4088] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem filter_of_tendsto_nhds_lem_3 (h : (fun i => (y i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).aux_sym_181 - (y' i).aux_sym_181) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (aux_sym_6440.dist_le_lem_339 (aux_sym_1852 S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (filter_of_tendsto_nhds_lem S e))

private theorem of_eventually_dist_lem_2 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_nhds_of_eventually_lem_15 S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem aux_sym_7570.filter_lem (h : S.aux_sym_7570 y) (fin : ∀ i, S.A.AuxNs1526 (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem aux_sym_96.tendsto_nhds_lem_268 (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact AuxStruct28.tendsto_nhds_lem_268 ⟨y, b⟩ ⟨y', b'⟩
theorem aux_sym_96.tendsto_nhds_lem_260 (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z) :
    Tendsto (fun i => aux_sym_10020.aux_sym_6129 (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (aux_sym_10020.aux_sym_6129 x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (aux_sym_8508.tendsto_nhds_lem_260 ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem aux_sym_96.tendsto_nhds_lem_254 (h : S.aux_sym_96 y x) :
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (aux_sym_10020.aux_sym_2804 x)) ∧
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (y i).aux_sym_2728 / S.lam i) (R.U : Filter ℕ) (𝓝 (aux_sym_10020.aux_sym_2804 x)) ∧
    Tendsto (fun i => dist (y i) (y i).aux_sym_2728 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).aux_sym_2728 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_eq_lem_154 (aux_sym_1852 S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have aux_sym_545 : Tendsto (fun i => aux_sym_10020.aux_sym_2804 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (aux_sym_10020.aux_sym_2804 x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (aux_sym_8508.tendsto_nhds_lem_254 ⟨y, b⟩).congr fun i => aux_eq_lem_4088 S i _
  refine ⟨aux_sym_545, aux_sym_545.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem aux_sym_7570.tendsto_nhds_le_lem_24 (h : S.aux_sym_7570 y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := eventually_filter_le_lem_86 S h.height
  have lim := tendsto_nhds_lem_109 R.U hC
  exact ⟨lim, ge_of_tendsto lim ((aux_lem_21404 S).mono fun i hi => div_nonneg (S.d.aux_sym_3481 (h.fin i)) hi.le)⟩
theorem aux_sym_7570.aux_lem_93 (h : S.aux_sym_7570 y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10020.aux_sym_2804 (y i) ≤ C * S.lam i) :
    ∃ x, S.aux_sym_96 y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, aux_le_lem_6335 S] with i hi h₁
  rwa [aux_eq_lem_4088, div_le_iff₀ (by linarith)]
theorem aux_sym_96.aux_lem_546 (h : S.aux_sym_96 y x) (h' : S.aux_sym_7570 y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.aux_sym_96 y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact AuxStruct28.rep ⟨y, b⟩ h' e
theorem eventually_filter_eq_lem_32 (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.aux_sym_7570 y' ∧ (∀ i, aux_sym_10033.AuxNs2652 (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.AuxNs1526 (y' i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.aux_sym_256, aux_sym_10033.AuxNs2652.aux_sym_256.aux_sym_224 (Nat.zero_le _)⟩]
  have aux_sym_1626 : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (aux_sym_1626.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (aux_sym_1626.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, aux_sym_1626⟩
private theorem aux_sym_7570.aux_sym_2116 (h : S.aux_sym_7570 y) (h' : S.aux_sym_7570 y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendsto_nhds_le_lem_24.1 (h.tendsto_nhds_le_lem_24.1.const_mul t) ((aux_lem_21404 S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem aux_lem_22072 : S.aux_sym_96 (fun _ => 0) 0 :=
  ⟨⟨fun _ => .aux_sym_256, ⟨fun _ => 0, fun _ => .aux_sym_256, filter_lem_28 R _⟩,
    by simpa only [aux_sym_6440.aux_sym_8397] using isLittleO_zero _ _,
    by simpa only [S.d.aux_lem_13119] using isBigO_zero _ _⟩, _, aux_sym_8508.aux_eq_lem_274⟩
private theorem aux_sym_7570.box (h : S.aux_sym_7570 y) (h' : S.aux_sym_7570 y') :
    S.aux_sym_7570 (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, aux_sym_5829, hρ⟩ := h.range
  obtain ⟨ρ', aux_sym_10838, h_step_39170⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add h_step_39170).add (filter_lem_28 R _)
  have aux_sym_2476 := (filter_lem_27 S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    aux_le_lem_10485 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((aux_sym_5829 i).aux_sym_224 (by omega))
      ((aux_sym_10838 i).aux_sym_224 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.aux_sym_7570 fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (aux_sym_5829 i).aux_lem_26659 (aux_sym_10838 i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add h_step_39170
    · simpa only [aux_sym_6440.aux_eq_lem_2289] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add aux_sym_2476.isBigO)
      exact (Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendsto_nhds_le_lem_24.1.add h'.tendsto_nhds_le_lem_24.1).add aux_sym_2476.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendsto_nhds_le_lem_24.1 lim ((aux_lem_21404 S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem aux_sym_96.box (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z) :
    S.aux_sym_96 (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨h_step_264, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := aux_sym_8508.aux_eq_lem_15624 (⟨y, b⟩ : S.AuxStruct28) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(aux_sym_7570.box adm h_step_264).1, hw, sum⟩, (aux_sym_7570.box adm h_step_264).2⟩
theorem aux_sym_96.smul (h : S.aux_sym_96 y x) (t : ℝ≥0) : ∃ y', S.aux_sym_96 y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, aux_sym_10033.AuxNs2652 (y i) ρ → aux_sym_10033.AuxNs2652 (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD aux_sym_3679 aux_sym_5829 using fun i => aux_lem_11091 S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    of_eventually_dist_lem_2 (.of_forall fun i => (dist_comm _ _).trans_le (aux_sym_3679 i))
  have h_step_264 : S.aux_sym_7570 y' :=
    ⟨fin, ⟨_, fun i => aux_sym_5829 i _ (hy i), filter_lem_6 (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      filter_of_tendsto_nhds_lem_3 (by simpa only [aux_sym_6440.aux_sym_1080] using adm.mean.const_mul_left t) e, aux_sym_7570.filter_lem adm fin hD⟩
  exact ⟨y', AuxStruct28.rep (aux_sym_8508.nnrealDef_26 t ⟨y, b⟩) h_step_264 e, aux_sym_7570.aux_sym_2116 adm h_step_264 hD, aux_sym_3679, aux_sym_5829⟩
theorem aux_sym_96.aux_sym_192 (h : S.aux_sym_96 y x) (g : aux_sym_7646) :
    S.aux_sym_96 (fun i => g i • y i) (S.auxDef_6148 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.aux_eq_lem_5493 (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).aux_sym_192 _, ⟨ρ, fun i => aux_lem_1490 (hy i) _, hρ⟩, ?_, ?_⟩, _, S.aux_eq_lem_7084 g ⟨y, b⟩⟩, ?_⟩
  · simpa only [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_14757] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem aux_sym_96.aux_decl_133 (h : S.aux_sym_96 y x) (a : ℝ≥0) : ∃ y', S.aux_sym_96 y' (S.nnrealDef_37 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728) ≤ 3) ∧
    ∀ i, aux_sym_10033.AuxNs2652 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD aux_sym_3679 aux_sym_5829 using fun i => aux_lem_29105 S.d (adm.fin i) (hy i) (a * S.lam i)
  have aux_sym_10838 : ∀ i, aux_sym_10033.AuxNs2652 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using aux_sym_5829 i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728 (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    of_eventually_dist_lem_2 (.of_forall fun i => (dist_comm _ _).trans_le (aux_sym_3679 i))
  have h_step_264 : S.aux_sym_7570 y' :=
    ⟨fin, ⟨_, aux_sym_10838, filter_lem_6 (fun i => by positivity) ((filter_lem_14 S).const_mul_left _) 0⟩,
      filter_of_tendsto_nhds_lem_3 (by simpa only [aux_sym_6440.aux_eq_zero_lem_991 (aux_sym_1852 S.A)] using isLittleO_zero _ _) e,
      aux_sym_7570.filter_lem adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ aux_sym_7570.aux_sym_2116 adm h_step_264 hD', fun i => (aux_sym_3679 i).trans (by norm_num), aux_sym_10838⟩
  rw [S.eq_of_nnreal_lem_45 a ⟨y, b⟩]
  exact AuxStruct28.rep _ h_step_264 e

theorem AuxNs1071.aux_sym_939 {a} (h : x ∈ S.AuxNs1071 a) : x ∈ S.AuxNs5212 :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem AuxNs1071.mono {a a'} (h : x ∈ S.AuxNs1071 a) (ha : a ≤ a') : x ∈ S.AuxNs1071 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.aux_sym_224 (Nat.ceil_mono (by gcongr))⟩
theorem AuxNs1071.smul {a} (h : x ∈ S.AuxNs1071 a) (t : ℝ≥0) : t • x ∈ S.AuxNs1071 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', aux_sym_2317, -, -, aux_sym_5829⟩ := aux_sym_96.smul rep t
  obtain ⟨ρ, hy', -⟩ := aux_sym_2317.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).aux_decl_133 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine of_eventually_dist_lem_2 (c := t + 2) (hy.mono fun i hi => ?_)
    have move := dist_le_of_nnreal_lem_4 (aux_sym_1852 S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [aux_eq_lem_10710 (aux_sym_5829 i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (aux_sym_2317.1.fin i).aux_decl_133 (n i)
  have aux_sym_10838 := fun i => aux_lem_25550 (hy' i) (n i)
  refine ⟨fun i => (y' i).aux_decl_133 (n i), aux_sym_2317.aux_lem_546 ⟨fin, ⟨n, aux_sym_10838, ?_⟩, filter_of_tendsto_nhds_lem_3 aux_sym_2317.1.mean e, ?_⟩ e,
    .of_forall aux_sym_10838⟩
  · exact filter_lem_6 (fun i => by positivity) ((filter_lem_14 S).const_mul_left _) 0
  · exact aux_sym_7570.filter_lem aux_sym_2317.1 fin fun i => (S.d.le_of_nnreal_lem_203 (aux_sym_2317.1.fin i) _).trans_eq (one_mul _).symm
private theorem AuxNs1071.box {a a'} (h : x ∈ S.AuxNs1071 a) (h' : z ∈ S.AuxNs1071 a') : x ⊞₂ z ∈ S.AuxNs1071 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', aux_sym_2317, hy'⟩ := h'
  refine ⟨_, (aux_sym_96.box rep aux_sym_2317).1, ?_⟩
  filter_upwards [hy, hy', aux_le_lem_6335 S] with i hi hi' h₁
  refine (hi.aux_lem_26659 hi').aux_sym_224 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem AuxNs1071.aux_sym_192 {a} (h : x ∈ S.AuxNs1071 a) (g : aux_sym_7646) : S.auxDef_6148 g x ∈ S.AuxNs1071 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (aux_sym_96.aux_sym_192 rep g).1, hy.mono fun i hi => aux_lem_1490 hi (g i)⟩
private theorem aux_sym_96.mem_of_nnreal_lem_6 (h : S.aux_sym_96 y x) (a : ℝ≥0) : S.nnrealDef_37 a x ∈ S.AuxNs1071 (2 * a) := by
  obtain ⟨y', rep, -, -, aux_sym_5829⟩ := h.aux_decl_133 a
  exact ⟨y', rep, .of_forall aux_sym_5829⟩
theorem aux_sym_96.aux_sym_939 (h : S.aux_sym_96 y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).aux_decl_133 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.AuxNs5212 := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.nnrealDef_37 a x, Set.mem_iUnion.2 ⟨_, h.mem_of_nnreal_lem_6 a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendsto_nhds_lem_254.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.eq_of_nnreal_lem_45 a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (AuxStruct28.tendsto_nhds_lem_268 _ _) bound ?_
  filter_upwards [ha, aux_le_lem_6335 S] with i hi h₁
  have aux_sym_9805 := dist_triangle (y i) (y i).aux_sym_2728 ((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728
  have short := aux_sym_6440.dist_le_lem_184 (aux_sym_1852 S.A) (y i) ((y i).aux_decl_133 (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (aux_sym_9805.trans (by linarith)) (Nat.cast_nonneg _)
private theorem aux_lem_4092 {f : S.auxDef_11078 → S.auxDef_11078} (hf : Continuous f) (rep : ∀ y x, S.aux_sym_96 y x → ∃ y', S.aux_sym_96 y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.AuxNs1071 a, ∃ a', f x ∈ S.AuxNs1071 a') : ∀ x ∈ S.AuxNs5212, f x ∈ S.AuxNs5212 := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem aux_lem_15869 : (0 : S.auxDef_11078) ∈ S.AuxNs5212 :=
  AuxNs1071.aux_sym_939 (a := 0) ⟨_, aux_lem_22072, .of_forall fun _ => aux_sym_10033.AuxNs2652.aux_sym_256.aux_sym_224 (Nat.zero_le _)⟩
theorem mem_of_nnreal_lem_2 (t : ℝ≥0) : ∀ x ∈ S.AuxNs5212, t • x ∈ S.AuxNs5212 :=
  aux_lem_4092 (LipschitzWith.of_dist_le_mul fun x z => (aux_sym_10020.dist_eq_of_nnreal_lem t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, AuxNs1071.smul h t⟩
theorem aux_lem_22662 : ∀ x ∈ S.AuxNs5212, ∀ z ∈ S.AuxNs5212, x ⊞₂ z ∈ S.AuxNs5212 := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (aux_sym_96.box hy hy').1⟩, map_mem_closure₂ continuous_lem_69 hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, AuxNs1071.box ha ha'⟩
theorem aux_mem_lem_311 (g : aux_sym_7646) : ∀ x ∈ S.AuxNs5212, S.auxDef_6148 g x ∈ S.AuxNs5212 :=
  aux_lem_4092 (S.aux_lem_656 g).continuous (fun _ _ h => ⟨_, (h.aux_sym_192 g).1⟩) fun a _ h => ⟨a, AuxNs1071.aux_sym_192 h g⟩
theorem mem_of_nnreal_lem_6 (a : ℝ≥0) : ∀ x ∈ S.AuxNs5212, S.nnrealDef_37 a x ∈ S.AuxNs1071 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => aux_sym_96.mem_of_nnreal_lem_6 hy a
theorem aux_eq_lem_12742 (x : S.auxDef_11078) : S.auxDef_6148 1 x = x := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  exact (S.aux_eq_lem_7084 1 p).trans (aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => one_smul _ (p.val i)))
theorem aux_eq_lem_15054 (g h : aux_sym_7646) (x : S.auxDef_11078) : S.auxDef_6148 (g * h) x = S.auxDef_6148 g (S.auxDef_6148 h x) := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  rw [S.aux_eq_lem_7084, S.aux_eq_lem_7084, S.aux_eq_lem_7084]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem aux_eq_lem_13997 (g : aux_sym_7646) (x z : S.auxDef_11078) : S.auxDef_6148 g (x ⊞₂ z) = S.auxDef_6148 g x ⊞₂ S.auxDef_6148 g z := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 z
  obtain ⟨w, hw, sum⟩ := aux_sym_8508.aux_eq_lem_15624 p q
  obtain ⟨w', hw', sum'⟩ := aux_sym_8508.aux_eq_lem_15624 (AuxStruct28.aux_sym_192 g p) (AuxStruct28.aux_sym_192 g q)
  rw [sum, S.aux_eq_lem_7084, S.aux_eq_lem_7084, S.aux_eq_lem_7084, sum']
  refine aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toAuxStruct53.aux_eq_lem_10995 (g i) _ _)
theorem eq_of_nnreal_lem_501 (g : aux_sym_7646) (t : ℝ≥0) (x : S.auxDef_11078) : S.auxDef_6148 g (t • x) = t • S.auxDef_6148 g x := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  rw [aux_sym_8508.aux_eq_lem_191, S.aux_eq_lem_7084, S.aux_eq_lem_7084, aux_sym_8508.aux_eq_lem_191]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => S.A.toAuxStruct53.eq_of_nnreal_lem_290 (g i) t (p.val i))
theorem aux_eq_lem_15322 (g : aux_sym_7646) (x z : S.auxDef_11078) : aux_sym_10020.aux_sym_6129 (S.auxDef_6148 g x) (S.auxDef_6148 g z) = aux_sym_10020.aux_sym_6129 x z := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 z
  rw [S.aux_eq_lem_7084, S.aux_eq_lem_7084]
  refine tendsto_nhds_unique (aux_sym_8508.tendsto_nhds_lem_260 _ _) ((aux_sym_8508.tendsto_nhds_lem_260 p q).congr fun i => ?_)
  exact congrArg _ (S.A.toAuxStruct53.aux_eq_lem_13580 (g i) (p.val i) (q.val i)).symm
end AuxStruct10

end aux_sym_4249.AuxNs1028
