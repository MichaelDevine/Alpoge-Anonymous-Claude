module

public import Proofs.Measure.MeasureTendstoEventuallyDefs2
public import Proofs.Measure.MeasurePrimeTendstoLe4
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Topology.TendstoEventuallyNhds20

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

theorem aux_lem_1888 (g : aux_sym_7646) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y := by
  exact (isometry_smul _ (g i)).lipschitzWith
theorem aux_sym_4690 (g : aux_sym_7646) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by simp [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4690]⟩
def auxDef_6148 (g : aux_sym_7646) : S.auxDef_11078 → S.auxDef_11078 :=
  (aux_sym_8508.aux_lem_12589 (fun i y => g i • y) 1 (S.aux_lem_1888 g) (S.aux_sym_4690 g)).choose
theorem of_nnreal_lem_366 (a : ℝ≥0) (i : ℕ) :
    LipschitzWith 1 fun y : S.A.M.F => (y.aux_decl_133 (a * S.lam i)).aux_sym_2728 := by
  exact .of_dist_le_mul fun x y =>
    (aux_sym_6440.dist_le_lem_184 (aux_sym_1852 S.A) _ _).trans ((aux_sym_6440.of_nnreal_lem_366 (a * S.lam i)).dist_le_mul x y)
theorem of_nnreal_lem_143 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).aux_decl_133 (a * S.lam i)).aux_sym_2728) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by rw [AuxNs2793.of_nnreal_lem_143, aux_sym_6440.aux_eq_zero_lem_1335, dist_self, mul_zero]⟩
def nnrealDef_37 (a : ℝ≥0) : S.auxDef_11078 → S.auxDef_11078 :=
  (aux_sym_8508.aux_lem_12589 (fun i y => (y.aux_decl_133 (a * S.lam i)).aux_sym_2728) 1 (S.of_nnreal_lem_366 a) (S.of_nnreal_lem_143 a)).choose

private abbrev AuxStruct28 := AuxNs5997 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem aux_lem_656 (g : aux_sym_7646) : LipschitzWith 1 (S.auxDef_6148 g) := by
  exact (aux_sym_8508.aux_lem_12589 _ 1 (S.aux_lem_1888 g) (S.aux_sym_4690 g)).choose_spec.1
private def AuxStruct28.map {S : AuxStruct10 R} (f : ℕ → S.A.M.F → S.A.M.F) (aux_sym_10973 : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.AuxStruct28) : S.AuxStruct28 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (aux_sym_10973 i).dist_le_mul (p.val i) 0)
      (abs_nonneg _)) hi⟩
private def AuxStruct28.aux_sym_192 {S : AuxStruct10 R} (g : aux_sym_7646) : S.AuxStruct28 → S.AuxStruct28 :=
  AuxStruct28.map (fun i y => g i • y) (S.aux_lem_1888 g) fun i => S.A.toAuxStruct53.aux_sym_4690 (g i)
private def AuxStruct28.aux_decl_133 {S : AuxStruct10 R} (a : ℝ≥0) : S.AuxStruct28 → S.AuxStruct28 :=
  AuxStruct28.map (fun i y => (y.aux_decl_133 (a * S.lam i)).aux_sym_2728) (S.of_nnreal_lem_366 a) fun i => by
    rw [AuxNs2793.of_nnreal_lem_143, aux_sym_6440.aux_eq_zero_lem_1335]

private theorem aux_eq_lem_7084 (g : aux_sym_7646) (p : S.AuxStruct28) : S.auxDef_6148 g (aux_sym_8508.mk p) = aux_sym_8508.mk (p.aux_sym_192 g) := by
  exact (aux_sym_8508.aux_lem_12589 _ 1 (S.aux_lem_1888 g) (S.aux_sym_4690 g)).choose_spec.2 p _ fun _ => rfl
private theorem eq_of_nnreal_lem_45 (a : ℝ≥0) (p : S.AuxStruct28) : S.nnrealDef_37 a (aux_sym_8508.mk p) = aux_sym_8508.mk (p.aux_decl_133 a) := by
  exact (aux_sym_8508.aux_lem_12589 _ 1 (S.of_nnreal_lem_366 a) (S.of_nnreal_lem_143 a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.auxDef_11078} {y y' : ℕ → S.A.M.F}
private theorem AuxStruct28.tendsto_nhds_lem_268 (p q : S.AuxStruct28) :
    Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (aux_sym_8508.mk p) (aux_sym_8508.mk q))) := by
  exact (aux_sym_8508.tendsto_nhds_lem_268 p q).congr fun i => aux_eq_lem_4088 S i _
private theorem AuxStruct28.rep (p : S.AuxStruct28) (h : S.aux_sym_7570 y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    S.aux_sym_96 y (aux_sym_8508.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, aux_sym_8508.aux_lem_77.2 (e.congr fun i => (aux_eq_lem_4088 S i _).symm)⟩
  filter_upwards [hC, e.eventually (Iic_mem_nhds one_pos)] with i h₁ h₂
  rw [aux_eq_lem_4088] at h₁ ⊢
  have := div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i))
    (Nat.cast_nonneg (S.lam i))
  rw [add_div] at this
  linarith
private theorem filter_of_tendsto_nhds_lem_3 (h : (fun i => (y i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine (h.add (filter_of_tendsto_nhds_lem S (squeeze_zero_norm (fun i => ?_) e))).congr_left
    fun i => add_sub_cancel _ _
  rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (aux_sym_6440.dist_le_lem_339 (aux_sym_1852 S.A) _ _) (Nat.cast_nonneg _)
private theorem of_eventually_dist_lem_2 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_nhds_of_eventually_lem_15 S (h.mono fun i hi => by rwa [abs_of_nonneg dist_nonneg])
private theorem filter_of_nnreal_lem (c : ℝ≥0) :
    (fun i => ((⌈(c : ℝ) * S.lam i⌉₊ : ℕ) : ℝ)) =O[(R.U : Filter ℕ)]
      fun i => R.J i ^ (1 / 10 : ℝ) := by
  simpa using filter_lem_6 (fun i => by positivity) ((filter_lem_14 S).const_mul_left _) 0
private theorem aux_sym_7570.filter_lem (h : S.aux_sym_7570 y) (fin : ∀ i, S.A.AuxNs1526 (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  exact (IsBigO.of_norm_le fun i => by
    rw [Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i))]; exact le i).trans (h.height.const_mul_left t)
theorem aux_sym_96.tendsto_nhds_lem_268 (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact AuxStruct28.tendsto_nhds_lem_268 ⟨y, hy⟩ ⟨y', hy'⟩
theorem aux_sym_96.tendsto_nhds_lem_260 (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z) :
    Tendsto (fun i => aux_sym_10020.aux_sym_6129 (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 (aux_sym_10020.aux_sym_6129 x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact (aux_sym_8508.tendsto_nhds_lem_260 (⟨y, hy⟩ : S.AuxStruct28) ⟨y', hy'⟩).congr fun i => by ring
theorem aux_sym_96.tendsto_nhds_lem_254 (h : S.aux_sym_96 y x) :
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (aux_sym_10020.aux_sym_2804 x)) ∧
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (y i).aux_sym_2728 / S.lam i) (R.U : Filter ℕ) (𝓝 (aux_sym_10020.aux_sym_2804 x)) ∧
    Tendsto (fun i => dist (y i) (y i).aux_sym_2728 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨ha, hy, rfl⟩ := h
  have n₁ := (aux_sym_8508.tendsto_nhds_lem_254 (⟨y, hy⟩ : S.AuxStruct28)).congr
    (f₂ := fun i => aux_sym_10020.aux_sym_2804 (y i) / S.lam i) fun i => aux_eq_lem_4088 S i _
  have n₃ : Tendsto (fun i => dist (y i) (y i).aux_sym_2728 / S.lam i) R.U (𝓝 0) := by
    simpa [AuxNs2793.dist_eq_lem_154 (aux_sym_1852 S.A), abs_div] using
      ha.mean.tendsto_div_nhds_zero.abs
  refine ⟨n₁, n₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) n₃), n₃⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (Nat.cast_nonneg _)
theorem aux_sym_7570.tendsto_nhds_le_lem_24 (h : S.aux_sym_7570 y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧
      0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := eventually_filter_le_lem_86 S h.height
  have t := tendsto_nhds_lem_109 R.U hC
  refine ⟨t, ge_of_tendsto t ?_⟩
  filter_upwards [aux_lem_21404 S] with i hi
  exact div_nonneg (S.d.aux_sym_3481 (h.fin i)) hi.le
theorem aux_sym_7570.aux_lem_93 (h : S.aux_sym_7570 y)
    (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10020.aux_sym_2804 (y i) ≤ C * S.lam i) :
    ∃ x, S.aux_sym_96 y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨aux_sym_8508.mk ⟨y, C, ?_⟩, h, _, rfl⟩
  filter_upwards [hC, aux_le_lem_6335 S] with i hi hl
  rw [aux_eq_lem_4088, div_le_iff₀ (by linarith)]
  exact hi
theorem aux_sym_96.aux_lem_546 (h : S.aux_sym_96 y x) (h' : S.aux_sym_7570 y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.aux_sym_96 y' x := by
  obtain ⟨-, hy, rfl⟩ := h
  exact AuxStruct28.rep ⟨y, hy⟩ h' e
theorem eventually_filter_eq_lem_32 (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.aux_sym_7570 y' ∧ (∀ i, aux_sym_10033.AuxNs2652 (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  obtain ⟨y', k, e⟩ : ∃ y' : ℕ → S.A.M.F, (∀ i, S.A.AuxNs1526 (y' i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ i)) ∧
      y' =ᶠ[(R.U : Filter ℕ)] y :=
    ⟨fun i => if S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (ρ i) then y i else 0, fun i => by
      dsimp only
      split_ifs with hi
      exacts [hi, ⟨.aux_sym_256, aux_sym_10033.AuxNs2652.aux_sym_256.aux_sym_224 (Nat.zero_le _)⟩], h.mono fun i hi => ite_eq_left hi⟩
  exact ⟨y', ⟨fun i => (k i).1, ⟨ρ, fun i => (k i).2, hρ⟩,
    hm.congr' (e.fun_comp aux_sym_6440.aux_sym_181).symm .rfl,
    hD.congr' (e.fun_comp S.d.D).symm .rfl⟩, fun i => (k i).2, e⟩
private theorem aux_sym_7570.aux_sym_2116 (h : S.aux_sym_7570 y) (h' : S.aux_sym_7570 y') {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y := by
  refine le_of_tendsto_of_tendsto (aux_sym_7570.tendsto_nhds_le_lem_24 h').1 ((aux_sym_7570.tendsto_nhds_le_lem_24 h).1.const_mul t) ?_
  filter_upwards [aux_lem_21404 S] with i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem aux_lem_22072 : S.aux_sym_96 (fun _ => 0) 0 := by
  refine ⟨⟨fun _ => .aux_sym_256, ⟨fun _ => 0, fun _ => aux_sym_10033.AuxNs2652.aux_sym_256, ?_⟩, ?_, ?_⟩, _, aux_sym_8508.aux_eq_lem_274⟩
  · simp only [Nat.cast_zero]; exact isBigO_zero _ _
  · simp only [aux_sym_6440.aux_sym_8397]; exact isLittleO_zero _ _
  · simp only [AuxNs273.aux_lem_13119]; exact isBigO_zero _ _
private theorem aux_sym_7570.box (h : S.aux_sym_7570 y) (h' : S.aux_sym_7570 y') :
    S.aux_sym_7570 (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, hρ, h_step_49239⟩ := h.range
  obtain ⟨ρ', h_step_39170, h_step_12477⟩ := h'.range
  have box (i : ℕ) := aux_le_lem_10485 S.d S.hA.nonneg S.hA.box (r := ρ i + ρ' i + 1) (by omega)
    (h.fin i) (h'.fin i) ((hρ i).aux_sym_224 (by omega)) ((h_step_39170 i).aux_sym_224 (by omega))
  have m := (filter_lem_27 S (f := fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ))
    (by simpa using (h_step_49239.add h_step_12477).add (filter_lem_28 R 1))).const_mul_left (2 * S.c₀)
  have adm : S.aux_sym_7570 (fun i => y i ⊞₂ y' i) := ⟨fun i => (h.fin i).box (h'.fin i),
    ⟨_, fun i => (hρ i).box (h_step_39170 i), by push_cast; exact h_step_49239.add h_step_12477⟩,
    by simpa only [aux_sym_6440.aux_eq_lem_2289] using h.mean.add h'.mean,
    (IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (S.d.aux_sym_3481 ((h.fin i).box (h'.fin i)))]
      exact box i).trans ((h.height.add h'.height).add m.isBigO)⟩
  refine ⟨adm, (le_of_tendsto_of_tendsto (aux_sym_7570.tendsto_nhds_le_lem_24 adm).1 (((aux_sym_7570.tendsto_nhds_le_lem_24 h).1.add
    (aux_sym_7570.tendsto_nhds_le_lem_24 h').1).add m.tendsto_div_nhds_zero) ?_).trans_eq (add_zero _)⟩
  filter_upwards [aux_lem_21404 S] with i hi
  exact (div_le_div_of_nonneg_right (box i) hi.le).trans_eq (by ring)
theorem aux_sym_96.box (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z) :
    S.aux_sym_96 (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ha', hy', rfl⟩ := h'
  have hb := aux_sym_7570.box ha ha'
  obtain ⟨⟨w, aux_sym_9191⟩, hw, e⟩ := aux_sym_8508.aux_eq_lem_15624 (⟨y, hy⟩ : S.AuxStruct28) ⟨y', hy'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext hw
  exact ⟨⟨hb.1, aux_sym_9191, e⟩, hb.2⟩
theorem aux_sym_96.smul (h : S.aux_sym_96 y x) (t : ℝ≥0) : ∃ y', S.aux_sym_96 y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, aux_sym_10033.AuxNs2652 (y i) ρ → aux_sym_10033.AuxNs2652 (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨ha, hy, rfl⟩ := h
  choose y' fin le aux_sym_3679 aux_sym_5829 using fun i => aux_lem_11091 S.d (ha.fin i) t
  obtain ⟨ρ, hρ, h_step_49239⟩ := ha.range
  have e := of_eventually_dist_lem_2 (y := fun i => t • y i) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (aux_sym_3679 i))
  have adm : S.aux_sym_7570 y' := ⟨fin, ⟨_, fun i => aux_sym_5829 i _ (hρ i),
      filter_lem_6 (fun i => by positivity) (h_step_49239.const_mul_left _) 1⟩,
    filter_of_tendsto_nhds_lem_3 (by simpa only [aux_sym_6440.aux_sym_1080] using ha.mean.const_mul_left (t : ℝ)) e,
    aux_sym_7570.filter_lem ha fin le⟩
  refine ⟨y', ?_, aux_sym_7570.aux_sym_2116 ha adm le, aux_sym_3679, aux_sym_5829⟩
  exact AuxStruct28.rep (aux_sym_8508.nnrealDef_26 t ⟨y, hy⟩) adm e
theorem aux_sym_96.aux_sym_192 (h : S.aux_sym_96 y x) (g : aux_sym_7646) :
    S.aux_sym_96 (fun i => g i • y i) (S.auxDef_6148 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, h_step_49239⟩ := ha.range
  have hD i : S.d.D (g i • y i) = S.d.D (y i) := S.d.aux_eq_lem_5493 (g i) (ha.fin i)
  have adm : S.aux_sym_7570 (fun i => g i • y i) :=
    ⟨fun i => (ha.fin i).aux_sym_192 (g i), ⟨ρ, fun i => aux_lem_1490 (hρ i) (g i), h_step_49239⟩,
      ha.mean.congr_left fun i => (S.A.toAuxStruct53.aux_eq_lem_14757 (g i) (y i)).symm,
      ha.height.congr_left fun i => (hD i).symm⟩
  exact ⟨⟨adm, _, S.aux_eq_lem_7084 g ⟨y, hy⟩⟩, by simp only [AuxStruct10.ht, hD]⟩
theorem aux_sym_96.aux_decl_133 (h : S.aux_sym_96 y x) (a : ℝ≥0) : ∃ y', S.aux_sym_96 y' (S.nnrealDef_37 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728) ≤ 3) ∧
    ∀ i, aux_sym_10033.AuxNs2652 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, -⟩ := ha.range
  choose y' fin le aux_sym_3679 aux_sym_5829 using fun i => aux_lem_29105 S.d (ha.fin i) (hρ i) (a * S.lam i)
  have aux_sym_10838 i : aux_sym_10033.AuxNs2652 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
    convert aux_sym_5829 i using 2; push_cast; ring
  have e := of_eventually_dist_lem_2 (y := fun i => ((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (aux_sym_3679 i))
  have aux_sym_4613 i : S.d.D (y' i) ≤ 1 * S.d.D (y i) := by rw [one_mul]; exact le i
  have adm : S.aux_sym_7570 y' := ⟨fin, ⟨_, aux_sym_10838, filter_of_nnreal_lem (2 * a)⟩, filter_of_tendsto_nhds_lem_3 (by
    simp only [aux_sym_6440.aux_eq_zero_lem_991 (aux_sym_1852 S.A)]; exact isLittleO_zero _ _) e,
    aux_sym_7570.filter_lem ha fin aux_sym_4613⟩
  refine ⟨y', ?_, by simpa using aux_sym_7570.aux_sym_2116 ha adm aux_sym_4613, fun i => (aux_sym_3679 i).trans (by norm_num), aux_sym_10838⟩
  rw [S.eq_of_nnreal_lem_45]
  exact AuxStruct28.rep (AuxStruct28.aux_decl_133 a ⟨y, hy⟩) adm e
theorem AuxNs1071.aux_sym_939 {a} (h : x ∈ S.AuxNs1071 a) : x ∈ S.AuxNs5212 := by
  exact ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem AuxNs1071.mono {a a'} (h : x ∈ S.AuxNs1071 a) (ha : a ≤ a') : x ∈ S.AuxNs1071 a' := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨y, hy, hl.mono fun i hi => hi.aux_sym_224 (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)))⟩
theorem AuxNs1071.smul {a} (h : x ∈ S.AuxNs1071 a) (t : ℝ≥0) : t • x ∈ S.AuxNs1071 (t * a) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y₁, h₁, -, -, h_step_18501⟩ := aux_sym_96.smul hy t
  obtain ⟨ρ₁, h_step_44265, -⟩ := h₁.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e := of_eventually_dist_lem_2 (y' := fun i => (y₁ i).aux_decl_133 (n i)) (c := t + 2) (by
    filter_upwards [hl] with i hi
    set c := ⌈(a : ℝ) * S.lam i⌉₊
    have := dist_le_of_nnreal_lem_4 (aux_sym_1852 S.A) (y₁ i) (⌈(t : ℝ) * c⌉₊ + 1 : ℕ) (n i)
    rw [AuxNs2793.aux_eq_lem_10710 (h_step_18501 i _ hi)] at this
    have c₁ : (c : ℝ) < a * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    have c₂ : (a : ℝ) * S.lam i ≤ c := Nat.le_ceil _
    have c₃ : ((t * a : ℝ≥0) : ℝ) * S.lam i ≤ n i := Nat.le_ceil _
    have c₄ : (n i : ℝ) < (t * a : ℝ≥0) * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at this c₃ c₄
    refine this.trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [Nat.le_ceil ((t : ℝ) * c), t.coe_nonneg,
      Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ t * c)])
  have aux_sym_2722 i : S.A.AuxNs1526 ((y₁ i).aux_decl_133 (n i)) := (h₁.1.fin i).aux_decl_133 _
  exact ⟨_, aux_sym_96.aux_lem_546 h₁ ⟨aux_sym_2722, ⟨n, fun i => aux_lem_25550 (h_step_44265 i) _, filter_of_nnreal_lem (t * a)⟩,
    filter_of_tendsto_nhds_lem_3 h₁.1.mean e, aux_sym_7570.filter_lem h₁.1 aux_sym_2722 (t := 1) fun i => by
      rw [one_mul]; exact S.d.le_of_nnreal_lem_203 (h₁.1.fin i) _⟩ e, .of_forall fun i => aux_lem_25550 (h_step_44265 i) _⟩
private theorem AuxNs1071.box {a a'} (h : x ∈ S.AuxNs1071 a) (h' : z ∈ S.AuxNs1071 a') :
    x ⊞₂ z ∈ S.AuxNs1071 (a + a' + 2) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y', hy', hl'⟩ := h'
  refine ⟨_, (aux_sym_96.box hy hy').1, ?_⟩
  filter_upwards [hl, hl', aux_le_lem_6335 S] with i h₁ h₂ h₃
  refine (h₁.box h₂).aux_sym_224 ((Nat.cast_le (α := ℝ)).1 ?_)
  have := Nat.le_ceil (((a + a' + 2 : ℝ≥0) : ℝ) * S.lam i)
  push_cast at this ⊢
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * S.lam i),
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a' * S.lam i)]
private theorem AuxNs1071.aux_sym_192 {a} (h : x ∈ S.AuxNs1071 a) (g : aux_sym_7646) : S.auxDef_6148 g x ∈ S.AuxNs1071 a := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨_, (aux_sym_96.aux_sym_192 hy g).1, hl.mono fun i hi => aux_lem_1490 hi (g i)⟩
private theorem aux_sym_96.mem_of_nnreal_lem_6 (h : S.aux_sym_96 y x) (a : ℝ≥0) : S.nnrealDef_37 a x ∈ S.AuxNs1071 (2 * a) := by
  obtain ⟨y', hy', -, -, aux_sym_5829⟩ := aux_sym_96.aux_decl_133 h a
  exact ⟨y', hy', .of_forall aux_sym_5829⟩
theorem aux_sym_96.aux_sym_939 (h : S.aux_sym_96 y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
      dist (y i) ((y i).aux_decl_133 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.AuxNs5212 := by
  have hn := (aux_sym_96.tendsto_nhds_lem_254 h).2.2
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 4) (by positivity)
  refine ⟨S.nnrealDef_37 a x, Set.mem_iUnion.2 ⟨2 * a, aux_sym_96.mem_of_nnreal_lem_6 h a⟩, ?_⟩
  obtain ⟨-, hy, rfl⟩ := h
  rw [S.eq_of_nnreal_lem_45]
  refine (le_of_tendsto_of_tendsto (AuxStruct28.tendsto_nhds_lem_268 _ _) (hn.add_const (ε / 4)) ?_).trans_lt
    (by linarith)
  filter_upwards [ha, (AuxNs2793.aux_sym_9372 S).eventually_gt_atTop 0] with i hi hl
  show dist (y i) ((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728 / S.lam i ≤ _
  rw [div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
  linarith [dist_triangle (y i) (y i).aux_sym_2728 ((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728,
    aux_sym_6440.dist_le_lem_184 (aux_sym_1852 S.A) (y i) ((y i).aux_decl_133 (a * S.lam i))]
private theorem aux_lem_4092 {f : S.auxDef_11078 → S.auxDef_11078} (hf : Continuous f)
    (rep : ∀ y x, S.aux_sym_96 y x → ∃ y', S.aux_sym_96 y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.AuxNs1071 a, ∃ a', f x ∈ S.AuxNs1071 a') : ∀ x ∈ S.AuxNs5212, f x ∈ S.AuxNs5212 := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, closure_mono ?_ (image_closure_subset_closure_image hf ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hw
  obtain ⟨a', h'⟩ := bdd a w ha
  exact Set.mem_iUnion.2 ⟨a', h'⟩
variable (S)
theorem aux_lem_15869 : (0 : S.auxDef_11078) ∈ S.AuxNs5212 := by
  exact AuxNs1071.aux_sym_939 (a := 0) ⟨fun _ => 0, aux_lem_22072, .of_forall fun i => by
    simpa using aux_sym_10033.AuxNs2652.aux_sym_256⟩
theorem mem_of_nnreal_lem_2 (t : ℝ≥0) : ∀ x ∈ S.AuxNs5212, t • x ∈ S.AuxNs5212 := by
  exact aux_lem_4092 (LipschitzWith.of_dist_le_mul fun x y => (aux_sym_10020.dist_eq_of_nnreal_lem t x y).le).continuous
    (fun _ _ h => (aux_sym_96.smul h t).imp fun _ h => h.1) fun a _ h => ⟨t * a, AuxNs1071.smul h t⟩
theorem aux_lem_22662 : ∀ x ∈ S.AuxNs5212, ∀ z ∈ S.AuxNs5212, x ⊞₂ z ∈ S.AuxNs5212 := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (aux_sym_96.box hy hy').1⟩,
    map_mem_closure₂ (f := fun a b => a ⊞₂ b) aux_sym_10020.continuous_lem_69 hx hz ?_⟩
  intro a ha b hb
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
  obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 hb
  exact Set.mem_iUnion.2 ⟨_, AuxNs1071.box hc hc'⟩
theorem aux_mem_lem_311 (g : aux_sym_7646) : ∀ x ∈ S.AuxNs5212, S.auxDef_6148 g x ∈ S.AuxNs5212 := by
  exact aux_lem_4092 (S.aux_lem_656 g).continuous (fun _ _ h => ⟨_, (aux_sym_96.aux_sym_192 h g).1⟩)
    fun a _ h => ⟨a, AuxNs1071.aux_sym_192 h g⟩
theorem mem_of_nnreal_lem_6 (a : ℝ≥0) : ∀ x ∈ S.AuxNs5212, S.nnrealDef_37 a x ∈ S.AuxNs1071 (2 * a) := by
  rintro x ⟨⟨y, hy⟩, -⟩
  exact aux_sym_96.mem_of_nnreal_lem_6 hy a
theorem aux_eq_lem_12742 (x : S.auxDef_11078) : S.auxDef_6148 1 x = x := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  rw [S.aux_eq_lem_7084]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => one_smul _ (p.val i))
theorem aux_eq_lem_15054 (g h : aux_sym_7646) (x : S.auxDef_11078) : S.auxDef_6148 (g * h) x = S.auxDef_6148 g (S.auxDef_6148 h x) := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  rw [S.aux_eq_lem_7084, S.aux_eq_lem_7084, S.aux_eq_lem_7084]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem aux_eq_lem_13997 (g : aux_sym_7646) (x z : S.auxDef_11078) : S.auxDef_6148 g (x ⊞₂ z) = S.auxDef_6148 g x ⊞₂ S.auxDef_6148 g z := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 z
  obtain ⟨w, hw, e⟩ := aux_sym_8508.aux_eq_lem_15624 p q
  obtain ⟨w', hw', e'⟩ := aux_sym_8508.aux_eq_lem_15624 (AuxStruct28.aux_sym_192 g p) (AuxStruct28.aux_sym_192 g q)
  rw [e, S.aux_eq_lem_7084, S.aux_eq_lem_7084, S.aux_eq_lem_7084, e']
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => (congrArg _ (hw i)).trans
    ((S.A.toAuxStruct53.aux_eq_lem_10995 _ _ _).trans (hw' i).symm))
theorem eq_of_nnreal_lem_501 (g : aux_sym_7646) (t : ℝ≥0) (x : S.auxDef_11078) : S.auxDef_6148 g (t • x) = t • S.auxDef_6148 g x := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  rw [aux_sym_8508.aux_eq_lem_191, S.aux_eq_lem_7084, S.aux_eq_lem_7084, aux_sym_8508.aux_eq_lem_191]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => S.A.toAuxStruct53.eq_of_nnreal_lem_290 (g i) t (p.val i))
theorem aux_eq_lem_15322 (g : aux_sym_7646) (x z : S.auxDef_11078) : aux_sym_10020.aux_sym_6129 (S.auxDef_6148 g x) (S.auxDef_6148 g z) = aux_sym_10020.aux_sym_6129 x z := by
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 z
  rw [S.aux_eq_lem_7084, S.aux_eq_lem_7084]
  exact tendsto_nhds_unique (aux_sym_8508.tendsto_nhds_lem_260 (AuxStruct28.aux_sym_192 g p) (AuxStruct28.aux_sym_192 g q)) ((aux_sym_8508.tendsto_nhds_lem_260 p q).congr
    fun i => congrArg _ (AuxStruct53.aux_eq_lem_13580 _ (g i) (p.val i) (q.val i)).symm)
end AuxStruct10

end aux_sym_4249.AuxNs1028
