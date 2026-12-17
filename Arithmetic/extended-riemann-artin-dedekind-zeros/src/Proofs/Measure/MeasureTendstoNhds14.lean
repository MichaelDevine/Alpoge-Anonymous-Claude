module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Topology.FilterIInfISupEq
import Proofs.Measure.MeasurableMeasureTendstoDefs2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

namespace AuxNs5727
variable (m : AuxNs5727 M)
def aux_sym_7740 (k : ℕ) : AuxStruct56 M := (m.aux_lem_31239 two_ne_zero k).choose
def auxDef_5989 (k : ℕ) (φ : aux_sym_340 M) : aux_sym_340 M := ((m.aux_sym_7740 k).aux_lem_233 fun i => (m.aux_sym_7740 k).π i * φ).choose
def iSupDef (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.aux_sym_7740 k).aux_decl_218 i).linearMapDef_4 ((m.aux_sym_7740 k).π i)
def AuxNs349 (φ φ₀ : aux_sym_340 M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => aux_sym_3844.aux_sym_332 (m.auxDef_5989 k φ - φ₀)) atTop (𝓝 0)
def AuxNs5841 (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => AuxStruct315.aux_decl_247 (m.iSupDef k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ h_step_36782 : aux_sym_340 M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem aux_eq_lem_7310 (m : AuxNs5727 M) (k : ℕ) (i : ℤ) : (m.aux_sym_7740 k).aux_decl_218 i = m.up.step (i / 2 ^ k) := by
  simpa [aux_sym_7740] using (m.aux_lem_31239 two_ne_zero k).choose_spec.2.2.1 i
private theorem aux_le_lem_9280 (m : AuxNs5727 M) (k : ℕ) (i : ℤ) :
    (m.aux_sym_7740 k).aux_sym_117 i ≤ m.aux_sym_9054.step (-(i / 2 ^ k)) := by
  rw [show (m.aux_sym_7740 k).aux_sym_117 i = _ from (m.aux_lem_31239 two_ne_zero k).choose_spec.2.2.2 i]
  exact iSup₂_le fun b hb => m.aux_sym_9054.anti (by push_cast at hb ⊢; exact hb.le)
private theorem aux_lem_20672 (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) :
    Stab φ ((m.aux_sym_7740 k).aux_decl_218 i) := by
  rw [aux_eq_lem_7310]; exact h _
private theorem aux_lem_4871 (h : m.AuxNs6352 S) (k : ℕ) (i : ℤ) : Stab ((m.aux_sym_7740 k).π i) S := by
  rw [show (m.aux_sym_7740 k).π i = _ from (m.aux_lem_31239 two_ne_zero k).choose_spec.1 i]; exact aux_lem_17870 h _
private theorem aux_eq_lem_1712 (m : AuxNs5727 M) (k : ℕ) (φ : aux_sym_340 M) :
    m.auxDef_5989 k φ = AuxNs1048.auxDef_5989 (m.aux_sym_7740 k) φ := rfl
private theorem aux_eq_lem_2145 (m : AuxNs5727 M) (k : ℕ) (S : M.Sub Unit) :
    m.iSupDef k S = AuxNs1048.iSupDef (m.aux_sym_7740 k) S := rfl

theorem aux_le_lem_9523 (h : S ≤ T) : m.iSupDef k S ≤ m.iSupDef k T :=
  AuxNs1048.aux_le_lem_9523 _ h

theorem AuxNs349.aux_sym_62 : m.AuxNs349 1 1 :=
  ⟨fun _ => Stab.aux_sym_62 _, by simp [aux_eq_lem_1712, AuxNs1048.aux_eq_lem_2321, aux_sym_3844.aux_iff_lem_1685]⟩

private theorem AuxNs349.aux_sym_256 : m.AuxNs349 0 0 :=
  ⟨fun _ => Stab.aux_sym_256 _, by simp [aux_eq_lem_1712, AuxNs1048.aux_eq_zero_lem_1946, aux_sym_3844.aux_iff_lem_1685]⟩

theorem AuxNs349.mul (h : m.AuxNs349 φ φ₀) (h' : m.AuxNs349 ψ h_step_36782) : m.AuxNs349 (φ * ψ) (φ₀ * h_step_36782) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [aux_eq_lem_1712, AuxNs1048.aux_eq_lem_10391 (aux_lem_20672 h.1 k) (aux_lem_20672 h'.1 k),
    show ∀ a b c d : aux_sym_340 M, a * b - c * d = (a - c) * b + c * (b - d) from fun a b c d => by
      simp only [sub_mul, mul_sub]; abel]
  exact (aux_sym_3844.aux_le_lem_8422 _ _).trans (add_le_add (aux_sym_3844.aux_le_lem_6613 _ _).1 (aux_sym_3844.aux_le_lem_6613 _ _).2)

private theorem AuxNs349.add (h : m.AuxNs349 φ φ₀) (h' : m.AuxNs349 ψ h_step_36782) : m.AuxNs349 (φ + ψ) (φ₀ + h_step_36782) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [aux_eq_lem_1712, AuxNs1048.aux_eq_lem_3231, add_sub_add_comm]
  exact aux_sym_3844.aux_le_lem_8422 _ _

private theorem AuxNs349.smul (c : K) (h : m.AuxNs349 φ φ₀) : m.AuxNs349 (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun k => ?_) h.2⟩
  rw [aux_eq_lem_1712, AuxNs1048.aux_eq_lem_15368, ← smul_sub]
  exact AuxNs1048.aux_le_lem_1681 _ _

private theorem AuxNs349.of_tendsto_nhds_lem_27 {a a₀ : ℕ → aux_sym_340 M} (h : ∀ n, m.AuxNs349 (a n) (a₀ n))
    (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => aux_sym_3844.aux_sym_332 (a n - φ)) atTop (𝓝 0))
    (h_step_16051 : Tendsto (fun n => aux_sym_3844.aux_sym_332 (a₀ n - φ₀)) atTop (𝓝 0)) : m.AuxNs349 φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (aux_sym_3844.aux_le_lem_4858 _),
    fun ε hε => ?_⟩⟩
  have aux_sym_7858 : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hn₀⟩ :=
    ((lim.eventually (gt_mem_nhds aux_sym_7858)).and (h_step_16051.eventually (gt_mem_nhds aux_sym_7858))).exists
  filter_upwards [(h n).2.eventually (gt_mem_nhds aux_sym_7858)] with k hk
  have e1 := AuxNs1048.aux_le_lem_3708 (aux_lem_20672 (fun b => (hφ b).aux_sym_60 ((h n).1 b)) k)
  rw [AuxNs1048.aux_eq_lem_15712, AuxNs1048.aux_eq_lem_13888 φ, ← aux_eq_lem_1712, ← aux_eq_lem_1712] at e1
  linarith [AuxNs1048.aux_le_lem_8062 (m.auxDef_5989 k φ) (m.auxDef_5989 k (a n)) φ₀,
    AuxNs1048.aux_le_lem_8062 (m.auxDef_5989 k (a n)) (a₀ n) φ₀]

theorem AuxNs5841.aux_lem_19617 (h : m.AuxNs5301 x) : m.AuxNs5841 x x := fun a =>
  (tendsto_congr fun k => by
    rw [aux_eq_lem_2145, AuxNs1048.aux_eq_lem_14000 (aux_lem_4871 (h a) k), AuxStruct315.aux_sym_5233]).2 tendsto_const_nhds

private theorem aux_le_lem_5619 (h : m.AuxNs5301 x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.iSupDef k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  have hz : m.AuxNs5301 (x₀ ⊞₂ m.up) := m.aux_sym_2786.aux_lem_29127 h m.aux_sym_2786.aux_sym_5519
  refine iSup_le fun i => ?_
  have h₁ : (x.step a ⊓ (m.aux_sym_7740 k).aux_decl_218 i).linearMapDef_4 ((m.aux_sym_7740 k).π i) ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) :=
    (AuxStruct26.Sub.aux_le_lem_3456 _ (by rw [aux_eq_lem_7310, ← e]; exact aux_sym_6440.aux_le_lem_6193 _ _ _ _)).trans
      (aux_lem_4871 (hz _) k i)
  have h₂ : (x.step a ⊓ (m.aux_sym_7740 k).aux_decl_218 i).linearMapDef_4 ((m.aux_sym_7740 k).π i) ≤ m.aux_sym_9054.step (-((i + 1 : ℤ) / 2 ^ k)) :=
    (aux_le_lem_3203 _ _).trans (((m.aux_sym_7740 k).aux_le_lem_8084 (lt_add_one i)).trans (aux_le_lem_9280 m k (i + 1)))
  have h₃ := (le_inf h₁ h₂).trans (aux_sym_6440.aux_le_lem_6193 _ _ _ _)
  rwa [m.aux_sym_2786.aux_eq_lem_8972 h,
    show a + (i : ℝ) / 2 ^ k + -(((i + 1 : ℤ) : ℝ) / 2 ^ k) = a - 1 / 2 ^ k by
    push_cast; ring] at h₃

private theorem tendsto_nhds_lem_114 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun i j hij =>
    x.anti (by gcongr <;> norm_num)
  have e : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                                                       linarith))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hb) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_div_pow] at hk
    exact (iInf_le _ k).trans (x.anti (by linarith))
  simpa only [e] using aux_sym_7861.tendsto_nhds_lem_204 anti

theorem AuxNs5841.aux_lem_20706 (h : m.AuxNs5301 x₀) (law : x.aux_decl_3 = x₀.aux_decl_3) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) :
    m.AuxNs5841 x x₀ := fun a => by
  have aux_sym_6589 : val (x.step a) = val (x₀.step a) := by rw [← aux_sym_6440.aux_eq_lem_3850, ← aux_sym_6440.aux_eq_lem_3850, law]
  refine squeeze_zero (fun _ => AuxStruct315.aux_le_lem_7355 _ _) (fun k => ?_)
    (by simpa only [sub_self, mul_zero] using
      ((tendsto_nhds_lem_114 x₀ a).sub_const (val (x₀.step a))).const_mul 2)
  have aux_sym_3262 : val (m.iSupDef k (x.step a)) = val (x.step a) := AuxNs1048.aux_eq_lem_5365 _ _
  have le₂ : x₀.step a ≤ x₀.step (a - 1 / 2 ^ k) :=
    x₀.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                linarith)
  have t := AuxStruct315.aux_le_lem_7107 (m.iSupDef k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [AuxStruct315.aux_eq_lem_3923 (aux_le_lem_5619 h e k a),
    AuxStruct315.aux_eq_lem_10867 (x₀.step (a - 1 / 2 ^ k)) (x₀.step a),
    AuxStruct315.aux_eq_lem_3923 le₂, aux_sym_3262, aux_sym_6589] at t
  linarith

section h_step_55789
variable (N : AuxNs5727 M) (a : ℝ)

private theorem indicator_lem_6 :
    N.aux_sym_262 ((Set.Ici a).indicator 1) * N.aux_sym_262 ((Set.Ici a).indicator 1) =
      N.aux_sym_262 ((Set.Ici a).indicator 1) := by
  rw [AuxNs5727.aux_sym_262, ← aux_eq_lem_7004 (.aux_decl_155 measurableSet_Ici) (.aux_decl_155 measurableSet_Ici),
    ← Set.inter_indicator_one, Set.inter_self]

private theorem indicator_le_lem_3 :
    aux_decl_375 (1 - N.aux_sym_262 ((Set.Ici a).indicator 1)) ≤ N.aux_sym_9054.step (-a) := by
  have e : 1 - N.aux_sym_262 ((Set.Ici a).indicator 1) =
      N.aux_sym_262 ((Set.Iic (- -a)).indicator 1) * N.aux_sym_262 ((Set.Iio a).indicator 1) := by
    rw [neg_neg, AuxNs5727.aux_sym_262, AuxNs5727.aux_sym_262, AuxNs5727.aux_sym_262,
      ← aux_eq_lem_7004 (.aux_decl_155 measurableSet_Iic) (.aux_decl_155 measurableSet_Iio),
      ← Set.inter_indicator_one, Set.inter_eq_right.2 Set.Iio_subset_Iic_self, sub_eq_iff_eq_add',
      ← aux_eq_lem_1786 (.aux_decl_155 measurableSet_Ici) (.aux_decl_155 measurableSet_Iio), ← Set.compl_Ici,
      Set.indicator_self_add_compl, aux_eq_lem_3111]
  rw [e, ← N.indicator_eq_lem_2]
  exact aux_le_lem_7329 _ _

private theorem indicator_eq_lem_10 (ha : N.up.aux_decl_3 {a} = 0) :
    aux_decl_375 (1 - N.aux_sym_262 ((Set.Ici a).indicator 1)) = N.aux_sym_9054.step (-a) := by
  refine aux_sym_3844.aux_eq_lem_8229 (indicator_le_lem_3 N a) ?_
  have h₁ : aux_sym_3844.aux_sym_6360 (aux_decl_375 (N.aux_sym_262 ((Set.Ici a).indicator 1))) +
      aux_sym_3844.aux_sym_6360 (aux_decl_375 (1 - N.aux_sym_262 ((Set.Ici a).indicator 1))) = M.aux_sym_127 :=
    aux_sym_3844.aux_eq_lem_8074 (AuxStruct26.Sub.aux_lem_18872 (indicator_lem_6 N a))
  have h₂ := aux_sym_3844.aux_eq_lem_8074 (N.aux_sym_2786.aux_lem_330 ha)
  rw [N.indicator_eq_lem] at h₁
  linarith
end h_step_55789

private theorem AuxNs349.indicator_lem_4 {N N₀ : AuxNs5727 M} (h : N.AuxNs5301 m.up) (up : m.AuxNs5841 N.up N₀.up)
    (aux_sym_9054 : m.AuxNs5841 N.aux_sym_9054 N₀.aux_sym_9054)
    {a : ℝ} (ha : N₀.up.aux_decl_3 {a} = 0) :
    m.AuxNs349 (N.aux_sym_262 ((Set.Ici a).indicator 1)) (N₀.aux_sym_262 ((Set.Ici a).indicator 1)) := by
  have st : ∀ b, Stab (N.aux_sym_262 ((Set.Ici a).indicator 1)) (m.up.step b) := fun b => aux_lem_17870 (h b) _
  refine ⟨st, squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun k => ?_)
    (by simpa using (up a).add (aux_sym_9054 (-a)))⟩
  refine (AuxNs1048.aux_le_lem_8555 (indicator_lem_6 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [N₀.indicator_eq_lem]
    refine (AuxStruct315.aux_le_lem_5168 ?_ _).trans (AuxNs1048.aux_le_lem_4192 _ _)
    rw [← N.indicator_eq_lem a]
    exact AuxNs1048.aux_le_lem_7762 (aux_lem_20672 st k)
  · rw [indicator_eq_lem_10 N₀ a ha]
    refine (AuxStruct315.aux_le_lem_5168 ?_ _).trans (AuxNs1048.aux_le_lem_4192 _ _)
    rw [aux_eq_lem_1712, ← AuxNs1048.aux_eq_lem_2321 (m.aux_sym_7740 k), ← AuxNs1048.aux_eq_lem_15712]
    exact (AuxNs1048.aux_le_lem_7762 (aux_lem_20672 (fun b => (Stab.aux_sym_62 _).aux_sym_60 (st b)) k)).trans
      (AuxNs1048.aux_le_lem_9523 _ (indicator_le_lem_3 N a))

theorem AuxNs349.aux_sym_262 {N N₀ : AuxNs5727 M} (h : N.AuxNs5301 m.up) (up : m.AuxNs5841 N.up N₀.up)
    (aux_sym_9054 : m.AuxNs5841 N.aux_sym_9054 N₀.aux_sym_9054) (f : ℝ → K) :
    m.AuxNs349 (N.aux_sym_262 f) (N₀.aux_sym_262 f) := by
  by_cases hf : AuxNs3632 f
  swap
  · have z : ∀ C : AuxNs3234 ℝ (M.Sub Unit), auxDef_8324 C f = 0 := fun C =>
      (aux_ne_zero_lem_1105 C).choose_spec.2.2.2.2 f hf
    rw [AuxNs5727.aux_sym_262, AuxNs5727.aux_sym_262, z, z]
    exact AuxNs349.aux_sym_256
  have cl : AuxNs1048.aux_sym_223 fun f => m.AuxNs349 (N.aux_sym_262 f) (N₀.aux_sym_262 f) :=
    { one := by rw [AuxNs5727.aux_sym_262, AuxNs5727.aux_sym_262, aux_eq_lem_3111, aux_eq_lem_3111]; exact AuxNs349.aux_sym_62
      add := fun f g hf hg p q => by simpa only [AuxNs5727.aux_sym_262, aux_eq_lem_1786 hf hg] using p.add q
      mul := fun f g hf hg p q => by simpa only [AuxNs5727.aux_sym_262, aux_eq_lem_7004 hf hg] using p.mul q
      smul := fun c f hf p => by simpa only [AuxNs5727.aux_sym_262, aux_eq_lem_2854 c hf] using p.smul c
      lim := fun f g hf hg p lim => AuxNs349.of_tendsto_nhds_lem_27 p (fun b => aux_lem_17870 (h b) f)
        (AuxNs1048.tendsto_nhds_of_eventually_lem_6 _ hf hg lim) (AuxNs1048.tendsto_nhds_of_eventually_lem_6 _ hf hg lim) }
  refine cl.of_indicator_lem
    ((Measure.countable_meas_level_set_pos (μ := N₀.up.aux_decl_3) measurable_id).dense_compl ℝ)
    (fun a ha => AuxNs349.indicator_lem_4 h up aux_sym_9054 ?_) hf
  simpa [Set.setOf_eq_eq_singleton] using ha

private theorem AuxNs349.tendsto_nhds_lem_290 (h : m.AuxNs349 φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => AuxStruct315.aux_decl_247 (m.iSupDef k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => AuxStruct315.aux_decl_247 (L := M.Sub Unit) ((m.iSupDef k S).linearMapDef_4 (m.auxDef_5989 k φ))
      (S₀.linearMapDef_4 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => AuxStruct315.aux_le_lem_7355 _ _) (fun k => (AuxStruct315.aux_le_lem_7107 _
    ((m.iSupDef k S).linearMapDef_4 φ₀) _).trans (add_le_add (aux_sym_3844.aux_le_lem_9718 _ _ _)
    (AuxNs1048.aux_le_lem_9718 _ _ _))) ?_
  simpa using (h.2.const_mul 2).add hS

theorem AuxNs5841.aux_sym_303 {u u₀ : (aux_sym_340 M)ˣ} (h : m.AuxNs349 u.1 u₀.1) (h' : m.AuxNs349 u⁻¹.1 u₀⁻¹.1)
    (hx : m.AuxNs5841 x x₀) :
    m.AuxNs5841 (auxDef_4375 u • x) (auxDef_4375 u₀ • x₀) := fun a => by
  simp only [aux_eq_lem_12919]
  refine (h.tendsto_nhds_lem_290 (hx a)).congr fun k => ?_
  rw [aux_eq_lem_2145, aux_eq_lem_1712, AuxNs1048.aux_eq_lem_8691 (aux_lem_20672 h.1 k) (aux_lem_20672 h'.1 k)]
  try rfl

theorem aux_lem_18903 (h : m.AuxNs349 φ φ₀) (hx : m.AuxNs5841 x x₀) (hy : m.AuxNs5841 y y₀)
    (s : AuxNs4561 φ x y c) :
    AuxNs4561 φ₀ x₀ y₀ c := fun a =>
  AuxStruct315.le_of_tendsto_eventually_lem_5 (h.tendsto_nhds_lem_290 (hx a)) (hy (a - c)) (.of_forall fun k =>
    (AuxNs1048.aux_le_lem_599 (aux_lem_20672 h.1 k) _).trans (aux_le_lem_9523 (s a)))

theorem aux_lem_16293 (hx : m.AuxNs5841 x x₀) (hy : m.AuxNs5841 y y₀) (s : aux_sym_7087 x y c) : aux_sym_7087 x₀ y₀ c :=
  ⟨fun a => AuxStruct315.le_of_tendsto_eventually_lem_5 (hx a) (hy (a - c)) (.of_forall fun _ => aux_le_lem_9523 (s.1 a)),
    fun a => AuxStruct315.le_of_tendsto_eventually_lem_5 (hy a) (hx (a - c)) (.of_forall fun _ => aux_le_lem_9523 (s.2 a))⟩
end AuxNs5727

end aux_sym_4249.AuxNs4096
