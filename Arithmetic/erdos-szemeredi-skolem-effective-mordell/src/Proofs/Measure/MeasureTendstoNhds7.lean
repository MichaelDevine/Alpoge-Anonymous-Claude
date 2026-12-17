module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Topology.TendstoNhdsFilterEq3
import Proofs.Measure.MeasurableMeasureTendstoDefs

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

private theorem aux_eq_lem_6115 (m : AuxNs5727 M) (k : ℕ) (i : ℤ) : (m.aux_sym_7740 k).π i = m.aux_sym_297 2 k i :=
  (m.aux_lem_31239 two_ne_zero k).choose_spec.1 i
private theorem aux_eq_lem_7310 (m : AuxNs5727 M) (k : ℕ) (i : ℤ) : (m.aux_sym_7740 k).aux_decl_218 i = m.up.step (i / 2 ^ k) := by
  simpa [aux_sym_7740] using (m.aux_lem_31239 two_ne_zero k).choose_spec.2.2.1 i
private theorem aux_le_lem_9280 (m : AuxNs5727 M) (k : ℕ) (i : ℤ) : (m.aux_sym_7740 k).aux_sym_117 i ≤ m.aux_sym_9054.step (-(i / 2 ^ k)) := by
  have lt : (m.aux_sym_7740 k).aux_sym_117 i = _ := (m.aux_lem_31239 two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.aux_sym_9054.anti (by simpa using hb.le))
private theorem aux_lem_20672 (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.aux_sym_7740 k).aux_decl_218 i) :=
  aux_eq_lem_7310 m k i ▸ h _
private theorem aux_lem_4871 (h : m.AuxNs6352 S) (k : ℕ) (i : ℤ) : Stab ((m.aux_sym_7740 k).π i) S := aux_eq_lem_6115 m k i ▸ aux_lem_17870 h _
private theorem aux_eq_lem_1712 (m : AuxNs5727 M) (k : ℕ) (φ : aux_sym_340 M) : m.auxDef_5989 k φ = AuxNs1048.auxDef_5989 (m.aux_sym_7740 k) φ := rfl
private theorem aux_eq_lem_2145 (m : AuxNs5727 M) (k : ℕ) (S : M.Sub Unit) : m.iSupDef k S = AuxNs1048.iSupDef (m.aux_sym_7740 k) S := rfl

theorem aux_le_lem_9523 (h : S ≤ T) : m.iSupDef k S ≤ m.iSupDef k T := AuxNs1048.aux_le_lem_9523 (m.aux_sym_7740 k) h
theorem aux_eq_lem_5365 (S : M.Sub Unit) : aux_sym_3844.aux_sym_6360 (m.iSupDef k S) = aux_sym_3844.aux_sym_6360 S := AuxNs1048.aux_eq_lem_5365 (m.aux_sym_7740 k) S
theorem aux_eq_lem_14000 (h : m.AuxNs6352 S) : m.iSupDef k S = S := AuxNs1048.aux_eq_lem_14000 (aux_lem_4871 h k)
theorem aux_eq_lem_10391 (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.auxDef_5989 k (φ * ψ) = m.auxDef_5989 k φ * m.auxDef_5989 k ψ := AuxNs1048.aux_eq_lem_10391 (aux_lem_20672 h k) (aux_lem_20672 h' k)
theorem aux_le_lem_599 (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.iSupDef k S).linearMapDef_4 (m.auxDef_5989 k φ) ≤ m.iSupDef k (S.linearMapDef_4 φ) := AuxNs1048.aux_le_lem_599 (aux_lem_20672 h k) S

theorem AuxNs349.aux_sym_62 : m.AuxNs349 1 1 :=
  ⟨fun _ => Stab.aux_sym_62 _, by simp [aux_eq_lem_1712, AuxNs1048.aux_eq_lem_2321, aux_sym_3844.aux_iff_lem_1685.2 rfl]⟩

private theorem AuxNs349.aux_sym_256 : m.AuxNs349 0 0 :=
  ⟨fun _ => Stab.aux_sym_256 _, by simp [aux_eq_lem_1712, AuxNs1048.aux_eq_zero_lem_1946, aux_sym_3844.aux_iff_lem_1685.2 rfl]⟩

theorem AuxNs349.mul (h : m.AuxNs349 φ φ₀) (h' : m.AuxNs349 ψ h_step_36782) : m.AuxNs349 (φ * ψ) (φ₀ * h_step_36782) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.auxDef_5989 k φ * m.auxDef_5989 k ψ - φ₀ * h_step_36782 = (m.auxDef_5989 k φ - φ₀) * m.auxDef_5989 k ψ + φ₀ * (m.auxDef_5989 k ψ - h_step_36782) := by
    noncomm_ring
  rw [aux_eq_lem_10391 h.1 h'.1, split]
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

private theorem AuxNs349.of_tendsto_nhds_lem_27 {a a₀ : ℕ → aux_sym_340 M} (h : ∀ n, m.AuxNs349 (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => aux_sym_3844.aux_sym_332 (a n - φ)) atTop (𝓝 0))
    (h_step_16051 : Tendsto (fun n => aux_sym_3844.aux_sym_332 (a₀ n - φ₀)) atTop (𝓝 0)) : m.AuxNs349 φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (aux_sym_3844.aux_le_lem_4858 _), fun ε hε => ?_⟩⟩
  have aux_sym_4326 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const aux_sym_4326).and (h_step_16051.eventually_lt_const aux_sym_4326)).exists
  filter_upwards [(h n).2.eventually_lt_const aux_sym_4326] with k hk
  have small : aux_sym_3844.aux_sym_332 (m.auxDef_5989 k φ - m.auxDef_5989 k (a n)) ≤ aux_sym_3844.aux_sym_332 (a n - φ) := by
    rw [AuxNs1048.aux_eq_lem_13888, aux_eq_lem_1712, aux_eq_lem_1712, ← AuxNs1048.aux_eq_lem_15712]
    exact AuxNs1048.aux_le_lem_3708 (aux_lem_20672 (fun b => ((h n).1 b).aux_sym_60 (hφ b)) k)
  linarith [AuxNs1048.aux_le_lem_8062 (m.auxDef_5989 k φ) (m.auxDef_5989 k (a n)) φ₀, AuxNs1048.aux_le_lem_8062 (m.auxDef_5989 k (a n)) (a₀ n) φ₀]

theorem AuxNs5841.aux_lem_19617 (h : m.AuxNs5301 x) : m.AuxNs5841 x x := fun a => by
  simpa only [aux_eq_lem_14000 (h a), AuxStruct315.aux_sym_5233] using tendsto_const_nhds

private theorem aux_le_lem_5619 (h : m.AuxNs5301 x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.iSupDef k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.aux_sym_7740 k).aux_decl_218 i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [aux_eq_lem_7310, ← e]
    exact aux_sym_6440.aux_le_lem_6193 _ _ _ _
  have keep := aux_lem_4871 (m.aux_sym_2786.aux_lem_29127 h m.aux_sym_2786.aux_sym_5519 (a + i / 2 ^ k)) k i
  have aux_sym_9054 := ((m.aux_sym_7740 k).aux_le_lem_8084 (lt_add_one i)).trans (aux_le_lem_9280 m k _)
  refine (le_inf ((AuxStruct26.Sub.aux_le_lem_3456 _ up).trans keep) ((aux_le_lem_3203 _ _).trans aux_sym_9054)).trans ?_
  refine (aux_sym_6440.aux_le_lem_6193 _ _ _ _).trans (le_of_eq ?_)
  rw [m.aux_sym_2786.aux_eq_lem_8972 h]
  congr 1
  push_cast
  ring

private theorem tendsto_nhds_lem_114 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have aux_sym_5647 : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (aux_sym_5647.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ aux_sym_7861.tendsto_nhds_lem_204 anti

theorem AuxNs5841.aux_lem_20706 (h : m.AuxNs5301 x₀) (law : x.aux_decl_3 = x₀.aux_decl_3) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.AuxNs5841 x x₀ := by
  intro a
  have lim := ((tendsto_nhds_lem_114 x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => AuxStruct315.aux_le_lem_7355 _ _) (fun k => ?_) lim
  have len : val (m.iSupDef k (x.step a)) = val (x₀.step a) :=
    (aux_eq_lem_5365 _).trans (by rw [← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_6440.aux_eq_lem_3850, law, aux_sym_6440.aux_eq_lem_3850])
  have aux_sym_9805 := AuxStruct315.aux_le_lem_7107 (m.iSupDef k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [AuxStruct315.aux_eq_lem_3923 (aux_le_lem_5619 h e k a), AuxStruct315.aux_eq_lem_10867 (x₀.step (a - _)),
    AuxStruct315.aux_eq_lem_3923 (x₀.anti (sub_le_self a (by positivity))), len] at aux_sym_9805
  linarith

section h_step_55789
variable (N : AuxNs5727 M) (a : ℝ)
private theorem indicator_lem_7 : AuxNs3632 ((Set.Ici a).indicator (1 : ℝ → K)) := .aux_decl_155 measurableSet_Ici
private theorem indicator_lem_8 : AuxNs3632 ((Set.Iio a).indicator (1 : ℝ → K)) := .aux_decl_155 measurableSet_Iio

private theorem indicator_lem_6 :
    N.aux_sym_262 ((Set.Ici a).indicator 1) * N.aux_sym_262 ((Set.Ici a).indicator 1) = N.aux_sym_262 ((Set.Ici a).indicator 1) := by
  rw [aux_sym_262, ← aux_eq_lem_7004 (indicator_lem_7 a) (indicator_lem_7 a), ← Set.inter_indicator_one, Set.inter_self]

private theorem indicator_le_lem_3 : aux_decl_375 (1 - N.aux_sym_262 ((Set.Ici a).indicator 1)) ≤ N.aux_sym_9054.step (-a) := by
  have compl : 1 - N.aux_sym_262 ((Set.Ici a).indicator 1) = N.aux_sym_262 ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', aux_sym_262, aux_sym_262, ← aux_eq_lem_1786 (indicator_lem_7 a) (indicator_lem_8 a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, aux_eq_lem_3111]
  rw [compl, ← N.indicator_eq_lem_2, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, aux_sym_262, aux_eq_lem_7004 (.aux_decl_155 measurableSet_Iic) (indicator_lem_8 a)]
  exact aux_le_lem_7329 _ _

private theorem indicator_eq_lem_10 (ha : N.up.aux_decl_3 {a} = 0) :
    aux_decl_375 (1 - N.aux_sym_262 ((Set.Ici a).indicator 1)) = N.aux_sym_9054.step (-a) := by
  refine aux_sym_3844.aux_eq_lem_8229 (indicator_le_lem_3 N a) ?_
  have idem : IsCompl (aux_decl_375 _) (aux_decl_375 _) := AuxStruct26.Sub.aux_lem_18872 (indicator_lem_6 N a)
  have add := aux_sym_3844.aux_eq_lem_8074 idem
  rw [indicator_eq_lem] at add
  linarith [aux_sym_3844.aux_eq_lem_8074 (N.aux_sym_2786.aux_lem_330 ha)]
end h_step_55789

private theorem AuxNs349.indicator_lem_4 {N N₀ : AuxNs5727 M} (h : N.AuxNs5301 m.up) (up : m.AuxNs5841 N.up N₀.up) (aux_sym_9054 : m.AuxNs5841 N.aux_sym_9054 N₀.aux_sym_9054)
    {a : ℝ} (ha : N₀.up.aux_decl_3 {a} = 0) :
    m.AuxNs349 (N.aux_sym_262 ((Set.Ici a).indicator 1)) (N₀.aux_sym_262 ((Set.Ici a).indicator 1)) := by
  have aux_sym_472 := fun b => aux_lem_17870 (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨aux_sym_472, squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun k => ?_) (by simpa using (up a).add (aux_sym_9054 (-a)))⟩
  refine (AuxNs1048.aux_le_lem_8555 (indicator_lem_6 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [indicator_eq_lem, ← N.indicator_eq_lem]
    exact (AuxStruct315.aux_le_lem_5168 (AuxNs1048.aux_le_lem_7762 (aux_lem_20672 aux_sym_472 k)) _).trans (AuxNs1048.aux_le_lem_4192 _ _)
  · rw [indicator_eq_lem_10 N₀ a ha, aux_eq_lem_1712, ← AuxNs1048.aux_eq_lem_2321 (m.aux_sym_7740 k), ← AuxNs1048.aux_eq_lem_15712]
    refine (AuxStruct315.aux_le_lem_5168 ?_ _).trans (AuxNs1048.aux_le_lem_4192 _ _)
    exact (AuxNs1048.aux_le_lem_7762 (aux_lem_20672 (fun b => (Stab.aux_sym_62 _).aux_sym_60 (aux_sym_472 b)) k)).trans
      (aux_le_lem_9523 (indicator_le_lem_3 N a))

theorem AuxNs349.aux_sym_262 {N N₀ : AuxNs5727 M} (h : N.AuxNs5301 m.up) (up : m.AuxNs5841 N.up N₀.up) (aux_sym_9054 : m.AuxNs5841 N.aux_sym_9054 N₀.aux_sym_9054) (f : ℝ → K) :
    m.AuxNs349 (N.aux_sym_262 f) (N₀.aux_sym_262 f) := by
  by_cases hf : AuxNs3632 f
  · have closed : AuxNs1048.aux_sym_223 fun f : ℝ → K => m.AuxNs349 (auxDef_8324 N.aux_decl_89 f) (auxDef_8324 N₀.aux_decl_89 f) :=
      { one := by simpa only [aux_eq_lem_3111] using AuxNs349.aux_sym_62
        add := fun f g hf hg p q => by simpa only [aux_eq_lem_1786 hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [aux_eq_lem_7004 hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [aux_eq_lem_2854 c hf] using p.smul c
        lim := fun f g hf hg p lim => AuxNs349.of_tendsto_nhds_lem_27 p (fun b => aux_lem_17870 (h b) f)
          (AuxNs1048.tendsto_nhds_of_eventually_lem_6 _ hf hg lim) (AuxNs1048.tendsto_nhds_of_eventually_lem_6 _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.aux_decl_3 {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.of_indicator_lem (atoms.dense_compl ℝ) (fun a ha => AuxNs349.indicator_lem_4 h up aux_sym_9054 (by simpa using ha)) hf
  · have zero : ∀ n : AuxNs5727 M, n.aux_sym_262 f = 0 := fun n => (aux_ne_zero_lem_1105 n.aux_decl_89).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact AuxNs349.aux_sym_256

private theorem AuxNs349.tendsto_nhds_lem_290 (h : m.AuxNs349 φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => AuxStruct315.aux_decl_247 (m.iSupDef k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => AuxStruct315.aux_decl_247 (L := M.Sub Unit) ((m.iSupDef k S).linearMapDef_4 (m.auxDef_5989 k φ)) (S₀.linearMapDef_4 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => AuxStruct315.aux_le_lem_7355 _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (AuxStruct315.aux_le_lem_7107 _ ((m.iSupDef k S).linearMapDef_4 φ₀) _).trans (add_le_add ?_ (AuxNs1048.aux_le_lem_9718 _ _ _))
  simpa using aux_sym_3844.aux_le_lem_9718 (m.auxDef_5989 k φ) φ₀ (m.iSupDef k S)

theorem AuxNs5841.aux_sym_303 {u u₀ : (aux_sym_340 M)ˣ} (h : m.AuxNs349 u.1 u₀.1) (h' : m.AuxNs349 u⁻¹.1 u₀⁻¹.1) (hx : m.AuxNs5841 x x₀) :
    m.AuxNs5841 (auxDef_4375 u • x) (auxDef_4375 u₀ • x₀) := fun a =>
  (h.tendsto_nhds_lem_290 (hx a)).congr fun k => by
    rw [aux_eq_lem_12919, aux_eq_lem_12919, aux_eq_lem_2145, aux_eq_lem_2145, aux_eq_lem_1712,
      AuxNs1048.aux_eq_lem_8691 (aux_lem_20672 h.1 k) (aux_lem_20672 h'.1 k)]

theorem aux_lem_18903 (h : m.AuxNs349 φ φ₀) (hx : m.AuxNs5841 x x₀) (hy : m.AuxNs5841 y y₀) (s : AuxNs4561 φ x y c) :
    AuxNs4561 φ₀ x₀ y₀ c := fun a =>
  AuxStruct315.le_of_tendsto_eventually_lem_5 (h.tendsto_nhds_lem_290 (hx a)) (hy (a - c))
    (.of_forall fun _ => (aux_le_lem_599 h.1 _).trans (aux_le_lem_9523 (s a)))

theorem aux_lem_16293 (hx : m.AuxNs5841 x x₀) (hy : m.AuxNs5841 y y₀) (s : aux_sym_7087 x y c) : aux_sym_7087 x₀ y₀ c :=
  ⟨fun a => AuxStruct315.le_of_tendsto_eventually_lem_5 (hx a) (hy (a - c)) (.of_forall fun _ => aux_le_lem_9523 (s.1 a)),
    fun a => AuxStruct315.le_of_tendsto_eventually_lem_5 (hy a) (hx (a - c)) (.of_forall fun _ => aux_le_lem_9523 (s.2 a))⟩
end AuxNs5727

end aux_sym_4249.AuxNs4096
