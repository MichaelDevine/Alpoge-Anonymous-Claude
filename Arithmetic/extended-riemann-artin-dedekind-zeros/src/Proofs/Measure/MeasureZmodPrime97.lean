module

public import Proofs.Measure.MeasureZmodPrime70
public import Proofs.Measure.MeasureLinearMapPrimeDefs2
import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5822
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} {ε : ℝ} (Φ : AuxNs473 X ε)
variable {a' : AuxStruct247 (AuxNs6406 p) N} (c : AuxNs1852 (a.comp (aux_sym_1669 p auxDef_5722)) a') (b' : N.F)

def aux_sym_360 (v : auxDef_270 p) : N.F := c.toAuxStruct334.aux_sym_4638 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem aux_eq_lem_9619 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') (g : AuxNs6406 p) {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) :
    a'.aux_sym_4638 g (aux_sym_360 Φ c b' v) = aux_sym_360 Φ c b' (g.1 v) := by
  unfold aux_sym_360
  rw [aux_lem_7942, hb', ← Φ.fld_2958 g v aux_sym_6589]
  exact congrArg (· ⊞₂ b') (c.aux_eq_lem_14431 g _).symm
theorem of_zmod_lem_16 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    aux_sym_6129 (aux_sym_360 Φ c b' (zmodDef_275 s)) (aux_sym_360 Φ c b' (zmodDef_275 t)) =
      aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)) := by
  obtain ⟨g, h₀, h₁⟩ := eq_of_zmod_lem_292 h
  rw [← h₀, ← h₁, ← aux_eq_lem_9619 Φ hb' g (aux_ne_zero_lem_5 0), ← aux_eq_lem_9619 Φ hb' g (aux_ne_zero_lem_5 1), aux_eq_lem_15209]
variable (hc : aux_sym_3844.AuxNs2751 c.toAuxStruct334 Φ.b b')
include hc
theorem aux_eq_lem_16640 (v : auxDef_270 p) : aux_sym_360 Φ c b' v ⊞₂ c.toAuxStruct334.aux_sym_4638 Φ.b = c.toAuxStruct334.aux_sym_4638 (Φ.H v) :=
  hc.aux_sym_2786.symm.aux_eq_lem_8972 (hc.aux_sym_10934 _).symm
theorem aux_lem_13337 (v : auxDef_270 p) : aux_sym_6440.AuxNs5301 (c.toAuxStruct334.aux_sym_4638 Φ.b) b' (aux_sym_360 Φ c b' v) :=
  hc.aux_sym_2786.aux_lem_29127 (hc.aux_sym_10934 _) hc.aux_sym_2786.aux_lem_6816
theorem aux_lem_23647 (z : M.F) (v : auxDef_270 p) :
    aux_sym_6129 (c.toAuxStruct334.aux_sym_4638 z) (aux_sym_360 Φ c b' v) =
      aux_sym_6129 (c.toAuxStruct334.aux_sym_4638 z) (c.toAuxStruct334.aux_sym_4638 (Φ.H v)) - aux_sym_6129 z Φ.b := by
  rw [aux_sym_360, hc.aux_sym_2786.symm.aux_lem_27896 (hc.aux_sym_10934 _).symm (hc.aux_sym_10934 z).symm]
  linarith [(hc.aux_sym_2786.aux_sym_6701 _).1 (hc.aux_sym_10934 z), hc.aux_sym_4277 z]
theorem aux_eq_zero_lem_769 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : aux_sym_6129 (aux_sym_360 Φ c b' v) (c.toAuxStruct334.aux_sym_4638 Φ.b) = 0 := by
  rw [aux_sym_876, aux_lem_23647 Φ hc, aux_sym_876 (c.toAuxStruct334.aux_sym_4638 Φ.b), hc.aux_sym_4277, aux_eq_lem_14999 Φ aux_sym_6589, aux_sym_2604, sub_self]
theorem aux_eq_lem_8635 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) :
    aux_sym_2804 (aux_sym_360 Φ c b' v) ^ 2 = aux_sym_2804 Φ.H₀ ^ 2 - aux_sym_2804 Φ.b ^ 2 := by
  rw [aux_sym_360, aux_eq_lem_15214, aux_eq_lem_5348, aux_eq_lem_15784 Φ aux_sym_6589, (dist_eq_lem_16 hc.aux_sym_2786).1, aux_eq_lem_5348]
  linarith [(hc.aux_sym_2786.aux_sym_6701 _).1 (hc.aux_sym_10934 (Φ.H v)), hc.aux_sym_4277 (Φ.H v), aux_eq_lem_14999 Φ aux_sym_6589]
theorem aux_eq_zero_lem_1686 : (aux_sym_360 Φ c b' (e p 0)).aux_sym_181 = 0 := by
  rw [aux_sym_360, aux_sym_6440.aux_eq_lem_2289, hc.aux_sym_2786.aux_sym_181, aux_eq_lem_5575, aux_eq_lem_5575, aux_eq_lem_9398]
  exact add_neg_cancel _
theorem le_of_eventually_filter_lem_9 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') {ξ : N.F}
    (hξ : ∀ᶠ n in atTop, a'.aux_sym_4638 (primeDef_163 p 0 n) ξ = ξ) : aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hξ
  obtain ⟨hx, aux_sym_8993⟩ := Φ.aux_sym_8974.aux_eq_lem_12354 ⟨(k + ·), add_right_injective k⟩
  refine aux_le_lem_6727 (ξ := ξ) (x := fun i => aux_sym_360 Φ c b' (e p (k + i)))
    (fun n => (hx.dist_le_lem_219 (aux_sym_8993 ▸ hc) n).trans_eq (mul_comm _ _)) fun i => le_of_eq ?_
  rw [← aux_eq_lem_15209 a' (primeDef_163 p 0 (k + i)), aux_eq_lem_9619 Φ hb' _ (aux_ne_zero_lem_5 0), aux_eq_lem_15887,
    Equiv.swap_apply_left, hk _ (by omega)]
theorem aux_le_lem_7538 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') :
    aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)) ≤ 0 :=
  le_of_eventually_filter_lem_9 Φ hc hb' <| (eventually_ge_atTop 2).mono fun n hn => by
    rw [aux_eq_lem_9619 Φ hb' _ (aux_ne_zero_lem_5 1), aux_eq_lem_15887, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
theorem aux_eq_lem_3143 {x x' : M.F} (ho : aux_sym_6440.aux_sym_9799 x x') (hb : aux_sym_6440.AuxNs5301 x x' Φ.b) {v : auxDef_270 p}
    (hH : aux_sym_6440.AuxNs5301 x x' (Φ.H v)) : aux_sym_6440.AuxNs5301 (c.toAuxStruct334.aux_sym_4638 x) (c.toAuxStruct334.aux_sym_4638 x') (aux_sym_360 Φ c b' v) ∧
      aux_sym_6129 (aux_sym_360 Φ c b' v) (c.toAuxStruct334.aux_sym_4638 x) = aux_sym_6129 (Φ.H v) x - aux_sym_6129 Φ.b x := by
  obtain ⟨o, -, kb'⟩ := aux_lem_29265 hc ho hb
  obtain ⟨aux_sym_1369, aux_sym_2954, -⟩ := aux_eq_lem_854 _ o hH
  refine ⟨o.aux_lem_29127 aux_sym_1369 kb', ?_⟩
  rw [aux_sym_360, aux_sym_876, o.aux_eq_lem_12972 aux_sym_1369 kb', aux_sym_876 (c.toAuxStruct334.aux_sym_4638 x), aux_sym_2954, aux_sym_876 Φ.b]
  linarith [(hc.aux_sym_2786.aux_sym_6701 _).1 (hc.aux_sym_10934 x), hc.aux_sym_4277 x]
theorem aux_le_lem_4519 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hl : X.auxDef_9106 0 Φ.H₀) (t : ℝ≥0) :
    aux_sym_10836 (fun s => Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0) ^ 2 ≤ aux_sym_10836 (fun s => aux_sym_360 Φ c b' (zmodDef_275 s)) ^ 2 +
      (p + 1) ^ 2 * (aux_sym_2804 Φ.b ^ 2 + t ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 2 * t * aux_sym_6129 Φ.b (X.f 0)) := by
  have h_step_29963 := aux_lem_22008 X 0
  have aux_sym_1352 := aux_lem_22169 Φ hl
  obtain ⟨o, h_step_46100, kb'⟩ := aux_lem_29265 hc h_step_29963 aux_sym_1352
  have o' := o.symm.smul t
  have par := fun {z} (k : aux_sym_6440.AuxNs5301 (c.toAuxStruct334.aux_sym_4638 (X.h 0)) (c.toAuxStruct334.aux_sym_4638 (X.f 0)) z) =>
    (o.symm.aux_iff_lem_232.1 k).aux_lem_238 t
  have aux_sym_1615 := fun s => aux_eq_lem_3143 Φ hc h_step_29963.symm aux_sym_1352.symm (aux_lem_9396 Φ hl (ne_zero_of_zmod_lem_21 s)).symm
  obtain ⟨h_step_27177, aux_sym_1137⟩ := aux_lem_24100 o' hc.aux_sym_2786 (par h_step_46100.symm) (par kb'.symm)
  have h_step_29025 : aux_sym_6129 Φ.b (X.h 0) = aux_sym_6129 Φ.H₀ (X.h 0) := by
    linarith [aux_eq_lem_6370 Φ hl, (h_step_29963.aux_sym_6701 _).1 aux_sym_1352, (h_step_29963.aux_sym_6701 _).1 hl]
  have key : ∀ s, c.toAuxStruct334.aux_sym_4638 (Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0) =
      aux_sym_360 Φ c b' (zmodDef_275 s) ⊞₂ (c.toAuxStruct334.aux_sym_4638 Φ.b ⊞₂ t • c.toAuxStruct334.aux_sym_4638 (X.h 0)) := fun s => by
    rw [aux_eq_lem_12456, eq_of_nnreal_lem_454, ← aux_eq_lem_16640 Φ hc (zmodDef_275 s), aux_sym_5591.aux_lem_58 o' (par (aux_sym_1615 s).1) (par h_step_46100.symm)]
    rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359,
      (aux_eq_lem_854 _ o (aux_lem_9396 Φ hl (ne_zero_of_zmod_lem_21 s))).2.2]
  have hn : aux_sym_2804 (c.toAuxStruct334.aux_sym_4638 Φ.b ⊞₂ t • c.toAuxStruct334.aux_sym_4638 (X.h 0)) ^ 2 =
      aux_sym_2804 Φ.b ^ 2 + t ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 2 * t * aux_sym_6129 Φ.b (X.f 0) := by
    rw [aux_eq_lem_15214, aux_eq_lem_5348, aux_eq_lem_14871, aux_eq_lem_5348, eq_of_nnreal_lem_359, aux_sym_876 (c.toAuxStruct334.aux_sym_4638 Φ.b),
      hc.aux_sym_4277, aux_sym_876 (X.h 0), (dist_eq_lem_16 h_step_29963).1]
    linear_combination 2 * (t : ℝ) * (h_step_29963.aux_sym_6701 _).1 aux_sym_1352
  have e1 := eq_of_zmod_sum_lem_2 ((aux_eq_lem_13353 c.toAuxStruct334).trans hM) (fun s => aux_sym_360 Φ c b' (zmodDef_275 s)) h_step_27177
    (fun s => (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_27177).2 (aux_sym_1137 _ (par (aux_sym_1615 s).1)
      (hc.aux_sym_2786.aux_iff_lem_232.1 (aux_lem_13337 Φ hc _))))
    (Finset.sum_eq_zero fun s _ => by
      rw [aux_sym_5591.aux_lem_27896 o' (par h_step_46100.symm) (par (aux_sym_1615 s).1), aux_eq_zero_lem_769 Φ hc (ne_zero_of_zmod_lem_21 s),
        eq_of_nnreal_lem_359, (aux_sym_1615 s).2, aux_eq_lem_8087 Φ (aux_eq_lem_15031 X) (ne_zero_of_zmod_lem_21 s), h_step_29025]
      ring)
  rw [hn, ← funext key] at e1
  exact e1 ▸ pow_le_pow_left₀ (aux_sym_6881 _) (le_of_zmod_lem_66 hM _ _) 2
end aux_sym_4249.aux_sym_1256.AuxNs5822
