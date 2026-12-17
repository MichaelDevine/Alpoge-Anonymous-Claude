module

public import Proofs.Measure.MeasureZmodPrime11
public import Proofs.Measure.MeasureLinearMapPrimeDefs
import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5822
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} {ε : ℝ} (Φ : AuxNs473 X ε)
variable {a' : AuxStruct247 (AuxNs6406 p) N} (c : AuxNs1852 (a.comp (aux_sym_1669 p auxDef_5722)) a') (b' : N.F)

def aux_sym_360 (v : auxDef_270 p) : N.F := c.toAuxStruct334.aux_sym_4638 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem aux_eq_lem_9619 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') (g : AuxNs6406 p) {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) :
    a'.aux_sym_4638 g (aux_sym_360 Φ c b' v) = aux_sym_360 Φ c b' (g.1 v) := by
  rw [aux_sym_360, aux_lem_7942, hb', aux_sym_360, ← Φ.fld_2958 g v aux_sym_6589]
  exact congrArg (· ⊞₂ b') (c.aux_eq_lem_14431 g _).symm
theorem of_zmod_lem_16 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    aux_sym_6129 (aux_sym_360 Φ c b' (zmodDef_275 s)) (aux_sym_360 Φ c b' (zmodDef_275 t)) = aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := eq_of_zmod_lem_292 h
  rw [← aux_eq_lem_15209 a' g (aux_sym_360 Φ c b' (e p 0)), aux_eq_lem_9619 Φ hb' g (aux_ne_zero_lem_5 0), aux_eq_lem_9619 Φ hb' g (aux_ne_zero_lem_5 1), hg₀, hg₁]

variable (hc : aux_sym_3844.AuxNs2751 c.toAuxStruct334 Φ.b b')
include hc
theorem aux_eq_lem_16640 (v : auxDef_270 p) : aux_sym_360 Φ c b' v ⊞₂ c.toAuxStruct334.aux_sym_4638 Φ.b = c.toAuxStruct334.aux_sym_4638 (Φ.H v) :=
  hc.aux_sym_2786.symm.aux_eq_lem_8972 (hc.aux_sym_10934 _).symm
theorem aux_lem_13337 (v : auxDef_270 p) : aux_sym_6440.AuxNs5301 (c.toAuxStruct334.aux_sym_4638 Φ.b) b' (aux_sym_360 Φ c b' v) :=
  hc.aux_sym_2786.aux_lem_29127 (hc.aux_sym_10934 _) hc.aux_sym_2786.aux_lem_6816
theorem aux_lem_23647 (z : M.F) (v : auxDef_270 p) :
    aux_sym_6129 (c.toAuxStruct334.aux_sym_4638 z) (aux_sym_360 Φ c b' v) = aux_sym_6129 (c.toAuxStruct334.aux_sym_4638 z) (c.toAuxStruct334.aux_sym_4638 (Φ.H v)) - aux_sym_6129 z Φ.b := by
  have h₁ := hc.aux_sym_2786.symm.aux_lem_27896 (hc.aux_sym_10934 (Φ.H v)).symm (hc.aux_sym_10934 z).symm
  rw [hc.aux_sym_2786.aux_eq_lem_14407 (hc.aux_sym_10934 z), hc.aux_sym_4277] at h₁
  exact h₁
theorem aux_eq_zero_lem_769 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : aux_sym_6129 (aux_sym_360 Φ c b' v) (c.toAuxStruct334.aux_sym_4638 Φ.b) = 0 := by
  rw [aux_sym_876, aux_lem_23647 Φ hc, aux_sym_876, aux_sym_2604]
  exact sub_eq_zero.2 ((hc.aux_sym_4277 _).trans (aux_eq_lem_14999 Φ aux_sym_6589))
theorem aux_eq_lem_8635 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : aux_sym_2804 (aux_sym_360 Φ c b' v) ^ 2 = aux_sym_2804 Φ.H₀ ^ 2 - aux_sym_2804 Φ.b ^ 2 := by
  have h₁ := aux_eq_lem_15214 (aux_sym_360 Φ c b' v) (c.toAuxStruct334.aux_sym_4638 Φ.b)
  rw [aux_eq_lem_16640 Φ hc, aux_eq_zero_lem_769 Φ hc aux_sym_6589, aux_eq_lem_5348, aux_eq_lem_5348, aux_eq_lem_15784 Φ aux_sym_6589] at h₁
  linarith
theorem aux_eq_zero_lem_1686 : (aux_sym_360 Φ c b' (e p 0)).aux_sym_181 = 0 := by
  have h₁ := aux_sym_6440.aux_eq_lem_2289 (aux_sym_360 Φ c b' (e p 0)) (c.toAuxStruct334.aux_sym_4638 Φ.b)
  rw [aux_eq_lem_16640 Φ hc, aux_eq_lem_5575, aux_eq_lem_5575, aux_eq_lem_9398] at h₁
  linarith
theorem le_of_eventually_filter_lem_9 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.aux_sym_4638 (primeDef_163 p 0 n) ξ = ξ) :
    aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, aux_sym_8993⟩ := Φ.aux_sym_8974.aux_eq_lem_12354 (addRightEmbedding m)
  have hc' : aux_sym_3844.AuxNs2751 c.toAuxStruct334 (aux_decl_19 ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [aux_sym_8993]
  have bound := fun n => (ex.dist_le_lem_219 hc' n).trans_eq (mul_comm _ _)
  refine aux_le_lem_6727 (ξ := ξ) bound fun i => ?_
  rw [← aux_eq_lem_15209 a' (primeDef_163 p 0 (i + m)), hm _ (Nat.le_add_left m i), aux_eq_lem_9619 Φ hb' _ (aux_ne_zero_lem_5 0), aux_eq_lem_15887,
    Equiv.swap_apply_left]
  rfl
theorem aux_le_lem_7538 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') : aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)) ≤ 0 := by
  refine le_of_eventually_filter_lem_9 Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [aux_eq_lem_9619 Φ hb' _ (aux_ne_zero_lem_5 1), aux_eq_lem_15887, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem aux_eq_lem_3143 {x x' : M.F} (ho : aux_sym_6440.aux_sym_9799 x x') (hb : aux_sym_6440.AuxNs5301 x x' Φ.b) {v : auxDef_270 p}
    (hH : aux_sym_6440.AuxNs5301 x x' (Φ.H v)) : aux_sym_6440.AuxNs5301 (c.toAuxStruct334.aux_sym_4638 x) (c.toAuxStruct334.aux_sym_4638 x') (aux_sym_360 Φ c b' v) ∧
      aux_sym_6129 (aux_sym_360 Φ c b' v) (c.toAuxStruct334.aux_sym_4638 x) = aux_sym_6129 (Φ.H v) x - aux_sym_6129 Φ.b x := by
  obtain ⟨o, -, k⟩ := aux_lem_29265 hc ho hb
  obtain ⟨k', e, -⟩ := aux_eq_lem_854 c.toAuxStruct334 o hH
  refine ⟨o.aux_lem_29127 k' k, ?_⟩
  rw [aux_sym_876, aux_lem_23647 Φ hc, aux_sym_876, aux_sym_876 x]
  exact congrArg (· - _) e

theorem aux_le_lem_4519 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hl : X.auxDef_9106 0 Φ.H₀) (t : ℝ≥0) :
    aux_sym_10836 (fun s => Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0) ^ 2 ≤ aux_sym_10836 (fun s => aux_sym_360 Φ c b' (zmodDef_275 s)) ^ 2 +
      (p + 1) ^ 2 * (aux_sym_2804 Φ.b ^ 2 + t ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 2 * t * aux_sym_6129 Φ.b (X.f 0)) := by
  have l := (aux_lem_22008 X 0).symm
  have lb := (aux_lem_22169 Φ hl).symm
  have aux_sym_9436 := fun s : OnePoint (ZMod p) => (aux_lem_9396 Φ hl (ne_zero_of_zmod_lem_21 s)).symm
  obtain ⟨o, aux_sym_1352, kb'⟩ := aux_lem_29265 hc l lb
  have aux_sym_1615 := fun s => aux_eq_lem_3143 Φ hc l lb (aux_sym_9436 s)
  have aux_sym_2141 := o.smul t
  have label : ∀ s, c.toAuxStruct334.aux_sym_4638 (Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0) =
      aux_sym_360 Φ c b' (zmodDef_275 s) ⊞₂ (c.toAuxStruct334.aux_sym_4638 Φ.b ⊞₂ t • c.toAuxStruct334.aux_sym_4638 (X.h 0)) := fun s => by
    rw [← aux_sym_2141.aux_eq_lem_3409 (o.of_nnreal_lem_149 (aux_sym_1615 s).1 t) (o.of_nnreal_lem_149 aux_sym_1352 t), aux_eq_lem_16640 Φ hc, aux_eq_lem_12456,
      eq_of_nnreal_lem_454]
    rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, (aux_eq_lem_854 c.toAuxStruct334 o (aux_sym_9436 s)).2.1]
  have aux_sym_8686 : ∀ s, aux_sym_6129 (aux_sym_360 Φ c b' (zmodDef_275 s)) (c.toAuxStruct334.aux_sym_4638 Φ.b ⊞₂ t • c.toAuxStruct334.aux_sym_4638 (X.h 0)) = 0 := fun s => by
    have h₁ : aux_sym_6129 Φ.H₀ (X.h 0) = aux_sym_6129 Φ.b (X.h 0) := by
      rw [l.symm.aux_eq_lem_14407 hl, l.symm.aux_eq_lem_14407 lb.symm, aux_eq_lem_6370 Φ hl]
    rw [o.eq_of_nnreal_lem_214 aux_sym_1352 (aux_sym_1615 s).1 t, aux_eq_zero_lem_769 Φ hc (ne_zero_of_zmod_lem_21 s), (aux_sym_1615 s).2,
      aux_eq_lem_8087 Φ (aux_eq_lem_15031 X) (ne_zero_of_zmod_lem_21 s), h₁, sub_self, mul_zero, add_zero]
  have level : aux_sym_2804 (c.toAuxStruct334.aux_sym_4638 Φ.b ⊞₂ t • c.toAuxStruct334.aux_sym_4638 (X.h 0)) ^ 2 =
      aux_sym_2804 Φ.b ^ 2 + t ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 2 * t * aux_sym_6129 Φ.b (X.f 0) := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_eq_lem_5348, aux_eq_lem_5348, l.symm.aux_sym_4301,
      (aux_eq_lem_854 c.toAuxStruct334 o lb).2.1, l.symm.aux_eq_lem_14407 lb.symm]
    ring
  have split := eq_of_zmod_sum_lem_2 ((aux_eq_lem_13353 c.toAuxStruct334).trans hM) (fun s => aux_sym_360 Φ c b' (zmodDef_275 s))
    (aux_sym_2141.box hc.aux_sym_2786 (o.of_nnreal_lem_149 aux_sym_1352 t) (o.of_nnreal_lem_149 kb' t))
    (fun s => aux_sym_2141.aux_lem_9525 hc.aux_sym_2786 (o.of_nnreal_lem_149 aux_sym_1352 t) (o.of_nnreal_lem_149 kb' t) (o.of_nnreal_lem_149 (aux_sym_1615 s).1 t)
      (aux_lem_13337 Φ hc _)) (Finset.sum_eq_zero fun s _ => aux_sym_8686 s)
  have up := le_of_zmod_lem_66 hM c.toAuxStruct334 fun s => Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (aux_sym_6881 _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => aux_sym_10836 z ^ 2) (funext label)

end aux_sym_4249.aux_sym_1256.AuxNs5822
