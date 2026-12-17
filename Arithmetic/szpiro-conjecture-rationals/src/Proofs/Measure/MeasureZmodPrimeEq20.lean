module

public import Proofs.Measure.MeasureZmodPrime5
public import Proofs.Measure.MeasureLinearMapPrimeDefs
import Proofs.Measure.MeasureZmodPrime25
import Proofs.Measure.MeasureZmodPrimeLe13

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {a₂ : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5822
namespace AuxNs473
variable {X G : AuxNs112 a} (Φ : AuxNs473 X 0)
theorem aux_eq_lem_6540 : aux_sym_2804 Φ.H₀ ^ 2 = X.aux_sym_153 := by
  rw [aux_sym_153, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem AuxNs5286.aux_lem_9128 (h : Φ.AuxNs5286 G 0) {i : ℕ} (hi : i ≤ 2) : G.auxDef_9106 i Φ.H₀ :=
  aux_lem_29163 (h i hi)
private theorem aux_lem_9128 {i : ℕ} (hi : i ≤ 2) : X.auxDef_9106 i Φ.H₀ := aux_lem_29163 (Φ.aux_sym_4773 i hi)
theorem AuxNs5286.aux_ne_zero_lem_36 (h : Φ.AuxNs5286 G 0) :
    G.auxDef_9106 0 Φ.b ∧ ∀ v ψ, AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs5301 (G.F (aux_sym_2184 auxDef_5722 v)) (G.H (aux_decl_995 auxDef_5722 ψ)) Φ.b ∧
      aux_sym_6129 Φ.b (G.F (aux_sym_2184 auxDef_5722 v)) = 0 ∧ aux_sym_6129 Φ.b (G.H (aux_decl_995 auxDef_5722 ψ)) = 0 :=
  ⟨aux_lem_22169 Φ (h.aux_lem_9128 Φ (by norm_num)), fun _ _ hψ aux_sym_6589 =>
    ⟨aux_lem_13949 Φ (h.aux_lem_9128 Φ le_rfl) hψ aux_sym_6589, aux_eq_zero_lem_569 Φ (h.aux_lem_9128 Φ le_rfl) hψ aux_sym_6589⟩⟩
theorem aux_eq_zero_lem_2095 (h : aux_sym_3781 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : AuxNs5229 p ψ) (h0 : ψ (e p 0) = 0)
    (aux_sym_6589 : ψ v ≠ 0) : aux_sym_6440.AuxNs5301 (G.F (aux_sym_2184 auxDef_5722 v)) (G.H (aux_decl_995 auxDef_5722 ψ)) Φ.H₀ ∧ aux_sym_6129 Φ.H₀ (G.H (aux_decl_995 auxDef_5722 ψ)) = 0 :=
  aux_eq_zero_lem_260 Φ (aux_lem_29163 h) (aux_ne_zero_lem_5 0) hψ h0 aux_sym_6589
theorem aux_lem_28757 {ε : ℝ} (Φ : AuxNs473 X ε) (hc : AuxNs415 X G) (h : aux_sym_3781 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.auxDef_9106 (i + 1) Φ.b ∧ G.auxDef_9106 (i + 1) Φ.aux_sym_3452 := by
  have hb := aux_lem_16524 Φ (aux_lem_29163 h) i
  have ho := aux_lem_22008 G (i + 1)
  exact ⟨hb, ho.aux_lem_29127 hb (ho.aux_sym_5039 (hc.aux_lem_11224 G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem aux_lem_29043 {z : M.F} (h₀ : X.auxDef_9106 0 z) (h₁ : X.auxDef_9106 1 z) :
    aux_sym_6440.AuxNs5301 X.V X.V' z ∧ aux_sym_6129 z X.V = aux_sym_6129 z (X.f 0) + aux_sym_6129 z (X.f 1) := by
  have hf := aux_lem_5106 X (i := 1) (j := 0) one_ne_zero
  have hh := X.aux_sym_9629.aux_lem_11224 X (i := 1) (j := 0) zero_ne_one
  exact ⟨(aux_lem_22008 X 1).aux_lem_9525 (aux_lem_22008 X 0) hf hh h₁ h₀, (aux_lem_22008 X 1).aux_lem_27896 hf h₁⟩
private theorem aux_eq_lem_14820 : aux_sym_6129 Φ.H₀ (X.f 0) + aux_sym_6129 Φ.H₀ (X.f 1) = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.fld_227)
theorem aux_lem_9292 : aux_sym_6440.AuxNs5301 X.V X.V' Φ.H₀ ∧ aux_sym_6129 Φ.H₀ X.V = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 :=
  (aux_lem_29043 (Φ.aux_lem_9128 zero_le_two) (Φ.aux_lem_9128 one_le_two)).imp_right fun h => h.trans Φ.aux_eq_lem_14820
theorem aux_lem_14292 : aux_sym_6129 Φ.H₀ (X.f 1) = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.aux_eq_lem_14820]
theorem aux_eq_lem_2916 : aux_sym_6129 Φ.b (X.f 0) = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [aux_eq_lem_6370 Φ (Φ.aux_lem_9128 zero_le_two), g]
  ring
private theorem aux_lem_21602 : X.auxDef_9106 0 Φ.b := aux_lem_22169 Φ (Φ.aux_lem_9128 zero_le_two)
private theorem aux_eq_lem_4764 : aux_sym_6129 Φ.b (X.h 0) = -((p + 1) * aux_sym_2804 (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(aux_lem_22008 X 0).aux_eq_lem_14407 Φ.aux_lem_21602, aux_eq_lem_2916]
theorem nnreal_eq_lem_34 : Φ.aux_sym_3452 ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((aux_lem_22008 X 0).symm.smul _).aux_eq_lem_8972 ((aux_lem_22008 X 0).symm.of_nnreal_lem_149 Φ.aux_lem_21602.symm _)
theorem aux_eq_lem_11494 : aux_sym_2804 Φ.b ^ 2 = (p + 1) ^ 2 * aux_sym_2804 (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + aux_sym_2804 Φ.aux_sym_3452 ^ 2 := by
  rw [aux_sym_3452, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_eq_lem_4764, (aux_lem_22008 X 0).aux_sym_4301]
  push_cast
  ring
theorem aux_eq_lem_3890 : aux_sym_6129 Φ.sig Φ.aux_sym_3452 = aux_sym_2804 Φ.aux_sym_3452 ^ 2 := by
  have l := aux_lem_22008 X 0
  have V := X.aux_lem_27520
  have hh := X.aux_sym_9629.aux_lem_11224 X (i := 1) (j := 0) zero_ne_one
  obtain ⟨aux_sym_2956, h_step_32756⟩ := aux_lem_29043 Φ.aux_lem_21602 (aux_lem_16524 Φ (Φ.aux_lem_9128 le_rfl) 0)
  obtain ⟨aux_sym_5849, h_step_41801⟩ := aux_lem_29043 l.aux_lem_6816 hh
  have h_step_12565 : X.auxDef_9106 0 X.V' := l.aux_lem_29127 l.aux_lem_6816 (X.aux_sym_9629.aux_lem_11224 X one_ne_zero)
  have h_step_2751 : X.auxDef_9106 0 Φ.sig := l.aux_lem_29127 (Φ.aux_lem_9128 zero_le_two) (l.aux_sym_5039 h_step_12565 _)
  have h₁ : aux_sym_6129 (X.h 0) (X.f 1) = 0 := by
    rw [aux_sym_876, X.aux_sym_9629.aux_lem_32212 (aux_lem_23404 0) (aux_ne_zero_lem_5 1)]
    simp
  have h₂ : aux_sym_6129 (X.h 0) (X.f 0) = -aux_sym_2804 (X.f 0) ^ 2 := (aux_sym_876 _ _).trans (dist_eq_lem_16 l).2.1
  have h₃ : aux_sym_6129 (X.h 0) Φ.H₀ = aux_sym_6129 Φ.b (X.h 0) := by
    rw [aux_sym_876, l.aux_eq_lem_14407 (Φ.aux_lem_9128 zero_le_two), l.aux_eq_lem_14407 Φ.aux_lem_21602, aux_eq_lem_6370 Φ (Φ.aux_lem_9128 zero_le_two)]
  have h_step_9447 : aux_sym_6129 Φ.b Φ.sig = aux_sym_2804 Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * aux_sym_6129 Φ.b (X.h 0) := by
    rw [sig, V.symm.eq_of_nnreal_lem_214 Φ.aux_lem_9292.1.symm aux_sym_2956.symm, V.aux_eq_lem_14407 aux_sym_2956, h_step_32756, (aux_eq_zero_lem_1462 Φ (Φ.aux_lem_9128 le_rfl) 0).1,
      aux_sym_876, aux_eq_lem_14999 Φ (aux_ne_zero_lem_5 0), l.aux_eq_lem_14407 Φ.aux_lem_21602]
    push_cast
    ring
  have h_step_42551 : aux_sym_6129 (X.h 0) Φ.sig = aux_sym_6129 Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * aux_sym_2804 (X.f 0) ^ 2 := by
    rw [sig, V.symm.eq_of_nnreal_lem_214 Φ.aux_lem_9292.1.symm aux_sym_5849.symm, V.aux_eq_lem_14407 aux_sym_5849, h_step_41801, h₁, h₂, h₃]
    push_cast
    ring
  have h_step_15658 := Φ.aux_eq_lem_11494
  rw [aux_sym_3452, l.symm.eq_of_nnreal_lem_214 Φ.aux_lem_21602.symm h_step_2751.symm, aux_sym_876, h_step_9447, aux_sym_876 Φ.sig, h_step_42551, aux_eq_lem_4764, ← aux_sym_3452]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM
theorem aux_eq_lem_11214 : aux_sym_2804 Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : aux_sym_2804 X.V' ^ 2 = 2 * aux_sym_2804 (X.f 0) ^ 2 := by
    rw [X.aux_lem_27520.aux_sym_4301, AuxNs112.V, aux_eq_lem_15214, X.aux_sym_4337, X.aux_sym_2657 (aux_ne_zero_lem_5 1)]
    ring
  rw [sig, aux_eq_lem_15214, aux_eq_lem_6540, aux_lem_28527 hM, aux_eq_lem_14871, mul_pow, hV, eq_of_nnreal_lem_359, X.aux_lem_27520.aux_eq_lem_14407 Φ.aux_lem_9292.1,
    Φ.aux_lem_9292.2]
  push_cast
  ring
section AuxStruct114
variable {a' : AuxStruct247 (AuxNs6406 p) N} {c : AuxNs1852 (a.comp (aux_sym_1669 p auxDef_5722)) a'} {b' : N.F}
  (hc : aux_sym_3844.AuxNs2751 c.toAuxStruct334 Φ.b b')
include hc
private theorem aux_le_lem_1763 : (p ^ 2 + 1) * aux_sym_2804 (aux_sym_360 Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * aux_sym_2804 Φ.aux_sym_3452 ^ 2) ≤
    aux_sym_10836 (fun s => aux_sym_360 Φ c b' (zmodDef_275 s)) ^ 2 := by
  have h₁ := Φ.aux_sym_3472.trans_eq (add_zero _)
  have h₂ := aux_le_lem_4519 Φ hc hM (Φ.aux_lem_9128 zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (aux_sym_2804 Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * aux_sym_2804 (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * aux_sym_6129 Φ.b (X.f 0)) =
      (p + 1) ^ 2 * aux_sym_2804 Φ.b ^ 2 + p ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 2 * p * (p + 1) * aux_sym_6129 Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, aux_eq_lem_2916, aux_eq_lem_11494] at h₂
  rw [aux_lem_28527 hM] at h₁
  rw [aux_eq_lem_8635 Φ hc (aux_ne_zero_lem_5 0), aux_eq_lem_6540, aux_lem_28527 hM, aux_eq_lem_11494]
  linarith
private theorem aux_le_lem_3466 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') :
    X.S ^ 2 / 2 ≤ aux_sym_2804 Φ.aux_sym_3452 ^ 2 + aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)) := by
  have h₁ := Φ.aux_le_lem_1763 hM hc
  have h₂ := le_of_zmod_lem_5 ((aux_eq_lem_13353 c.toAuxStruct334).trans hM) (fun s => aux_sym_360 Φ c b' (zmodDef_275 s))
    (fun s => aux_eq_lem_8635 Φ hc (ne_zero_of_zmod_lem_21 s)) fun _ _ h => of_zmod_lem_16 Φ hb' h
  rw [aux_eq_lem_8635 Φ hc (aux_ne_zero_lem_5 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end AuxStruct114
theorem aux_le_lem_4580 : X.S ^ 2 / 2 ≤ aux_sym_2804 Φ.aux_sym_3452 ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := aux_eq_lem_10699 ⟨M, a.comp (aux_sym_1669 p auxDef_5722), hM⟩ Φ.b Φ.aux_eq_lem_14750
  linarith [Φ.aux_le_lem_3466 hM hc hb', aux_le_lem_7538 Φ hc hb']
theorem aux_lem_7597 (hb : aux_sym_2804 Φ.aux_sym_3452 ^ 2 ≤ X.S ^ 2 / 2) {a' : AuxStruct247 (AuxNs6406 p) N} (c : AuxNs1852 (a.comp (aux_sym_1669 p auxDef_5722)) a')
    {b' : N.F} (hc : aux_sym_3844.AuxNs2751 c.toAuxStruct334 Φ.b b') (hb' : ∀ g, a'.aux_sym_4638 g b' = b') :
    ∃ Q : AuxNs6656 a', (∀ v, Q.F v = c.aux_sym_4638 (Φ.H v) ⊞₂ b') ∧ Q.AuxNs3832 ∧
      (p ^ 2 + 1) * aux_sym_2804 (Q.F (e p 0)) ^ 2 ≤ aux_sym_10836 (fun s => Q.F (zmodDef_275 s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.aux_sym_4638 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : AuxNs112 a, Φ.AuxNs5286 G 0 → ∃ G' : AuxNs112 a', c.aux_sym_9908 (G.aux_sym_81 auxDef_5722) G' ∧ Q.AuxNs5286 G' := by
  have hbl : aux_sym_2804 Φ.aux_sym_3452 ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.aux_le_lem_4580 hM)
  have aux_sym_8686 : aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)) = 0 :=
    le_antisymm (aux_le_lem_7538 Φ hc hb') (by linarith [Φ.aux_le_lem_3466 hM hc hb'])
  have star : (p ^ 2 + 1) * aux_sym_2804 (aux_sym_360 Φ c b' (e p 0)) ^ 2 ≤ aux_sym_10836 (fun s => aux_sym_360 Φ c b' (zmodDef_275 s)) ^ 2 := by
    have := Φ.aux_le_lem_1763 hM hc
    rw [hbl] at this
    linarith
  have flat : aux_sym_360 Φ c b' (e p 0 + e p 1) ⊞₂ aux_sym_360 Φ c b' (e p 1) = aux_sym_360 Φ c b' (e p 0) ⊞₂ aux_sym_360 Φ c b' (e p 1) := by
    have := eq_of_zmod_lem_263 (fun s => aux_sym_360 Φ c b' (zmodDef_275 s))
      (fun s => (aux_eq_lem_8635 Φ hc (ne_zero_of_zmod_lem_21 s)).trans (aux_eq_lem_8635 Φ hc (aux_ne_zero_lem_5 0)).symm)
      (fun _ _ h => (of_zmod_lem_16 Φ hb' h).trans aux_sym_8686) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [zmodDef_275, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [aux_sym_7494, this, aux_sym_7494]
  refine ⟨⟨aux_sym_360 Φ c b', fun g _ => aux_eq_lem_9619 Φ hb' g, fun r v hr => by rw [aux_sym_360, Φ.aux_sym_6056 r v hr, aux_sym_360], aux_eq_zero_lem_1686 Φ hc, aux_sym_8686,
    flat⟩, fun _ => rfl, fun _ => le_of_eventually_filter_lem_9 Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have aux_sym_3399 : X.auxDef_9106 2 Φ.H₀ := Φ.aux_lem_9128 le_rfl
    have h₁ := (aux_eq_lem_3143 Φ hc (aux_lem_22008 X 1) (aux_lem_16524 Φ aux_sym_3399 0) (Φ.aux_lem_9128 one_le_two)).2
    rw [(aux_eq_zero_lem_1462 Φ aux_sym_3399 0).1, aux_lem_14292] at h₁
    change dist (aux_sym_360 Φ c b' (e p 0)) _ ^ 2 = _
    rw [AuxNs1852.aux_sym_4638, dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359, h₁, aux_eq_lem_8635 Φ hc (aux_ne_zero_lem_5 0), aux_eq_lem_6540, aux_lem_28527 hM,
      aux_eq_lem_11494, hbl, aux_eq_lem_5348, X.aux_sym_2657 (aux_ne_zero_lem_5 1)]
    push_cast
    ring
  ·
    have aux_sym_3399 : G.auxDef_9106 2 Φ.H₀ := hG.aux_lem_9128 Φ le_rfl
    have aux_sym_1352 := aux_lem_16524 Φ aux_sym_3399 0
    have aux_sym_1369 : G.auxDef_9106 1 (Φ.H (e p 1)) := by
      simpa using (aux_eq_zero_lem_260 Φ aux_sym_3399 (v := e p 0) (aux_ne_zero_lem_5 1) (aux_lem_23404 0) (by simp) (by simp)).1
    have hk : c.AuxNs5301 (G.aux_sym_81 auxDef_5722) := by
      rw [AuxNs1852.AuxNs5301, aux_eq_lem_13953, aux_eq_lem_2392]
      exact (aux_lem_29265 hc (aux_lem_22008 G 1) aux_sym_1352).1
    have aux_sym_1814 := aux_lem_25474 c hk
    refine ⟨_, aux_sym_1814, ?_⟩
    rw [AuxNs6656.AuxNs5286, auxDef_9106, auxDef_9106, aux_sym_1814.1, aux_sym_1814.2, aux_eq_lem_13953, aux_eq_lem_2392]
    exact ⟨(aux_eq_lem_3143 Φ hc (aux_lem_22008 G 1) aux_sym_1352 (hG.aux_lem_9128 Φ one_le_two)).1, (aux_eq_lem_3143 Φ hc (aux_lem_22008 G 1) aux_sym_1352 aux_sym_1369).1⟩
end AuxNs473
theorem of_dist_nnreal_lem [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X P : AuxNs112 a} (hc : AuxNs415 X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * aux_sym_2804 (P.f 0) ^ 2 ≤ P.aux_sym_153)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : AuxNs6722 X P := by
  have hu := aux_lem_15477 hM hs
  refine ⟨hc, hu, le_antisymm (aux_le_lem_7613 hM X hu) ((sq_le_sq₀ dist_nonneg (aux_sym_6881 _)).1 ?_)⟩
  rw [dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876] at hd
  push_cast at hd
  change aux_sym_10411 X P ^ 2 ≤ X.S ^ 2
  rw [aux_lem_21209 hc]
  linarith

end aux_sym_4249.aux_sym_1256
