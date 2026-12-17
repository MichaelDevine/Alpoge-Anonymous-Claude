module

public import Proofs.Measure.MeasureZmodPrime63
public import Proofs.Measure.MeasureLinearMapPrimeDefs2
import Proofs.Measure.MeasureZmodPrime97
import Proofs.Measure.MeasureZmodPrimeLe56

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {a₂ : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5822
namespace AuxNs473
variable {X G : AuxNs112 a} (Φ : AuxNs473 X 0)
theorem aux_eq_lem_6540 : aux_sym_2804 Φ.H₀ ^ 2 = X.aux_sym_153 := by
  have h := Φ.norm
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, aux_sym_153]

private theorem AuxNs5286.aux_lem_9128 (h : Φ.AuxNs5286 G 0) {i : ℕ} (hi : i ≤ 2) : G.auxDef_9106 i Φ.H₀ :=
  aux_lem_29163 (h i hi)

private theorem aux_lem_9128 {i : ℕ} (hi : i ≤ 2) : X.auxDef_9106 i Φ.H₀ :=
  aux_lem_29163 (Φ.aux_sym_4773 i hi)

theorem AuxNs5286.aux_ne_zero_lem_36 (h : Φ.AuxNs5286 G 0) :
    G.auxDef_9106 0 Φ.b ∧ ∀ v ψ, AuxNs5229 p ψ → ψ v ≠ 0 →
      aux_sym_6440.AuxNs5301 (G.F (aux_sym_2184 auxDef_5722 v)) (G.H (aux_decl_995 auxDef_5722 ψ)) Φ.b ∧
      aux_sym_6129 Φ.b (G.F (aux_sym_2184 auxDef_5722 v)) = 0 ∧ aux_sym_6129 Φ.b (G.H (aux_decl_995 auxDef_5722 ψ)) = 0 :=
  ⟨aux_lem_22169 Φ (AuxNs5286.aux_lem_9128 Φ h (by norm_num)), fun _ _ hψ aux_sym_6589 =>
    ⟨aux_lem_13949 Φ (AuxNs5286.aux_lem_9128 Φ h le_rfl) hψ aux_sym_6589, aux_eq_zero_lem_569 Φ (AuxNs5286.aux_lem_9128 Φ h le_rfl) hψ aux_sym_6589⟩⟩

theorem aux_eq_zero_lem_2095 (h : aux_sym_3781 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : AuxNs5229 p ψ) (h0 : ψ (e p 0) = 0)
    (aux_sym_6589 : ψ v ≠ 0) :
    aux_sym_6440.AuxNs5301 (G.F (aux_sym_2184 auxDef_5722 v)) (G.H (aux_decl_995 auxDef_5722 ψ)) Φ.H₀ ∧ aux_sym_6129 Φ.H₀ (G.H (aux_decl_995 auxDef_5722 ψ)) = 0 :=
  aux_eq_zero_lem_260 Φ (aux_lem_29163 h) (aux_ne_zero_lem_5 0) hψ h0 aux_sym_6589

theorem aux_lem_28757 {ε : ℝ} (Φ : AuxNs473 X ε) (hc : AuxNs415 X G) (h : aux_sym_3781 (G.f 2) (G.h 2) Φ.H₀ ≤ 0)
    (i : ℕ) :
    G.auxDef_9106 (i + 1) Φ.b ∧ G.auxDef_9106 (i + 1) Φ.aux_sym_3452 := by
  have hb : G.auxDef_9106 (i + 1) Φ.b := aux_lem_16524 Φ (aux_lem_29163 (G := G) (i := 2) h) i
  have hl : G.auxDef_9106 (i + 1) (X.h 0) := hc.aux_lem_11224 G (i := i + 1) (j := 0) (by omega)
  refine ⟨hb, ?_⟩
  rw [AuxNs473.aux_sym_3452]
  exact (aux_lem_22008 G (i + 1)).aux_lem_29127 hb ((aux_lem_22008 G (i + 1)).aux_sym_5039 hl _)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem aux_lem_29043 {z : M.F} (h₀ : X.auxDef_9106 0 z) (h₁ : X.auxDef_9106 1 z) :
    aux_sym_6440.AuxNs5301 X.V X.V' z ∧ aux_sym_6129 z X.V = aux_sym_6129 z (X.f 0) + aux_sym_6129 z (X.f 1) := by
  have o₁ : aux_sym_6440.aux_sym_9799 (X.f 1) (X.h 1) := aux_lem_22008 X 1
  have k₀ : X.auxDef_9106 1 (X.f 0) := aux_lem_5106 X (i := 1) (j := 0) (by norm_num)
  have k₀' : X.auxDef_9106 1 (X.h 0) := X.aux_sym_9629.aux_lem_11224 X (i := 1) (j := 0) (by norm_num)
  have e := o₁.eq_of_nnreal_lem_214 k₀ h₁ 1
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [AuxNs112.V, AuxNs112.V']
  exact ⟨o₁.aux_lem_9525 (aux_lem_22008 X 0) k₀ k₀' h₁ h₀, e⟩

private theorem aux_eq_lem_14820 : aux_sym_6129 Φ.H₀ (X.f 0) + aux_sym_6129 Φ.H₀ (X.f 1) = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 := by
  have h := Φ.fld_227
  rw [abs_nonpos_iff, sub_eq_zero] at h
  exact h

theorem aux_lem_9292 : aux_sym_6440.AuxNs5301 X.V X.V' Φ.H₀ ∧ aux_sym_6129 Φ.H₀ X.V = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 := by
  obtain ⟨k, e⟩ := aux_lem_29043 (aux_lem_9128 Φ (by norm_num)) (aux_lem_9128 Φ (by norm_num))
  exact ⟨k, e.trans (aux_eq_lem_14820 Φ)⟩

theorem aux_lem_14292 : aux_sym_6129 Φ.H₀ (X.f 1) = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 / 2 - Φ.g := by
  have := aux_eq_lem_14820 Φ
  rw [g]
  linarith

theorem aux_eq_lem_2916 : aux_sym_6129 Φ.b (X.f 0) = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [aux_eq_lem_6370 Φ (aux_lem_9128 Φ (by norm_num)), g]
  ring

private theorem aux_lem_21602 : X.auxDef_9106 0 Φ.b := aux_lem_22169 Φ (aux_lem_9128 Φ (by norm_num))

private theorem aux_eq_lem_4764 : aux_sym_6129 Φ.b (X.h 0) = -((p + 1) * aux_sym_2804 (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(aux_lem_22008 X 0).aux_eq_lem_14407 (aux_lem_21602 Φ), aux_eq_lem_2916]

theorem nnreal_eq_lem_34 : Φ.aux_sym_3452 ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((aux_lem_22008 X 0).symm.smul _).aux_eq_lem_8972 ((aux_lem_22008 X 0).symm.of_nnreal_lem_149 (aux_lem_21602 Φ).symm _)

theorem aux_eq_lem_11494 :
    aux_sym_2804 Φ.b ^ 2 = (p + 1) ^ 2 * aux_sym_2804 (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + aux_sym_2804 Φ.aux_sym_3452 ^ 2 := by
  rw [aux_sym_3452, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_eq_lem_4764, (aux_lem_22008 X 0).aux_sym_4301]
  push_cast
  ring

theorem aux_eq_lem_3890 : aux_sym_6129 Φ.sig Φ.aux_sym_3452 = aux_sym_2804 Φ.aux_sym_3452 ^ 2 := by
  set T : ℝ≥0 := ((p : ℝ≥0) + 1) / 2
  have o := aux_lem_22008 X 0
  have aux_sym_5270 : X.auxDef_9106 0 Φ.H₀ := aux_lem_9128 Φ (by norm_num)
  have aux_sym_3145 : X.auxDef_9106 1 (X.h 0) := X.aux_sym_9629.aux_lem_11224 X (i := 1) (j := 0) (by norm_num)
  have aux_sym_1352 := aux_lem_29043 (aux_lem_21602 Φ) (aux_lem_16524 Φ (aux_lem_9128 Φ le_rfl) 0)
  have aux_sym_2565 := aux_lem_29043 o.aux_lem_6816 aux_sym_3145
  have aux_sym_1211 : X.auxDef_9106 0 Φ.sig := o.aux_lem_29127 aux_sym_5270 (o.aux_sym_5039
    (o.aux_lem_29127 o.aux_lem_6816 (X.aux_sym_9629.aux_lem_11224 X (i := 0) (j := 1) (by norm_num))) T)
  have A : aux_sym_6129 Φ.sig Φ.aux_sym_3452 = _ := o.symm.eq_of_nnreal_lem_214 (aux_lem_21602 Φ).symm aux_sym_1211.symm T
  have B : aux_sym_6129 Φ.b Φ.sig = _ := X.aux_lem_27520.symm.eq_of_nnreal_lem_214 (aux_lem_9292 Φ).1.symm aux_sym_1352.1.symm T
  have C : aux_sym_6129 (X.h 0) Φ.sig = _ := X.aux_lem_27520.symm.eq_of_nnreal_lem_214 (aux_lem_9292 Φ).1.symm aux_sym_2565.1.symm T
  have D := (aux_lem_22008 X 1).aux_eq_lem_14407 aux_sym_3145
  have E := o.aux_eq_lem_14407 o.aux_lem_6816
  rw [X.fld_1046] at D
  rw [aux_sym_2604, o.aux_sym_4301] at E
  have hg : aux_sym_6129 Φ.H₀ (X.f 0) = Φ.g + (p + 1) * aux_sym_2804 (X.f 0) ^ 2 / 2 := by unfold AuxNs473.g; ring
  rw [A, aux_sym_876 Φ.sig, B, aux_sym_876 Φ.sig, C, aux_sym_876 Φ.b, aux_eq_lem_14999 Φ (aux_ne_zero_lem_5 0),
    X.aux_lem_27520.aux_eq_lem_14407 aux_sym_1352.1, aux_sym_1352.2, X.aux_lem_27520.aux_eq_lem_14407 aux_sym_2565.1, aux_sym_2565.2, aux_sym_876 (X.h 0), o.aux_eq_lem_14407 aux_sym_5270,
    (aux_eq_zero_lem_1462 Φ (aux_lem_9128 Φ le_rfl) 0).1,
    aux_eq_lem_2916 Φ, hg, aux_eq_lem_11494 Φ]
  simp only [T]
  push_cast
  linear_combination -((↑p + 1) ^ 2 / 4) * E - (↑p + 1) ^ 2 / 4 * D

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM
theorem aux_eq_lem_11214 : aux_sym_2804 Φ.sig ^ 2 = X.S ^ 2 := by
  have e := (aux_lem_9292 Φ).2
  rw [AuxNs473.sig, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, X.aux_lem_27520.aux_eq_lem_14407 (aux_lem_9292 Φ).1, e, aux_eq_lem_6540,
    AuxNs112.aux_lem_28527 hM X, X.aux_lem_27520.aux_sym_4301]
  have hV : aux_sym_2804 X.V ^ 2 = 2 * aux_sym_2804 (X.f 0) ^ 2 := by
    rw [AuxNs112.V, aux_eq_lem_15214, X.aux_sym_4337, X.aux_sym_2657 (aux_ne_zero_lem_5 1)]
    ring
  push_cast
  nlinarith [hV]

section AuxStruct114
variable {a' : AuxStruct247 (AuxNs6406 p) N} {c : AuxNs1852 (a.comp (aux_sym_1669 p auxDef_5722)) a'} {b' : N.F}
  (hc : aux_sym_3844.AuxNs2751 c.toAuxStruct334 Φ.b b')
include hc
private theorem aux_le_lem_1763 :
    (p ^ 2 + 1) * aux_sym_2804 (aux_sym_360 Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * aux_sym_2804 Φ.aux_sym_3452 ^ 2) ≤
    aux_sym_10836 (fun s => aux_sym_360 Φ c b' (zmodDef_275 s)) ^ 2 := by
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have pl := Φ.aux_sym_3472
  have aux_sym_5829 := aux_le_lem_4519 Φ hc hM (aux_lem_9128 Φ (by norm_num)) t
  have key : ((p : ℝ) + 1) ^ 2 * ((t : ℝ) ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 2 * t * aux_sym_6129 Φ.b (X.f 0)) =
      p ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 2 * p * (p + 1) * aux_sym_6129 Φ.b (X.f 0) := by
    have : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [t]
    push_cast
    field_simp
  rw [aux_eq_lem_8635 Φ hc (aux_ne_zero_lem_5 0), aux_eq_lem_6540, aux_lem_28527 hM X, aux_eq_lem_11494 Φ]
  rw [aux_lem_28527 hM X, add_zero] at pl
  rw [aux_eq_lem_11494 Φ] at aux_sym_5829
  rw [aux_eq_lem_2916 Φ] at key aux_sym_5829
  linear_combination pl + aux_sym_5829 + key

private theorem aux_le_lem_3466 (hb' : ∀ g, a'.aux_sym_4638 g b' = b') :
    X.S ^ 2 / 2 ≤ aux_sym_2804 Φ.aux_sym_3452 ^ 2 + aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)) := by
  have st := aux_le_lem_1763 Φ hM hc
  have up := le_of_zmod_lem_5 ((aux_eq_lem_13353 c.toAuxStruct334).trans hM) (fun s => aux_sym_360 Φ c b' (zmodDef_275 s))
    (n := aux_sym_2804 (aux_sym_360 Φ c b' (e p 0)) ^ 2) (t := aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)))
    (fun s => by rw [aux_eq_lem_8635 Φ hc (ne_zero_of_zmod_lem_21 s), aux_eq_lem_8635 Φ hc (aux_ne_zero_lem_5 0)])
    (fun s s' h => of_zmod_lem_16 Φ hb' h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

end AuxStruct114
theorem aux_le_lem_4580 : X.S ^ 2 / 2 ≤ aux_sym_2804 Φ.aux_sym_3452 ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ :=
    aux_eq_lem_10699 (⟨M, a.comp (aux_sym_1669 p auxDef_5722), hM⟩ : AuxNs12 K (AuxNs6406 p)) Φ.b fun g => Φ.aux_eq_lem_14750 g
  have h₁ := aux_le_lem_3466 Φ hM hc hb'
  have h₂ := aux_le_lem_7538 Φ hc hb'
  linarith

theorem aux_lem_7597 (hb : aux_sym_2804 Φ.aux_sym_3452 ^ 2 ≤ X.S ^ 2 / 2) {a' : AuxStruct247 (AuxNs6406 p) N}
    (c : AuxNs1852 (a.comp (aux_sym_1669 p auxDef_5722)) a')
    {b' : N.F} (hc : aux_sym_3844.AuxNs2751 c.toAuxStruct334 Φ.b b') (hb' : ∀ g, a'.aux_sym_4638 g b' = b') :
    ∃ Q : AuxNs6656 a', (∀ v, Q.F v = c.aux_sym_4638 (Φ.H v) ⊞₂ b') ∧ Q.AuxNs3832 ∧
      (p ^ 2 + 1) * aux_sym_2804 (Q.F (e p 0)) ^ 2 ≤ aux_sym_10836 (fun s => Q.F (zmodDef_275 s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.aux_sym_4638 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : AuxNs112 a, Φ.AuxNs5286 G 0 →
        ∃ G' : AuxNs112 a', c.aux_sym_9908 (G.aux_sym_81 auxDef_5722) G' ∧ Q.AuxNs5286 G' := by
  have hbl : aux_sym_2804 Φ.aux_sym_3452 ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (aux_le_lem_4580 Φ hM)
  have aux_sym_3145 : aux_sym_6129 (aux_sym_360 Φ c b' (e p 0)) (aux_sym_360 Φ c b' (e p 1)) = 0 :=
    le_antisymm (aux_le_lem_7538 Φ hc hb') (by linarith [aux_le_lem_3466 Φ hM hc hb'])
  have star := aux_le_lem_1763 Φ hM hc
  rw [hbl, show X.S ^ 2 - 2 * (X.S ^ 2 / 2) = 0 by ring, mul_zero, add_zero] at star
  have hn : ∀ s, aux_sym_2804 (aux_sym_360 Φ c b' (zmodDef_275 s)) ^ 2 = aux_sym_2804 (aux_sym_360 Φ c b' (e p 0)) ^ 2 := fun s => by
    rw [aux_eq_lem_8635 Φ hc (ne_zero_of_zmod_lem_21 s), aux_eq_lem_8635 Φ hc (aux_ne_zero_lem_5 0)]
  have flat := eq_of_zmod_lem_263 (fun s => aux_sym_360 Φ c b' (zmodDef_275 s)) hn
    (fun s s' h => (of_zmod_lem_16 Φ hb' h).trans aux_sym_3145) star (a := OnePoint.infty)
    (b := ((1 : ZMod p) : OnePoint (ZMod p))) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
  simp only [zmodDef_275, one_smul, zero_smul, add_zero] at flat
  let Q : AuxNs6656 a' :=
    { F := aux_sym_360 Φ c b'
      fld_196 := fun g d hd => aux_eq_lem_9619 Φ hb' g hd
      aux_sym_3689 := fun r d hr => by simp only [aux_sym_360, Φ.aux_sym_6056 r d hr]
      mean := aux_eq_zero_lem_1686 Φ hc
      aux_sym_4337 := aux_sym_3145
      aux_sym_4246 := by rw [aux_sym_7494, flat, aux_sym_7494] }
  refine ⟨Q, fun v => rfl, fun ξ hξ => le_of_eventually_filter_lem_9 Φ hc hb' hξ, star, ?_, ?_⟩
  · have aux_sym_5336 : X.auxDef_9106 1 Φ.b := aux_lem_16524 Φ (aux_lem_9128 Φ le_rfl) 0
    have e1 := (aux_eq_lem_3143 Φ hc (aux_lem_22008 X 1) aux_sym_5336 (aux_lem_9128 Φ (i := 1) (by norm_num))).2
    have aux_sym_8407 : aux_sym_6129 Φ.b (X.f 1) = 0 := (aux_eq_zero_lem_1462 Φ (aux_lem_9128 Φ le_rfl) 0).1
    change dist (aux_sym_360 Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toAuxStruct334.aux_sym_4638 (X.f 1)) ^ 2 = _
    rw [dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_eq_lem_5348, X.aux_sym_2657 (aux_ne_zero_lem_5 1), e1, aux_sym_8407, aux_lem_14292,
      aux_eq_lem_8635 Φ hc (aux_ne_zero_lem_5 0), aux_eq_lem_6540, aux_lem_28527 hM X, aux_eq_lem_11494 Φ, hbl]
    push_cast
    ring
  · intro G hG
    have ho : aux_sym_6440.aux_sym_9799 ((G.aux_sym_81 auxDef_5722).f 0) ((G.aux_sym_81 auxDef_5722).h 0) := aux_lem_22008 _ 0
    have aux_sym_8713 : (G.aux_sym_81 auxDef_5722).auxDef_9106 0 Φ.b := by
      simpa [AuxNs112.auxDef_9106] using
        ((AuxNs5286.aux_ne_zero_lem_36 Φ hG).2 (e p 0) (finsuppDef_53 p 0) (aux_lem_23404 0) (by simp)).1
    have hH : ∀ i ≤ 1, (G.aux_sym_81 auxDef_5722).auxDef_9106 0 (Φ.H (e p i)) := fun i hi => by
      interval_cases i
      · simpa [AuxNs112.auxDef_9106] using AuxNs5286.aux_lem_9128 Φ hG (i := 1) (by norm_num)
      · simpa [AuxNs112.auxDef_9106] using (aux_eq_zero_lem_260 Φ (AuxNs5286.aux_lem_9128 Φ hG le_rfl) (aux_ne_zero_lem_5 1)
          (aux_lem_23404 0) (v := e p 0) (by simp) (by simp)).1
    obtain ⟨o, -, -⟩ := aux_lem_29265 hc ho aux_sym_8713
    exact ⟨_, aux_lem_25474 c o, (aux_eq_lem_3143 Φ hc ho aux_sym_8713 (hH 0 (by norm_num))).1,
      (aux_eq_lem_3143 Φ hc ho aux_sym_8713 (hH 1 le_rfl)).1⟩
end AuxNs473
theorem of_dist_nnreal_lem [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X P : AuxNs112 a} (hc : AuxNs415 X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * aux_sym_2804 (P.f 0) ^ 2 ≤ P.aux_sym_153)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : AuxNs6722 X P := by
  classical
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have aux_sym_9018 : aux_sym_2804 (P.aux_sym_9018 OnePoint.infty) ^ 2 = aux_sym_2804 (P.f 0) ^ 2 / 2 := by
    rw [← aux_sym_2604, P.aux_sym_9629.aux_eq_lem_5563, ite_eq_left rfl, aux_sym_1324, aux_sym_2604]
  have aux_sym_4357 : P.AuxNs5483 := by
    apply aux_lem_20888 hM
    rw [aux_sym_9018]
    rw [aux_lem_28527 hM P] at hs
    nlinarith
  refine ⟨hc, aux_sym_4357, le_antisymm (aux_le_lem_7613 hM X aux_sym_4357) ?_⟩
  have g2 := aux_lem_21209 hc
  have aux_sym_4684 := dist_lem (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0)
  rw [aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876] at aux_sym_4684
  rw [aux_sym_1324] at g2
  push_cast at aux_sym_4684
  have aux_sym_6713 : 0 ≤ aux_sym_10411 X P := dist_nonneg
  have s0 : 0 ≤ X.S := aux_sym_6881 _
  nlinarith

end aux_sym_4249.aux_sym_1256
