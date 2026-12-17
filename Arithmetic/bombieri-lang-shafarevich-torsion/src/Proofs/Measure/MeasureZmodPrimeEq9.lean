module

public import Proofs.Measure.MeasureZmodPrimeEq2
public import Proofs.Measure.MeasureZmodPrimeEq20
public import Proofs.Measure.MeasureLinearMapZmod3
import Proofs.Measure.MeasureZmodPrime11
import Proofs.Measure.MeasureLinIndepLinearMapEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2598
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5822

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} {d : AuxNs1852 a b} {X Y : AuxNs112 a}
  {X' : AuxNs112 b} (Φ : AuxNs473 Y 0) {B : AuxNs6157 X'} {γ : aux_sym_4209 (p := p)}

theorem nnreal_eq_lem_21 {Y' : AuxNs112 b} (hY : d.aux_sym_9908 Y Y') :
    d.aux_sym_4638 Φ.aux_sym_3452 = d.aux_sym_4638 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := aux_eq_lem_854 d.toAuxStruct334 hY.aux_sym_10934 (AuxNs473.AuxNs5286.aux_ne_zero_lem_36 Φ Φ.aux_sym_4773).1
  rw [hY.2, AuxNs473.aux_sym_3452, AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, aux_eq_lem_12456, eq_of_nnreal_lem_454]
  rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h.2.2]
theorem nnreal_eq_lem_37 {Y' : AuxNs112 b} (hY : d.aux_sym_9908 Y Y') :
    d.aux_sym_4638 Φ.sig = d.aux_sym_4638 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := aux_eq_lem_10039 hY
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 Y.V) (d.aux_sym_4638 Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.aux_lem_27520
  have h := aux_eq_lem_854 d.toAuxStruct334 aux_sym_2786 Φ.aux_lem_9292.1
  rw [← h₂, AuxNs473.sig, AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, aux_eq_lem_12456, eq_of_nnreal_lem_454]
  rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h.2.2]

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hN : N.aux_sym_127 = 1)
include hN in
theorem aux_lem_30521 (hX : d.aux_sym_9908 X X') (hK : Φ.AuxNs5286 X 0) (B : AuxNs6157 X') (i : ℕ) :
    AuxNs2332 B (i + 1) (d.aux_sym_4638 Φ.b) := fun δ => by
  have aux_sym_3399 := fun t => (B.aux_sym_81 hN auxDef_5722).aux_sym_10934 hN ((d.aux_sym_4638 Φ.b).step t) (fun v φ hφ aux_sym_6589 => by
    have aux_sym_2786 := aux_lem_26788 X' hφ aux_sym_6589
    change aux_sym_6440.AuxNs6352 (X'.F (aux_sym_2184 auxDef_5722 v)) (X'.H (aux_decl_995 auxDef_5722 φ)) _
    rw [hX.F (aux_ne_zero_lem_704 auxDef_5722 (aux_ne_zero_lem_1059 aux_sym_6589)), hX.H (hφ.aux_decl_995 auxDef_5722)] at aux_sym_2786 ⊢
    exact (aux_eq_lem_854 d.toAuxStruct334 aux_sym_2786 ((hK.aux_ne_zero_lem_36 Φ).2 v φ hφ aux_sym_6589).1).1 t) δ (e p i) (finsuppDef_53 p i)
    (aux_lem_23404 i) (by simp)
  simp only [B.aux_eq_lem_14303, aux_eq_lem_13953, aux_eq_lem_2392, aux_sym_8517] at aux_sym_3399
  exact ⟨fun t => by rw [aux_sym_6440.AuxNs6352, (aux_sym_3399 t).1, (aux_sym_3399 t).2, add_zero],
    AuxNs4995.aux_eq_zero_lem_1630 (fun t => (aux_sym_3399 t).1) (aux_eq_zero_lem_665 _ (aux_ne_zero_lem_5 _))⟩

include hM in
theorem aux_eq_lem_13478 {P : N.F} (h0 : aux_sym_6129 (d.aux_sym_4638 Φ.b) P = 0) (h₁ : aux_sym_2804 P ^ 2 ≤ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) P)
    (h₂ : aux_sym_2804 P ^ 2 = (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    aux_sym_2804 Φ.aux_sym_3452 ^ 2 = Y.S ^ 2 / 2 ∧ d.aux_sym_4638 Φ.H₀ = d.aux_sym_4638 Φ.b ⊞₂ P ∧ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 Φ.b) = aux_sym_6129 Φ.H₀ Φ.b := by
  have hH : aux_sym_2804 (d.aux_sym_4638 Φ.H₀) ^ 2 = (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [AuxNs1852.aux_sym_4638, aux_eq_lem_5348, Φ.aux_eq_lem_6540, aux_lem_28527 hM]
  have hw : aux_sym_2804 (d.aux_sym_4638 Φ.b ⊞₂ P) ^ 2 = aux_sym_2804 Φ.b ^ 2 + aux_sym_2804 P ^ 2 := by
    rw [aux_eq_lem_15214, h0, AuxNs1852.aux_sym_4638, aux_eq_lem_5348, mul_zero, add_zero]
  have hb : aux_sym_6129 Φ.H₀ Φ.b = aux_sym_2804 Φ.b ^ 2 := aux_eq_lem_14999 Φ (aux_ne_zero_lem_5 0)
  have h₃ : aux_sym_6129 Φ.H₀ Φ.b ≤ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 Φ.b) := aux_le_lem_5466 _ _ _
  have h₄ := aux_lem_27896 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 Φ.b) P
  have h₅ := Φ.aux_eq_lem_11494
  have h₆ := Φ.aux_le_lem_4580 hM
  have eq : d.aux_sym_4638 Φ.H₀ = d.aux_sym_4638 Φ.b ⊞₂ P := aux_eq_lem_10541 (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, aux_sym_2604] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem aux_sym_2044 {u : N.F} (h₁ : AuxNs2332 B 1 u) :
    u ⊞₂ (B.aux_sym_8338 γ.aux_sym_145).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.aux_sym_8338 γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.aux_sym_8338 γ).h 0 ⊞₂ B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (aux_lem_1813 B γ zero_ne_one).smul t
  have o := (aux_lem_22008 (B.aux_sym_8338 γ) 1).symm
  have h_step_16214 := aux_lem_22008 (B.aux_sym_8338 γ.aux_sym_145) 1
  have aux_sym_1615 := o.of_nnreal_lem_149 (aux_lem_31552 (B.aux_sym_258 γ.aux_sym_145 γ) 1 1).symm t
  have aux_sym_10934 : ∀ {v}, AuxNs2332 B 1 v → _ := fun h => o.of_nnreal_lem_149 (h γ).1.symm t
  rw [← aux_lem_14882, V', aux_sym_7451, ← (o.smul t).aux_eq_lem_3409 ((o.smul t).aux_lem_29127 (aux_sym_10934 h₁) aux_sym_1615) (aux_sym_10934 hl),
    ← (o.smul t).aux_eq_lem_3409 (aux_sym_10934 (h₁.box hl)) aux_sym_1615, aux_sym_7494 _ (t • (B.aux_sym_8338 γ).h 0),
    ← h_step_16214.aux_eq_lem_3409 (hl _).1 (h₁ _).1, aux_sym_7494 (t • (B.aux_sym_8338 γ).h 0)]

include hM hN in
theorem aux_lem_5014 (hX : d.aux_sym_9908 X X') (hK : Φ.AuxNs5286 X 0) (hγ : d.aux_sym_9908 Y (B.aux_sym_8338 γ))
    (h₁ : aux_sym_2804 ((B.aux_sym_8338 γ.aux_sym_145).f 1) ^ 2 ≤ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) ((B.aux_sym_8338 γ.aux_sym_145).f 1))
    (h₂ : aux_sym_2804 ((B.aux_sym_8338 γ.aux_sym_145).f 1) ^ 2 = (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    aux_sym_2804 Φ.aux_sym_3452 ^ 2 = Y.S ^ 2 / 2 ∧ d.aux_sym_4638 Φ.H₀ = d.aux_sym_4638 Φ.b ⊞₂ (B.aux_sym_8338 γ.aux_sym_145).f 1 ∧
      aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 Φ.b) = aux_sym_6129 Φ.H₀ Φ.b ∧ d.aux_sym_4638 Φ.sig = d.aux_sym_4638 Φ.aux_sym_3452 ⊞₂ B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 1 ∧
      ∀ δ i, 1 ≤ i → (B.aux_sym_8338 δ).auxDef_9106 i (d.aux_sym_4638 Φ.aux_sym_3452) ∧ aux_sym_6129 (d.aux_sym_4638 Φ.aux_sym_3452) ((B.aux_sym_8338 δ).f i) = 0 := by
  have hb := aux_lem_30521 Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := aux_eq_lem_13478 Φ hM (hb 0 γ.aux_sym_145).2 h₁ h₂
  have e₄ := nnreal_eq_lem_21 Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [nnreal_eq_lem_37 Φ hγ, e₂, e₄, aux_sym_2044 (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((aux_lem_1813 B γ (Nat.succ_ne_zero i).symm).smul _) δ

end aux_sym_4249.aux_sym_1256.AuxNs2598
