module

public import Proofs.Measure.MeasureZmodPrimeEq24
public import Proofs.Measure.MeasureZmodPrimeEq65
public import Proofs.Measure.MeasureLinearMapZmodEq5
import Proofs.Measure.MeasureZmodPrime70
import Proofs.Measure.MeasureIntegralZmodEqZero2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2598
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5822
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} {d : AuxNs1852 a b}
  {X Y : AuxNs112 a} {X' : AuxNs112 b} (Φ : AuxNs473 Y 0) {B : AuxNs6157 X'} {γ : aux_sym_4209 (p := p)}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem eq_of_nnreal_lem_201 {x x' z : M.F} (h : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 x) (d.aux_sym_4638 x'))
    (hz : aux_sym_6440.AuxNs5301 x x' z) (t : ℝ≥0) : d.aux_sym_4638 (z ⊞₂ t • x) = d.aux_sym_4638 z ⊞₂ t • d.aux_sym_4638 x := by
  have k := (aux_eq_lem_854 d.toAuxStruct334 h hz).2.1
  simp only [AuxNs1852.aux_sym_4638] at k ⊢
  rw [aux_eq_lem_12456 _ (le_of_eq (by rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, k])), eq_of_nnreal_lem_454]
theorem nnreal_eq_lem_21 {Y' : AuxNs112 b} (hY : d.aux_sym_9908 Y Y') :
    d.aux_sym_4638 Φ.aux_sym_3452 = d.aux_sym_4638 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [AuxNs473.aux_sym_3452, eq_of_nnreal_lem_201 hY.aux_sym_10934.symm
    (aux_lem_22169 Φ (aux_lem_29163 (Φ.aux_sym_4773 0 (by norm_num)))).symm, hY.2]
theorem nnreal_eq_lem_37 {Y' : AuxNs112 b} (hY : d.aux_sym_9908 Y Y') :
    d.aux_sym_4638 Φ.sig = d.aux_sym_4638 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := aux_eq_lem_10039 hY
  rw [AuxNs473.sig, eq_of_nnreal_lem_201 (hV.1 ▸ hV.2 ▸ Y'.aux_lem_27520.symm) Φ.aux_lem_9292.1.symm, hV.2]
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hN : N.aux_sym_127 = 1)
include hN in
theorem aux_lem_30521 (hX : d.aux_sym_9908 X X') (hK : Φ.AuxNs5286 X 0) (B : AuxNs6157 X') (i : ℕ) :
    AuxNs2332 B (i + 1) (d.aux_sym_4638 Φ.b) := by
  intro δ
  have step := fun t => (B.aux_sym_81 hN auxDef_5722).aux_sym_10934 hN ((d.aux_sym_4638 Φ.b).step t) (fun v φ hφ aux_sym_6589 => by
    have hv' : aux_sym_2184 auxDef_5722 v ≠ 0 := fun h => aux_sym_6589 (by rw [← aux_eq_lem_7573 auxDef_5722, h, map_zero])
    have aux_sym_2786 := X'.aux_sym_1109 (hφ.aux_decl_995 auxDef_5722) (d := aux_sym_2184 auxDef_5722 v) (by rwa [aux_eq_lem_7573])
    change aux_sym_6440.AuxNs6352 (X'.F (aux_sym_2184 auxDef_5722 v)) (X'.H (aux_decl_995 auxDef_5722 φ)) _
    rw [hX.F hv', hX.H (hφ.aux_decl_995 auxDef_5722)] at aux_sym_2786 ⊢
    exact (aux_eq_lem_854 d.toAuxStruct334 aux_sym_2786 ((hK.aux_ne_zero_lem_36 Φ).2 v φ hφ aux_sym_6589).1).1 t) δ (e p i) (finsuppDef_53 p i)
    (aux_lem_23404 i) (by simp)
  have hf := AuxNs4995.aux_eq_zero_lem_1630 (fun t => (step t).1) (aux_eq_zero_lem_665 _ (aux_ne_zero_lem_5 i))
  have hh := AuxNs4995.aux_eq_zero_lem_1630 (fun t => (step t).2) (aux_lem_19306 _ (aux_lem_23404 i))
  rw [B.aux_eq_lem_14303, ← AuxNs112.f, aux_eq_lem_13953] at hf
  rw [B.aux_eq_lem_14303, ← AuxNs112.h, aux_eq_lem_2392] at hh
  exact ⟨(aux_lem_22008 _ (auxDef_5722 i)).aux_lem_31647 (by rw [hf, hh, add_zero]), hf⟩
include hM in
theorem aux_eq_lem_13478 {P : N.F} (h0 : aux_sym_6129 (d.aux_sym_4638 Φ.b) P = 0) (h₁ : aux_sym_2804 P ^ 2 ≤ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) P)
    (h₂ : aux_sym_2804 P ^ 2 = (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    aux_sym_2804 Φ.aux_sym_3452 ^ 2 = Y.S ^ 2 / 2 ∧ d.aux_sym_4638 Φ.H₀ = d.aux_sym_4638 Φ.b ⊞₂ P ∧
      aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 Φ.b) = aux_sym_6129 Φ.H₀ Φ.b := by
  have aux_sym_9054 : ∀ z, aux_sym_2804 (d.aux_sym_4638 z) = aux_sym_2804 z := aux_eq_lem_5348 _
  have hQ : aux_sym_2804 (d.aux_sym_4638 Φ.b ⊞₂ P) ^ 2 = aux_sym_2804 Φ.b ^ 2 + aux_sym_2804 P ^ 2 := by rw [aux_eq_lem_15214, h0, aux_sym_9054]; ring
  have hx : aux_sym_2804 (d.aux_sym_4638 Φ.H₀) ^ 2 = Y.aux_sym_153 := by rw [aux_sym_9054, Φ.aux_eq_lem_6540]
  have lb : _ ≤ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 Φ.b) := aux_le_lem_5466 _ _ _; have := aux_eq_lem_14999 Φ (aux_ne_zero_lem_5 0)
  have := aux_lem_28527 hM Y; have := Φ.aux_eq_lem_11494; have := Φ.aux_le_lem_4580 hM
  have eq := aux_eq_lem_16131 (w := d.aux_sym_4638 Φ.H₀) ((pow_le_pow_iff_left₀ (aux_sym_6881 _) (aux_sym_6881 _)
    two_ne_zero).1 (by linarith)) (by linarith)
  have up := aux_lem_27896 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 Φ.b) P
  have n := congrArg (fun z => aux_sym_2804 z ^ 2) eq
  rw [← eq, aux_sym_2604] at up
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
theorem aux_sym_2044 {u : N.F} (h₁ : AuxNs2332 B 1 u) :
    u ⊞₂ (B.aux_sym_8338 γ.aux_sym_145).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.aux_sym_8338 γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.aux_sym_8338 γ).h 0 ⊞₂ B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 1 := by
  rw [← aux_lem_14882 B γ 1, V', aux_sym_7451]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  have o := aux_lem_22008 (B.aux_sym_8338 γ) 1
  have o' := o.symm.smul t
  have k := fun {x} (hx : (B.aux_sym_8338 γ).auxDef_9106 1 x) => o.symm.of_nnreal_lem_149 hx.symm t
  have c := aux_lem_31552 (B.aux_sym_258 γ.aux_sym_145 γ) 1 1
  have l := o.aux_sym_5039 (aux_lem_8974 (B.aux_sym_258 γ γ) 1 0) t
  rw [← o'.aux_eq_lem_3409 (k (o.aux_lem_29127 (h₁ γ).1 c)) (k l),
    ← o'.aux_eq_lem_3409 (k (o.aux_lem_29127 (h₁ γ).1 l)) (k c)]
  congr 1
  rw [aux_sym_7494, ← (aux_lem_22008 _ 1).aux_eq_lem_3409
    ((aux_lem_22008 _ 1).aux_sym_5039 (aux_lem_8974 (B.aux_sym_258 γ γ.aux_sym_145) 1 0) t) (h₁ γ.aux_sym_145).1, aux_sym_7494 _ u]
include hM hN in
theorem aux_lem_5014 (hX : d.aux_sym_9908 X X') (hK : Φ.AuxNs5286 X 0) (hγ : d.aux_sym_9908 Y (B.aux_sym_8338 γ))
    (h₁ : aux_sym_2804 ((B.aux_sym_8338 γ.aux_sym_145).f 1) ^ 2 ≤ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) ((B.aux_sym_8338 γ.aux_sym_145).f 1))
    (h₂ : aux_sym_2804 ((B.aux_sym_8338 γ.aux_sym_145).f 1) ^ 2 =
      (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    aux_sym_2804 Φ.aux_sym_3452 ^ 2 = Y.S ^ 2 / 2 ∧ d.aux_sym_4638 Φ.H₀ = d.aux_sym_4638 Φ.b ⊞₂ (B.aux_sym_8338 γ.aux_sym_145).f 1 ∧
      aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 Φ.b) = aux_sym_6129 Φ.H₀ Φ.b ∧
      d.aux_sym_4638 Φ.sig = d.aux_sym_4638 Φ.aux_sym_3452 ⊞₂ B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 1 ∧
      ∀ δ i, 1 ≤ i → (B.aux_sym_8338 δ).auxDef_9106 i (d.aux_sym_4638 Φ.aux_sym_3452) ∧ aux_sym_6129 (d.aux_sym_4638 Φ.aux_sym_3452) ((B.aux_sym_8338 δ).f i) = 0 := by
  have hb := aux_lem_30521 Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := aux_eq_lem_13478 Φ hM ((hb 0 γ.aux_sym_145).2) h₁ h₂
  refine ⟨e₁, e₂, e₃, by rw [nnreal_eq_lem_37 Φ hγ, e₂, aux_sym_2044 (hb 0), ← nnreal_eq_lem_21 Φ hγ], fun δ i hi => ?_⟩
  rcases i with _ | j; · omega
  rw [nnreal_eq_lem_21 Φ hγ]
  exact ((hb j).box ((aux_lem_1813 B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end aux_sym_4249.aux_sym_1256.AuxNs2598
