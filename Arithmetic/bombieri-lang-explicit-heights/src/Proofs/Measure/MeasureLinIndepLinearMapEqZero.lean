module

public import Proofs.Measure.MeasureZmodPrimeLe2
public import Proofs.Measure.MeasureZmodPrimeEq20
public import Proofs.Measure.MeasureLinearMapZmod3
import Proofs.Measure.MeasurableMeasureIntegrable43

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4995
open aux_sym_10020 AuxNs355 AuxNs112

theorem aux_eq_zero_lem_1630 {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} (h : ∀ t, aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step t)) y = 0)
    (hy : y.aux_sym_181 = 0) : aux_sym_6129 x y = 0 := by
  simp [aux_sym_6440.integral_lem_11 x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} {Y : AuxNs112 a} (Φ : AuxNs473 Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem aux_lem_26350 : aux_sym_5591 (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.aux_sym_4773 0 (by norm_num)
  have h₂ := Y.aux_sym_2786.aux_le_lem_6218 Φ.H₀
  rw [aux_sym_3781] at h₁
  exact le_antisymm h₂ (by linarith)
theorem aux_eq_lem_3204 : ((p : ℝ) + 1) ^ 2 * aux_sym_2804 (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.aux_sym_153 -
    2 * p * (p + 1) * ((p + 1) * aux_sym_2804 (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 := by
  have h : aux_sym_6129 Φ.H₀ (Y.h 0) = -aux_sym_6129 Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (aux_lem_26350 Φ)
  rw [hat, aux_eq_lem_15214, Φ.aux_eq_lem_6540, aux_eq_lem_14871, eq_of_nnreal_lem_359, h, Y.aux_eq_lem_15784 (aux_lem_23404 0), AuxNs473.g]
  push_cast
  field_simp
  ring
theorem nnreal_of_zmod_lem (s : OnePoint (ZMod p)) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 (zmodDef_63 s)) (hat Φ) = Φ.H (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.fld_2958 (zmodDef_63 s) _ (aux_ne_zero_lem_5 0)
  have h₂ := Y.fld_2958 (aux_sym_1669 p auxDef_5722 (zmodDef_63 s)) _ (aux_lem_23404 0)
  rw [eq_of_zmod_lem_379] at h₁
  rw [show _ ∘ₗ _ = _ from aux_eq_lem_12940 auxDef_5722 (zmodDef_63 s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, AuxStruct247.aux_sym_4638, aux_sym_1736, aux_sym_10195]
  rfl

variable {d : AuxNs1852 a b} {Y' : AuxNs112 b} (hY : d.aux_sym_9908 Y Y')
include hY
theorem aux_eq_lem_10958 {u : N.F} (hu : aux_sym_6440.AuxNs5301 (Y'.f 0) (Y'.h 0) u) (h0 : aux_sym_6129 u (Y'.h 0) = 0) :
    aux_sym_6129 (d.aux_sym_4638 (hat Φ)) u = aux_sym_6129 (d.aux_sym_4638 Φ.H₀) u := by
  have h₁ := aux_eq_lem_854 d.toAuxStruct334 hY.aux_sym_10934 ((Y.aux_sym_2786.aux_sym_6701 _).2 (aux_lem_26350 Φ))
  have h₂ : d.aux_sym_4638 (hat Φ) = d.aux_sym_4638 Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, AuxNs1852.aux_sym_4638, aux_eq_lem_12456, eq_of_nnreal_lem_454]
    · rfl
    · rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h₁.2.2]
  have h₃ : aux_sym_6440.AuxNs5301 (Y'.f 0) (Y'.h 0) (d.aux_sym_4638 Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have aux_sym_2786 : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (aux_sym_7494 _ _).trans Y'.aux_sym_2786
  rw [aux_sym_876, h₂, aux_sym_5591.aux_lem_27896 (aux_lem_20007 aux_sym_2786 _) ((aux_sym_5591.symm ((Y'.aux_sym_2786.aux_sym_6701 _).1 h₃)).aux_lem_238 _)
    ((aux_sym_5591.symm ((Y'.aux_sym_2786.aux_sym_6701 _).1 hu)).aux_lem_238 _), eq_of_nnreal_lem_359, h0, mul_zero, add_zero, aux_sym_876]
theorem aux_eq_lem_14821 {W : AuxNs112 b} (hW : AuxNs415 W Y') (i : ℕ) :
    aux_sym_6129 (d.aux_sym_4638 (hat Φ)) (W.f (i + 1)) = aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (W.f (i + 1)) :=
  aux_eq_lem_10958 Φ hY (hW.of_zmod_lem_89 (aux_lem_23404 0) (by simp) (aux_ne_zero_lem_5 _) (.inl (by simp)))
    ((hW.aux_lem_32212 (aux_lem_23404 0) (aux_ne_zero_lem_5 _)).trans (by simp))
theorem aux_eq_lem_9552 {W : AuxNs112 b} (hW : AuxNs415 W Y') (i : ℕ) :
    aux_sym_6129 (d.aux_sym_4638 (hat Φ)) (W.h (i + 1)) = aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (W.h (i + 1)) := by
  refine aux_eq_lem_10958 Φ hY (hW.of_zmod_lem_146 (aux_lem_23404 0) (by simp) (aux_lem_23404 _) (.inl (by simp)))
    (hW.eq_zero_of_lin_indep_zmod_lem_2 (aux_lem_23404 _) (aux_lem_23404 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem aux_le_lem_4670 : (p + 1) * aux_sym_2804 (Y.f 0) ^ 2 / 2 - Φ.g ≤ aux_sym_6129 (d.aux_sym_4638 (hat Φ)) (Y'.f 1) := by
  rw [aux_eq_lem_14821 Φ hY Y'.aux_sym_9629 0, ← Φ.aux_lem_14292, show Y'.f (0 + 1) = _ from hY.F (aux_ne_zero_lem_5 1)]
  exact aux_le_lem_5466 _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hN : N.aux_sym_127 = 1)
include hM in
theorem aux_le_lem_3743 : (p ^ 2 + p + 1) * (Y.aux_sym_153 - p * aux_sym_2804 (Y.f 0) ^ 2) ≤
    aux_sym_10836 (aux_decl_327 (b.comp (aux_sym_1669 p auxDef_5722)) (d.aux_sym_4638 (hat Φ))) ^ 2 := by
  have h₁ := le_of_zmod_lem_66 hM d.toAuxStruct334 fun s => Φ.H (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : aux_decl_327 (b.comp (aux_sym_1669 p auxDef_5722)) (d.aux_sym_4638 (hat Φ)) =
      fun s => d.toAuxStruct334.aux_sym_4638 (Φ.H (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [aux_decl_327, AuxStruct247.aux_eq_lem_15653, ← d.aux_eq_lem_14431, nnreal_of_zmod_lem, AuxNs1852.aux_sym_4638]
  rw [h₂]
  exact (Φ.aux_sym_3472.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (aux_sym_6881 _) h₁ 2)

variable {X : AuxNs112 a} {X' : AuxNs112 b} (hX : d.aux_sym_9908 X X') (B : AuxNs6157 X')
  (hK : aux_sym_3781 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem aux_eq_zero_lem_1653 (δ) : aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 δ).f 1) = 0 ∧
    aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 δ).h 1) = 0 := by
  have aux_sym_3399 := fun t => (B.aux_sym_81 hN auxDef_5722).aux_eq_zero_lem_2125 hN 1 ((d.aux_sym_4638 Φ.H₀).step t) (fun v φ hφ h0 aux_sym_6589 => by
    have hv' : aux_sym_2184 auxDef_5722 v ≠ 0 := fun h => aux_sym_6589 (by rw [← aux_eq_lem_7573 auxDef_5722, h, map_zero])
    have aux_sym_2786 := X'.aux_sym_1109 (hφ.aux_decl_995 auxDef_5722) (d := aux_sym_2184 auxDef_5722 v) (by rwa [aux_eq_lem_7573])
    change aux_sym_6440.AuxNs6352 (X'.F (aux_sym_2184 auxDef_5722 v)) (X'.H (aux_decl_995 auxDef_5722 φ)) _
    rw [hX.F hv', hX.H (hφ.aux_decl_995 auxDef_5722)] at aux_sym_2786 ⊢
    exact (aux_eq_lem_854 d.toAuxStruct334 aux_sym_2786 (Φ.aux_eq_zero_lem_2095 hK hφ (h0 0 one_pos) aux_sym_6589).1).1 t) δ (e p 1) (finsuppDef_53 p 1)
    (aux_lem_23404 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨aux_eq_zero_lem_1630 (fun t => (aux_sym_3399 t).1) (aux_eq_zero_lem_665 _ (aux_ne_zero_lem_5 1)),
    aux_eq_zero_lem_1630 (fun t => (aux_sym_3399 t).2) (aux_lem_19306 _ (aux_lem_23404 1))⟩

include hM in
theorem aux_le_lem_5599 (d : AuxNs1852 a b) (B₁ : AuxNs6157 (X'.aux_sym_81 auxDef_5722)) (c) :
    aux_sym_8227 B₁ (aux_decl_327 (b.comp (aux_sym_1669 p auxDef_5722)) (d.aux_sym_4638 (hat Φ))) c ≤ p * ((p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - aux_sym_2804 ((B₁.aux_sym_8338 c).f 0) ^ 2) := by
  have h₁ := aux_le_lem_3743 Φ (d := d) hM
  rw [aux_lem_1085, show aux_sym_2804 (d.aux_sym_4638 (hat Φ)) = _ from aux_eq_lem_5348 _ _, aux_eq_lem_3204]
  rw [aux_lem_28527 hM] at h₁ ⊢
  linarith

variable {γ : aux_sym_4209 (p := p)} (hγ : d.aux_sym_9908 Y (B.aux_sym_8338 γ))
include hX hK hγ in
theorem aux_lem_6066 : AuxNs10 (B.aux_sym_81 hN auxDef_5722) (d.aux_sym_4638 (hat Φ)) := fun δ => by
  have h := aux_eq_zero_lem_1653 Φ hN hX B hK δ
  rw [B.aux_eq_lem_14303, aux_eq_lem_13953, aux_eq_lem_2392] at h ⊢
  exact ⟨(aux_eq_lem_14821 Φ hγ (B.aux_sym_258 δ γ) 1).trans h.1, (aux_eq_lem_9552 Φ hγ (B.aux_sym_258 δ γ) 1).trans h.2⟩
theorem aux_eq_lem_16491 (δ) : ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 δ).f 0 = (B.aux_sym_8338 δ).f 1 := by rw [B.aux_eq_lem_14303, aux_eq_lem_13953]; rfl
include hγ in
theorem aux_eq_lem_6495 : γ.measureIntegralDef_2 B.m = (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * aux_sym_1324 ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 γ) ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 γ.aux_sym_145) +
      2 * aux_sym_2804 (((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 γ.aux_sym_145).f 0) ^ 2 := by
  have h : aux_sym_2804 (((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 γ).f 0) = aux_sym_2804 (Y.f 0) := by
    rw [aux_eq_lem_16491, f, hγ.F (aux_ne_zero_lem_5 1), ← Y.aux_sym_2657 (aux_ne_zero_lem_5 1)]
    exact aux_eq_lem_5348 _ _
  rw [← B.aux_eq_lem_1124 hN auxDef_5722, ← (B.aux_sym_81 hN auxDef_5722).aux_eq_lem_741 hN, ((B.aux_sym_81 hN auxDef_5722).aux_lem_21982 hN γ).eq,
    aux_lem_21209 ((B.aux_sym_81 hN auxDef_5722).aux_sym_258 _ _), h]
  ring

include hM hN hX hK hγ
theorem aux_lem_551 : Y.S ^ 2 = γ.measureIntegralDef_2 B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.aux_eq_lem_741 hN]
    exact pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_3560 hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((aux_lem_6066 Φ hN hX B hK hγ).aux_le_lem_4931 hN γ).trans (aux_le_lem_5599 Φ hM d (B.aux_sym_81 hN auxDef_5722) γ.aux_sym_145)) hp
    have h₂ := mul_le_mul_of_nonneg_left (aux_le_lem_4670 Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← aux_eq_lem_16491 hN] at h₂
    rw [aux_eq_lem_6495 hN B hγ]
    linarith

omit hγ in
theorem of_nnreal_lem_215 {l : ℝ≥0} (hl : measureNnrealDef p B.m l) (hγ : d.aux_sym_9908 Y (B.aux_sym_8338 (.const l))) :
    aux_sym_2804 ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) ^ 2 ≤ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) ∧
      aux_sym_2804 ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) ^ 2 =
        (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (aux_lem_551 Φ hM hN hX B hK hγ).trans (aux_eq_lem_6495 hN B hγ)
  have h := (aux_lem_6066 Φ hN hX B hK hγ).aux_eq_zero_lem_1198 hN (l := l) (by rwa [B.aux_eq_lem_1124])
    (E := (p + 1) * aux_sym_2804 (Y.f 0) ^ 2 / 2 - Φ.g -
      aux_sym_1324 ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 (.const l)) ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 (aux_sym_4209.const l).aux_sym_145))
    (by rw [aux_eq_lem_16491 hN B (.const l)]; linarith [aux_le_lem_4670 Φ hγ])
    ((aux_le_lem_5599 Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [aux_eq_lem_16491, aux_eq_lem_14821 Φ hγ (B.aux_sym_258 _ _) 0] at h
  rw [aux_eq_lem_16491] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end aux_sym_4249.aux_sym_1256.AuxNs4995
