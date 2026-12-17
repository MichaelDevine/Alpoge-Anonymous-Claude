module

public import Proofs.Measure.MeasureZmodPrimeLe33
public import Proofs.Measure.MeasureZmodPrimeEq65
public import Proofs.Measure.MeasureLinearMapZmodEq5
import Proofs.Measure.MeasurableMeasureIntegrable148

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4995
open aux_sym_10020 AuxNs355 AuxNs112

theorem aux_eq_zero_lem_1630 {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L}
    (h : ∀ t, aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step t)) y = 0) (hy : y.aux_sym_181 = 0) : aux_sym_6129 x y = 0 := by
  rw [aux_sym_6440.integral_lem_11]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} {Y : AuxNs112 a} (Φ : AuxNs473 Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem aux_lem_26350 : aux_sym_5591 (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h := Φ.aux_sym_4773 0 (by norm_num)
  rw [aux_sym_3781] at h; exact le_antisymm (Y.aux_sym_2786.aux_le_lem_6218 _) (by linarith)

theorem aux_eq_lem_3204 : ((p : ℝ) + 1) ^ 2 * aux_sym_2804 (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.aux_sym_153 -
    2 * p * (p + 1) * ((p + 1) * aux_sym_2804 (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 := by
  have h : aux_sym_6129 Φ.H₀ (Y.f 0) + aux_sym_6129 Φ.H₀ (Y.h 0) = 0 := aux_lem_26350 Φ
  rw [hat, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, Φ.aux_eq_lem_6540, Y.aux_eq_lem_15784 (aux_lem_23404 0),
    eq_neg_of_add_eq_zero_right h, AuxNs473.g]
  push_cast; field_simp; ring

theorem nnreal_of_zmod_lem (s : OnePoint (ZMod p)) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 (zmodDef_63 s)) (hat Φ) =
      Φ.H (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  rw [hat, AuxStruct247.aux_sym_4638, aux_sym_1736, aux_sym_10195, ← AuxStruct247.aux_sym_4638, ← AuxStruct247.aux_sym_4638, Φ.fld_2958 _ _ (aux_ne_zero_lem_5 0), eq_of_zmod_lem_379,
    Y.fld_2958 _ _ (aux_lem_23404 0)]
  exact congrArg (fun φ => _ ⊞₂ _ • Y.H φ) (aux_eq_lem_12940 auxDef_5722 _ (by simp [auxDef_5722]))

variable {d : AuxNs1852 a b} {Y' : AuxNs112 b} (hY : d.aux_sym_9908 Y Y')
include hY
theorem aux_eq_lem_10958 {u : N.F} (hu : aux_sym_6440.AuxNs5301 (Y'.f 0) (Y'.h 0) u) (h0 : aux_sym_6129 u (Y'.h 0) = 0) :
    aux_sym_6129 (d.aux_sym_4638 (hat Φ)) u = aux_sym_6129 (d.aux_sym_4638 Φ.H₀) u := by
  rw [hY.1, hY.2] at hu; rw [hY.2] at h0
  have ho : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (Y.f 0)) (d.aux_sym_4638 (Y.h 0)) := by rw [← hY.1, ← hY.2]; exact Y'.aux_sym_2786
  have hp : aux_sym_6129 Φ.H₀ (Y.f 0) + aux_sym_6129 Φ.H₀ (Y.h 0) = 0 := aux_lem_26350 Φ
  obtain ⟨-, e₁, e₂⟩ : _ ∧ aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 (Y.f 0)) = _ ∧
      aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (d.aux_sym_4638 (Y.h 0)) = _ :=
    aux_eq_lem_854 d.toAuxStruct334 ho (Y.aux_sym_2786.aux_iff_lem_232.2 hp)
  have hu' : aux_sym_6129 u (d.aux_sym_4638 (Y.f 0)) + aux_sym_6129 u (d.aux_sym_4638 (Y.h 0)) = 0 := ho.aux_iff_lem_232.1 hu
  rw [hat]
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht := (ho.smul t).symm
  have key := ht.aux_lem_27896 (x := d.aux_sym_4638 Φ.H₀) (z := u)
    (ht.aux_iff_lem_232.2 (by simp only [aux_sym_5591, eq_of_nnreal_lem_359]; linear_combination t * (e₁ + e₂ + hp)))
    (ht.aux_iff_lem_232.2 (by simp only [aux_sym_5591, eq_of_nnreal_lem_359]; linear_combination t * hu'))
  have hb := aux_eq_lem_12456 d.toAuxStruct334 (x := Φ.H₀) (y := t • Y.h 0) (by
    rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]; exact (congrArg _ e₂).le)
  rw [eq_of_nnreal_lem_454] at hb
  rw [show d.aux_sym_4638 (Φ.H₀ ⊞₂ t • Y.h 0) = d.aux_sym_4638 Φ.H₀ ⊞₂ t • d.aux_sym_4638 (Y.h 0) from hb, aux_sym_876, key,
    eq_of_nnreal_lem_359, h0, mul_zero, add_zero, aux_sym_876]

theorem aux_eq_lem_14821 {W : AuxNs112 b} (hW : AuxNs415 W Y') (i : ℕ) :
    aux_sym_6129 (d.aux_sym_4638 (hat Φ)) (W.f (i + 1)) = aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (W.f (i + 1)) := by
  have hn : (finsuppDef_53 p 0) (e p (i + 1)) = 0 := by simp
  refine aux_eq_lem_10958 Φ hY (hW.of_zmod_lem_89 (aux_lem_23404 0) (by simp) (aux_ne_zero_lem_5 _) (.inl hn)) ?_
  simpa only [hn, ↓reduceIte] using hW.aux_lem_32212 (aux_lem_23404 0) (aux_ne_zero_lem_5 (i + 1))

theorem aux_eq_lem_9552 {W : AuxNs112 b} (hW : AuxNs415 W Y') (i : ℕ) :
    aux_sym_6129 (d.aux_sym_4638 (hat Φ)) (W.h (i + 1)) = aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (W.h (i + 1)) := by
  have hn : (finsuppDef_53 p (i + 1)) (e p 0) = 0 := by simp
  have hk := hW.of_zmod_lem_146 (aux_lem_23404 0) (by simp) (aux_lem_23404 (i + 1)) (.inl hn)
  refine aux_eq_lem_10958 Φ hY hk ?_
  have h := hW.symm.aux_lem_32212 (aux_lem_23404 (i + 1)) (aux_ne_zero_lem_5 0)
  simp only [hn, ↓reduceIte] at h
  have hp : aux_sym_6129 (W.h (i + 1)) (Y'.f 0) + aux_sym_6129 (W.h (i + 1)) (Y'.h 0) = 0 := Y'.aux_sym_2786.aux_iff_lem_232.1 hk
  rw [aux_sym_876] at h
  change aux_sym_6129 (W.h (i + 1)) (Y'.f 0) = 0 at h
  linarith

theorem aux_le_lem_4670 : (p + 1) * aux_sym_2804 (Y.f 0) ^ 2 / 2 - Φ.g ≤ aux_sym_6129 (d.aux_sym_4638 (hat Φ)) (Y'.f 1) := by
  rw [aux_eq_lem_14821 Φ hY Y'.aux_sym_9629 0, show Y'.f (0 + 1) = d.aux_sym_4638 (Y.f 1) from hY.F (aux_ne_zero_lem_5 1),
    ← Φ.aux_lem_14292]
  exact aux_le_lem_5466 d.toAuxStruct334 _ _

omit hY
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hN : N.aux_sym_127 = 1)
include hM in
theorem aux_le_lem_3743 : (p ^ 2 + p + 1) * (Y.aux_sym_153 - p * aux_sym_2804 (Y.f 0) ^ 2) ≤
    aux_sym_10836 (aux_decl_327 (b.comp (aux_sym_1669 p auxDef_5722)) (d.aux_sym_4638 (hat Φ))) ^ 2 := by
  refine (Φ.aux_sym_3472.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (aux_sym_6881 _)
    ((le_of_zmod_lem_66 hM d.toAuxStruct334 _).trans_eq (congrArg aux_sym_10836 (funext fun s => ?_))) 2)
  rw [aux_decl_327, AuxStruct247.aux_eq_lem_15653, ← AuxNs1852.aux_eq_lem_14431, nnreal_of_zmod_lem]; rfl

variable {X : AuxNs112 a} {X' : AuxNs112 b} (hX : d.aux_sym_9908 X X') (B : AuxNs6157 X')
  (hK : aux_sym_3781 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem aux_eq_zero_lem_1653 (δ) : aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 δ).f 1) = 0 ∧
    aux_sym_6129 (d.aux_sym_4638 Φ.H₀) (((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 δ).h 1) = 0 := by
  have aux_sym_3399 := fun t => (B.aux_sym_81 hN auxDef_5722).aux_eq_zero_lem_2125 hN 1 ((d.aux_sym_4638 Φ.H₀).step t) (fun v φ hφ h0 aux_sym_6589 => by
    have hu : aux_sym_2184 auxDef_5722 v ≠ 0 := fun h => aux_sym_6589 (by rw [← aux_eq_lem_7573 auxDef_5722, h, map_zero])
    have ho := X'.aux_sym_1109 (hφ.aux_decl_995 auxDef_5722) (d := aux_sym_2184 auxDef_5722 v) (by rwa [aux_eq_lem_7573])
    rw [hX.F hu, hX.H (hφ.aux_decl_995 auxDef_5722)] at ho
    show aux_sym_6440.AuxNs6352 (X'.F (aux_sym_2184 auxDef_5722 v)) (X'.H (aux_decl_995 auxDef_5722 φ)) _
    rw [hX.F hu, hX.H (hφ.aux_decl_995 auxDef_5722)]
    exact (aux_eq_lem_854 d.toAuxStruct334 ho (Φ.aux_eq_zero_lem_2095 hK hφ (h0 0 one_pos) aux_sym_6589).1).1 t)
    δ (e p 1) (finsuppDef_53 p 1) (aux_lem_23404 1) (by simp) (by simp)
  exact ⟨aux_eq_zero_lem_1630 (fun t => (aux_sym_3399 t).1) (aux_eq_zero_lem_665 _ (aux_ne_zero_lem_5 1)),
    aux_eq_zero_lem_1630 (fun t => (aux_sym_3399 t).2) (aux_lem_19306 _ (aux_lem_23404 1))⟩

include hM in
theorem aux_le_lem_5599 (d : AuxNs1852 a b) (B₁ : AuxNs6157 (X'.aux_sym_81 auxDef_5722)) (c) :
    aux_sym_8227 B₁ (aux_decl_327 (b.comp (aux_sym_1669 p auxDef_5722)) (d.aux_sym_4638 (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        aux_sym_2804 ((B₁.aux_sym_8338 c).f 0) ^ 2) := by
  rw [aux_lem_1085, show aux_sym_2804 (d.aux_sym_4638 (hat Φ)) = aux_sym_2804 (hat Φ) from aux_eq_lem_5348 d.toAuxStruct334 _]
  nlinarith [aux_le_lem_3743 Φ hM (d := d), aux_eq_lem_3204 Φ, aux_lem_28527 hM Y]

variable {γ : aux_sym_4209 (p := p)} (hγ : d.aux_sym_9908 Y (B.aux_sym_8338 γ))
include hX hK hγ in
theorem aux_lem_6066 : AuxNs10 (B.aux_sym_81 hN auxDef_5722) (d.aux_sym_4638 (hat Φ)) := by
  intro δ
  have h₀ := aux_eq_zero_lem_1653 Φ hN hX B hK δ
  simp only [AuxNs6157.aux_eq_lem_14303, aux_eq_lem_13953, aux_eq_lem_2392] at h₀ ⊢
  exact ⟨(aux_eq_lem_14821 Φ hγ (B.aux_sym_258 δ γ) 1).trans h₀.1, (aux_eq_lem_9552 Φ hγ (B.aux_sym_258 δ γ) 1).trans h₀.2⟩

theorem aux_eq_lem_16491 (δ) : ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 δ).f 0 = (B.aux_sym_8338 δ).f 1 := by
  rw [AuxNs6157.aux_eq_lem_14303, aux_eq_lem_13953]; rfl

include hγ in
theorem aux_eq_lem_6495 : γ.measureIntegralDef_2 B.m = (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * aux_sym_1324 ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 γ) ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 γ.aux_sym_145) +
      2 * aux_sym_2804 (((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 γ.aux_sym_145).f 0) ^ 2 := by
  have hf : aux_sym_2804 (((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 γ).f 0) = aux_sym_2804 (Y.f 0) := by
    rw [aux_eq_lem_16491, aux_sym_2657 _ (aux_ne_zero_lem_5 1), hγ.1]
    exact aux_eq_lem_5348 d.toAuxStruct334 _
  have e : γ.measureIntegralDef_2 B.m =
      2 * ∫ μ, (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.aux_sym_145.1 μ) ^ 2 ∂B.m := by
    rw [aux_sym_4209.measureIntegralDef_2, ← integral_const_mul]
    exact B.integral_eq_lem_106 fun μ hμ => by rw [aux_eq_lem_7126 γ hμ]; ring
  have h := (B.aux_sym_81 hN auxDef_5722).integral_lem_4 ((p + 1) / 2) 1 γ γ.aux_sym_145
  rw [AuxNs6157.aux_eq_lem_1124] at h; rw [e, h]; simp only [aux_sym_1324, aux_sym_2604, hf]; ring

include hM hN hX hK hγ
theorem aux_lem_551 : Y.S ^ 2 = γ.measureIntegralDef_2 B.m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have aux_sym_10764 : Y.S ^ 2 ≤ γ.measureIntegralDef_2 B.m := by
    rw [← B.aux_eq_lem_741 hN γ]
    exact pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_3560 hM hγ) 2
  have h₁ := (aux_lem_6066 Φ hN hX B hK hγ).aux_le_lem_4931 hN γ
  have h₂ := aux_le_lem_5599 Φ hM d (B.aux_sym_81 hN auxDef_5722) γ.aux_sym_145
  have h₃ := mul_le_mul_of_nonneg_left (aux_le_lem_4670 Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := aux_eq_lem_6495 hN B hγ
  rw [aux_eq_lem_16491 hN B γ] at h₁
  have h₅ := le_of_mul_le_mul_left (h₁.trans h₂) hp
  exact le_antisymm aux_sym_10764 (by linarith)

omit hγ in
theorem of_nnreal_lem_215 {l : ℝ≥0} (hl : measureNnrealDef p B.m l) (hγ : d.aux_sym_9908 Y (B.aux_sym_8338 (.const l))) :
    aux_sym_2804 ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) ^ 2 ≤
            aux_sym_6129 (d.aux_sym_4638 Φ.H₀) ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) ∧
      aux_sym_2804 ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) ^ 2 =
        (p + 1) ^ 2 * aux_sym_2804 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hS := aux_lem_551 Φ hM hN hX B hK hγ
  have hx := aux_eq_lem_6495 hN B hγ
  have hI := aux_le_lem_4670 Φ hγ
  rw [← aux_eq_lem_16491 hN B] at hI
  have hl' : measureNnrealDef p (B.aux_sym_81 hN auxDef_5722).m l := by rwa [AuxNs6157.aux_eq_lem_1124]
  have hcap := aux_le_lem_5599 Φ hM d (B.aux_sym_81 hN auxDef_5722) (aux_sym_4209.const l).aux_sym_145
  have e := ((aux_lem_6066 Φ hN hX B hK hγ).aux_eq_zero_lem_1198 hN hl'
    (E := (p + 1) * aux_sym_2804 (Y.f 0) ^ 2 / 2 - Φ.g -
      aux_sym_1324 ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 (.const l)) ((B.aux_sym_81 hN auxDef_5722).aux_sym_8338 (aux_sym_4209.const l).aux_sym_145)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [aux_eq_lem_16491 hN B, aux_eq_lem_14821 Φ hγ (B.aux_sym_258 (aux_sym_4209.const l).aux_sym_145 _) 0] at e
  rw [aux_eq_lem_16491 hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end aux_sym_4249.aux_sym_1256.AuxNs4995
