import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CombinatoricsGraph.KCombinatoricsGraphMem
import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8CoreArithmeticExists
import Proofs.CoreArithmetic.KConvexMeasureNs1594

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

namespace CoreArithmeticAttributeNs

def matrix_linear_le_lem_12 (b c j : ℕ) : ℕ := c / b ^ j % b

def matrix_eq_lem_2602 (g r c j i : ℕ) : ℕ := matrix_linear_le_lem_12 r (matrix_linear_le_lem_12 (r ^ g * r ^ g) c j / r ^ g) i

def coreArithmeticDef_2492 (g r c j i : ℕ) : ℕ := matrix_linear_le_lem_12 r (matrix_linear_le_lem_12 (r ^ g * r ^ g) c j % r ^ g) i

def artin_galois_prop_of_ideal_lem_22 (g t d j i : ℕ) : ℤ := (matrix_linear_le_lem_12 (2 * t + 1) (matrix_linear_le_lem_12 ((2 * t + 1) ^ g) d j) i : ℤ) - t

def convexMeasureDef_662 (g r l c t d : ℕ) : List (List ℤ) := (List.range g).map fun i => (List.range g).map fun i' =>
  ((List.range l).map fun j => (r * artin_galois_prop_of_ideal_lem_22 g t d j i + matrix_eq_lem_2602 g r c j i) * (r * artin_galois_prop_of_ideal_lem_22 g t d j i' + matrix_eq_lem_2602 g r c j i')).sum

def coreArithmeticDef_1180 (g r l c t d : ℕ) : ℤ := ((List.range l).map fun j => ((List.range g).map fun i =>
  (matrix_eq_lem_2602 g r c j i + 2 * r * artin_galois_prop_of_ideal_lem_22 g t d j i) * coreArithmeticDef_2492 g r c j i).sum).sum

def deriv_coeff_abs_mem_lem (ζ : AlgebraicNumbers) (z : ℤ) : AlgebraicNumbers := ζ ^ z.toNat * ζ⁻¹ ^ (-z).toNat

def mvpoly_poly_eq_lem_4 (g : ℕ) (L : List (List ℤ)) : ℕ := ((List.range g).map fun i => (L.getD i []).getD i 0).sum.toNat

def matrixLinearDef_666 (ζ : AlgebraicNumbers) (g r l c t : ℕ) (L : List (List ℤ)) : AlgebraicNumbers :=
  ((List.range (((2 * t + 1) ^ g) ^ l)).map fun d =>
    if convexMeasureDef_662 g r l c t d = L then deriv_coeff_abs_mem_lem ζ (coreArithmeticDef_1180 g r l c t d) else 0).sum

def IsConvexMeasureLtPred (ζ : AlgebraicNumbers) (g r l N : ℕ) (L : List (List ℤ)) : List (List ℕ × AlgebraicNumbers) :=
  if mvpoly_poly_eq_lem_4 g L ≤ N then (List.range ((r ^ g * r ^ g) ^ l)).map fun c =>
    ((List.range l).map (matrix_linear_le_lem_12 (r ^ g * r ^ g) c), matrixLinearDef_666 ζ g r l c (mvpoly_poly_eq_lem_4 g L) L) else []

def matrix_linear_eq_lem_2192 (ζ : AlgebraicNumbers) (g r l N : ℕ) : List (List (List ℕ × AlgebraicNumbers)) :=
  (List.range ((r ^ g * r ^ g) ^ l)).flatMap fun c => (List.range (((2 * N + 1) ^ g) ^ l)).map fun d =>
    IsConvexMeasureLtPred ζ g r l N (convexMeasureDef_662 g r l c N d)

section
attribute [local irreducible] Computable
variable {α : Type} [Primcodable α] {g r l c t d j i : α → ℕ} {L : α → List (List ℤ)}

@[fun_prop] theorem computable_eq_lem_266 (a : Computable r) (b : Computable c) (e : Computable j) :
    Computable fun x => matrix_linear_le_lem_12 (r x) (c x) (j x) := LinearRecurrenceNatNs8.computable_eq_lem_4 (LinearRecurrenceNatNs8.core_arithmetic_eq_lem_300 b (LinearRecurrenceNatNs8.pow a e)) a

@[fun_prop] theorem computable_eq_lem_768 (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => matrix_eq_lem_2602 (g x) (r x) (c x) (j x) (i x) :=
  computable_eq_lem_266 b (LinearRecurrenceNatNs8.core_arithmetic_eq_lem_300 (computable_eq_lem_266 (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.pow b a) (LinearRecurrenceNatNs8.pow b a)) e f) (LinearRecurrenceNatNs8.pow b a)) h

@[fun_prop] theorem computable_eq_lem_122 (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => coreArithmeticDef_2492 (g x) (r x) (c x) (j x) (i x) :=
  computable_eq_lem_266 b (LinearRecurrenceNatNs8.computable_eq_lem_4 (computable_eq_lem_266 (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.pow b a) (LinearRecurrenceNatNs8.pow b a)) e f) (LinearRecurrenceNatNs8.pow b a)) h

@[fun_prop] theorem computable_eq_lem_690 (a : Computable g) (b : Computable t) (e : Computable d) (f : Computable j)
    (h : Computable i) : Computable fun x => artin_galois_prop_of_ideal_lem_22 (g x) (t x) (d x) (j x) (i x) := by
  have k : Computable fun x => 2 * t x + 1 := LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul (.const 2) b) (.const 1)
  exact LinearRecurrenceNatNs8.computable_eq_lem_464 (LinearRecurrenceNatNs8.natCast (computable_eq_lem_266 k (computable_eq_lem_266 (LinearRecurrenceNatNs8.pow k a) e f) h)) (LinearRecurrenceNatNs8.natCast b)

@[fun_prop] theorem computable_eq_lem_762 (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => convexMeasureDef_662 (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold convexMeasureDef_662
  fun_prop

@[fun_prop] theorem computable_eq_lem_1326 (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => coreArithmeticDef_1180 (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold coreArithmeticDef_1180
  fun_prop

@[fun_prop] theorem computable_eq_lem_446 (a : Computable g) (b : Computable L) :
    Computable fun x => mvpoly_poly_eq_lem_4 (g x) (L x) := by
  unfold mvpoly_poly_eq_lem_4
  fun_prop

variable [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] {ζ : α → AlgebraicNumbers}

@[fun_prop] theorem computable_eq_lem_1160 {z : α → ℤ} (a : Computable ζ) (b : Computable z) :
    Computable fun x => deriv_coeff_abs_mem_lem (ζ x) (z x) :=
  LinearRecurrenceNatNs8.witt_subspace_eq_lem_1118 (LinearRecurrenceNatNs8.card_sum_mem_lem_40 a (LinearRecurrenceNatNs8.computable_eq_lem_8 b)) (LinearRecurrenceNatNs8.card_sum_mem_lem_40 (LinearRecurrenceNatNs8.abs_eq_lem_636 a) (LinearRecurrenceNatNs8.computable_eq_lem_8 (LinearRecurrenceNatNs8.computable_eq_lem_508 b)))

@[fun_prop] theorem computable_eq_lem_150 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (f : Computable c) (h : Computable t) (k : Computable L) :
    Computable fun x => matrixLinearDef_666 (ζ x) (g x) (r x) (l x) (c x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => convexMeasureDef_662 (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2 := by fun_prop
  have v : Computable fun y : α × ℕ => deriv_coeff_abs_mem_lem (ζ y.1) (coreArithmeticDef_1180 (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2) := by
    fun_prop
  exact LinearRecurrenceNatNs8.matrix_det_card_mem_lem_4 (LinearRecurrenceNatNs8.map (by fun_prop) (LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_590 u (k.comp .fst)) v (.const 0)))

@[fun_prop] theorem computable_eq_lem_1176 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) (k : Computable L) :
    Computable fun x => IsConvexMeasureLtPred (ζ x) (g x) (r x) (l x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => (List.range (l y.1)).map (matrix_linear_le_lem_12 (r y.1 ^ g y.1 * r y.1 ^ g y.1) y.2) :=
    LinearRecurrenceNatNs8.map (by fun_prop) (by fun_prop)
  have v : Computable fun y : α × ℕ =>
    matrixLinearDef_666 (ζ y.1) (g y.1) (r y.1) (l y.1) y.2 (mvpoly_poly_eq_lem_4 (g y.1) (L y.1)) (L y.1) := by fun_prop
  exact LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_le_lem_16 (computable_eq_lem_446 a k) h) (LinearRecurrenceNatNs8.map (by fun_prop) (u.pair v)) (.const [])

theorem computable_eq_lem_414 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) : Computable fun x => matrix_linear_eq_lem_2192 (ζ x) (g x) (r x) (l x) (t x) := by
  have u : Computable fun y : (α × ℕ) × ℕ => IsConvexMeasureLtPred (ζ y.1.1) (g y.1.1) (r y.1.1) (l y.1.1) (t y.1.1)
    (convexMeasureDef_662 (g y.1.1) (r y.1.1) (l y.1.1) y.1.2 (t y.1.1) y.2) := by fun_prop
  exact LinearRecurrenceNatNs8.computable_eq_lem_28 (by fun_prop) (LinearRecurrenceNatNs8.map (by fun_prop) u)

end

theorem core_arithmetic_eq_lem_18094 {β : Type} {n : ℕ} {f : Fin n → β} {h : ℕ → β} (e : ∀ i : Fin n, h i = f i) :
    (List.range n).map h = List.ofFn f :=
  List.ext_getElem (by simp) fun i a _ => by simpa using e ⟨i, by simpa using a⟩

theorem sum_eq_lem_40 {β : Type} [AddCommMonoid β] {n : ℕ} {f : Fin n → β} {h : ℕ → β}
    (e : ∀ i : Fin n, h i = f i) : ((List.range n).map h).sum = ∑ i, f i := by
  rw [core_arithmetic_eq_lem_18094 e, List.sum_ofFn]

variable {g r l t : ℕ}

def IsCoreArithmeticEqPred (g r l : ℕ) : Fin ((r ^ g * r ^ g) ^ l) ≃ (Fin l → MatrixLinearNs1568 (Fin g) r) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (primeDef_258 g r).symm)

theorem core_arithmetic_eq_lem_814 (c : Fin ((r ^ g * r ^ g) ^ l)) (j : Fin l) :
    matrix_linear_le_lem_12 (r ^ g * r ^ g) c j = primeDef_258 g r (IsCoreArithmeticEqPred g r l c j) ∧
      ∀ i : Fin g, matrix_eq_lem_2602 g r c j i = (IsCoreArithmeticEqPred g r l c j).1 i ∧ coreArithmeticDef_2492 g r c j i = (IsCoreArithmeticEqPred g r l c j).2 i := by
  refine ⟨by simp [IsCoreArithmeticEqPred, matrix_linear_le_lem_12], fun i => ⟨rfl, rfl⟩⟩

def coreArithmeticDef_570 (g t l : ℕ) (d : Fin (((2 * t + 1) ^ g) ^ l)) (j : Fin l) (i : Fin g) : ℤ := artin_galois_prop_of_ideal_lem_22 g t d j i

def artin_galois_eq_lem_2998 (g l : ℕ) (t : ℤ) : Finset (Fin l → Fin g → ℤ) :=
  Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g => Finset.Icc (-t) t

theorem inj_iff_lem_20 : Function.Injective (coreArithmeticDef_570 g t l) ∧ ∀ f, f ∈ artin_galois_eq_lem_2998 g l t ↔ ∃ d, coreArithmeticDef_570 g t l d = f := by
  let E : Fin (((2 * t + 1) ^ g) ^ l) ≃ (Fin l → Fin g → Fin (2 * t + 1)) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm)
  have e (d j i) : coreArithmeticDef_570 g t l d j i = (E d j i : ℤ) - t := rfl
  refine ⟨fun d d' h => E.injective (funext fun j => funext fun i => Fin.ext ?_), fun f => ⟨fun m => ?_, ?_⟩⟩
  · have := congrFun (congrFun h j) i
    rw [e, e] at this
    omega
  · simp only [artin_galois_eq_lem_2998, Fintype.mem_piFinset, Finset.mem_Icc] at m
    refine ⟨E.symm fun j i => ⟨(f j i + t).toNat, by have := m j i; omega⟩, funext fun j => funext fun i => ?_⟩
    rw [e, E.apply_symm_apply]
    have := m j i
    dsimp only
    omega
  · rintro ⟨d, rfl⟩
    simp only [artin_galois_eq_lem_2998, Fintype.mem_piFinset, Finset.mem_Icc, e]
    intro j i
    have := (E d j i).2
    omega

def artinGaloisDef_58 (M : Fin g → Fin g → ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (M i)

theorem inj_sum_eq_lem : Function.Injective (artinGaloisDef_58 (g := g)) := fun _ _ h =>
  funext fun i => List.ofFn_injective (congrFun (List.ofFn_injective h) i)

theorem sum_eq_lem_2356 (M : Fin g → Fin g → ℤ) : mvpoly_poly_eq_lem_4 g (artinGaloisDef_58 M) = (∑ i, M i i).toNat :=
  congrArg Int.toNat (sum_eq_lem_40 fun i => by simp [artinGaloisDef_58])

theorem convex_measure_eq_lem_770 (c : Fin ((r ^ g * r ^ g) ^ l)) (d : Fin (((2 * t + 1) ^ g) ^ l)) :
    convexMeasureDef_662 g r l c t d = artinGaloisDef_58 (matrixMatrixDef_4 (IsCoreArithmeticEqPred g r l c) (coreArithmeticDef_570 g t l d)) :=
  core_arithmetic_eq_lem_18094 fun i => core_arithmetic_eq_lem_18094 fun i' => sum_eq_lem_40 fun j => by
    rw [((core_arithmetic_eq_lem_814 c j).2 i).1, ((core_arithmetic_eq_lem_814 c j).2 i').1]
    rfl

variable {k : Type} [Field k] (e : AlgebraicNumbers →+* k) (ζ : AlgebraicNumbers)

theorem abs_eq_lem_1152 (z : ℤ) : e (deriv_coeff_abs_mem_lem ζ z) = e ζ ^ z := by
  rw [deriv_coeff_abs_mem_lem, map_mul, map_pow, map_pow, map_inv₀]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp

theorem matrix_linear_eq_lem_8380 (c : Fin ((r ^ g * r ^ g) ^ l)) {M : Fin g → Fin g → ℤ} (h : ∑ i, M i i = t) :
    e (matrixLinearDef_666 ζ g r l c t (artinGaloisDef_58 M)) = row (IsCoreArithmeticEqPred g r l c) (e ζ) M := by
  rw [row, h, Finset.sum_filter, matrixLinearDef_666, sum_eq_lem_40 (f := fun d => _) fun _ => rfl, map_sum]
  refine Finset.sum_bij (fun d _ => coreArithmeticDef_570 g t l d) (fun d _ => (inj_iff_lem_20.2 _).2 ⟨d, rfl⟩)
    (fun _ _ _ _ h => inj_iff_lem_20.1 h) (fun f m => ((inj_iff_lem_20.2 f).1 m).imp fun d h => ⟨Finset.mem_univ _, h⟩)
    fun d _ => ?_
  rw [convex_measure_eq_lem_770, apply_ite e, map_zero, abs_eq_lem_1152]
  refine if_congr inj_sum_eq_lem.eq_iff (congrArg (e ζ ^ ·) ?_) rfl
  exact sum_eq_lem_40 fun j => sum_eq_lem_40 fun i => by
    rw [((core_arithmetic_eq_lem_814 c j).2 i).1, ((core_arithmetic_eq_lem_814 c j).2 i).2]
    rfl

theorem sum_iff_lem_14 (N : ℕ) (x : List ℕ → k) {M : Fin g → Fin g → ℤ} (h : 0 ≤ ∑ i, M i i) :
    ((IsConvexMeasureLtPred ζ g r l N (artinGaloisDef_58 M)).map fun t => x t.1 * e t.2).sum = 0 ↔ ((∑ i, M i i).toNat ≤ N →
      ∑ m : Fin l → MatrixLinearNs1568 (Fin g) r, x (List.ofFn fun j => primeDef_258 g r (m j)) * row m (e ζ) M = 0) := by
  rw [IsConvexMeasureLtPred, sum_eq_lem_2356]
  split_ifs with c
  · rw [List.map_map, ← (IsCoreArithmeticEqPred g r l).sum_comp, imp_iff_right c]
    refine Eq.congr_left (sum_eq_lem_40 fun c => ?_)
    rw [← matrix_linear_eq_lem_8380 e ζ c (Int.toNat_of_nonneg h).symm, ← core_arithmetic_eq_lem_18094 fun j => (core_arithmetic_eq_lem_814 c j).1]
    rfl
  · simp [c]

theorem computable_sum_exists_lem (m : Fin l → MatrixLinearNs1568 (Fin g) r) (f : Fin l → Fin g → ℤ) : 0 ≤ ∑ i, matrixMatrixDef_4 m f i i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end CoreArithmeticAttributeNs

open CoreArithmeticAttributeNs in
theorem core_arithmetic_eq_zero_of_computable_sum_lem [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] :
    ∃ A : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × AlgebraicNumbers)), Computable A ∧
      ∀ (ζ : AlgebraicNumbers) (g r l N : ℕ) (k : Type) [Field k] (e : AlgebraicNumbers →+* k) (x : List ℕ → k),
        (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → MatrixLinearNs1568 (Fin g) r, x (List.ofFn fun j => primeDef_258 g r (m j)) * row m (e ζ) M = 0 := by
  refine ⟨fun p => matrix_linear_eq_lem_2192 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2, computable_eq_lem_414 (LinearRecurrenceNatNs8.computable_eq_lem_10 .fst) (LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNatNs8.snd .fst))
    (LinearRecurrenceNatNs8.snd (LinearRecurrenceNatNs8.snd .fst)) (LinearRecurrenceNatNs8.computable_eq_lem_10 .snd) (LinearRecurrenceNatNs8.snd .snd), fun ζ g r l N k _ e x => ?_⟩
  simp only [matrix_linear_eq_lem_2192, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨fun h M b => ?_, ?_⟩
  · by_contra n
    obtain ⟨m, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨f, u, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul n')
    obtain ⟨u, rfl⟩ := Finset.mem_filter.1 u
    obtain ⟨c, rfl⟩ := (IsCoreArithmeticEqPred g r l).surjective m
    obtain ⟨d, rfl⟩ := ((inj_iff_lem_20 (t := N)).2 f).1 (by
      simp only [artin_galois_eq_lem_2998, Fintype.mem_piFinset, Finset.mem_Icc] at u ⊢
      intro j i
      have := u j i
      omega)
    exact n ((sum_iff_lem_14 e ζ N x (computable_sum_exists_lem _ _)).1 (h _ ⟨c, c.2, d, d.2, by rw [convex_measure_eq_lem_770]⟩) b)
  · rintro h _ ⟨c, a, d, b, rfl⟩
    rw [convex_measure_eq_lem_770 ⟨c, a⟩ ⟨d, b⟩]
    exact (sum_iff_lem_14 e ζ N x (computable_sum_exists_lem _ _)).2 (h _)

end CoreArithmeticNs1650.K

end
