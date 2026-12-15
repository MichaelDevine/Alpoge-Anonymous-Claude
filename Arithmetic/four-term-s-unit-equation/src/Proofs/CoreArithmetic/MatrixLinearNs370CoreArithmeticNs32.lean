module

public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def CoreArithmeticNs32 (M : ConvexMeasureNs826.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ (CoreArithmeticNs32 M) where
  smul g w i := (w i).matrixLinearDef_58 g.1
  one_smul w := funext fun i => Sub.matrix_linear_eq_lem_11784 (w i)
  mul_smul g g' w := funext fun i => Sub.matrix_linear_eq_lem_2128 g.1 g'.1 (w i)

theorem CoreArithmeticNs32.card_eq_lem (g : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (w : CoreArithmeticNs32 M) (i : ℤ) : (g • w) i = (w i).matrixLinearDef_58 g.1 := rfl

theorem CoreArithmeticNs32.matrix_iff_lem {g : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} {w : CoreArithmeticNs32 M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => (h i).core_arithmetic_eq_lem_284

namespace CoreArithmeticNs506
variable (G : CoreArithmeticNs506 M)

def w₀ : CoreArithmeticNs32 M := G.suppSumProdDef
def coreArithmeticDef_1398 : CoreArithmeticNs32 M := fun i => G.core_arithmetic_le_lem_36 (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ where
  val := G.polynomial_rings_eq_lem_74 fun i => (t : K) ^ c i
  inv := G.polynomial_rings_eq_lem_74 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.convex_measure_eq_lem_974, ← G.convex_measure_eq_lem_1564]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.convex_measure_eq_lem_974, ← G.convex_measure_eq_lem_1564]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem convex_measure_eq_lem_6262 (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.polynomial_rings_eq_lem_74 fun i => (t : K) ^ c i := rfl

theorem core_arithmetic_eq_lem_24606 (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, convex_measure_eq_lem_6262, convex_measure_eq_lem_6262, convex_measure_eq_lem_6262, ← G.convex_measure_eq_lem_974]
  congr 1
  funext i
  simp [mul_zpow]

theorem core_arithmetic_eq_lem_12452 (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, convex_measure_eq_lem_6262, convex_measure_eq_lem_6262, convex_measure_eq_lem_6262, ← G.convex_measure_eq_lem_974]
  congr 1
  funext i
  simp [zpow_add₀]

theorem core_arithmetic_eq_lem_23572 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ := CoreArithmeticNs32.matrix_iff_lem fun _ => G.core_arithmetic_eq_lem_21102 _ _

theorem core_arithmetic_eq_lem_16808 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.coreArithmeticDef_1398 = G.coreArithmeticDef_1398 := CoreArithmeticNs32.matrix_iff_lem fun _ => G.core_arithmetic_eq_lem_21102 _ _

variable {G} {n : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ}

theorem core_arithmetic_eq_lem_21298 (h₀ : n • G.w₀ = G.coreArithmeticDef_1398) (h₁ : n • G.coreArithmeticDef_1398 = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.core_arithmetic_eq_of_inj_lem_14 (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.core_arithmetic_iff_lem_492 (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.core_arithmetic_iff_lem_492 (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem core_arithmetic_eq_lem_15846 (h₀ : n • G.w₀ = G.coreArithmeticDef_1398) (h₁ : n • G.coreArithmeticDef_1398 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.convex_measure_eq_lem_644 fun b => ?_)
  simp only [Units.val_mul, convex_measure_eq_lem_6262, mul_assoc, G.convex_measure_eq_lem_7614, mul_smul_comm, core_arithmetic_eq_lem_21298 h₀ h₁]
  rw [← mul_assoc, G.convex_measure_eq_lem_7614, smul_mul_assoc]
  simp
end CoreArithmeticNs506

namespace CoreArithmeticNs3906
variable (S : CoreArithmeticNs3906 M)

def sumDef_606 (α : K) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ := S.combinatorics_graph_prop_lem_512.tensor_liouville_prop_lem_2 α
def polynomial_rings_eq_lem_2610 (β : K) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ := S.combinatorics_graph_prop_lem_416.tensor_liouville_prop_lem_2 β

theorem core_arithmetic_eq_lem_24240 (α β : K) : S.sumDef_606 (α + β) = S.sumDef_606 α * S.sumDef_606 β := S.combinatorics_graph_prop_lem_512.combinatorics_graph_eq_lem_2092 α β
theorem core_arithmetic_eq_lem_3706 (α β : K) : S.polynomial_rings_eq_lem_2610 (α + β) = S.polynomial_rings_eq_lem_2610 α * S.polynomial_rings_eq_lem_2610 β := S.combinatorics_graph_prop_lem_416.combinatorics_graph_eq_lem_2092 α β

theorem core_arithmetic_eq_lem_13580 (α : K) (t : Kˣ) : S.sumDef_606 (α * t) = (S.toCoreArithmeticNs506.tor id t)⁻¹ * S.sumDef_606 α * S.toCoreArithmeticNs506.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.combinatorics_graph_prop_lem_512.combinatorics_graph_eq_lem_2974 (fun i l => by simp [zpow_add₀]) α)

theorem core_arithmetic_eq_lem_4526 (β : K) (t : Kˣ) : S.polynomial_rings_eq_lem_2610 (β * (t : K)⁻¹) = (S.toCoreArithmeticNs506.tor id t)⁻¹ * S.polynomial_rings_eq_lem_2610 β * S.toCoreArithmeticNs506.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.combinatorics_graph_prop_lem_416.combinatorics_graph_eq_lem_2974 (fun i l => by simp [zpow_add₀]) β)

theorem abs_eq_lem_1438 (β : K) : S.toCoreArithmeticNs506.CoreArithmeticNs466 (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.combinatorics_graph_prop_lem_416.prod_eq_lem_8, S.idem]
  · rw [S.prop_fld_738 β a b hlt, S.matrix_linear_eq_zero_lem_1342 a b hlt.ne]

theorem core_arithmetic_eq_lem_2570 (α : K) : S.sumDef_606 α • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.toCoreArithmeticNs506.coreArithmeticDef_1398 :=
  CoreArithmeticNs32.matrix_iff_lem fun _ => S.toCoreArithmeticNs506.core_arithmetic_iff_lem_108.2 fun a ha b hb => S.complex_analytic_eventually_lem_36 α a b (hb.trans_le ha)

theorem core_arithmetic_ne_zero_lem_760 (β : K) : S.polynomial_rings_eq_lem_2610 β • S.toCoreArithmeticNs506.w₀ = S.toCoreArithmeticNs506.w₀ := CoreArithmeticNs32.matrix_iff_lem (S.abs_eq_lem_1438 β).artin_galois_exists_of_submodule_lem

theorem core_arithmetic_eq_lem_4554 {s : K} (hs : s ≠ 0) : S.sumDef_606 s • S.toCoreArithmeticNs506.w₀ = S.polynomial_rings_eq_lem_2610 s⁻¹ • S.toCoreArithmeticNs506.coreArithmeticDef_1398 := by
  have join : S.sumDef_606 1 • S.toCoreArithmeticNs506.w₀ = S.polynomial_rings_eq_lem_2610 1 • S.toCoreArithmeticNs506.coreArithmeticDef_1398 := funext S.join
  have hu := S.core_arithmetic_eq_lem_13580 1 (Units.mk0 s hs)
  have core_arithmetic_eq_lem_15176 := S.core_arithmetic_eq_lem_4526 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu core_arithmetic_eq_lem_15176
  rw [hu, core_arithmetic_eq_lem_15176, mul_smul, mul_smul, mul_smul, mul_smul, CoreArithmeticNs506.core_arithmetic_eq_lem_23572, CoreArithmeticNs506.core_arithmetic_eq_lem_16808, join]

theorem core_arithmetic_eq_lem_1778 {s : K} (hs : s ≠ 0) : S.polynomial_rings_eq_lem_2610 s • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.sumDef_606 s⁻¹ • S.toCoreArithmeticNs506.w₀ := by
  rw [S.core_arithmetic_eq_lem_4554 (inv_ne_zero hs), inv_inv]

theorem core_arithmetic_eq_lem_1668 (α β : K) (w : CoreArithmeticNs32 M) : S.sumDef_606 α • S.sumDef_606 β • w = S.sumDef_606 (α + β) • w := by rw [core_arithmetic_eq_lem_24240, mul_smul]

theorem core_arithmetic_eq_lem_15840 (α β : K) (w : CoreArithmeticNs32 M) : S.polynomial_rings_eq_lem_2610 α • S.polynomial_rings_eq_lem_2610 β • w = S.polynomial_rings_eq_lem_2610 (α + β) • w := by rw [core_arithmetic_eq_lem_3706, mul_smul]

theorem core_arithmetic_eq_lem_19538 (w : CoreArithmeticNs32 M) : S.sumDef_606 0 • w = w := by rw [sumDef_606, S.combinatorics_graph_prop_lem_512.combinatorics_graph_eq_lem_5016, one_smul]

theorem core_arithmetic_eq_lem_8552 (w : CoreArithmeticNs32 M) : S.polynomial_rings_eq_lem_2610 0 • w = w := by rw [polynomial_rings_eq_lem_2610, S.combinatorics_graph_prop_lem_416.combinatorics_graph_eq_lem_5016, one_smul]

theorem core_arithmetic_ne_zero_lem_270 (t : K) (w : CoreArithmeticNs32 M) : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t • w = S.sumDef_606 t • S.polynomial_rings_eq_lem_2610 (-t⁻¹) • S.sumDef_606 t • w := by
  rw [convexMeasureDef_324, mul_smul, mul_smul]

theorem core_arithmetic_ne_zero_lem_620 {t : K} (ht : t ≠ 0) : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t • S.toCoreArithmeticNs506.w₀ = S.toCoreArithmeticNs506.coreArithmeticDef_1398 := by
  rw [core_arithmetic_ne_zero_lem_270, S.core_arithmetic_eq_lem_4554 ht, core_arithmetic_eq_lem_15840, neg_add_cancel, core_arithmetic_eq_lem_8552, core_arithmetic_eq_lem_2570]

theorem core_arithmetic_ne_zero_lem_782 {t : K} (ht : t ≠ 0) : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.toCoreArithmeticNs506.w₀ := by
  rw [core_arithmetic_ne_zero_lem_270, core_arithmetic_eq_lem_2570, S.core_arithmetic_eq_lem_1778 (neg_ne_zero.2 (inv_ne_zero ht)), core_arithmetic_eq_lem_1668, inv_neg, inv_inv,
    add_neg_cancel, core_arithmetic_eq_lem_19538]

theorem core_arithmetic_eq_lem_6550 {t : K} (ht : t ≠ 0) (a : K) :
    convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t • S.sumDef_606 a • S.toCoreArithmeticNs506.w₀ = S.polynomial_rings_eq_lem_2610 (-a / t ^ 2) • S.toCoreArithmeticNs506.coreArithmeticDef_1398 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [core_arithmetic_eq_lem_19538, S.core_arithmetic_ne_zero_lem_620 ht, neg_zero, zero_div, core_arithmetic_eq_lem_8552]
  rw [core_arithmetic_ne_zero_lem_270, core_arithmetic_eq_lem_1668]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, core_arithmetic_eq_lem_19538, core_arithmetic_ne_zero_lem_760, S.core_arithmetic_eq_lem_4554 ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.core_arithmetic_eq_lem_4554 h₀, core_arithmetic_eq_lem_15840, e, S.core_arithmetic_eq_lem_1778 (by           simp [*]), core_arithmetic_eq_lem_1668, S.core_arithmetic_eq_lem_1778 (by simp [*])]
    congr 2
    field_simp
    ring

theorem convex_measure_prop_lem_1498 (t : Kˣ) :
    convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t * (convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 1)⁻¹ = S.toCoreArithmeticNs506.tor (fun i => -2 * i - 1) t := by
  have conj : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t = (S.toCoreArithmeticNs506.tor id t)⁻¹ * convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 1 * S.toCoreArithmeticNs506.tor id t := by
    have hu := S.core_arithmetic_eq_lem_13580 1 t
    have core_arithmetic_eq_lem_15176 := S.core_arithmetic_eq_lem_4526 (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at core_arithmetic_eq_lem_15176
    rw [convexMeasureDef_324, convexMeasureDef_324, hu, core_arithmetic_eq_lem_15176, inv_one]
    group
  rw [conj, mul_assoc _ (convexMeasureDef_324 _ _ _), CoreArithmeticNs506.core_arithmetic_eq_lem_15846 (S.core_arithmetic_ne_zero_lem_620 one_ne_zero) (S.core_arithmetic_ne_zero_lem_782 one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← CoreArithmeticNs506.core_arithmetic_eq_lem_12452]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem core_arithmetic_prop_lem_1138 {n : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (h₀ : n • S.toCoreArithmeticNs506.w₀ = S.toCoreArithmeticNs506.coreArithmeticDef_1398) (h₁ : n • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.toCoreArithmeticNs506.w₀)
    (a : K) : S.toCoreArithmeticNs506.CoreArithmeticNs466 (n * S.sumDef_606 a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [CoreArithmeticNs506.core_arithmetic_eq_lem_21298 h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have core_arithmetic_eq_lem_17920 : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.combinatorics_graph_prop_lem_512.prod_eq_lem_8, S.idem]
    · rw [S.complex_analytic_eventually_lem_36 a _ _ (by omega), S.matrix_linear_eq_zero_lem_1342 _ _ (by omega)]
  calc S.π i * (n * S.sumDef_606 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [core_arithmetic_eq_lem_17920, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem core_arithmetic_eq_lem_24920 {t : K} (ht : t ≠ 0) (a : K) :
    convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t * S.sumDef_606 a = S.polynomial_rings_eq_lem_2610 (-a / t ^ 2) * convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t := by
  set n := convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t
  have h₀ : n • S.toCoreArithmeticNs506.w₀ = S.toCoreArithmeticNs506.coreArithmeticDef_1398 := S.core_arithmetic_ne_zero_lem_620 ht
  have fix : ((S.polynomial_rings_eq_lem_2610 (-a / t ^ 2))⁻¹ * (n * S.sumDef_606 a * n⁻¹)) • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.toCoreArithmeticNs506.coreArithmeticDef_1398 := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.core_arithmetic_eq_lem_6550 ht, inv_smul_smul]
  have one : (S.polynomial_rings_eq_lem_2610 (-a / t ^ 2))⁻¹ * (n * S.sumDef_606 a * n⁻¹) = 1 := by
    refine Units.ext (CoreArithmeticNs506.CoreArithmeticNs466.schemes_curves_eq_of_matrix_lem ((S.abs_eq_lem_1438 _).mul (S.core_arithmetic_prop_lem_1138 h₀ (S.core_arithmetic_ne_zero_lem_782 ht) a)) fun i => ?_)
    simpa only [Stab, CoreArithmeticNs32.card_eq_lem, CoreArithmeticNs506.coreArithmeticDef_1398, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem core_arithmetic_eq_lem_13454 {t : K} (ht : t ≠ 0) (b : K) :
    convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t * S.polynomial_rings_eq_lem_2610 b = S.sumDef_606 (-(t ^ 2 * b)) * convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t := by
  have inv : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 (-t) = (convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t)⁻¹ := by
    simp only [convexMeasureDef_324, sumDef_606, polynomial_rings_eq_lem_2610, inv_neg, CombinatoricsGraphNs576.combinatorics_graph_eq_lem_2856]
    group
  have h := S.core_arithmetic_eq_lem_24920 (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem core_arithmetic_exists_of_abs_lem : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ, (∀ α, ρ (detDef_2 α) = S.sumDef_606 α) ∧
    (∀ β, ρ (detDef_8 β) = S.polynomial_rings_eq_lem_2610 β) ∧ ∀ t : Kˣ, ρ (detDef_24 t) = S.toCoreArithmeticNs506.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, core_arithmetic_eq_lem_15176⟩ := convex_measure_prop_lem_1228 S.sumDef_606 S.polynomial_rings_eq_lem_2610 S.core_arithmetic_eq_lem_24240 S.core_arithmetic_eq_lem_3706 (fun _ => S.core_arithmetic_eq_lem_24920) (fun _ => S.core_arithmetic_eq_lem_13454)
    fun s hs t ht => by
      have h := S.toCoreArithmeticNs506.core_arithmetic_eq_lem_24606 (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.convex_measure_prop_lem_1498, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, core_arithmetic_eq_lem_15176, fun t => ?_⟩
  rw [← S.convex_measure_prop_lem_1498, ← MatrixLinearNs370.convex_measure_prop_lem_1498]
  simp only [convexMeasureDef_324, map_mul, map_inv, hu, core_arithmetic_eq_lem_15176]
end CoreArithmeticNs3906
end PlacedTensorLiouville.MatrixLinearNs370
