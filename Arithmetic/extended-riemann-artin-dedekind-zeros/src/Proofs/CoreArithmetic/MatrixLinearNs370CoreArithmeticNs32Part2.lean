module
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphEqPart3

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
  funext fun i => Stab.core_arithmetic_eq_lem_284 (h i)

namespace CoreArithmeticNs506
variable (G : CoreArithmeticNs506 M)

def w₀ : CoreArithmeticNs32 M := G.suppSumProdDef
def coreArithmeticDef_1398 : CoreArithmeticNs32 M := fun i => G.core_arithmetic_le_lem_36 (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ where
  val := G.polynomial_rings_eq_lem_74 fun i => (t : K) ^ c i
  inv := G.polynomial_rings_eq_lem_74 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.convex_measure_eq_lem_974, ← G.convex_measure_eq_lem_1564]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]
  inv_val := by
    rw [← G.convex_measure_eq_lem_974, ← G.convex_measure_eq_lem_1564]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]

theorem convex_measure_eq_lem_6262 (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.polynomial_rings_eq_lem_74 fun i => (t : K) ^ c i := rfl

theorem core_arithmetic_eq_lem_24606 (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [convex_measure_eq_lem_6262, ← convex_measure_eq_lem_974, mul_zpow, Pi.mul_def]

theorem core_arithmetic_eq_lem_12452 (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [convex_measure_eq_lem_6262, ← convex_measure_eq_lem_974, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem core_arithmetic_eq_lem_23572 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  CoreArithmeticNs32.matrix_iff_lem fun i => by
    show Stab (G.polynomial_rings_eq_lem_74 _) (G.suppSumProdDef i)
    rw [G.core_arithmetic_eq_lem_7352]
    exact G.core_arithmetic_eq_lem_21102 _ _

theorem core_arithmetic_eq_lem_16808 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.coreArithmeticDef_1398 = G.coreArithmeticDef_1398 :=
  CoreArithmeticNs32.matrix_iff_lem fun i => by
    show Stab (G.polynomial_rings_eq_lem_74 _) (G.core_arithmetic_le_lem_36 (-i))
    rw [G.core_arithmetic_mem_lem_176]
    exact G.core_arithmetic_eq_lem_21102 _ _

variable {G} {n : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ}

theorem core_arithmetic_eq_lem_21298 (h₀ : n • G.w₀ = G.coreArithmeticDef_1398) (h₁ : n • G.coreArithmeticDef_1398 = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.core_arithmetic_eq_of_inj_lem_14 (σ := fun b => -b - 1) (fun a c hac => ?_) (fun x y h => by simp only at h; omega) b
  have e₀ : (G.abelianHeightsDef_4 (Set.Ici c)).matrixLinearDef_58 n.1 ≤ G.abelianHeightsDef_4 (Set.Iio (-c)) := by
    rw [← G.core_arithmetic_eq_lem_7352, ← G.core_arithmetic_mem_lem_176]; exact (congrFun h₀ c).le
  have e₁ : (G.abelianHeightsDef_4 (Set.Iio (c + 1))).matrixLinearDef_58 n.1 ≤ G.abelianHeightsDef_4 (Set.Ici (-c - 1)) := by
    rw [← G.core_arithmetic_eq_lem_7352, ← G.core_arithmetic_mem_lem_176, show c + 1 = -(-c - 1) by ring]; exact (congrFun h₁ (-c - 1)).le
  rcases lt_or_ge a (-c) with h | h
  · exact G.core_arithmetic_iff_lem_492.1 e₁ a (by simp only [Set.mem_Ici, not_le]; omega) c (by simp)
  · exact G.core_arithmetic_iff_lem_492.1 e₀ a (by simp only [Set.mem_Iio, not_lt]; omega) c (by simp)

theorem core_arithmetic_eq_lem_15846 (h₀ : n • G.w₀ = G.coreArithmeticDef_1398) (h₁ : n • G.coreArithmeticDef_1398 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.convex_measure_eq_lem_644 fun j => ?_)
  simp only [Units.val_mul, convex_measure_eq_lem_6262, mul_assoc, convex_measure_eq_lem_7614, mul_smul_comm, core_arithmetic_eq_lem_21298 h₀ h₁]
  rw [← mul_assoc, convex_measure_eq_lem_7614, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end CoreArithmeticNs506

namespace CoreArithmeticNs3906
variable (S : CoreArithmeticNs3906 M)

def sumDef_606 (α : K) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ := S.combinatorics_graph_prop_lem_512.tensor_liouville_prop_lem_2 α
def polynomial_rings_eq_lem_2610 (β : K) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ := S.combinatorics_graph_prop_lem_416.tensor_liouville_prop_lem_2 β

theorem core_arithmetic_eq_lem_24240 (α β : K) : S.sumDef_606 (α + β) = S.sumDef_606 α * S.sumDef_606 β := S.combinatorics_graph_prop_lem_512.combinatorics_graph_eq_lem_2092 α β
theorem core_arithmetic_eq_lem_3706 (α β : K) : S.polynomial_rings_eq_lem_2610 (α + β) = S.polynomial_rings_eq_lem_2610 α * S.polynomial_rings_eq_lem_2610 β := S.combinatorics_graph_prop_lem_416.combinatorics_graph_eq_lem_2092 α β

theorem core_arithmetic_eq_lem_13580 (α : K) (t : Kˣ) : S.sumDef_606 (α * t) = (S.toCoreArithmeticNs506.tor id t)⁻¹ * S.sumDef_606 α * S.toCoreArithmeticNs506.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.combinatorics_graph_prop_lem_512.combinatorics_graph_eq_lem_2974 (fun i l => by simp [zpow_add₀ t.ne_zero]) α)

theorem core_arithmetic_eq_lem_4526 (β : K) (t : Kˣ) : S.polynomial_rings_eq_lem_2610 (β * (t : K)⁻¹) = (S.toCoreArithmeticNs506.tor id t)⁻¹ * S.polynomial_rings_eq_lem_2610 β * S.toCoreArithmeticNs506.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.combinatorics_graph_prop_lem_416.combinatorics_graph_eq_lem_2974 (fun i l => by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem abs_eq_lem_1438 (β : K) : S.toCoreArithmeticNs506.CoreArithmeticNs466 (S.v β) := fun a b hab => by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.prop_fld_738 β a b h, S.matrix_linear_eq_zero_lem_1342 a b h.ne]
  · rw [S.combinatorics_graph_prop_lem_416.prod_eq_lem_8, S.idem]

theorem core_arithmetic_eq_lem_2570 (α : K) : S.sumDef_606 α • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.toCoreArithmeticNs506.coreArithmeticDef_1398 :=
  CoreArithmeticNs32.matrix_iff_lem fun i => by
    show (S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-i)).matrixLinearDef_58 (S.u α) ≤ S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-i)
    rw [S.toCoreArithmeticNs506.core_arithmetic_mem_lem_176, S.toCoreArithmeticNs506.core_arithmetic_iff_lem_492]
    exact fun a ha b hb => S.complex_analytic_eventually_lem_36 α a b (by simp only [Set.mem_Iio, not_lt] at ha hb; omega)

theorem core_arithmetic_ne_zero_lem_760 (β : K) : S.polynomial_rings_eq_lem_2610 β • S.toCoreArithmeticNs506.w₀ = S.toCoreArithmeticNs506.w₀ :=
  CoreArithmeticNs32.matrix_iff_lem fun i => by
    show (S.toCoreArithmeticNs506.suppSumProdDef i).matrixLinearDef_58 (S.v β) ≤ S.toCoreArithmeticNs506.suppSumProdDef i
    rw [S.toCoreArithmeticNs506.core_arithmetic_eq_lem_7352, S.toCoreArithmeticNs506.core_arithmetic_iff_lem_492]
    exact fun a ha b hb => S.prop_fld_738 β a b (by simp only [Set.mem_Ici, not_le] at ha hb; omega)

theorem core_arithmetic_eq_lem_4554 {s : K} (hs : s ≠ 0) : S.sumDef_606 s • S.toCoreArithmeticNs506.w₀ = S.polynomial_rings_eq_lem_2610 s⁻¹ • S.toCoreArithmeticNs506.coreArithmeticDef_1398 := by
  have hu := S.core_arithmetic_eq_lem_13580 1 (Units.mk0 s hs)
  have core_arithmetic_eq_lem_15176 := S.core_arithmetic_eq_lem_4526 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu core_arithmetic_eq_lem_15176
  simp only [hu, core_arithmetic_eq_lem_15176, mul_smul, CoreArithmeticNs506.core_arithmetic_eq_lem_23572, CoreArithmeticNs506.core_arithmetic_eq_lem_16808]
  rw [show S.sumDef_606 1 • S.toCoreArithmeticNs506.w₀ = S.polynomial_rings_eq_lem_2610 1 • S.toCoreArithmeticNs506.coreArithmeticDef_1398 from funext S.join]

theorem core_arithmetic_eq_lem_1778 {s : K} (hs : s ≠ 0) : S.polynomial_rings_eq_lem_2610 s • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.sumDef_606 s⁻¹ • S.toCoreArithmeticNs506.w₀ := by
  rw [S.core_arithmetic_eq_lem_4554 (inv_ne_zero hs), inv_inv]

theorem core_arithmetic_eq_lem_1668 (α β : K) (w : CoreArithmeticNs32 M) : S.sumDef_606 α • S.sumDef_606 β • w = S.sumDef_606 (α + β) • w := by
  rw [← mul_smul, ← S.core_arithmetic_eq_lem_24240]

theorem core_arithmetic_eq_lem_15840 (α β : K) (w : CoreArithmeticNs32 M) : S.polynomial_rings_eq_lem_2610 α • S.polynomial_rings_eq_lem_2610 β • w = S.polynomial_rings_eq_lem_2610 (α + β) • w := by
  rw [← mul_smul, ← S.core_arithmetic_eq_lem_3706]

theorem core_arithmetic_eq_lem_19538 (w : CoreArithmeticNs32 M) : S.sumDef_606 0 • w = w := by
  rw [show S.sumDef_606 0 = 1 from S.combinatorics_graph_prop_lem_512.combinatorics_graph_eq_lem_5016, one_smul]

theorem core_arithmetic_eq_lem_8552 (w : CoreArithmeticNs32 M) : S.polynomial_rings_eq_lem_2610 0 • w = w := by
  rw [show S.polynomial_rings_eq_lem_2610 0 = 1 from S.combinatorics_graph_prop_lem_416.combinatorics_graph_eq_lem_5016, one_smul]

theorem core_arithmetic_ne_zero_lem_270 (t : K) (w : CoreArithmeticNs32 M) : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t • w = S.sumDef_606 t • S.polynomial_rings_eq_lem_2610 (-t⁻¹) • S.sumDef_606 t • w := by
  rw [convexMeasureDef_324, mul_smul, mul_smul]

theorem core_arithmetic_ne_zero_lem_620 {t : K} (ht : t ≠ 0) : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t • S.toCoreArithmeticNs506.w₀ = S.toCoreArithmeticNs506.coreArithmeticDef_1398 := by
  rw [S.core_arithmetic_ne_zero_lem_270, S.core_arithmetic_eq_lem_4554 ht, S.core_arithmetic_eq_lem_15840, neg_add_cancel, S.core_arithmetic_eq_lem_8552, S.core_arithmetic_eq_lem_2570]

theorem core_arithmetic_ne_zero_lem_782 {t : K} (ht : t ≠ 0) : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.toCoreArithmeticNs506.w₀ := by
  rw [S.core_arithmetic_ne_zero_lem_270, S.core_arithmetic_eq_lem_2570, S.core_arithmetic_eq_lem_1778 (neg_ne_zero.2 (inv_ne_zero ht)), inv_neg, inv_inv,
    S.core_arithmetic_eq_lem_1668, add_neg_cancel, S.core_arithmetic_eq_lem_19538]

theorem core_arithmetic_eq_lem_6550 {t : K} (ht : t ≠ 0) (a : K) :
    convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t • S.sumDef_606 a • S.toCoreArithmeticNs506.w₀ = S.polynomial_rings_eq_lem_2610 (-a / t ^ 2) • S.toCoreArithmeticNs506.coreArithmeticDef_1398 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.core_arithmetic_eq_lem_19538, S.core_arithmetic_ne_zero_lem_620 ht, neg_zero, zero_div, S.core_arithmetic_eq_lem_8552]
  rw [S.core_arithmetic_ne_zero_lem_270, S.core_arithmetic_eq_lem_1668]
  rcases eq_or_ne (t + a) 0 with h | h
  · rw [h, S.core_arithmetic_eq_lem_19538, S.core_arithmetic_ne_zero_lem_760, S.core_arithmetic_eq_lem_4554 ht, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hc : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
  have hx : t + (-a / (t * (t + a)))⁻¹ = (-a / t ^ 2)⁻¹ := by field_simp; ring
  rw [S.core_arithmetic_eq_lem_4554 h, S.core_arithmetic_eq_lem_15840, hc, S.core_arithmetic_eq_lem_1778 (by simp [*]), S.core_arithmetic_eq_lem_1668, hx,
    S.core_arithmetic_eq_lem_4554 (by simp [*]), inv_inv]

theorem convex_measure_prop_lem_1498 (t : Kˣ) :
    convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t * (convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 1)⁻¹ = S.toCoreArithmeticNs506.tor (fun i => -2 * i - 1) t := by
  have hu := S.core_arithmetic_eq_lem_13580 1 t
  have core_arithmetic_eq_lem_15176 := S.core_arithmetic_eq_lem_4526 (-1) t
  simp only [one_mul, neg_one_mul] at hu core_arithmetic_eq_lem_15176
  have hs := CoreArithmeticNs506.core_arithmetic_eq_lem_15846 (S.core_arithmetic_ne_zero_lem_620 one_ne_zero) (S.core_arithmetic_ne_zero_lem_782 one_ne_zero) id t
  calc _ = (S.toCoreArithmeticNs506.tor id t)⁻¹ * (convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 1 * S.toCoreArithmeticNs506.tor id t) * (convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 1)⁻¹ := by
        simp only [convexMeasureDef_324, inv_one, hu, core_arithmetic_eq_lem_15176]
        group
    _ = _ := by
        rw [hs, ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← CoreArithmeticNs506.core_arithmetic_eq_lem_12452]
        congr 1
        funext i
        simp only [id, Pi.add_apply]
        ring

theorem core_arithmetic_prop_lem_1138 {n : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (h₀ : n • S.toCoreArithmeticNs506.w₀ = S.toCoreArithmeticNs506.coreArithmeticDef_1398) (h₁ : n • S.toCoreArithmeticNs506.coreArithmeticDef_1398 = S.toCoreArithmeticNs506.w₀)
    (a : K) : S.toCoreArithmeticNs506.CoreArithmeticNs466 (n * S.sumDef_606 a * n⁻¹).1 := fun i j hij => by
  have hl : S.π i * n.1 = n.1 * S.π (-i - 1) := by rw [CoreArithmeticNs506.core_arithmetic_eq_lem_21298 h₀ h₁, show -(-i - 1) - 1 = i by ring]
  have hr := CoreArithmeticNs506.core_arithmetic_eq_lem_21298 (inv_smul_eq_iff.2 h₁.symm) (inv_smul_eq_iff.2 h₀.symm) j
  have e : S.π i * (n * S.sumDef_606 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
    show S.π i * (n.1 * S.u a * (n⁻¹).1) * S.π j = _
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  rcases hij.lt_or_eq with h | rfl
  · rw [e, S.complex_analytic_eventually_lem_36 a _ _ (by omega), mul_zero, zero_mul, S.matrix_linear_eq_zero_lem_1342 i j h.ne]
  · rw [e, S.combinatorics_graph_prop_lem_512.prod_eq_lem_8, ← hl, mul_assoc, Units.mul_inv, mul_one, S.idem]

theorem core_arithmetic_eq_lem_24920 {t : K} (ht : t ≠ 0) (a : K) :
    convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t * S.sumDef_606 a = S.polynomial_rings_eq_lem_2610 (-a / t ^ 2) * convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t := by
  have h₀ := S.core_arithmetic_ne_zero_lem_620 ht
  have fix : ((S.polynomial_rings_eq_lem_2610 (-a / t ^ 2))⁻¹ * (convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t * S.sumDef_606 a * (convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t)⁻¹)) • S.toCoreArithmeticNs506.coreArithmeticDef_1398 =
      S.toCoreArithmeticNs506.coreArithmeticDef_1398 := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.core_arithmetic_eq_lem_6550 ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| CoreArithmeticNs506.CoreArithmeticNs466.schemes_curves_eq_of_matrix_lem ((S.abs_eq_lem_1438 (-(-a / t ^ 2))).mul (S.core_arithmetic_prop_lem_1138 h₀ (S.core_arithmetic_ne_zero_lem_782 ht) a))
    fun k => ?_
  have e := congrFun fix (-k)
  change (S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-(-k))).matrixLinearDef_58 _ = S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-(-k)) at e
  rw [neg_neg] at e
  exact e.le

theorem core_arithmetic_eq_lem_13454 {t : K} (ht : t ≠ 0) (b : K) :
    convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t * S.polynomial_rings_eq_lem_2610 b = S.sumDef_606 (-(t ^ 2 * b)) * convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t := by
  have hn : convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 (-t) = (convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 t)⁻¹ := by
    simp only [convexMeasureDef_324, sumDef_606, polynomial_rings_eq_lem_2610, inv_neg, neg_neg, S.combinatorics_graph_prop_lem_512.combinatorics_graph_eq_lem_2856, S.combinatorics_graph_prop_lem_416.combinatorics_graph_eq_lem_2856]
    group
  have h := S.core_arithmetic_eq_lem_24920 (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [hn, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h
  exact h.symm

theorem core_arithmetic_exists_of_abs_lem : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ, (∀ α, ρ (detDef_2 α) = S.sumDef_606 α) ∧
    (∀ β, ρ (detDef_8 β) = S.polynomial_rings_eq_lem_2610 β) ∧ ∀ t : Kˣ, ρ (detDef_24 t) = S.toCoreArithmeticNs506.tor (fun i => -2 * i - 1) t := by
  have e := fun x (hx : x ≠ 0) => S.convex_measure_prop_lem_1498 (Units.mk0 x hx)
  simp only [Units.val_mk0] at e
  obtain ⟨ρ, hl, hu⟩ := convex_measure_prop_lem_1228 S.sumDef_606 S.polynomial_rings_eq_lem_2610 S.core_arithmetic_eq_lem_24240 S.core_arithmetic_eq_lem_3706 (fun t ht a => S.core_arithmetic_eq_lem_24920 ht a)
    (fun t ht b => S.core_arithmetic_eq_lem_13454 ht b) fun s hs t ht => by
      rw [e s hs, e t ht, e (s * t) (mul_ne_zero hs ht), ← CoreArithmeticNs506.core_arithmetic_eq_lem_24606]
      congr 1; ext; simp
  refine ⟨ρ, hl, hu, fun t => ?_⟩
  rw [← S.convex_measure_prop_lem_1498 t, ← _root_.PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_lem_1498 t, map_mul, map_inv]
  simp only [convexMeasureDef_324, map_mul, hl, hu]
end CoreArithmeticNs3906
end PlacedTensorLiouville.MatrixLinearNs370
