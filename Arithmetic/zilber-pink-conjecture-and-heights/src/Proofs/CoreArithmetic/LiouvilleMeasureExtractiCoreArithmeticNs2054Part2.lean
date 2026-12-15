module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs464CoreArithmetic2538Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure CoreArithmeticNs2054 (r : PolynomialRingsNs2058 E E) : Prop where
  matrixDef_46 : r.HasHasseSchmidtDerivationKernel
  matrix_fld_16 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix κ (Option ι) ℚ)
    (ξ val_fld_48 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) *
        (r.N b (fun o => o.elim ⟨val_fld_48, β'⟩ a) m : ℝ) ^ θ
  matrix_fld_20 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) *
        (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.mvpoly_poly_eq_lem ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

private theorem core_arithmetic_le_lem_3320 {w y z x θ : ℝ} (h : w ≤ y ^ (1 - θ) * z ^ θ) (hx : 0 ≤ x)
    (hy : y = x) (hz : z = x) : w ≤ x := by
  rwa [hy, hz, ← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_one] at h

namespace CoreArithmeticNs2054
variable {r : PolynomialRingsNs2058 E E} (h : CoreArithmeticNs2054 r) (ρ : CoreArithmeticNs1212 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem matrix_lt_lem : CoreArithmeticNs2054 r.matrix_lt_lem := by
  have e : ∀ {ι : Type} (t : Tag E) (a : ι → Tag E),
      Tag.mvpoly_poly_eq_lem_14 ∘ (fun o : Option ι => o.elim t a) = fun o => o.elim t.mvpoly_poly_eq_lem_14 (Tag.mvpoly_poly_eq_lem_14 ∘ a) :=
    fun _ _ => funext fun o => by cases o <;> rfl
  refine ⟨h.matrixDef_46.matrix_lt_lem, fun b a M ξ val_fld_48 β β' θ hθ => ?_, fun b a M ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => ?_⟩
  · simpa only [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, e, Tag.mvpoly_poly_eq_lem_14, mul_neg, neg_add] using
      h.matrix_fld_20 (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) M.transpose ξ val_fld_48 (-β) (-β') θ hθ
  · simpa only [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, e, Tag.mvpoly_poly_eq_lem_14, mul_neg, neg_add] using
      h.matrix_fld_16 (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) M.transpose ζ ζ' (-β) (-β') θ hθ
  · simpa only [CoreArithmeticNs760.mvpoly_poly_eq_lem, CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, Function.comp_def, Tag.mvpoly_poly_eq_lem_14, neg_zero,
      Matrix.transpose_one, norm_sub_rev] using h.pair ζ ξ

theorem exp_norm_eq_lem (ξ ζ : E) (c d : ℝ) :
    r.mvpoly_poly_eq_lem ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have z : ∀ (x : E) (t : ℝ), (fun _ : Unit => (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ => ⟨x, 0⟩ :=
    fun x t => funext fun _ => Tag.ext rfl (zero_add t).symm
  have hp := h.pair ξ ζ
  rw [CoreArithmeticNs760.mvpoly_poly_eq_lem] at hp
  rw [CoreArithmeticNs760.mvpoly_poly_eq_lem, z ξ c, h.matrixDef_46.col, z ζ d, h.matrixDef_46.row, hp, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

theorem core_arithmetic_le_lem_3824 (ξ val_fld_48 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨val_fld_48, c'⟩ ⊔ ρ.low b := by
  have hx := core_arithmetic_le_lem_3320 (h.matrix_fld_16 b ![(⟨ξ, c⟩ : Tag E), ⟨val_fld_48, c'⟩] (fun _ _ => 1) ξ val_fld_48 c c' θ hθ)
    (CoreArithmeticNs464.core_arithmetic_le_lem_5452 r b _) (CoreArithmeticNs464.core_arithmetic_eq_lem_11042 ρ b ![⟨ξ, c⟩, ⟨val_fld_48, c'⟩] 0)
    (CoreArithmeticNs464.core_arithmetic_eq_lem_11042 ρ b ![⟨ξ, c⟩, ⟨val_fld_48, c'⟩] 1)
  rw [← CoreArithmeticNs464.core_arithmetic_eq_lem_2834]
  refine (CoreArithmeticNs464.coreArithmeticDef_2538 ρ.M).core_arithmetic_le_lem_4476 ?_ ?_
  · show ρ.M.rel _ _ ≤ ρ.M.rel _ _
    rw [← CoreArithmeticNs464.core_arithmetic_eq_lem_12654, ρ.tensor_liouville_eq_lem_50, ρ.tensor_liouville_eq_lem_50]
    exact ENNReal.ofReal_le_ofReal hx
  · show ρ.M.rel _ _ ≠ ⊤
    rw [ρ.tensor_liouville_eq_lem_50]
    exact ENNReal.ofReal_ne_top

theorem core_arithmetic_le_lem_6384 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤
      ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  have hx := core_arithmetic_le_lem_3320 (h.matrix_fld_20 ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩] a (fun _ _ => 1) ζ ζ' d d' θ hθ)
    (CoreArithmeticNs464.core_arithmetic_le_lem_5452 r _ a) (CoreArithmeticNs464.core_arithmetic_eq_lem_17484 ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 0)
    (CoreArithmeticNs464.core_arithmetic_eq_lem_17484 ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 1)
  rw [← CoreArithmeticNs464.core_arithmetic_le_lem_6192]
  show OrderDual.toDual _ ≤
    OrderDual.toDual (ρ.low ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩]) ⊔ OrderDual.toDual (ρ.high a)
  refine (CoreArithmeticNs464.coreArithmeticDef_2538 ρ.M).det_sum_exists_lem.core_arithmetic_le_lem_4476 ?_ ?_ <;>
    dsimp only [CoreArithmeticNs464.CoreArithmeticNs3936.det_sum_exists_lem, CoreArithmeticNs464.coreArithmeticDef_2538, _root_.ofDual_sup,
      OrderDual.ofDual_toDual]
  · rw [← CoreArithmeticNs464.core_arithmetic_eq_lem_1420, ρ.tensor_liouville_eq_lem_50, ρ.tensor_liouville_eq_lem_50]
    exact ENNReal.ofReal_le_ofReal hx
  · rw [ρ.tensor_liouville_eq_lem_50]
    exact ENNReal.ofReal_ne_top

private def coreArithmeticDef_1538 : CoreArithmeticNs464.CoreArithmeticNs2172 E (ρ.Sub Unit) where
  __ := CoreArithmeticNs464.coreArithmeticDef_2538 ρ.M
  U := ρ.U
  K := ρ.K
  mono_fld_14 := ρ.mono_fld_14
  mono_fld_2 := ρ.mono_fld_2
  pair ξ ζ c d := (ρ.matrix_eq_lem_2910 _ _).trans (by rw [h.exp_norm_eq_lem])
  core_arithmetic_le_lem_3824 ξ val_fld_48 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.core_arithmetic_le_lem_3824 ρ ξ val_fld_48 c c' hθ b
  core_arithmetic_le_lem_6384 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.core_arithmetic_le_lem_6384 ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := CoreArithmeticNs464.exp_eq_lem_4 h.matrixDef_46 ρ c (fun _ : Unit => u) b
    simp only [CoreArithmeticNs1212.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    CoreArithmeticNs464.core_arithmetic_eq_lem_10690 (CoreArithmeticNs464.core_arithmetic_eq_of_matrix_lem_878 h.matrixDef_46 c) ρ
      (ρ.pull (CoreArithmeticNs464.coreArithmeticDef_2382 E c) (CoreArithmeticNs464.coreArithmeticDef_2382 E c)) u₀ u₁ u k b i hi

private def coreArithmeticDef_1910 : CoreArithmeticNs464.CoreArithmeticNs2172 E (ρ.Sub Unit)ᵒᵈ where
  __ := (CoreArithmeticNs464.coreArithmeticDef_2538 ρ.M).det_sum_exists_lem
  U t := OrderDual.toDual (ρ.K t.mvpoly_poly_eq_lem_14)
  K t := OrderDual.toDual (ρ.U t.mvpoly_poly_eq_lem_14)
  mono_fld_14 _ _ h := ρ.mono_fld_2 ⟨h.1.symm, neg_le_neg h.2⟩
  mono_fld_2 _ _ h := ρ.mono_fld_14 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.matrix_eq_lem_2910 _ _).trans
    (by rw [Tag.mvpoly_poly_eq_lem_14, Tag.mvpoly_poly_eq_lem_14, h.exp_norm_eq_lem, norm_sub_rev]; congr 2; ring)
  core_arithmetic_le_lem_3824 ξ val_fld_48 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.core_arithmetic_le_lem_6384 ρ ξ val_fld_48 (-c) (-c') hθ (Tag.mvpoly_poly_eq_lem_14 ∘ b)).trans
      (ρ.mono_fld_2 ⟨rfl, by simp only [Tag.mvpoly_poly_eq_lem_14]; linarith⟩)
  core_arithmetic_le_lem_6384 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.core_arithmetic_le_lem_3824 ρ ζ ζ' (-d) (-d') hθ (Tag.mvpoly_poly_eq_lem_14 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := CoreArithmeticNs464.exp_eq_lem_70 h.matrixDef_46 ρ (-c) (Tag.mvpoly_poly_eq_lem_14 ∘ b) (fun _ : Unit => u.mvpoly_poly_eq_lem_14)
    simp only [CoreArithmeticNs1212.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
      ← CoreArithmeticNs464.matrix_eq_lem_628] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := CoreArithmeticNs464.core_arithmetic_eq_lem_16438 (CoreArithmeticNs464.core_arithmetic_eq_of_matrix_lem_878 h.matrixDef_46 (-c)) ρ
      (ρ.pull (CoreArithmeticNs464.coreArithmeticDef_2382 E (-c)) (CoreArithmeticNs464.coreArithmeticDef_2382 E (-c)))
      u₀.mvpoly_poly_eq_lem_14 u₁.mvpoly_poly_eq_lem_14 u.mvpoly_poly_eq_lem_14 k.mvpoly_poly_eq_lem_14 (Tag.mvpoly_poly_eq_lem_14 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, CoreArithmeticNs464.matrix_eq_lem_628]
    exact this

theorem tendsto_eq_lem_60 (ξ val_fld_48 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨val_fld_48, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨val_fld_48, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (coreArithmeticDef_1538 h ρ).tendsto_eq_lem_100 ξ val_fld_48 c c' hθ ⟨κ, inferInstance, b, rfl⟩

theorem core_arithmetic_le_lem_632 (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (coreArithmeticDef_1538 h ρ).split ξ e c β ⟨κ, inferInstance, b, rfl⟩

theorem core_arithmetic_le_lem_692 (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤
      ρ.K ⟨ζ, d⟩ := by
  have hn : ∀ t : Tag E, t.mvpoly_poly_eq_lem_14.mvpoly_poly_eq_lem_14 = t := fun t => Tag.ext rfl (neg_neg t.h)
  have H := (coreArithmeticDef_1910 h ρ).split ζ e (-d) (-β) (B := OrderDual.toDual (ρ.high a))
    ⟨ι, inferInstance, Tag.mvpoly_poly_eq_lem_14 ∘ a, by
      show univ.inf (OrderDual.toDual ∘ ρ.U ∘ a) = _
      exact Finset.inf_congr rfl fun i _ =>
        congrArg (fun t => OrderDual.toDual (ρ.U t)) (hn (a i)).symm⟩
  simp only [coreArithmeticDef_1910, Tag.mvpoly_poly_eq_lem_14, neg_neg, sub_neg_eq_add, neg_add', ← _root_.toDual_inf,
    ← _root_.toDual_sup, OrderDual.toDual_le_toDual] at H
  rw [sup_comm (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩),
    sup_inf_assoc_of_le _ (le_sup_right : ρ.K ⟨ζ, d⟩ ≤ ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ _)]
  refine sup_le le_rfl (le_trans (le_inf (inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans ?_)) H)
  exact (sup_inf_assoc_of_le _ inf_le_left).le.trans
    (sup_le (le_sup_of_le_right (inf_comm _ _).le) le_sup_left)

end CoreArithmeticNs2054
end PlacedTensorLiouville.LiouvilleMeasureExtraction
