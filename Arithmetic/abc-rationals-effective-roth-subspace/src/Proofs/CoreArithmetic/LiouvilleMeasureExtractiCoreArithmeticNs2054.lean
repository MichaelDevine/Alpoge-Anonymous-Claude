module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEq
import Proofs.CoreArithmetic.CoreArithmeticNs464CoreArithmetic2538

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure CoreArithmeticNs2054 (r : PolynomialRingsNs2058 E E) : Prop where
  matrixDef_46 : r.HasHasseSchmidtDerivationKernel
  matrix_fld_16 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ val_fld_48 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨val_fld_48, β'⟩ a) m : ℝ) ^ θ
  matrix_fld_20 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.mvpoly_poly_eq_lem ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace CoreArithmeticNs2054
variable {r : PolynomialRingsNs2058 E E} (h : CoreArithmeticNs2054 r) (ρ : CoreArithmeticNs1212 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem matrix_lt_lem : CoreArithmeticNs2054 r.matrix_lt_lem where
  matrixDef_46 := h.matrixDef_46.matrix_lt_lem
  matrix_fld_16 b a m ξ val_fld_48 β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.mvpoly_poly_eq_lem_14 ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.mvpoly_poly_eq_lem_14 (Tag.mvpoly_poly_eq_lem_14 ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.matrix_fld_20 (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) m.transpose ξ val_fld_48 (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, e]
    exact this
  matrix_fld_20 b a m ξ val_fld_48 β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.mvpoly_poly_eq_lem_14 ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.mvpoly_poly_eq_lem_14 (Tag.mvpoly_poly_eq_lem_14 ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.matrix_fld_16 (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) m.transpose ξ val_fld_48 (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, CoreArithmeticNs760.mvpoly_poly_eq_lem, CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, Matrix.transpose_one]
    simp only [CoreArithmeticNs760.mvpoly_poly_eq_lem, Function.comp_def, Tag.mvpoly_poly_eq_lem_14, neg_zero]

theorem exp_norm_eq_lem (ξ ζ : E) (c d : ℝ) : r.mvpoly_poly_eq_lem ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.matrixDef_46.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.matrixDef_46.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [CoreArithmeticNs760.mvpoly_poly_eq_lem, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem core_arithmetic_le_lem_3824 (ξ val_fld_48 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨val_fld_48, c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨val_fld_48, c'⟩]
  have hN : r.IsCardExistsPred b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.IsCardExistsPred b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.IsCardExistsPred b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.matrix_fld_16 b a (fun _ _ => 1) ξ val_fld_48 c c' θ hθ
  rw [CoreArithmeticNs464.core_arithmetic_eq_lem_11042 ρ, CoreArithmeticNs464.core_arithmetic_eq_lem_11042 ρ, ← Real.rpow_add' (CoreArithmeticNs464.core_arithmetic_le_lem_5452 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.tensor_liouville_eq_lem_50, ← ρ.tensor_liouville_eq_lem_50, CoreArithmeticNs464.core_arithmetic_eq_lem_12654] at hrel
  rw [← CoreArithmeticNs464.core_arithmetic_eq_lem_2834]
  exact (CoreArithmeticNs464.coreArithmeticDef_2538 ρ.M).core_arithmetic_le_lem_4476 hrel ((ρ.tensor_liouville_eq_lem_50 _ _).trans_ne ENNReal.ofReal_ne_top)

theorem core_arithmetic_le_lem_6384 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.IsCardExistsPred (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.IsCardExistsPred (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.IsCardExistsPred (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.matrix_fld_20 b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [CoreArithmeticNs464.core_arithmetic_eq_lem_17484 ρ, CoreArithmeticNs464.core_arithmetic_eq_lem_17484 ρ, ← Real.rpow_add' (CoreArithmeticNs464.core_arithmetic_le_lem_5452 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.tensor_liouville_eq_lem_50, ← ρ.tensor_liouville_eq_lem_50, CoreArithmeticNs464.core_arithmetic_eq_lem_1420] at hrel
  rw [← CoreArithmeticNs464.core_arithmetic_le_lem_6192]
  exact (CoreArithmeticNs464.coreArithmeticDef_2538 ρ.M).det_sum_exists_lem.core_arithmetic_le_lem_4476 (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.tensor_liouville_eq_lem_50 a b).trans_ne ENNReal.ofReal_ne_top)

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
    CoreArithmeticNs464.core_arithmetic_eq_lem_10690 (CoreArithmeticNs464.core_arithmetic_eq_of_matrix_lem_878 h.matrixDef_46 c) ρ (ρ.pull (CoreArithmeticNs464.coreArithmeticDef_2382 E c) (CoreArithmeticNs464.coreArithmeticDef_2382 E c)) u₀ u₁ u k b i hi

private def coreArithmeticDef_1910 : CoreArithmeticNs464.CoreArithmeticNs2172 E (ρ.Sub Unit)ᵒᵈ where
  __ := (CoreArithmeticNs464.coreArithmeticDef_2538 ρ.M).det_sum_exists_lem
  U t := OrderDual.toDual (ρ.K t.mvpoly_poly_eq_lem_14)
  K t := OrderDual.toDual (ρ.U t.mvpoly_poly_eq_lem_14)
  mono_fld_14 _ _ h := ρ.mono_fld_2 ⟨h.1.symm, neg_le_neg h.2⟩
  mono_fld_2 _ _ h := ρ.mono_fld_14 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.matrix_eq_lem_2910 _ _).trans (by rw [Tag.mvpoly_poly_eq_lem_14, Tag.mvpoly_poly_eq_lem_14, h.exp_norm_eq_lem, norm_sub_rev]; congr 2; ring)
  core_arithmetic_le_lem_3824 ξ val_fld_48 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.core_arithmetic_le_lem_6384 ρ ξ val_fld_48 (-c) (-c') hθ (Tag.mvpoly_poly_eq_lem_14 ∘ b)).trans (ρ.mono_fld_2 ⟨rfl, by simp only [Tag.mvpoly_poly_eq_lem_14]; linarith⟩)
  core_arithmetic_le_lem_6384 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.core_arithmetic_le_lem_3824 ρ ζ ζ' (-d) (-d') hθ (Tag.mvpoly_poly_eq_lem_14 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := CoreArithmeticNs464.exp_eq_lem_70 h.matrixDef_46 ρ (-c) (Tag.mvpoly_poly_eq_lem_14 ∘ b) (fun _ : Unit => u.mvpoly_poly_eq_lem_14)
    simp only [CoreArithmeticNs1212.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← CoreArithmeticNs464.matrix_eq_lem_628] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := CoreArithmeticNs464.core_arithmetic_eq_lem_16438 (CoreArithmeticNs464.core_arithmetic_eq_of_matrix_lem_878 h.matrixDef_46 (-c)) ρ (ρ.pull (CoreArithmeticNs464.coreArithmeticDef_2382 E (-c)) (CoreArithmeticNs464.coreArithmeticDef_2382 E (-c)))
      u₀.mvpoly_poly_eq_lem_14 u₁.mvpoly_poly_eq_lem_14 u.mvpoly_poly_eq_lem_14 k.mvpoly_poly_eq_lem_14 (Tag.mvpoly_poly_eq_lem_14 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, CoreArithmeticNs464.matrix_eq_lem_628]
    exact this

theorem tendsto_eq_lem_60 (ξ val_fld_48 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨val_fld_48, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨val_fld_48, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.coreArithmeticDef_1538 ρ).tendsto_eq_lem_100 ξ val_fld_48 c c' hθ ⟨_, _, b, rfl⟩

theorem core_arithmetic_le_lem_632 (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.coreArithmeticDef_1538 ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem core_arithmetic_le_lem_692 (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : CoreArithmeticNs464.ArtinGaloisNs2078 (h.coreArithmeticDef_1910 ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.mvpoly_poly_eq_lem_14 ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.coreArithmeticDef_1910 ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end CoreArithmeticNs2054
end PlacedTensorLiouville.LiouvilleMeasureExtraction
