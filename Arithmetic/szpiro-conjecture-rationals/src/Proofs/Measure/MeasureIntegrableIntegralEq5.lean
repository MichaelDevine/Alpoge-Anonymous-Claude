module

public import Proofs.Measure.MeasureMatrixTrace
public import Proofs.Matrix.MatrixTendstoEventuallyEq2
public import Proofs.Measure.MeasurableMeasureIntegrableLe
import Proofs.Measure.MeasureIntegrableInnerProdEq
import Proofs.Measure.MeasurableMeasureIntegrable37

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6898

theorem integral_eq_lem_113 (p q s : ℝ) : ∫ z, z.1 * z.2 ∂measureProdDef p q s = p * q := by
  have sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have form : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) := fun z => by ring
  rw [integral_prod_of_continuous_lem p q s (f := fun z => z.1 * z.2) (by fun_prop)]
  simp only [form]
  rw [integral_add ((sq.comp_fst _).const_mul _) ((one.mul_prod one).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun t : ℝ => t) fun t : ℝ => t, integral_fun_fst fun t : ℝ => t ^ 2, second]
  simp

variable {C R J : Type} {r : aux_sym_9784 C R} {ρ : AuxNs2179 r} {c₀ : C} {r₀ : R}

theorem aux_lem_20811 (ρ : AuxNs2179 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.K k₀ ≤ ρ.aux_sym_23 k₀ γ c b :=
  (ρ.aux_eq_lem_1104 k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem aux_sym_10251 (ρ : AuxNs2179 r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.aux_eq_lem_1104 k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero, h]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : AuxNs1711 r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem aux_eq_lem_7330 (ρ : AuxNs2179 r) (j : J) : ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  have one := h.aux_eq_lem_117 hc hr j le_rfl 0 0
  rw [hc] at one
  simp [ρ.M.aux_eq_lem_15046, ρ.aux_lem_32056, one]

variable (W : AuxNs218 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem aux_eq_lem_14889 (j : J) : W.N.aux_sym_127 = 1 := by
  rw [← aux_sym_3844.aux_sym_10508, AuxNs1264.aux_eq_lem_6466 W le_sup_right, aux_eq_lem_7330 h hc hr ρ j, ENNReal.toReal_one]

theorem aux_lem_832 (j : J) : AuxNs639 fun b => W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine AuxNs6650.of_measure_lem_2 (fun _ _ hb => (W.read Unit).mono (ρ.aux_sym_3433 _ _ le_rfl hb))
    ((gaussianReal 0 1).map fun z => √(G j j) * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ((memLp_id_gaussianReal 2).const_mul _)
  · rw [AuxNs1264.aux_eq_lem_519 W (aux_lem_20811 ρ _ _ _ _) (aux_sym_10251 ρ _ (hc j) _ _), h.exp_ennreal_lem hc hr, Real.exp_zero, one_mul,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [aux_sym_3844.aux_sym_10508, aux_eq_lem_14889 h hc hr W j, probReal_univ]

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem aux_eq_lem_7263 (a b : ℝ) : aux_sym_3844.aux_sym_6360 (M := W.N) (W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j') 0 b)) = prodDef_43 p q s a b := by
  rw [← AuxNs1264.aux_sym_7258 W (aux_lem_20811 ρ _ _ _ _) (aux_sym_10251 ρ _ (hc j) _ _) (aux_lem_20811 ρ _ _ _ _) (aux_sym_10251 ρ _ (hc j') _ _),
    ← aux_sym_3844.aux_eq_lem_4150, AuxNs1264.aux_eq_lem_519 W (le_inf (aux_lem_20811 ρ _ _ _ _) (aux_lem_20811 ρ _ _ _ _))
      (inf_le_left.trans (aux_sym_10251 ρ _ (hc j) _ _)), h.ennreal_lem_2 hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem aux_eq_lem_3734 {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j') 0 b)) : aux_sym_10020.aux_sym_6129 x y = G j j' := by
  have law : aux_sym_6440.aux_decl_825 x y = measureProdDef p q s := aux_sym_6440.eq_of_measure_lem_10 x y fun a b => by
    rw [aux_eq_lem_11806, hx, hy, aux_sym_3844.aux_eq_lem_4150, aux_eq_lem_7263 h hc hr W hp hq hs]
  rw [aux_sym_6440.aux_sym_4277, law, integral_eq_lem_113, hq]

end aux_sym_4249.AuxNs65.AuxNs6898
