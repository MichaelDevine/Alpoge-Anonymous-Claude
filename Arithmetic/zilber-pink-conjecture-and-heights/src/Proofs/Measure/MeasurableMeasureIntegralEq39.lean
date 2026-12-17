module

public import Proofs.Measure.MeasureMatrixEuclidean
public import Proofs.Matrix.MatrixTendstoEventuallyEq4
public import Proofs.Measure.MeasurableMeasureIntegrable61
import Proofs.Measure.MeasureIntegrableInnerProdEq2
import Proofs.Measure.MeasurableMeasureIntegrable134

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6898

theorem integral_eq_lem_113 (p q s : ℝ) : ∫ z, z.1 * z.2 ∂measureProdDef p q s = p * q := by
  have m := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have i := m.integrable (by norm_num)
  have sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using (variance_of_integral_eq_zero (X := fun x => x) aemeasurable_id'
      integral_id_gaussianReal).symm.trans (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) :=
    fun z => by ring
  rw [integral_prod_of_continuous_lem p q s (by fun_prop)]
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ => x ^ 2),
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  · simp [sq, integral_id_gaussianReal]
  exacts [(m.integrable_sq.comp_fst _).const_mul _, (i.mul_prod i).const_mul _]

variable {C R J : Type} {r : aux_sym_9784 C R} {ρ : AuxNs2179 r} {c₀ : C} {r₀ : R}

theorem aux_lem_20811 (ρ : AuxNs2179 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.aux_sym_23 k₀ γ c b :=
  (ρ.aux_eq_lem_1104 k₀ γ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

theorem aux_sym_10251 (ρ : AuxNs2179 r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.aux_eq_lem_1104 k₀ γ c b).1 ⟨0, le_rfl, by rw [h, zero_mul, sub_zero]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : AuxNs1711 r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem aux_eq_lem_7330 (ρ : AuxNs2179 r) (j : J) :
    ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  rw [ρ.M.aux_eq_lem_15046, ρ.aux_lem_32056, ← hc j, h.aux_eq_lem_117 hc hr j le_rfl]; simp

variable (W : AuxNs218 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem aux_eq_lem_14889 (j : J) : W.N.aux_sym_127 = 1 := by
  rw [← aux_sym_3844.aux_sym_10508, AuxNs1264.aux_eq_lem_6466 W le_sup_right, aux_eq_lem_7330 h hc hr ρ j]; rfl

theorem aux_lem_832 (j : J) : AuxNs639 fun b => W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine AuxNs6650.of_measure_lem_2 (fun a b hab => (W.read Unit).monotone
    (ρ.aux_sym_3433 _ _ le_rfl hab)) ((gaussianReal 0 1).map fun z => √(G j j) * z)
    ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul _)) (fun a => ?_) ?_
  · rw [AuxNs1264.aux_eq_lem_519 W (aux_lem_20811 ρ _ _ _ _) (aux_sym_10251 ρ _ (hc j) _ _),
      h.exp_ennreal_lem hc hr ρ j, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      Real.exp_zero, one_mul]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      probReal_univ]
    exact aux_eq_lem_14889 h hc hr W j

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
  (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem aux_eq_lem_7263 (a b : ℝ) : aux_sym_3844.aux_sym_6360 (M := W.N) (W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j') 0 b)) = prodDef_43 p q s a b := by
  rw [← AuxNs1264.aux_sym_7258 W (aux_lem_20811 ρ _ _ _ _) (aux_sym_10251 ρ _ (hc j) _ _) (aux_lem_20811 ρ _ _ _ _)
      (aux_sym_10251 ρ _ (hc j') _ _), ← aux_sym_3844.aux_eq_lem_4150,
    AuxNs1264.aux_eq_lem_519 W (le_inf (aux_lem_20811 ρ _ _ _ _) (aux_lem_20811 ρ _ _ _ _))
      (inf_le_left.trans (aux_sym_10251 ρ _ (hc j) _ _)), h.ennreal_lem_2 hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem aux_eq_lem_3734 {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j') 0 b)) : aux_sym_10020.aux_sym_6129 x y = G j j' := by
  have law : aux_sym_6440.aux_decl_825 x y = measureProdDef p q s := aux_sym_6440.eq_of_measure_lem_10 x y fun a b => by
    rw [aux_eq_lem_11806, hx, hy, aux_sym_3844.aux_eq_lem_4150, aux_eq_lem_7263 h hc hr W hp hq hs]
  rw [aux_sym_6440.aux_sym_4277, law, integral_eq_lem_113, hq]

end aux_sym_4249.AuxNs65.AuxNs6898
