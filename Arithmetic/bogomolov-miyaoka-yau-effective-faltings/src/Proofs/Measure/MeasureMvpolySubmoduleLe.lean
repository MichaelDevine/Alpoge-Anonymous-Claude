module

public import Proofs.Measure.MeasureFilterEnnrealEq4
import Proofs.Measure.MeasureMvpolyFinrank2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AuxNs2746
variable (S : AuxNs2746 dep)
theorem le_of_finset_lem_7 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.AuxStruct4 S.P ≤ S.finsetCardDef_74 z T θ ∧ S.finsetCardDef_74 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.aux_le_lem_3287⟩
theorem le_of_nnreal_lem_146 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.AuxStruct4 S.P ≤ S.nnrealDef_58 ω γ ∧ S.nnrealDef_58 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.aux_le_lem_3287⟩
theorem aux_sym_1046 {t C₀} (h : S.AuxStruct27 t C₀) (φ : aux_sym_9450.AuxStruct4 (aux_sym_7328 S.p) dep) {Z : S.Ω.Sub Unit} (aux_sym_5944 : S.X.AuxStruct4 S.P ≤ Z)
    (hφ : (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.aux_decl_164 t).aux_sym_139 (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.aux_sym_7112 t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have aux_sym_1626 : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.aux_sym_4480]
    exact S.h.bas.sum_equivFun _
  have aux_sym_3399 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ AuxNs4360.aux_sym_10976 S t (S.m.lift (S.X.AuxStruct4 S.P)) := by
    refine AuxNs4360.aux_le_lem_306 h ((S.h.dist.ker _ S.aux_le_lem_3434).le ?_)
    rw [LinearMap.mem_ker, map_sub, aux_sym_1626, sub_self]
  have h_step_48504 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ AuxNs4360.aux_sym_10976 S t (S.m.lift Z) := le_trans aux_sym_3399 (S.m.mono aux_sym_5944)
  exact AuxNs4360.le_of_mvpoly_sum_lem (((AuxNs4360.aux_sym_10976 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 h_step_48504)
private theorem le_of_submodule_lem_30 {t C₀} (h : S.AuxStruct27 t C₀) {U : Submodule (aux_sym_7328 S.p) (aux_sym_9450.AuxStruct4 (aux_sym_7328 S.p) dep)}
    {Z : S.Ω.Sub Unit} (aux_sym_5944 : S.X.AuxStruct4 S.P ≤ Z) (hU : U ≤ AuxNs4360.aux_sym_10976 S t (S.m.lift Z)) :
    S.aux_decl_364 t (U.map (S.h.π S.P.N)) ≤ S.aux_sym_7112 t Z := by
  refine aux_lem_20460.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.aux_sym_1046 h φ aux_sym_5944 (hU hφ)
theorem card_le_of_finset_lem_50 {t C₀} (h : S.AuxStruct27 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.aux_decl_364 t (S.submoduleFinsetDef_7 z T (θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)) ≤ S.aux_sym_7112 t (S.finsetCardDef_74 z T θ) := by
  rw [submoduleFinsetDef_7, ← S.h.dist.aux_sym_10041 _ S.aux_le_lem_3434]
  exact S.le_of_submodule_lem_30 h (S.le_of_finset_lem_7 z T θ).1 (AuxNs4360.linear_map_card_le_of_finset_lem h z T θ)
theorem le_of_nnreal_lem_182 {t C₀} (h : S.AuxStruct27 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.aux_decl_364 t (S.submoduleNnrealDef_9 ω γ) ≤ S.aux_sym_7112 t (S.nnrealDef_58 ω γ) := by
  rw [submoduleNnrealDef_9, ← S.h.dist.aux_sym_3399 _ S.aux_le_lem_3434 _ fun l => (ω l).coe_nonneg]
  exact S.le_of_submodule_lem_30 h (S.le_of_nnreal_lem_146 ω γ).1 (AuxNs4360.le_of_nnreal_lem_76 h ω γ)
theorem card_le_of_finset_lem_39 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : aux_sym_6360 (S.finsetCardDef_74 z T θ) - aux_sym_6360 (S.X.AuxStruct4 S.P) ≤ (aux_sym_8265 (aux_sym_10603 dep) S.κ).real
    (S.P.auxDef_858 (aux_sym_8954 (fun β => aux_sym_4076 (aux_sym_325 dep T) β) (θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) S.P.N)) :=
  AuxNs4360.card_le_of_finset_lem_27 S.X S.P (by linarith [S.aux_le_lem_3918]) _ _ θ
theorem le_of_nnreal_lem_139 (ω : ι → ℝ≥0) (γ : ℝ) : aux_sym_6360 (S.nnrealDef_58 ω γ) - aux_sym_6360 (S.X.AuxStruct4 S.P) ≤
    S.X.aux_sym_7933 S.P - (aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.auxDef_858 (aux_sym_8954 (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  AuxNs4360.le_of_nnreal_lem_167 S.X S.P _ γ
end AuxNs2746
theorem aux_le_lem_900 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ z T θ, (aux_sym_325 dep T).Nonempty →
    AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (S.finsetCardDef_74 z T θ)) (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ)) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, aux_sym_7112⟩ := aux_le_lem_9133 dep C₀
  obtain ⟨C₂, hC₂, aux_sym_8131⟩ := AuxNs4360.aux_lem_27692 dep
  obtain ⟨C₃, h_step_28926, count⟩ := AuxNs4360.card_le_lem_313 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := AuxNs4360.of_finset_lem_172 hT
  have wide : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * 1 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ with h_step_23956
  have below := S.card_le_of_finset_lem_50 h z T θ
  have h_step_36613 := AuxNs4360.le_of_submodule_lem_18 S t (AuxNs4360.le_of_finset_lem_135 S z T (show θ' ≤ θ by linarith))
  have aux_sym_9805 := AuxStruct315.aux_le_lem_7107 (S.aux_sym_7112 t (S.finsetCardDef_74 z T θ)) (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ')) (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ))
  rw [AuxStruct315.aux_eq_lem_10867 _ (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ')), AuxStruct315.aux_eq_lem_3923 below, AuxStruct315.aux_eq_lem_3923 h_step_36613] at aux_sym_9805
  simp only [aux_eq_lem_4150, AuxNs4360.finrank_eq_lem_38, AuxNs4360.finrank_eq_of_finset_lem] at aux_sym_9805
  have len := (abs_le.1 (aux_sym_7112 S hε t h _ (S.le_of_finset_lem_7 z T θ).1 (S.le_of_finset_lem_7 z T θ).2)).2
  have aux_sym_2394 := S.card_le_of_finset_lem_39 z T θ
  have flat := (abs_le.1 (AuxNs4360.aux_le_lem_1186 S (fun β => aux_sym_4076 (aux_sym_325 dep T) β) (θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ))).2
  have cut := (AuxNs4360.aux_le_lem_4711 S _ (c := θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (aux_sym_8131 S _ θ' hτ)
  have low := AuxNs4360.aux_le_lem_6972 h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem nnreal_le_lem_69 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : aux_sym_9450.aux_sym_384 dep, 1 / 2 ≤ ω β.1.1) →
    AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (S.nnrealDef_58 ω γ)) (S.aux_decl_364 t (S.submoduleNnrealDef_9 ω γ)) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, aux_sym_7112⟩ := aux_le_lem_9133 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := aux_sym_134 dep C₀
  obtain ⟨C₃, h_step_28926, count⟩ := AuxNs4360.card_le_lem_313 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω aux_sym_8482 => ?_⟩
  have hτ : AuxNs4360.aux_sym_7418 fun β : aux_sym_9450.aux_sym_384 dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, aux_sym_8482.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * 1 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨aux_sym_8482.choose⟩)
  rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (S.le_of_nnreal_lem_182 h ω γ), aux_eq_lem_4150, aux_eq_lem_4150, AuxNs4360.finrank_eq_lem_38]
  have len := (abs_le.1 (aux_sym_7112 S (hε.trans (min_le_left _ _)) t h _ (S.le_of_nnreal_lem_146 ω γ).1 (S.le_of_nnreal_lem_146 ω γ).2)).2
  have aux_sym_2394 := S.le_of_nnreal_lem_139 ω γ
  have flat := (abs_le.1 (AuxNs4360.aux_le_lem_1186 S (fun β => ω β.1.1) (γ - 1))).1
  have aux_sym_545 := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (AuxNs4360.finrank_card_le_of_nnreal_lem S ω γ) (aux_sym_7861.aux_sym_10201 (S.aux_decl_164 t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [aux_eq_lem_4150] at dim
  linarith

end aux_sym_4249.AuxNs4096.AuxNs5507
