module

public import Proofs.Measure.MeasureFilterNnrealEq10
import Proofs.Measure.MeasureMvpolyFinrank5

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}


namespace AuxNs2746
variable (S : AuxNs2746 dep)
theorem le_of_finset_lem_7 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.X.AuxStruct4 S.P ≤ S.finsetCardDef_74 z T θ ∧ S.finsetCardDef_74 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.aux_le_lem_3287⟩
theorem le_of_nnreal_lem_146 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.AuxStruct4 S.P ≤ S.nnrealDef_58 ω γ ∧ S.nnrealDef_58 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.aux_le_lem_3287⟩
theorem aux_sym_1046 {t C₀} (h : S.AuxStruct27 t C₀) (φ : aux_sym_9450.AuxStruct4 (aux_sym_7328 S.p) dep)
    {Z : S.Ω.Sub Unit} (aux_sym_5944 : S.X.AuxStruct4 S.P ≤ Z)
    (hφ : (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.aux_decl_164 t).aux_sym_139 (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.aux_sym_7112 t Z := by
  have hk : φ - ∑ a, S.h.bas.equivFun (S.h.π S.P.N φ) a • MvPolynomial.monomial a.1 1 ∈
      LinearMap.ker (S.h.π S.P.N) := by
    simp only [LinearMap.mem_ker, map_sub, map_sum, map_smul, ← S.h.aux_sym_4480,
      S.h.bas.sum_equivFun, sub_self]
  rw [S.h.dist.ker _ S.aux_le_lem_3434] at hk
  exact AuxNs4360.le_of_mvpoly_sum_lem ((Submodule.sub_mem_iff_right _
    (show φ ∈ AuxNs4360.aux_sym_10976 S t (S.m.lift Z) from hφ)).1
    ((show (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ _) ≤ _ from AuxNs4360.aux_le_lem_306 h hk).trans
      (S.m.mono aux_sym_5944)))
private theorem le_of_submodule_lem_30 {t C₀} (h : S.AuxStruct27 t C₀)
    {U : Submodule (aux_sym_7328 S.p) (aux_sym_9450.AuxStruct4 (aux_sym_7328 S.p) dep)}
    {Z : S.Ω.Sub Unit} (aux_sym_5944 : S.X.AuxStruct4 S.P ≤ Z) (hU : U ≤ AuxNs4360.aux_sym_10976 S t (S.m.lift Z)) :
    S.aux_decl_364 t (U.map (S.h.π S.P.N)) ≤ S.aux_sym_7112 t Z :=
  aux_lem_20460.2 <| by rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact S.aux_sym_1046 h φ aux_sym_5944 (hU hφ)
theorem card_le_of_finset_lem_50 {t C₀} (h : S.AuxStruct27 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.aux_decl_364 t (S.submoduleFinsetDef_7 z T (θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)) ≤
      S.aux_sym_7112 t (S.finsetCardDef_74 z T θ) := by
  rw [AuxNs2746.submoduleFinsetDef_7, ← S.h.dist.aux_sym_10041 _ S.aux_le_lem_3434]
  exact S.le_of_submodule_lem_30 h (S.le_of_finset_lem_7 z T θ).1 (AuxNs4360.linear_map_card_le_of_finset_lem h z T θ)
theorem le_of_nnreal_lem_182 {t C₀} (h : S.AuxStruct27 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    S.aux_decl_364 t (S.submoduleNnrealDef_9 ω γ) ≤ S.aux_sym_7112 t (S.nnrealDef_58 ω γ) := by
  rw [AuxNs2746.submoduleNnrealDef_9, ← S.h.dist.aux_sym_3399 _ S.aux_le_lem_3434 (fun l => ω l) fun l => (ω l).coe_nonneg]
  exact S.le_of_submodule_lem_30 h (S.le_of_nnreal_lem_146 ω γ).1 (AuxNs4360.le_of_nnreal_lem_76 h ω γ)
theorem card_le_of_finset_lem_39 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    aux_sym_6360 (S.finsetCardDef_74 z T θ) - aux_sym_6360 (S.X.AuxStruct4 S.P) ≤ (aux_sym_8265 (aux_sym_10603 dep) S.κ).real
      (S.P.auxDef_858 (aux_sym_8954 (fun β => aux_sym_4076 (aux_sym_325 dep T) β)
        (θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) S.P.N)) :=
  AuxNs4360.card_le_of_finset_lem_27 S.X S.P (by linarith [S.aux_le_lem_3918]) (fun β => z β.1.1) (aux_sym_325 dep T) θ
theorem le_of_nnreal_lem_139 (ω : ι → ℝ≥0) (γ : ℝ) : aux_sym_6360 (S.nnrealDef_58 ω γ) - aux_sym_6360 (S.X.AuxStruct4 S.P) ≤
    S.X.aux_sym_7933 S.P - (aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.auxDef_858 (aux_sym_8954 (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  AuxNs4360.le_of_nnreal_lem_167 S.X S.P (fun β => ω β.1.1) γ
end AuxNs2746
theorem aux_le_lem_900 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ z T θ,
    (aux_sym_325 dep T).Nonempty →
    AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (S.finsetCardDef_74 z T θ)) (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ)) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := aux_le_lem_9133 dep C₀
  obtain ⟨C₂, hC₂, aux_sym_8131⟩ := AuxNs4360.aux_lem_27692 dep
  obtain ⟨C₃, h_step_28926, count⟩ := AuxNs4360.card_le_lem_313 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + C₂ + C₃ + 4 * |C₀|, ε₁, by positivity,
    hε₁, fun S hS t ht z T θ hT => ?_⟩
  have h0 := Nat.cast_nonneg (α := ℝ) (Fintype.card (aux_sym_9450.aux_sym_384 dep))
  have hb := le_mul_of_one_le_right h0 (show 1 ≤ S.P.Δ by linarith [S.aux_le_lem_3918])
  have wt := AuxNs4360.of_finset_lem_172 hT
  obtain ⟨θ', h_step_23956⟩ : ∃ θ', θ' = θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ := ⟨_, rfl⟩
  have low := S.card_le_of_finset_lem_50 ht z T θ
  rw [← h_step_23956] at low
  have e1 := aux_eq_lem_3923 low
  have e2 := (AuxStruct315.aux_eq_lem_10867 _ _).trans (aux_eq_lem_3923 (AuxNs4360.le_of_submodule_lem_18 S t
    (AuxNs4360.le_of_finset_lem_135 S z T (show θ' ≤ θ by linarith))))
  rw [AuxNs4360.finrank_eq_lem_38, AuxNs4360.finrank_eq_of_finset_lem] at e1
  rw [AuxNs4360.finrank_eq_lem_38, AuxNs4360.finrank_eq_lem_38, AuxNs4360.finrank_eq_of_finset_lem,
    AuxNs4360.finrank_eq_of_finset_lem] at e2
  have m : AuxNs4360.aux_sym_9299 S (fun β => aux_sym_4076 (aux_sym_325 dep T) β)
      (θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) S.P.N ≤ _ :=
    (AuxNs4360.aux_le_lem_4711 S _ (by linarith) (by linarith)).trans (aux_sym_8131 S _ θ' wt)
  linarith [AuxStruct315.aux_le_lem_7107 (S.aux_sym_7112 t (S.finsetCardDef_74 z T θ)) (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ'))
      (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ)),
    abs_le.1 (hc S hS t ht _ (S.le_of_finset_lem_7 z T θ).1 (S.le_of_finset_lem_7 z T θ).2), S.card_le_of_finset_lem_39 z T θ,
    abs_le.1 (AuxNs4360.aux_le_lem_1186 S (fun β => aux_sym_4076 (aux_sym_325 dep T) β)
      (θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)),
    AuxNs4360.aux_le_lem_6972 ht wt θ', count S t ht _ θ θ' wt (by linarith)]
theorem nnreal_le_lem_69 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ →
    ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : aux_sym_9450.aux_sym_384 dep, 1 / 2 ≤ ω β.1.1) →
    AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (S.nnrealDef_58 ω γ)) (S.aux_decl_364 t (S.submoduleNnrealDef_9 ω γ)) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := aux_le_lem_9133 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, tot⟩ := aux_sym_134 dep C₀
  obtain ⟨C₃, h_step_28926, count⟩ := AuxNs4360.card_le_lem_313 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + C₂ + C₃, min ε₁ ε₂, by positivity,
    lt_min hε₁ hε₂, fun S hS t ht ω γ hω hβ => ?_⟩
  obtain ⟨β, hβ⟩ := hβ
  have h1 : (1 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨β⟩)
  have hb := le_mul_of_one_le_right (zero_le_one.trans h1) (show 1 ≤ S.P.Δ by linarith [S.aux_le_lem_3918])
  have wt : AuxNs4360.aux_sym_7418 fun β : aux_sym_9450.aux_sym_384 dep => (ω β.1.1 : ℝ) :=
    ⟨fun _ => ⟨(ω _).coe_nonneg, by exact_mod_cast hω _⟩, β, by exact_mod_cast hβ⟩
  rw [aux_eq_lem_3923 (S.le_of_nnreal_lem_182 ht ω γ), AuxNs4360.finrank_eq_lem_38]
  linarith [abs_le.1 (hc S (hS.trans (min_le_left ..)) t ht _ (S.le_of_nnreal_lem_146 ω γ).1
      (S.le_of_nnreal_lem_146 ω γ).2), S.le_of_nnreal_lem_139 ω γ,
    abs_le.1 (AuxNs4360.aux_le_lem_1186 S (fun β => ω β.1.1) (γ - 1)),
    abs_le.1 (tot S (hS.trans (min_le_right ..)) t ht), count S t ht _ γ (γ - 1) wt (by linarith),
    mul_le_mul_of_nonneg_right (AuxNs4360.finrank_card_le_of_nnreal_lem S ω γ) (aux_le_lem_9167 (S.aux_decl_164 t))]

end aux_sym_4249.AuxNs4096.AuxNs5507
