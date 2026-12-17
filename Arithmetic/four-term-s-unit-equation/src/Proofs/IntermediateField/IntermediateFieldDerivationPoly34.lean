import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace AuxNs4907
open Polynomial IntermediateField

theorem fin {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : aux_decl_799 D α x y) : FiniteDimensional K⟮x⟯ F := by
  let L := K⟮x⟯
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
  let aux_sym_2846 : L := ⟨x, hx⟩
  let P : L[X] := X ^ 2 + C (algebraMap K L α * aux_sym_2846 + 1) * X - C (aux_sym_2846 ^ 3)
  have hP : P.Monic := by
    simp only [P]
    monicity!
  have hy : IsIntegral L y := by
    refine ⟨P, hP, ?_⟩
    simp only [P, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_pow]
    have e1 : algebraMap L F aux_sym_2846 = x := rfl
    have e2 : algebraMap L F (algebraMap K L α) = algebraMap K F α := rfl
    simp only [map_add, map_mul, map_pow, map_one, e1, e2]
    linear_combination h.eq
  have htop : L⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact h.gen
  have := IntermediateField.adjoin.finiteDimensional hy
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem aux_sym_5632 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} {α : K} {x y : F} (h : aux_decl_799 D α x y) : AuxNs699 K F := by
  refine ⟨⟨x, h.free, fin h⟩, fun z hz => ?_⟩
  have hi : IsIntegral K z := hz.isIntegral
  have h1 : (minpoly K z).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
    exact natDegree_eq_of_degree_eq_some this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

end AuxNs4907

theorem AuxNs4907 : auxDef_3487 := by
  intro h_step_34412 h_step_47929 h_step_1970 h_step_48755 h_step_54912 h_step_51578 p _ k L _ _ _ _ e f t y hp3 hsq aux_sym_8921 h_step_3655
  obtain ⟨F, h_step_43354, iA, D, j, κ, E, ⟨α, x, y', hT, hD⟩, hj, hκ, hDE, aux_sym_7039⟩ :=
    h_step_47929 p k L e f t y hp3 hsq aux_sym_8921 h_step_3655
  refine ⟨F, h_step_43354, iA, D, j, κ, E, fun hp2 => ?_, hj, hκ, hDE, aux_sym_7039⟩
  have h_step_19903 : α ^ 3 ≠ 27 := by
    rcases hT with ⟨_, h2⟩ | h1
    · intro h0
      rw [h0, sub_self, norm_zero] at h2
      exact zero_ne_one h2
    · intro h0
      have hn : ‖α‖ ^ 3 ≤ 1 := by
        rw [← norm_pow, h0]
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ h1 (by norm_num)
      linarith
  have h_step_53365 : aux_decl_37 D := h_step_1970 p F D α x y' hD h_step_19903
  have hC : AuxNs699 (PadicAlgCl p) F := AuxNs4907.aux_sym_5632 hD
  obtain ⟨l, hl⟩ := h_step_34412 p
  obtain ⟨A, hA⟩ : ∃ A : AuxStruct20 l D, A.AuxNs3805 := by
    rcases hT with ⟨h1, h2⟩ | h1
    · exact h_step_48755 p F D l α x y' hl hD h1 h2
    · exact h_step_54912 p F D l α x y' hl hD h1
  exact ⟨h_step_53365, hC, h_step_51578 p F D hp2 l A hA h_step_53365⟩

end aux_sym_5167.AuxNs1603
