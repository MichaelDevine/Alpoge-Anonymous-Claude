import Proofs.NumberField.NumberFieldMvpolyMatrix103

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs8

open MvPolynomial Module

namespace AuxNs2965

def aux_sym_1286 (F : Type) [Field F] (q D : ℕ) : MvPolynomial (Fin q) F →ₗ[F] (auxDef_1897 q D → F) :=
  LinearMap.pi fun ν => lcoeff F ν.1

theorem aux_eq_lem_3751 {q D : ℕ} {ν : Fin q →₀ ℕ} (h : ν ∈ auxDef_1897 q D) : ν.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finset.Nat.mem_antidiagonalTuple] at ht
  rw [Finsupp.degree_eq_sum]
  simpa using ht

theorem submodule_eq_of_mvpoly_lem {F : Type} [Field F] {q D : ℕ} {β : Type} (e : β → MvPolynomial (Fin q) F)
    (h_step_26873 : ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) :
    Submodule.span F (Set.range (aux_sym_1286 F q D ∘ e)) = ⊤ := by
  rw [Set.range_comp, Submodule.span_image, eq_top_iff, ← (Pi.basisFun F (auxDef_1897 q D)).span_eq,
    Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  refine ⟨monomial ν.1 1, h_step_26873 _ (isHomogeneous_monomial _ (aux_eq_lem_3751 ν.2)), ?_⟩
  ext ν'
  change (monomial ν.1 (1 : F)).coeff ν'.1 = Pi.basisFun F (auxDef_1897 q D) ν ν'
  rw [coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
  split_ifs with aux_sym_1515 hsub hsub
  · rfl
  · exact absurd (Subtype.ext aux_sym_1515.symm) hsub
  · exact absurd (congrArg Subtype.val hsub).symm aux_sym_1515
  · rfl

end AuxNs2965

open AuxNs2965 in
theorem aux_lem_23059 : AuxNs2965 := by
  intro F _ q D β e _ h_step_26873
  obtain ⟨κ, a, -, aux_sym_2720, hli⟩ := exists_linearIndependent' F (aux_sym_1286 F q D ∘ e)
  have htop : Submodule.span F (Set.range ((aux_sym_1286 F q D ∘ e) ∘ a)) = ⊤ :=
    aux_sym_2720.trans (submodule_eq_of_mvpoly_lem e h_step_26873)
  let σ := (Pi.basisFun F (auxDef_1897 q D)).indexEquiv (Basis.mk hli htop.ge)
  refine ⟨a ∘ σ, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun μ ν : auxDef_1897 q D => (e ((a ∘ σ) μ)).coeff ν).row :=
    hli.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

end aux_sym_5167.AuxNs409.AuxNs8
