import Proofs.General.AuxDefs18
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerMem
import Proofs.Measure.MeasurableMeasureIntegralEq14
import Proofs.IntermediateField.IntermediateFieldLocalizationFinset
set_option autoImplicit false

open MvPolynomial aux_sym_4033 aux_sym_5167 aux_sym_5167.AuxNs5459

namespace aux_sym_7646.B

theorem aux_lem_26144 : AuxNs376.AuxNs6543 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → derivationSubalgebraDef_5 := by
  intro lm aux_sym_572 k E _ _ _ _ T t aux_sym_5862
  have fg : (⊤ : IntermediateField k E).FG := aux_sym_5862 ▸ IntermediateField.fg_adjoin_of_finite t
  obtain ⟨p, τ, tb⟩ := aux_sym_7646.IntermediateFieldLocalizationNs.aux_decl_210 fg
  obtain ⟨M, x, x0, aux_sym_1504, aux_sym_502, aux_sym_1703, aux_sym_1862⟩ := AuxNs4730.aux_decl_134 t aux_sym_5862
  obtain ⟨δ, hδ⟩ := (aux_sym_572 k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, aux_sym_1504, aux_sym_502⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (aux_sym_1504 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.aux_sym_7565 b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, (x 0 / x (b₀ b))⁻¹ = x (b₀ b) := fun b => by rw [x0, one_div, inv_inv]
  choose S s aux_sym_3836 using fun b => aux_sym_9015.aux_sym_3750 (A := Y.aux_sym_7565 b) (P := fun σ => AuxNs4730.aux_sym_6710 δ (fun i => Y.x i / Y.x b) (Y.aux_sym_7565 b) σ) fun q u => by
    obtain ⟨z, a, l, aux_sym_7014, aux_sym_619, -⟩ := h b q u
    exact AuxNs4730.aux_sym_3679 (γ := fun i => Y.x i / Y.x b) (A := Y.aux_sym_7565 b) (fun l => Algebra.subset_adjoin (Set.mem_range_self l)) (aux_sym_9015.aux_decl_178 Y.intermediate_field_fld_3 Y.x_zero (Y.x_ne b)) hδ q (fun i => (aux_sym_7014 i).1) aux_sym_619
  choose z D d1 d2 d3 using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  obtain ⟨B, hB⟩ : ∃ B : (Σ b, S b) → Subalgebra k E, ∀ ν, B ν = Algebra.adjoin k (Set.range (fun i => Y.x i / Y.x ν.1) ∪ {((ν.2.1 : Y.aux_sym_7565 ν.1) : E)⁻¹, (x 0 / x (b₀ ν.1))⁻¹}) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨q, p, fun ν => B (e.symm ν), fun ν => z (e.symm ν), fun ν => D (e.symm ν), fun ν => ?_, fun O o aux_sym_9743 => ?_⟩
  · beta_reduce
    generalize e.symm ν = ν
    obtain ⟨r1, r2, aux_sym_1252, aux_sym_8663⟩ := AuxNs4730.ring (γ := fun i => Y.x i / Y.x ν.1) (A := Y.aux_sym_7565 ν.1) rfl (s ν.1 ν.2.1 ν.2.2).1 ν.2.1.2 (m ν.1 0) (hB ν)
    refine ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.toFinite _), (hB ν).symm⟩, fun a u => ?_, ⟨fg, MeasurableMeasureNs84.aux_decl_210 (aux_sym_572 k E).1 δ τ _ tb hδ (d1 ν), d2 ν⟩,
      fun i => ⟨aux_sym_1252 _ (d3 ν i).1, aux_sym_1252 _ (d3 ν i).2.1, aux_sym_8663 _ (d3 ν i).2.2⟩⟩
    rcases eq_or_ne a 0 with rfl | n
    · exact zero_mem _
    · obtain ⟨i, rfl⟩ := aux_sym_1703 a u n
      rw [w] at r2
      have := mul_mem (r1 (m ν.1 i)) r2
      rwa [div_mul_cancel₀ (x i) (aux_sym_1504 (b₀ ν.1))] at this
  · obtain ⟨b, c⟩ := aux_sym_9015.aux_lem_401 Y.x_ne O o
    obtain ⟨σ, u, v⟩ := aux_sym_3836 b O c
    refine ⟨e ⟨b, σ, u⟩, ?_⟩
    beta_reduce
    rw [e.symm_apply_apply, hB]
    refine fun a => AuxNs4730.aux_sym_60 O o ?_ a
    rintro a (t | rfl | rfl)
    · exact c a (Algebra.subset_adjoin t)
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
    · rw [w]
      exact (aux_sym_1862 (b₀ b)).elim (fun g => g.symm ▸ O.one_mem) fun g => aux_sym_9743 g

end aux_sym_7646.B
