import Proofs.General.AuxDefs6
import Proofs.Derivation.DerivationMvpolyMatrixEq28

set_option autoImplicit false
open MvPolynomial
namespace aux_sym_7646
open aux_sym_6115 in
theorem aux_lem_19068 : derivationMatrixDetDef_13 := by
  intro s N d A _ G h
  have t : ∀ β, aux_sym_6351 d (aux_sym_3187 G) β = _ := fun β => aux_sym_5862 G β.1
  refine ⟨fun γ m => ?_, aux_sym_144 G, fun β => ?_, fun γ r => ?_, fun α => ⟨aux_decl_215 α, (aux_decl_368 G _).trans (congrArg Matrix.det (Matrix.ext fun j l => ?_))⟩, aux_sym_378 G, fun _ _ => aux_decl_78 G, ac G,
    fun _ _ _ D => aux_sym_7769 G D⟩
  · have e := aux_sym_377 G h (((aux_decl_368 G γ).symm.trans_ne (mem_support_iff.1 m)))
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩, e⟩
    rw [Fintype.sum_prod_type]
    simp [e]
  · rw [t]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [show (aux_sym_3187 G).coeff γ = _ from aux_decl_368 G γ]
    by_cases z : (aux_decl_411 G γ).det = 0
    · rw [z, zero_smul]
      exact zero_mem _
    · rw [aux_decl_76]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨aux_decl_215 fun i => γ.curry (l.succAbove i),
        Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩, t _⟩)
      have e : ∀ i, ∑ x, (aux_decl_215 fun i => γ.curry (l.succAbove i)) (i, x) = d := fun i =>
        (Finset.sum_congr rfl fun x _ => DFunLike.congr_fun (aux_eq_lem_8631 (fun i => γ.curry (l.succAbove i)) i) x).trans (aux_sym_377 G h z _)
      rw [Fintype.sum_prod_type]
      simp [e]
  · rw [aux_decl_411, Matrix.of_apply, aux_eq_lem_8631, Matrix.of_apply]
end aux_sym_7646
