import Proofs.General.AuxLemmas912
import Proofs.Derivation.DerivationMvpolyLaurent
import Proofs.Derivation.DerivationMvpolyPoly37
import Proofs.Derivation.DerivationMvpolyPoly42
import Proofs.MvPolynomial.MvpolyLaurentLinIndepEq

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs3968 AuxNs3968.AuxNs204 DerivationMvpolyNs17 AuxNs3344.AuxNs495

theorem aux_lem_19920 : auxDef_12727 := by
  intro hC R _ _ _ g D hg hs hD hdisc
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) (u : Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)),
      ∃ F, auxDef_10224 (4 * g + 1) (4 * g) (laurentSumDef D t) (aux_decl_601 D u) F := fun t u =>
    (hC.aux_sym_10313.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (aux_lem_30817 hD t)
      (aux_lem_21078 hD u)).2.2.2 g D inferInstance hD (aux_mem_lem_564 t) (aux_mem_lem_1728 u)
  choose F hF using hrel
  have h_step_26873 := MvpolyLaurentNs13.aux_eq_lem_81 hC hD hg hs hdisc F hF
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ h_step_26873 ?_
  rintro ⟨_, ⟨l, rfl⟩⟩
  have aux_sym_4595 := AuxNs4495.mvpoly_localization_of_laurent_lem_2 hC.aux_sym_10313 (by omega) (by omega) hcop (aux_mem_lem_564 l.1) (aux_mem_lem_1728 l.2)
    (aux_lem_30817 hD l.1) (aux_lem_21078 hD l.2) (hF l.1 l.2) fun x hx =>
      DerivationMvpolyNs10.aeval_mem_lem_24 hC.aux_sym_10313 hD (by omega) (by omega) hcop (aux_mem_lem_564 l.1) (aux_mem_lem_1728 l.2)
        (aux_lem_30817 hD l.1) (aux_lem_21078 hD l.2) (hF l.1 l.2) hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact aux_sym_4595

end aux_sym_5167.aux_sym_7962.AuxNs1513
