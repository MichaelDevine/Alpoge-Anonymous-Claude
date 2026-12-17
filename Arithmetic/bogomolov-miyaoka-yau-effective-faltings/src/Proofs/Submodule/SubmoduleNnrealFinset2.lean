import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem aux_lem_8779 : auxDef_732 := by
  intro AuxStruct114 K nm cn L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have cl := AuxStruct114.aux_sym_5632
  obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
  have z0 := fun i => (K.vertex L Ω F t ht C.X b S M hM.pre i).2.2
  have e := fun n hn q hq => (cn L Ω F t ht C.X b S M hM.pre n hn q hq).2
  refine ⟨?_, fun n' hn' q hq q' hq' => ?_⟩
  · obtain ⟨r, q, hq, hon⟩ := hM.dim (fun i => (C.X.D (M.z i) ^ n)⁻¹) (C.X.R n 0)
      (fun h => inv_ne_zero (zpow_ne_zero n (z0 S.pos.some)) (congrFun h _)) (cl.fld_1753 _ _ _)
    refine ⟨r, q, hq, fun a => ?_⟩
    rw [← hon a, AuxNs409.ν, e n hn _ (hq ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))]
    simp only [AuxStruct121.aux_sym_4658, div_eq_mul_inv]
  · have m : q * q' ∈ C.X.R (n + n') 0 := (aux_iff_lem_444 cl).2 fun P =>
      P.aux_lem_27824 (le_of_eq (by simp; ring)) (P.aux_sym_1014 cl.aux_sym_7194 ((aux_iff_lem_444 cl).1 hq P) ((aux_iff_lem_444 cl).1 hq' P))
    refine ⟨m, ?_⟩
    rw [AuxNs409.ν, AuxNs409.ν, AuxNs409.ν, e _ (by omega) _ m, e n hn q hq, e n' hn' q' hq']
    refine Finset.sup_le fun i hi => ?_
    rw [AuxStruct121.aux_sym_4658, zpow_add₀ (z0 i), mul_div_mul_comm, map_mul]
    exact mul_le_mul' (Finset.le_sup (f := fun i => M.aux_sym_4658 C.X n i q) hi)
      (Finset.le_sup (f := fun i => M.aux_sym_4658 C.X n' i q') hi)

end aux_sym_5167.AuxNs6291.AuxNs6143
