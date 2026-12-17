module
public import Proofs.WittVector.WittMvpolyPolyNeZero2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_26882 : wittMvpolyPrimeDef_43 := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := witt_mvpoly_ne_zero_of_prime_lem p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : wittMvpolyPrimeDef_30 p n F = eval₂Hom (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))))
      (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) (MvPolynomial.map (Int.castRingHom (WittVector p (aux_sym_1256.aux_sym_7932 p))) F) := by
    rw [wittMvpolyPrimeDef_30, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have aux_sym_3246 : wittMvpolyPrimeDef_30 p n F = ∏ i, wittAlgHomPrimeDef_5 p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [wittAlgHomPrimeDef_5]
  rw [aux_sym_3246]

end aux_sym_5167.AuxNs191
