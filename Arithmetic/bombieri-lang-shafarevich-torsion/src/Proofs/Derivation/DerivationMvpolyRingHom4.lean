import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationPolyMatrixIff
set_option autoImplicit false
set_option linter.style.haveILetI false

open MvPolynomial aux_sym_7646.DerivationPolyNs3 in
theorem aux_sym_7646.aux_lem_5416 : AuxStruct3 → AuxStruct32 → AuxNs324 → AuxNs6310 → ringHomDef_36 → auxDef_1943 := by
  intro o u aux_sym_6944 aux_sym_3749 up s N n d a b p E _ _ τ δ₀ F a0 aux_sym_3389 _ aux_sym_3431 aux_sym_5355 R _ _ l S x D pt aux_sym_7426 r ψ aux_sym_5256
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 E).injective
  obtain ⟨s₁, aux_sym_8248⟩ := aux_sym_3749 E R r ψ aux_sym_7426 aux_sym_5256
  refine ⟨s₁ + 4, fun L _ _ _ _ ι aux_sym_9569 w => by_contra fun h => ?_⟩
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 L).injective
  letI : Algebra aux_sym_4014 R := ((algebraMap E R).comp (algebraMap aux_sym_4014 E)).toAlgebra
  haveI : IsScalarTower aux_sym_4014 E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have aux_sym_6612 := aux_sym_5256.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (u.aux_sym_2442 aux_sym_4014 E R pt.frame.fg aux_sym_7426 r ψ aux_sym_5256 (Fin (s₁ + 4)) L ι aux_sym_9569).2.2 (by simp) e
  obtain ⟨Ω, _, _, j, hj, t⟩ := aux_decl_202 (K := aux_sym_9017.Φ aux_sym_4014 ψ ι) h
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨g, aux_sym_6713, hg⟩ := aux_decl_68 (algebraMap L Ω) j M0
  obtain ⟨R', _, _, i', j', li, aux_sym_6083⟩ := aux_sym_8248 L Ω _ ι (algebraMap L Ω) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ aux_sym_6612)) aux_sym_9569 aux_sym_6713 fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj ⟨_, m a⟩) q
  have hom := ((o.aux_sym_6351 s N d).2 E F aux_sym_3431.aux_sym_3079).1
  have tm : ∀ φ : E →+* Ω, aux_sym_10091 φ (aux_sym_6351 d F) = aux_sym_6351 d (map φ F) := fun φ => by
    obtain ⟨ε, -, hε⟩ := (o.aux_sym_6351 s N d).1
    refine funext fun β => MvPolynomial.ext _ _ fun α => ?_
    rw [hε, aux_sym_10091, coeff_map, coeff_map, hε]
  obtain ⟨D1, p1⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ i' aux_sym_7426 li
  obtain ⟨D2, p2⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ j' aux_sym_7426 aux_sym_6083
  rw [tm] at p1 p2
  obtain ⟨δ, hδ⟩ := (o.aux_sym_7306 L Ω).2.1 1 (fun _ => j (algebraMap E L w)) (algebraicIndependent_unique_type_iff.2 t)
  have aux_sym_7769 : ∀ (φ : E →+* Ω) α, (derivationCoeffSumDef (δ 0) (map φ F)).coeff α = δ 0 (φ (F.coeff α)) := fun φ α => by
    obtain ⟨-, -, -, -, -, -, -, -, -, m⟩ := o.aux_sym_6299 s N Ω (map φ F)
    rw [(m L (δ 0)).1, coeff_map]
  obtain ⟨Y, hY⟩ := aux_sym_6944 s N n d a b L Ω R' _ _ l l S S _ _ D1 D2 (δ 0) a0 aux_sym_3389 (((o.fld_484 s N n d a b E F).2 Ω _).2 aux_sym_3431)
    (((o.fld_484 s N n d a b E F).2 Ω _).2 aux_sym_3431) p1 p2 (MvPolynomial.ext _ _ fun α => (aux_sym_7769 _ α).trans ((δ 0).map_algebraMap _))
  letI : Algebra E Ω := (j.comp (algebraMap E L)).toAlgebra
  refine one_ne_zero ((hδ 0 0).symm.trans ((Module.forall_dual_apply_eq_zero_iff E _).1 fun f => ?_))
  obtain ⟨D', hD⟩ := aux_decl_44 (k := aux_sym_4014) (E := E) (δ 0) (fun c => by
    show δ 0 (j (algebraMap E L (algebraMap aux_sym_4014 E c))) = 0
    rw [← IsScalarTower.algebraMap_apply, show j (algebraMap aux_sym_4014 L c) = algebraMap L Ω (algebraMap aux_sym_4014 L c) from hj ⟨_, (aux_sym_9017.Φ aux_sym_4014 ψ ι).algebraMap_mem c⟩,
      Derivation.map_algebraMap]) f
  have z := aux_sym_5355 D' (Y.map f) (MvPolynomial.ext _ _ fun α => by
    obtain ⟨-, -, -, -, -, m1, aux_sym_1112, -, -, aux_sym_9946⟩ := o.aux_sym_6299 s N E F
    obtain ⟨-, -, -, -, -, -, aux_sym_3185, -⟩ := o.aux_sym_6299 s N Ω (map (j.comp (algebraMap E L)) F)
    have c := aux_sym_7769 (j.comp (algebraMap E L)) α
    rw [hY, aux_sym_3185 Y (fun _ => α) (l, l), (m1 Ω _).2.2.1] at c
    rw [(aux_sym_9946 aux_sym_4014 D').1, aux_sym_1112 (Y.map f) (fun _ => α) (l, l), hD]
    refine (congrArg f c.symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul f _ (Y q.1 q.2))
  exact (hD w).symm.trans (by rw [z]; rfl)
