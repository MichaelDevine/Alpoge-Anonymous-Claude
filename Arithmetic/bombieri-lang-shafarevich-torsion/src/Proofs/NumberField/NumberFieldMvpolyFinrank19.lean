import Proofs.Galois.GaloisIntermediateFieldNumberField17

set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain Module

namespace aux_sym_4033.aux_sym_7037

theorem aux_lem_19686 : computableDef_20 → auxDef_12900 → derivationMvpolyMatrixDef_4 → numberFieldIdealFinsetDef_2 → numberFieldFinrankAlgHomDef_4 → finrankCoeffDef_2 → numberFieldMvpolyFinrankDef_57 := by
  intro _ aux_sym_3452 aux_sym_6682 aux_sym_3428 sh aux_sym_9440
  obtain ⟨c, cc, hc⟩ := aux_sym_9440
  refine ⟨fun σ => c σ + 1, Computable.succ.comp cc, fun n d d3 K _ _ S F hF aux_sym_10448 => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have aux_sym_3759 := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) d3 K _ (map (algebraMap _ K) F) aux_sym_3759
    (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (aux_sym_3428.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (aux_sym_3428.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((aux_sym_6682 n _ F).2.2.2.2.2.1 O _).2.2.2.2 aux_sym_10448⟩
  have aux_sym_10678 : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 aux_sym_3759
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have aux_sym_918 := one_le_mul_of_one_le_of_one_le aux_sym_10678 D1
  have b := aux_sym_3452 (c (n + d)) 0 (finrank ℚ K) 0 0 _ 0 finrank_pos aux_sym_918
  refine ⟨g, fun α => ((sh K _).2.1 _ (aux_sym_918.trans b.1) (hg α)).trans (b.2.2.2.2.2.2.2.2.trans_eq ?_)⟩
  rw [Real.log_mul (one_pos.trans_le aux_sym_10678).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m), aux_sym_4033.aux_sym_7037.aux_decl_449, add_assoc]

end aux_sym_4033.aux_sym_7037
