import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_31113 : auxDef_1206 := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM
  have hC := T.aux_sym_6199.aux_sym_5632
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have aux_sym_3452 := hb L Ω F t₀ hB X b S M hM
  have id := hI L Ω F t₀ hB X b S M hM
  have de := h1 L Ω F t₀ hB X b S M hM
  have e : ∀ a a' g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) + -(a' * g ^ 7) * (g * X.D (a * g ^ 7)) := fun a a' g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  refine ⟨fun φ hφ => ⟨(aux_sym_3452 15).2.2.1 (aux_subset_lem_163 ?_ hφ), fun β hβ => ?_⟩, fun a ha a' ha' β => ?_⟩
  · rintro _ ⟨a, ha, a', ha', rfl⟩
    refine aux_mem_lem_519 (((aux_sym_3452 15).1 _).mpr fun β => ?_)
    have m := ((aux_sym_3452 7).1 a).mp ha β
    have m' := ((aux_sym_3452 7).1 a').mp ha' β
    exact e .. ▸ (M.ring hC β).add_mem (mul_mem m (de β _ m').1) (mul_mem (neg_mem m') (de β _ m).1)
  · obtain ⟨-, aux_sym_3336, aux_sym_7167, aux_sym_4350, -⟩ := id β
    refine aux_lem_31439 (fun φ => auxDef_5431 M β (φ * M.gen X β ^ 15)) (by simpa) ?_ (fun a a' h h' => add_mul a a' _ ▸ aux_sym_7167 _ _ h h')
      (fun c a hc h => ?_) hφ
    · rintro _ ⟨a, ha, a', ha', rfl⟩
      have m := ((aux_sym_3452 7).1 a).mp ha β
      have m' := ((aux_sym_3452 7).1 a').mp ha' β
      exact e .. ▸ aux_sym_7167 _ _ (aux_sym_4350 _ m _ ((de β _ m').2 hβ)) (aux_sym_4350 _ ((M.ring hC β).neg_mem m') _ ((de β _ m).2 hβ))
    · rw [Algebra.smul_def, mul_assoc]
      exact aux_sym_4350 _ (M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hM.toAuxStruct159 β hc) _ h
  have m := ((aux_sym_3452 7).1 a).mp ha β
  have m' := ((aux_sym_3452 7).1 a').mp ha' β
  have n' := (M.ring hC β).neg_mem m'
  obtain ⟨r1, r2⟩ := h2 L Ω F t₀ hB X b S M hM β _ m'
  have g1 := (hm.value β _ m).1
  have g2 : β.2.aux_decl_218 (if β ∈ S.aux_decl_114 then 1 else 0) (M.red β.1 (M.gen X β * X.D (a * M.gen X β ^ 7))) := by
    split_ifs with h
    · exact (aux_sym_9762.aux_iff_lem_8 _ hC (hm.value β _ (de β _ m).1).1).mp ((id β).2.2.2.2.1 _ ((de β _ m).2 h)).2
    · exact (hm.value β _ (de β _ m).1).1
  simp only [aux_decl_441]
  rw [e, hM.aux_sym_3771 _ _ _ (hM.aux_le_lem_6363 m.2.1 (de β _ m').1.2.1) (hM.aux_le_lem_6363 n'.2.1 (de β _ m).1.2.1),
    hM.aux_sym_6601 _ _ _ m.2.1 (de β _ m').1.2.1, hM.aux_sym_6601 _ _ _ n'.2.1 (de β _ m).1.2.1, hM.aux_eq_lem_4339 m'.2.1]
  refine ⟨fun aux_sym_5336 aux_sym_5555 => ?_, fun hn k => hC.aux_sym_3120 _ _ _ _ _ _ (by simpa using β.2.aux_sym_1014 hC.aux_sym_7194 g1 (r2 hn k))
    (by simpa using β.2.aux_sym_1014 hC.aux_sym_7194 (β.2.aux_sym_7075 hC.aux_sym_7194 k) (hm.value β _ (de β _ m).1).1)⟩
  obtain ⟨s0, s1⟩ := r1 aux_sym_5555
  have a0 : M.red β.1 (a * M.gen X β ^ 7) ≠ 0 := fun h => aux_sym_5336 ((aux_sym_9762.aux_iff_lem_8 _ hC g1).mpr (.inl h))
  have aux_sym_9003 := hC.aux_sym_7194 _ _ β.2 _ _ a0 s0
  rw [(aux_sym_9762.aux_iff_lem_31 _ hC a0 g1).mp aux_sym_5336, s1, zero_add] at aux_sym_9003
  rcases β.2.aux_sym_1014 hC.aux_sym_7194 (β.2.aux_sym_7075 hC.aux_sym_7194 (.inr aux_sym_5555.ge)) g2 with h | h
  · rw [h, add_zero]
    exact ⟨mul_ne_zero a0 s0, aux_sym_9003⟩
  · refine ⟨fun h' => ?_, (β.2.aux_lem_25731 hC (mul_ne_zero a0 s0) (by omega)).trans aux_sym_9003⟩
    rw [eq_neg_of_add_eq_zero_left h', β.2.aux_sym_285 hC.aux_sym_7194] at aux_sym_9003
    omega

end aux_sym_5167.AuxNs6225.Loc
