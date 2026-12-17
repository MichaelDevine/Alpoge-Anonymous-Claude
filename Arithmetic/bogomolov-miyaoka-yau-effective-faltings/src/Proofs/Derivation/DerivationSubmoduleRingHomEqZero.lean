import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.DerivationSubmoduleNs6

open aux_sym_5167.AuxNs6291

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem eq_zero_of_derivation_alg_hom_lem (hL : AuxNs2638) [AuxNs699 k' F'] (hg : 2 ≤ aux_sym_2928 k' F')
    (b : Derivation ℤ F' F') (hb : ∀ c, b (algebraMap k' F' c) = 0)
    (hreg : ∀ P : aux_sym_9762 k' F', P.aux_decl_218 0 (b P.aux_sym_350)) : b = 0 := by
  obtain ⟨x, hx, -⟩ := (inferInstance : AuxNs699 k' F').aux_sym_1031
  have hnc : ∀ c : k', x ≠ algebraMap k' F' c := by
    rintro c rfl
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.aux_sym_4124 k' F' x hnc
  let X : Frame k' F' := ⟨x, D, hD⟩
  let b' : Derivation k' F' F' :=
    { toFun := b
      map_add' := b.map_add
      map_smul' := fun c f => by
        show b (c • f) = c • b f
        rw [Algebra.smul_def, Algebra.smul_def, b.leibniz, hb, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := b.map_one_eq_zero
      leibniz' := b.leibniz }
  have hmul : ∀ f, b f = b x * D f := by
    intro f
    have h := congrArg (fun e : Derivation k' F' F' => e f) (hL.fld_949 k' F' D b' x hD)
    simpa [b'] using h
  have hh : b x = 0 := by
    by_contra aux_sym_8036
    have hmem : b x ∈ aux_sym_2217 k' (-X.K) := by
      rw [hL.aux_sym_3971 k' F']
      intro P
      have hz := P.aux_eq_lem_12895 hL.fld_1474
      obtain ⟨hDz, hK⟩ := X.aux_ne_zero_lem_1183 hL.fld_124 hL.aux_sym_4124 hL.fld_949 hL.fld_1197 P hz
      have aux_sym_8200 : b x * D P.aux_sym_350 ≠ 0 := mul_ne_zero aux_sym_8036 hDz
      have hr := hreg P
      rw [hmul] at hr
      have h0 := (P.aux_iff_lem_967 aux_sym_8200).mp hr
      rw [hL.aux_sym_7194 k' F' P _ _ aux_sym_8036 hDz] at h0
      refine Or.inr ?_
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, hK]
      change 0 ≤ P.aux_sym_61 (b x) + P.aux_sym_61 (X.D P.aux_sym_350) at h0
      omega
    have aux_sym_8921 : (-X.K).aux_sym_377 < 0 := by
      rw [AuxNs84.aux_eq_lem_6122, hL.fld_1093 k' F' X]
      omega
    rw [hL.fld_544 k' F' _ aux_sym_8921, Submodule.mem_bot] at hmem
    exact aux_sym_8036 hmem
  ext f
  rw [hmul, hh, zero_mul, Derivation.zero_apply]

theorem derivation_lem_2 : AuxNs1031 (0 : Derivation ℤ k k) (0 : Derivation ℤ F F) := by
  intro c
  simp

theorem of_ring_hom_lem_158 (hL : AuxNs2638) (hE : auxDef_7923) [AuxNs699 k F] [IsAlgClosed k']
    (i₁ i₂ : k →+* k') (j₁ j₂ : F →+* F') (h₁ : AuxNs5990 i₁ j₁) (h₂ : AuxNs5990 i₂ j₂)
    (hi : ∀ c, ∃ c₀, i₂ c = i₁ c₀) (hg : 2 ≤ aux_sym_2928 k F) (f : F) : j₂ f ∈ Set.range j₁ := by
  obtain ⟨hA, -, hC, hD⟩ := hE
  obtain ⟨h_step_25907, hgen, -, -, -, -, -, -⟩ := hA k F k' F' i₁ j₁ h₁
  have h_step_38247 := (hA k F k' F' i₂ j₂ h₂).2.2.2.2.2.2.2
  have := h_step_25907
  apply hD k F k' F' i₁ j₁ h₁
  intro d' a' ha' h_step_12634
  have hd₁ : ∀ c, d' (i₁ c) = 0 := by
    intro c
    have h := ha' (i₁ c)
    rw [← h₁.comm, h_step_12634] at h
    exact (map_eq_zero_iff (algebraMap k' F') (algebraMap k' F').injective).mp h.symm
  have hd₂ : ∀ c, d' (i₂ c) = i₂ ((0 : Derivation ℤ k k) c) := by
    intro c
    obtain ⟨c₀, hc⟩ := hi c
    rw [hc, hd₁, Derivation.zero_apply, map_zero]
  obtain ⟨a₂, ha₂, hk₂⟩ := h_step_38247 0 0 d' derivation_lem_2 hd₂
  have aux_sym_6647 : ∀ P : aux_sym_9762 k F, P.aux_decl_218 0 ((0 : Derivation ℤ F F) P.aux_sym_350) := fun P => by
    rw [Derivation.zero_apply]
    exact Or.inl rfl
  have h_step_49076 := (hC k F k' F' i₁ j₁ h₁ 0 0 d' a' derivation_lem_2 ha'
    (fun f => by rw [h_step_12634, Derivation.zero_apply, map_zero])).1.mp aux_sym_6647
  have h_step_45150 := (hC k F k' F' i₂ j₂ h₂ 0 0 d' a₂ derivation_lem_2 ha₂ hk₂).1.mp aux_sym_6647
  have hb : ∀ c, (a' - a₂) (algebraMap k' F' c) = 0 := by
    intro c
    rw [Derivation.sub_apply, ha' c, ha₂ c, sub_self]
  have hreg : ∀ P : aux_sym_9762 k' F', P.aux_decl_218 0 ((a' - a₂) P.aux_sym_350) := fun P => by
    rw [Derivation.sub_apply]
    exact P.aux_sym_3675 hL.aux_sym_7194 hL.aux_sym_3120 (h_step_49076 P) (h_step_45150 P)
  have heq : a' = a₂ :=
    sub_eq_zero.mp (eq_zero_of_derivation_alg_hom_lem hL (hgen ▸ hg) _ hb hreg)
  rw [heq, hk₂, Derivation.zero_apply, map_zero]

end aux_sym_5167.AuxNs6291.AuxNs4657.DerivationSubmoduleNs6

namespace aux_sym_5167.AuxNs6291.AuxNs4657

open DerivationSubmoduleNs6

theorem aux_lem_8519 : auxDef_2207 := by
  intro hL _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj hg σ j' hj'
  have h₁ : ∀ f, j' f ∈ Set.range j :=
    of_ring_hom_lem_158 hL hE i (i.comp σ.toRingHom) j j' hj hj' (fun c => ⟨σ c, rfl⟩) hg
  have h₂ : ∀ f, j f ∈ Set.range j' :=
    of_ring_hom_lem_158 hL hE (i.comp σ.toRingHom) i j' j hj' hj (fun c => ⟨σ.symm c, by simp⟩) hg
  have hrange : j'.range = j.range := by
    ext y
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact h₁ f
    · rintro ⟨f, rfl⟩
      exact h₂ f
  let e : F ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => j.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let e' : F ≃+* j'.range := RingEquiv.ofBijective j'.rangeRestrict
    ⟨fun a b h => j'.injective (congrArg Subtype.val h), j'.rangeRestrict_surjective⟩
  let J : F ≃+* F := (e'.trans (RingEquiv.subringCongr hrange)).trans e.symm
  have key : ∀ f, j (J f) = j' f := by
    intro f
    have h := congrArg Subtype.val (e.apply_symm_apply (RingEquiv.subringCongr hrange (e' f)))
    exact h
  refine ⟨J, fun c => j.injective ?_⟩
  rw [key, hj'.comm, hj.comm]
  rfl

end aux_sym_5167.AuxNs6291.AuxNs4657
