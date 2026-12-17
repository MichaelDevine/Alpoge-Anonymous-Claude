import Proofs.Finset.FinsetEq3

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open scoped Classical

open FinsetNs3 in
theorem aux_lem_10699 : auxDef_13124 := by
  intro _ _ aux_sym_10652 hSM L Ω F _ _ _ _ _ _ t hB X b S M hM T D sp p hT _ aux_sym_3171
  have h_step_26621 : ∀ (f : F) (γ γ' : S.aux_sym_10325), γ = γ' → γ.2.aux_sym_61 (M.red γ.1 f) = γ'.2.aux_sym_61 (M.red γ'.1 f) := by
    rintro f _ _ rfl; rfl
  have h_step_20081 : ∀ β : D.auxDef_223.aux_sym_10325, (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T → S.val (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ≤ 2 := by
    intro β hj
    have := (hT.small _ hj).2
    omega
  refine ⟨fun β a c c' h1 h2 => ?_, fun w hw => ?_⟩
  · have hs : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.next T (S.aux_sym_4038 T β) := D.spec β
    have h2' : M.v (S.aux_sym_4038 T (D.aux_sym_2786 β)).1 (c' • a) = 1 := h2
    by_cases hj : (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T
    · have hf : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.aux_sym_3399 (S.aux_sym_4038 T β) := hs.trans (aux_eq_lem_306 hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.aux_sym_310 D sp p).Over x β), x.aux_sym_61 a) =
          ∑ᶠ (x) (_ : M.aux_sym_348 (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 x), x.aux_sym_61 a :=
        finsum_congr fun x => by rw [propext ((aux_sym_3171 β x).trans (iff_of_eq (if_pos hj)))]
      have hn : β ∈ D.auxDef_223.aux_decl_114 ↔ S.aux_sym_3399 (S.aux_sym_4038 T β) ≠ S.aux_sym_4038 T β := by
        rw [D.auxDef_223.aux_iff_lem_1779]
        constructor
        · intro h e; apply h; apply aux_sym_10854; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.aux_sym_4038 T) e
      rw [hsum, aux_sym_10652 L Ω F t hB X b S M hM _ (aux_sym_4272 (η := S.aux_sym_4038 T β) β.1.2 hj) (h_step_20081 β hj) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.auxDef_223.aux_decl_114
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (h_step_26621 _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
    · have hf : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.aux_sym_2786 (S.aux_sym_4038 T β) := hs.trans (aux_eq_lem_1853 hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.aux_sym_310 D sp p).Over x β), x.aux_sym_61 a) =
          ∑ᶠ (x) (_ : M.Over x (S.aux_sym_4038 T β)), x.aux_sym_61 a :=
        finsum_congr fun x => by rw [propext ((aux_sym_3171 β x).trans (iff_of_eq (if_neg hj)))]
      have hn : β ∈ D.auxDef_223.aux_decl_114 ↔ S.aux_sym_4038 T β ∈ S.aux_decl_114 := by
        rw [D.auxDef_223.aux_iff_lem_1779, S.aux_iff_lem_1779]
        constructor
        · intro h e; apply h; apply aux_sym_10854; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.aux_sym_4038 T) e
      rw [hsum, hM.slope (S.aux_sym_4038 T β) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.auxDef_223.aux_decl_114
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (h_step_26621 _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
  · obtain ⟨γ, hγ⟩ := hM.centre w hw
    have aux_sym_2452 : ∀ h_step_18614 : S.aux_sym_10325, h_step_18614.1 ∈ T → M.AuxStruct4 h_step_18614 = M.AuxStruct4 γ → ∃ β, ∀ a ∈ (M.aux_sym_310 D sp p).AuxStruct4 β, w a ≤ 1 := by
      intro h_step_18614 h0 hO
      obtain ⟨δ, hδ, aux_sym_6035⟩ := aux_lem_17329 hT h0
      have h_step_50908 : δ.1 ∈ T := by rw [aux_sym_6035]; exact h0
      refine ⟨aux_sym_4357 (γ := S.aux_sym_2786 δ) (hT.aux_sym_6434 δ hδ h_step_50908), fun a ha => ?_⟩
      obtain ⟨aux_sym_4153, aux_sym_2090, aux_sym_8664⟩ := ha
      have hj : (S.aux_sym_2786 (S.aux_sym_2786 δ)).1 ∈ T := by rw [S.aux_sym_5386]; exact h_step_50908
      have hj' : (S.aux_sym_2786 (S.aux_sym_4038 T (aux_sym_4357 (γ := S.aux_sym_2786 δ) (hT.aux_sym_6434 δ hδ h_step_50908)))).1 ∈ T := hj
      have hf : S.aux_sym_4038 T (D.aux_sym_2786 (aux_sym_4357 (γ := S.aux_sym_2786 δ) (hT.aux_sym_6434 δ hδ h_step_50908))) = S.aux_sym_3399 (S.aux_sym_2786 δ) :=
        (D.spec _).trans (aux_eq_lem_306 hj')
      have h_step_38136 : M.v (S.aux_sym_3399 (S.aux_sym_2786 δ)).1 a ≤ 1 := by
        have := aux_sym_8664
        change M.v (S.aux_sym_4038 T (D.aux_sym_2786 (aux_sym_4357 (γ := S.aux_sym_2786 δ) (hT.aux_sym_6434 δ hδ h_step_50908)))).1 a ≤ 1 at this
        rwa [hf] at this
      have h_step_14244 : ∀ x, M.aux_sym_348 (S.aux_sym_2786 (S.aux_sym_2786 δ)).1 x → x.aux_decl_218 0 a := fun x hx =>
        aux_sym_4153 x (((aux_sym_3171 _ x).trans (iff_of_eq (if_pos hj'))).mpr hx)
      have hmem := hSM L Ω F t hB X b S M hM (S.aux_sym_2786 δ) (S.aux_sym_1375.mpr hδ) (h_step_20081 _ hj') a h_step_14244 aux_sym_2090 h_step_38136 h_step_18614
        (by rw [S.aux_sym_5386, aux_sym_6035])
      rw [hO] at hmem
      exact hγ a hmem
    by_cases h1 : γ.1 ∈ T
    · exact aux_sym_2452 γ h1 rfl
    by_cases h2 : (S.aux_sym_2786 γ).1 ∈ T
    · exact aux_sym_2452 (S.aux_sym_2786 γ) h2 (M.aux_lem_29337 γ)
    refine ⟨aux_sym_4357 (γ := γ) h1, fun a ha => ?_⟩
    obtain ⟨aux_sym_4153, aux_sym_2090, aux_sym_8664⟩ := ha
    have h2' : (S.aux_sym_2786 (S.aux_sym_4038 T (aux_sym_4357 (γ := γ) h1))).1 ∉ T := h2
    have hf : S.aux_sym_4038 T (D.aux_sym_2786 (aux_sym_4357 (γ := γ) h1)) = S.aux_sym_2786 γ := (D.spec _).trans (aux_eq_lem_1853 h2')
    have h_step_38136 : M.v (S.aux_sym_2786 γ).1 a ≤ 1 := by
      have := aux_sym_8664
      change M.v (S.aux_sym_4038 T (D.aux_sym_2786 (aux_sym_4357 (γ := γ) h1))).1 a ≤ 1 at this
      rwa [hf] at this
    exact hγ a ⟨fun x hx => aux_sym_4153 x (((aux_sym_3171 _ x).trans (iff_of_eq (if_neg h2'))).mpr hx), aux_sym_2090, h_step_38136⟩

end aux_sym_5167.AuxNs6291.AuxNs2339
