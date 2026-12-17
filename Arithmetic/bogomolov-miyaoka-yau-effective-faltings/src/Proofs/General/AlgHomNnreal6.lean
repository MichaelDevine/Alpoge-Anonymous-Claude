import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_25003 : auxDef_2465 := by
  intro G K hT L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 aux_sym_8036
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  obtain ⟨f1, f2, -, aux_sym_9157⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)
  unfold AuxStruct121.aux_decl_49
  generalize S.aux_sym_3399 β = φ at *
  obtain ⟨c₁, aux_sym_6475, -, e1⟩ := (hM.par β).2.2 hβ
  obtain ⟨c₂, h_step_47305, -, e2⟩ := (hM.par φ).2.2 f1
  have aux_sym_9435 : ∀ γ, M.v γ.1 (M.par γ) = 1 := fun γ => (K.coord L Ω F t hB X b S M hM γ).2.2.1
  have nz : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using aux_sym_9435 γ
  have aux_sym_5670 : ∀ γ c, M.par γ * M.par (S.aux_sym_2786 γ) = algebraMap Ω F c →
      M.v (S.aux_sym_2786 γ).1 (M.par γ) = b.1 c ∧ M.v γ.1 (M.par (S.aux_sym_2786 γ)) = b.1 c := fun γ c h =>
    ⟨by rw [← hV.ext (S.aux_sym_2786 γ).1, ← h, map_mul, aux_sym_9435, mul_one], by rw [← hV.ext γ.1, ← h, map_mul, aux_sym_9435, one_mul]⟩
  have aux_sym_9003 := S.other β (S.aux_iff_lem_1779.mp hβ)
  have aux_sym_6212 := S.other φ (S.aux_iff_lem_1779.mp f1)
  let s : S.ι → Ω := fun i => if i = β.1 then 1 else if i = (S.aux_sym_2786 β).1 then c₁⁻¹ else (c₁ * c₂)⁻¹
  have s0 : ∀ i, s i ≠ 0 := fun i => by
    simp only [s]
    split_ifs
    exacts [one_ne_zero, inv_ne_zero aux_sym_6475, inv_ne_zero (mul_ne_zero aux_sym_6475 h_step_47305)]
  have s1 : s β.1 = 1 := if_pos rfl
  have s2 : s (S.aux_sym_2786 β).1 = c₁⁻¹ := (if_neg aux_sym_9003).trans (if_pos rfl)
  have aux_sym_7098 : s (S.aux_sym_2786 φ).1 = c₁⁻¹ := tt ▸ s2
  have aux_sym_9858 : s φ.1 = (c₁ * c₂)⁻¹ := (if_neg aux_sym_8036).trans (if_neg (tt ▸ aux_sym_6212.symm))
  have a1 : M.v β.1 (M.par β)⁻¹ = b.1 (s β.1) := by rw [s1, map_inv₀, aux_sym_9435, inv_one, map_one]
  have a2 : M.v (S.aux_sym_2786 β).1 (M.par β)⁻¹ = b.1 (s (S.aux_sym_2786 β).1) := by rw [s2, map_inv₀, map_inv₀, (aux_sym_5670 β _ e1).1]
  have a3 : M.v (S.aux_sym_2786 φ).1 (c₁ • M.par (S.aux_sym_2786 φ))⁻¹ = b.1 (s (S.aux_sym_2786 φ).1) := by
    rw [aux_sym_7098, map_inv₀, map_inv₀, hV.aux_eq_lem_1998, aux_sym_9435, mul_one]
  have aux_sym_6438 : M.v φ.1 (c₁ • M.par (S.aux_sym_2786 φ))⁻¹ = b.1 (s φ.1) := by
    rw [aux_sym_9858, map_inv₀, map_inv₀, hV.aux_eq_lem_1998, (aux_sym_5670 φ _ e2).2, map_mul]
  have ex : ∀ γ ∈ S.aux_decl_114, ∃ g : F, (M.v γ.1 g = b.1 (s γ.1) ∧ M.v (S.aux_sym_2786 γ).1 g = b.1 (s (S.aux_sym_2786 γ).1)) ∧
      (γ = β ∨ γ = S.aux_sym_2786 β → g = (M.par β)⁻¹) ∧ (γ = φ ∨ γ = S.aux_sym_2786 φ → g = (c₁ • M.par (S.aux_sym_2786 φ))⁻¹) := by
    intro γ hγ
    by_cases p1 : γ = β ∨ γ = S.aux_sym_2786 β
    · refine ⟨_, ?_, fun _ => rfl, fun p2 => False.elim ?_⟩
      · rcases p1 with rfl | rfl
        exacts [⟨a1, a2⟩, ⟨a2, by rwa [S.aux_sym_5386]⟩]
      · rcases p1 with rfl | rfl <;> rcases p2 with h | h
        exacts [f2 h.symm, aux_sym_9003 (tt.symm.trans (congrArg _ h.symm)), aux_sym_6212 (tt.trans (congrArg _ h)),
          f2 (S.aux_sym_9172 h).symm]
    by_cases p2 : γ = φ ∨ γ = S.aux_sym_2786 φ
    · refine ⟨_, ?_, fun h => (p1 h).elim, fun _ => rfl⟩
      rcases p2 with rfl | rfl
      exacts [⟨aux_sym_6438, a3⟩, ⟨a3, by rwa [S.aux_sym_5386]⟩]
    · obtain ⟨g, hg⟩ := (hT L Ω F t hB X b S M hM γ hγ).2 _ _ (s0 γ.1) (s0 (S.aux_sym_2786 γ).1)
      exact ⟨g, hg, fun h => (p1 h).elim, fun h => (p2 h).elim⟩
  choose! g g1 g2 aux_sym_8244 using ex
  obtain ⟨r, -, r1, -⟩ := aux_decl_989 S.aux_sym_2786 S.aux_decl_114 (fun _ => S.aux_sym_1375.mpr) (fun γ _ => S.aux_sym_5386 γ)
    (fun _ => S.aux_iff_lem_1779.mp) (fun _ => True) fun _ _ => .inl trivial
  let H : S.aux_sym_10325 → F := fun γ => if γ ∈ r then g γ else g (S.aux_sym_2786 γ)
  have H0 : ∀ γ ∈ S.aux_decl_114, H (S.aux_sym_2786 γ) = H γ ∧ M.v γ.1 (H γ) = b.1 (s γ.1) := fun γ hγ => by
    by_cases h : γ ∈ r
    · simp only [H, if_pos h, if_neg ((r1 γ hγ).mp h), S.aux_sym_5386]
      exact ⟨trivial, (g1 γ hγ).1⟩
    · simp only [H, if_neg h, if_pos (not_not.mp ((r1 γ hγ).not.mp h))]
      exact ⟨trivial, by simpa only [S.aux_sym_5386] using (g1 _ (S.aux_sym_1375.mpr hγ)).2⟩
  have H1 : H β = (M.par β)⁻¹ := by
    simp only [H, g2 β hβ (.inl rfl), g2 _ (S.aux_sym_1375.mpr hβ) (.inr rfl), ite_self]
  have H2 : H φ = (c₁ • M.par (S.aux_sym_2786 φ))⁻¹ := by
    simp only [H, aux_sym_8244 φ f1 (.inl rfl), aux_sym_8244 _ (S.aux_sym_1375.mpr f1) (.inr rfl), ite_self]
  have inv : ∀ γ : S.aux_sym_10325, γ.2.aux_sym_61 (M.red γ.1 (M.par γ)⁻¹) = -1 := fun γ => by
    rw [hV.aux_eq_lem_11444 (aux_sym_9435 γ), γ.2.aux_eq_lem_15486 hC.aux_sym_7194 ((hV.aux_iff_lem_2068 (aux_sym_9435 γ).le).mp (aux_sym_9435 γ)), (hM.par γ).2.1]
  have cF : algebraMap Ω F c₁ ≠ 0 := (map_ne_zero _).mpr aux_sym_6475
  refine ⟨s, H, s0, s1, ?_, H0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [aux_sym_9858, map_inv₀, aux_eq_lem_503, map_mul, aux_lem_10854 ((map_ne_zero _).mpr aux_sym_6475) ((map_ne_zero _).mpr h_step_47305), AuxStruct121.aux_sym_272,
      AuxStruct121.aux_sym_272, (aux_sym_5670 β _ e1).1, (aux_sym_5670 φ _ e2).1]
  · rw [H1, x.aux_eq_lem_15486 hC.aux_sym_7194 (nz β), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx, neg_zero]
  · rw [H2, x.aux_eq_lem_15486 hC.aux_sym_7194 (smul_ne_zero aux_sym_6475 (nz _)), Algebra.smul_def,
      x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 aux_sym_6475,
      (K.clear L Ω F t hB X b S M hM _).2.1 (S.aux_sym_1375.mpr f1) x (M.aux_sym_5876.mpr hx), neg_zero]
  · rw [AuxStruct121.aux_sym_2528, s1, H1, inv_one, one_smul, inv]
  · rw [AuxStruct121.aux_sym_2528, s2, (H0 β hβ).1, H1, inv_inv, Algebra.smul_def, ← e1, mul_comm, inv_mul_cancel_left₀ (nz β),
      (hM.par _).2.1]
  · rw [AuxStruct121.aux_sym_2528, aux_sym_7098, (H0 φ f1).1, H2, inv_inv, smul_inv₀, smul_inv_smul₀ aux_sym_6475, inv]
  · rw [AuxStruct121.aux_sym_2528, aux_sym_9858, H2, inv_inv, smul_inv₀, mul_comm, mul_smul, smul_inv_smul₀ aux_sym_6475, Algebra.smul_def, ← e2,
      mul_inv_cancel_right₀ (nz _), (hM.par _).2.1]

end aux_sym_5167.AuxNs6291.AuxNs2339
