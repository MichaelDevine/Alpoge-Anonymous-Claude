import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem of_finsupp_lem_3 (hI : auxDef_4706) (hM : auxDef_6758) (hP : auxDef_7035)
    {A : AuxNs84 k F} {P : aux_sym_9762 k F} {f : F} (hf : f ∈ aux_sym_2217 k (A + Finsupp.single P 1)) :
    P.aux_decl_218 0 (f * P.aux_sym_350 ^ (A P + 1)) := by
  have h := (hI k F _ f).mp hf P
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h
  by_cases aux_sym_706 : f = 0
  · exact Or.inl (by simp [aux_sym_706])
  have ht := P.aux_ne_zero_lem_266 hP
  right
  rw [hM k F P _ _ aux_sym_706 (zpow_ne_zero _ ht), P.aux_eq_lem_11419 hM ht, P.aux_eq_lem_12895 hP]
  rcases h with h | h
  · exact absurd h aux_sym_706
  · linarith

private theorem mem_of_finsupp_lem_3 (hI : auxDef_4706) (hM : auxDef_6758) (hP : auxDef_7035)
    {A : AuxNs84 k F} {P : aux_sym_9762 k F} {f : F} (hf : f ∈ aux_sym_2217 k (A + Finsupp.single P 1))
    (aux_sym_3753 : P.aux_decl_218 1 (f * P.aux_sym_350 ^ (A P + 1))) : f ∈ aux_sym_2217 k A := by
  by_cases aux_sym_706 : f = 0
  · rw [aux_sym_706]
    exact Submodule.zero_mem _
  rw [hI k F]
  intro Q
  by_cases hQ : Q = P
  · subst hQ
    have ht := Q.aux_ne_zero_lem_266 hP
    right
    rcases aux_sym_3753 with h | h
    · exact absurd h (mul_ne_zero aux_sym_706 (zpow_ne_zero _ ht))
    rw [hM k F Q _ _ aux_sym_706 (zpow_ne_zero _ ht), Q.aux_eq_lem_11419 hM ht, Q.aux_eq_lem_12895 hP] at h
    linarith
  · have h := (hI k F _ f).mp hf Q
    simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
      add_zero] using h

private theorem submodule_finsupp_le_lem_2 (hI : auxDef_4706) (hM : auxDef_6758) (hA : auxDef_4433)
    (hC : algHomDef_173) (hP : auxDef_7035) (hV : algHomDef_121) (A : AuxNs84 k F) (P : aux_sym_9762 k F) :
    ∃ g : F, aux_sym_2217 k (A + Finsupp.single P 1) ≤ aux_sym_2217 k A ⊔ Submodule.span k {g} := by
  by_cases hg : ∃ g ∈ aux_sym_2217 k (A + Finsupp.single P 1), g ∉ aux_sym_2217 k A
  · obtain ⟨g, h_step_54951, hgA⟩ := hg
    refine ⟨g, fun f hf => ?_⟩
    have hb : P.val (g * P.aux_sym_350 ^ (A P + 1)) ≠ 0 := by
      intro h0
      apply hgA
      apply mem_of_finsupp_lem_3 hI hM hP h_step_54951
      simpa [h0] using P.aux_sym_1310 hV (of_finsupp_lem_3 hI hM hP h_step_54951)
    set c := P.val (f * P.aux_sym_350 ^ (A P + 1)) / P.val (g * P.aux_sym_350 ^ (A P + 1)) with hc
    have hfc : f - c • g ∈ aux_sym_2217 k A := by
      apply mem_of_finsupp_lem_3 hI hM hP (Submodule.sub_mem _ hf (Submodule.smul_mem _ c h_step_54951))
      have hcb : c * P.val (g * P.aux_sym_350 ^ (A P + 1)) = P.val (f * P.aux_sym_350 ^ (A P + 1)) :=
        div_mul_cancel₀ _ hb
      have e : (f - c • g) * P.aux_sym_350 ^ (A P + 1) =
          (f * P.aux_sym_350 ^ (A P + 1) - algebraMap k F (P.val (f * P.aux_sym_350 ^ (A P + 1)))) -
            algebraMap k F c * (g * P.aux_sym_350 ^ (A P + 1) -
              algebraMap k F (P.val (g * P.aux_sym_350 ^ (A P + 1)))) := by
        rw [Algebra.smul_def, ← hcb, map_mul]
        ring
      rw [e]
      refine P.aux_sym_3675 hM hA (P.aux_sym_1310 hV (of_finsupp_lem_3 hI hM hP hf)) ?_
      have h := P.aux_sym_1014 hM (P.aux_sym_1816 hC c) (P.aux_sym_1310 hV (of_finsupp_lem_3 hI hM hP h_step_54951))
      rwa [zero_add] at h
    have hsplit : f = (f - c • g) + c • g := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hfc (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · simp only [not_exists, not_and, not_not] at hg
    exact ⟨0, fun f hf => Submodule.mem_sup_left (hg f hf)⟩

private theorem finrank_finsupp_le_lem_3 (hI : auxDef_4706) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hP : auxDef_7035) (hV : algHomDef_121) (A : AuxNs84 k F) (P : aux_sym_9762 k F)
    [FiniteDimensional k (aux_sym_2217 k A)] :
    FiniteDimensional k (aux_sym_2217 k (A + Finsupp.single P 1)) ∧
      Module.finrank k (aux_sym_2217 k (A + Finsupp.single P 1)) ≤ Module.finrank k (aux_sym_2217 k A) + 1 := by
  obtain ⟨g, hg⟩ := submodule_finsupp_le_lem_2 hI hM hA hC hP hV A P
  refine ⟨Submodule.finiteDimensional_of_le hg, ?_⟩
  have h_step_26873 : Module.finrank k (Submodule.span k ({g} : Set F)) ≤ 1 := by
    simpa using finrank_span_le_card (R := k) ({g} : Set F)
  calc Module.finrank k (aux_sym_2217 k (A + Finsupp.single P 1))
      ≤ Module.finrank k (aux_sym_2217 k A ⊔ Submodule.span k {g} : Submodule k F) :=
        Submodule.finrank_mono hg
    _ ≤ Module.finrank k (aux_sym_2217 k A) + Module.finrank k (Submodule.span k ({g} : Set F)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank k (aux_sym_2217 k A) + 1 := by omega

omit [AuxNs699 k F] in
private theorem aux_le_lem_7596 {D : AuxNs84 k F} (hD : 0 ≤ D) : 0 ≤ D.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp hD P

omit [AuxNs699 k F] in
private theorem aux_eq_zero_lem_1431 {D : AuxNs84 k F} (hD : 0 ≤ D)
    (aux_sym_8921 : D.aux_sym_377 = 0) : D = 0 := by
  unfold AuxNs84.aux_sym_377 Finsupp.sum at aux_sym_8921
  have aux_sym_6647 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ =>
    (by simpa using Finsupp.le_def.mp hD P : (0 : ℤ) ≤ D P)).mp aux_sym_8921
  ext P
  by_cases hP : P ∈ D.support
  · simpa using aux_sym_6647 P hP
  · simpa using hP

omit [AuxNs699 k F] in
private theorem finsupp_eq_lem_179 (P : aux_sym_9762 k F) :
    AuxNs84.aux_sym_377 (Finsupp.single P (1 : ℤ) : AuxNs84 k F) = 1 := by
  unfold AuxNs84.aux_sym_377
  rw [Finsupp.sum_single_index rfl]

omit [AuxNs699 k F] in
private theorem aux_le_lem_65 {A B : AuxNs84 k F} (hAB : A ≤ B) : 0 ≤ B - A :=
  Finsupp.le_def.mpr fun P => by
    have h := Finsupp.le_def.mp hAB P
    simp only [Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply]
    omega

private theorem finrank_le_lem_76 (hI : auxDef_4706) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hP : auxDef_7035) (hV : algHomDef_121) (n : ℕ) :
    ∀ A B : AuxNs84 k F, A ≤ B → (B - A).aux_sym_377 = n → FiniteDimensional k (aux_sym_2217 k A) →
      FiniteDimensional k (aux_sym_2217 k B) ∧
        (Module.finrank k (aux_sym_2217 k B) : ℤ) ≤ Module.finrank k (aux_sym_2217 k A) + n := by
  induction n with
  | zero =>
    intro A B hAB aux_sym_8921 hfin
    have hBA : B - A = 0 :=
      aux_eq_zero_lem_1431 (aux_le_lem_65 hAB) (by simpa using aux_sym_8921)
    rw [sub_eq_zero.mp hBA]
    exact ⟨hfin, by simp⟩
  | succ n ih =>
    intro A B hAB aux_sym_8921 hfin
    by_cases hBA : B = A
    · subst hBA
      exact ⟨hfin, by omega⟩
    obtain ⟨P, hlt⟩ : ∃ P, A P < B P := by
      by_contra aux_sym_8036
      simp only [not_exists, not_lt] at aux_sym_8036
      exact hBA (le_antisymm (Finsupp.le_def.mpr aux_sym_8036) hAB)
    have hnext : A + Finsupp.single P 1 ≤ B := by
      rw [Finsupp.le_def]
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
          add_zero]
        exact Finsupp.le_def.mp hAB Q
    have h_step_13311 : (B - (A + Finsupp.single P 1)).aux_sym_377 = (n : ℤ) := by
      rw [sub_add_eq_sub_sub, AuxNs84.aux_lem_22815, aux_sym_8921, finsupp_eq_lem_179]
      push_cast
      ring
    obtain ⟨h_step_30417, hrank⟩ := finrank_finsupp_le_lem_3 hI hM hA hC hP hV A P
    obtain ⟨h_step_19778, h_step_33327⟩ := ih _ B hnext h_step_13311 h_step_30417
    exact ⟨h_step_19778, by push_cast; omega⟩

theorem aux_lem_23591 : auxDef_7506 := by
  intro hI hM hA hC h_step_21272 hP hV hN
  have hchain : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
      (A B : AuxNs84 k F), A ≤ B → FiniteDimensional k (aux_sym_2217 k A) →
        FiniteDimensional k (aux_sym_2217 k B) ∧
          (Module.finrank k (aux_sym_2217 k B) : ℤ) ≤ Module.finrank k (aux_sym_2217 k A) + (B - A).aux_sym_377 := by
    intro k F _ _ _ _ A B hAB hfin
    have h0 : 0 ≤ (B - A).aux_sym_377 := aux_le_lem_7596 (aux_le_lem_65 hAB)
    have h := finrank_le_lem_76 hI hM hA hC hP hV (B - A).aux_sym_377.toNat A B hAB (by omega) hfin
    rwa [Int.toNat_of_nonneg h0] at h
  have hfinite : auxDef_3804 := by
    intro k F _ _ _ _ E
    let D : AuxNs84 k F := Finsupp.mapRange (fun n : ℤ => |n|) abs_zero E
    have hD : 0 ≤ D := Finsupp.le_def.mpr fun P => by simp [D]
    have h_step_10826 : E ≤ D := Finsupp.le_def.mpr fun P => by simp [D, le_abs_self]
    have hconst : aux_sym_2217 k (0 : AuxNs84 k F) ≤ Submodule.span k {(1 : F)} := by
      intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f fun P => by simpa using hf P
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have : FiniteDimensional k (aux_sym_2217 k (0 : AuxNs84 k F)) :=
      Submodule.finiteDimensional_of_le hconst
    have := (hchain k F 0 D (by simpa using hD) inferInstance).1
    exact Submodule.finiteDimensional_of_le (aux_le_lem_9854 hI h_step_10826)
  exact ⟨hfinite, fun k F _ _ _ _ A B hAB => (hchain k F A B hAB (hfinite k F A)).2⟩

end aux_sym_5167.AuxNs6291
