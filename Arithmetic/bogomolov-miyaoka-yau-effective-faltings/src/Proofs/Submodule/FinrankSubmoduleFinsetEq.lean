import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module AuxNs253
open scoped Classical

namespace FinrankSubmoduleNs9

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem finsupp_eq_lem_38 (x : aux_sym_9762 k F) : AuxNs84.aux_sym_377 (Finsupp.single x (1 : ℤ) : AuxNs84 k F) = 1 := by
  unfold AuxNs84.aux_sym_377
  rw [Finsupp.sum_single_index rfl]

theorem aux_le_lem_931 {E : AuxNs84 k F} (hE : 0 ≤ E) : 0 ≤ E.aux_sym_377 :=
  Finsupp.sum_nonneg fun x _ => hE x

variable [AuxNs699 k F]

theorem finrank_finsupp_le_lem (hC : AuxNs2638) (Φ : Frame k F) (D : AuxNs84 k F) (x : aux_sym_9762 k F) :
    finrank k (aux_sym_2217 k D) ≤ finrank k (aux_sym_2217 k (D - Finsupp.single x 1)) + 1 := by
  have h1 := hC.aux_sym_3234 k F Φ D
  have h2 := hC.aux_sym_3234 k F Φ (D - Finsupp.single x 1)
  have hd : AuxNs84.aux_sym_377 (D - Finsupp.single x 1) = D.aux_sym_377 - 1 := by rw [AuxNs84.aux_lem_22815, finsupp_eq_lem_38]
  have hle : aux_sym_2217 k (Φ.K - D) ≤ aux_sym_2217 k (Φ.K - (D - Finsupp.single x 1)) := by
    apply aux_le_lem_9854 (k := k) (F := F) hC.aux_sym_3971
    intro P
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
    omega
  have := hC.fld_1753 k F (Φ.K - (D - Finsupp.single x 1))
  have hm := Submodule.finrank_mono hle
  omega

end

section Family
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] {t : Ω}

def aux_sym_8606 (C : AuxNs409 L F t) (η : ℝ) (E : AuxNs84 Ω F) : Prop :=
  ∃ (c : ℝ) (n₀ : ℤ), 0 ≤ c ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, n * E.aux_sym_377 * η - c ≤ aux_sym_92 C n 0 - aux_sym_92 C n E ∧
    (0 ≤ η → ∀ a ≥ c, finrankSubmoduleNnrealDef_4 (C.ν n) (C.X.R n (-E)) a → finrankSubmoduleNnrealDef_4 (C.ν n) (C.X.R n 0) a)

omit [AuxNs699 Ω F] in
theorem aux_lem_3329 (C : AuxNs409 L F t) (η : ℝ) : aux_sym_8606 C η 0 :=
  ⟨0, 2, le_rfl, le_rfl, fun n _ => ⟨by simp [AuxNs84.aux_sym_377], fun _ _ _ h => by simpa using h⟩⟩

theorem finsupp_lem_44 (hC : AuxNs2638) (hA : ValuationNormNnrealStruct) (h_step_50081 : finrankSubmoduleNnrealDef) (hB : AuxNs311 L t)
    (C : AuxNs409 L F t) (h_step_53770 : ∀ n ≥ (2 : ℤ), AuxNs1126 (C.ν n) (C.X.R n 0)) {η h : ℝ} (hh : η ≤ h)
    {E : AuxNs84 Ω F} (hE : 0 ≤ E) (x : aux_sym_9762 Ω F)
    (aux_sym_4289 : ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ aux_sym_92 C n E - aux_sym_92 C n (E + Finsupp.single x 1))
    (hg : aux_sym_8606 C η E) : aux_sym_8606 C η (E + Finsupp.single x 1) := by
  obtain ⟨c, n₀, hc, hn₀, h_step_42058⟩ := hg
  obtain ⟨c', n₁, hs⟩ := aux_sym_4289
  refine ⟨c + max c' 0, max n₀ n₁, by positivity, le_max_of_le_left hn₀, fun n hn => ?_⟩
  have aux_sym_1930 : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ n₁ := le_trans (le_max_right _ _) hn
  have hn2 : (2 : ℤ) ≤ n := le_trans hn₀ aux_sym_1930
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := h_step_42058 n aux_sym_1930
  have s1 := hs n hn1
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  have h_step_13461 : (n : ℝ) * η ≤ n * h := mul_le_mul_of_nonneg_left hh hnr
  have aux_sym_8921 : AuxNs84.aux_sym_377 (E + Finsupp.single x 1) = E.aux_sym_377 + 1 := by
    rw [AuxNs84.aux_lem_25787, finsupp_eq_lem_38]
  have hm := le_max_left c' 0
  refine ⟨?_, fun hη a ha hN => aux_sym_4725 hη a (by linarith [le_max_right c' 0]) ?_⟩
  · rw [aux_sym_8921]
    push_cast
    nlinarith
  ·
    set D : AuxNs84 Ω F := n • C.X.K + -E with hD
    have hW : C.X.R n (-E) = aux_sym_2217 Ω D := rfl
    have hW' : C.X.R n (-(E + Finsupp.single x 1)) = aux_sym_2217 Ω (D - Finsupp.single x 1) := by
      simp only [Frame.R, hD]
      congr 1
      abel
    rw [hW'] at hN
    rw [hW]
    have hle : aux_sym_2217 Ω (D - Finsupp.single x 1) ≤ aux_sym_2217 Ω D := by
      apply aux_le_lem_9854 (k := Ω) (F := F) hC.aux_sym_3971
      intro P
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
      omega
    have h_step_35814 : aux_sym_2217 Ω D ≤ C.X.R n 0 := by
      apply aux_le_lem_9854 (k := Ω) (F := F) hC.aux_sym_3971
      intro P
      simp only [hD, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, add_zero]
      have := hE P
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hr := finrank_finsupp_le_lem hC C.X D x
    have hfin : FiniteDimensional Ω (aux_sym_2217 Ω D) := hC.fld_1753 Ω F D
    have hm' := Submodule.finrank_mono hle
    by_cases heq : finrank Ω (aux_sym_2217 Ω (D - Finsupp.single x 1)) = finrank Ω (aux_sym_2217 Ω D)
    · rwa [Submodule.eq_of_le_of_finrank_eq hle heq] at hN
    · have aux_sym_1012 := (hA.degree L Ω t hB F F F).sub (C.ν n) _ _ (h_step_53770 n hn2) h_step_35814
      refine (h_step_50081 L Ω t hB F (C.ν n) _ a aux_sym_1012).2.2.1 _ hle (by omega) hN ?_
      have s2 : -c' ≤ aux_sym_92 C n E - aux_sym_92 C n (E + Finsupp.single x 1) := by nlinarith
      have e1 : aux_sym_92 C n E = aux_sym_2348 (C.ν n) (aux_sym_2217 Ω D) := rfl
      have e2 : aux_sym_92 C n (E + Finsupp.single x 1) = aux_sym_2348 (C.ν n) (aux_sym_2217 Ω (D - Finsupp.single x 1)) := by
        rw [← hW']
        rfl
      rw [e1, e2] at s2
      linarith

end Family

theorem aux_sym_419 {k F : Type} [Field k] [Field F] [Algebra k F] {E : AuxNs84 k F} (hE : 0 ≤ E)
    (x : aux_sym_9762 k F) : E x ≤ E.aux_sym_377 := by
  by_cases hx : x ∈ E.support
  · exact Finset.single_le_sum (f := fun y => E y) (fun y _ => hE y) hx
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact aux_le_lem_931 hE

theorem aux_lem_3782 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
    {t : Ω} (hC : AuxNs2638) (hA : ValuationNormNnrealStruct) (h_step_50081 : finrankSubmoduleNnrealDef) (hB : AuxNs311 L t) (C : AuxNs409 L F t)
    (h_step_53770 : ∀ n ≥ (2 : ℤ), AuxNs1126 (C.ν n) (C.X.R n 0)) {η : ℝ} (hη : ∀ x h, auxDef_1785 C x h → η ≤ h)
    (h_step_45991 : ∀ x, ∃ h, auxDef_1785 C x h)
    (h_step_49945 : ∀ x h, auxDef_1785 C x h → ∀ E ≥ (0 : AuxNs84 Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀,
      n * h - c ≤ aux_sym_92 C n E - aux_sym_92 C n (E + Finsupp.single x 1)) :
    ∀ E ≥ (0 : AuxNs84 Ω F), aux_sym_8606 C η E := by
  suffices H : ∀ m : ℕ, ∀ E : AuxNs84 Ω F, 0 ≤ E → E.aux_sym_377 = m → aux_sym_8606 C η E by
    intro E hE
    exact H E.aux_sym_377.toNat E hE (by have := aux_le_lem_931 hE; omega)
  intro m
  induction m with
  | zero =>
    intro E hE hd
    have h0 : E = 0 := by
      ext x
      have := aux_sym_419 hE x
      have := hE x
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      push_cast at hd
      omega
    rw [h0]
    exact aux_lem_3329 C η
  | succ m ih =>
    intro E hE hd
    have aux_sym_8036 : E ≠ 0 := by
      rintro rfl
      simp [AuxNs84.aux_sym_377] at hd
      omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr aux_sym_8036
    have hpos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have h_step_35869 : 0 ≤ E - Finsupp.single x 1 := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.single_eq_of_ne hy, sub_zero]
        exact hE y
    have hd₀ : AuxNs84.aux_sym_377 (E - Finsupp.single x 1) = m := by
      rw [AuxNs84.aux_lem_22815, finsupp_eq_lem_38, hd]
      push_cast
      ring
    obtain ⟨h, hh⟩ := h_step_45991 x
    have := finsupp_lem_44 hC hA h_step_50081 hB C h_step_53770 (hη x h hh) h_step_35869 x (h_step_49945 x h hh _ h_step_35869) (ih _ h_step_35869 hd₀)
    rwa [sub_add_cancel] at this

end FinrankSubmoduleNs9

theorem AuxNs5969 : auxDef_7706 := by
  intro hC hA h_step_53770 h_step_50081 h_step_45991 h_step_49945 L Ω F _ _ _ _ _ _ t hB hg C η hη E hE
  obtain ⟨c, n₀, -, -, h⟩ := FinrankSubmoduleNs9.aux_lem_3782 hC hA h_step_50081 hB C (fun n hn => (h_step_53770 L Ω F t hB hg C n hn).1) hη
    (h_step_45991 L Ω F t hB hg C) (h_step_49945 L Ω F t hB hg C) E hE
  exact ⟨c, n₀, h⟩

end aux_sym_5167.AuxNs6291.Height
