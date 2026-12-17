import Proofs.Galois.GaloisIntermediateFieldValuationLt2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs4314

open IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_lem_32931 (hB : AuxNs311 L t) (hM : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (b : aux_sym_3292 L t) :
    ∃ (m : ℕ) (f : Fin m → (N.1 →ₐ[L⟮t⟯] Ω)), Function.Injective f ∧
      (∀ j (c : N.1), b.1 (f j c) = b.1 c) ∧ 1 ≤ m * b.aux_sym_303 N := by
  classical
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  obtain ⟨-, ⟨w, hw, h_step_45958⟩, -⟩ := hM.aux_sym_4795 AuxNs345.aux_decl_417 b
  obtain ⟨e, u, ζ, γ, he, -, -, h_step_27897, -, aux_sym_5406, -, -, happ⟩ := hM.aux_sym_939 AuxNs345.aux_decl_417 M b w hw h_step_45958
  let γ' : Ω ≃ₐ[L⟮t⟯] Ω := γ.restrictScalars L⟮t⟯
  have hcoe : ∀ j (a : Ω), (γ' ^ j) a = (⇑γ')^[j] a := fun j a => by rw [AlgEquiv.coe_pow]
  have hgb : ∀ j (a : Ω), b.1 ((⇑γ')^[j] a) = b.1 a := by
    intro j
    induction j with
    | zero => intro a; rfl
    | succ j ih => intro a; rw [Function.iterate_succ_apply']; exact (h_step_27897 _).symm.trans (ih a)
  have h_step_56129 : ∀ j, ∀ a ∈ M.1, (⇑γ')^[j] a ∈ M.1 := by
    intro j
    induction j with
    | zero => intro a ha; exact ha
    | succ j ih => intro a ha; rw [Function.iterate_succ_apply']; exact aux_sym_3738 hB M hG γ' (ih a ha)
  have hex : ∃ j, 0 < j ∧ ∀ c ∈ N.1, (⇑γ')^[j] c = c :=
    ⟨e, he, fun c hc => by have h := aux_sym_5406 c (hNM hc); rw [AlgEquiv.coe_pow] at h; exact h⟩
  set m := Nat.find hex with h_step_11530
  have hm : 0 < m ∧ ∀ c ∈ N.1, (⇑γ')^[m] c = c := Nat.find_spec hex
  have aux_sym_2099 : ∀ j, 0 < j → j < m → ¬∀ c ∈ N.1, (⇑γ')^[j] c = c :=
    fun j hj hjm h => Nat.find_min hex hjm ⟨hj, h⟩
  obtain ⟨hpos, ⟨π, hπ, h_step_32009⟩, -⟩ := hM.aux_sym_4795 N b
  have aux_sym_5293 : π ≠ 0 := by rintro rfl; rw [map_zero, aux_sym_3619] at h_step_32009; linarith
  set P := ∏ j ∈ Finset.range m, (⇑γ')^[j] π with h_step_27095
  have h_step_31127 : P ∈ M.1 := prod_mem fun j _ => h_step_56129 j π (hNM hπ)
  have h_step_12339 : γ' P = P := by
    have h1 : γ' P = ∏ j ∈ Finset.range m, (⇑γ')^[j + 1] π := by
      rw [h_step_27095, map_prod]
      exact Finset.prod_congr rfl fun j _ => (Function.iterate_succ_apply' _ j π).symm
    have h2 : (∏ j ∈ Finset.range m, (⇑γ')^[j + 1] π) * π = P * π := by
      have h3 := Finset.prod_range_succ' (fun j => (⇑γ')^[j] π) m
      have h4 := Finset.prod_range_succ (fun j => (⇑γ')^[j] π) m
      simp only [Function.iterate_zero, id_eq] at h3
      rw [← h3, h4, hm.2 π hπ]
    rw [h1]
    exact mul_right_cancel₀ aux_sym_5293 h2
  have h_step_29513 : b.1 P = b.1 π ^ m := by
    rw [h_step_27095, map_prod]
    simp only [hgb, Finset.prod_const, Finset.card_range]
  have h_step_22468 : b.1 π ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_5293
  have h_step_10490 : 0 < b.1 P := by rw [h_step_29513]; exact pow_pos (pos_iff_ne_zero.2 h_step_22468) m
  obtain ⟨a', ha', hlt⟩ := happ P h_step_31127 h_step_12339 (b.1 P) h_step_10490
  have hba : b.1 a' = b.1 P := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact hlt
  obtain ⟨n, hn⟩ := aux_eq_lem_5094 hB b (mem_of_intermediate_field_lem_5 ha')
  have h_step_53620 : (m : ℝ) * b.aux_sym_303 N = n := by rw [← hn, hba, h_step_29513, aux_lem_27474, h_step_32009]
  have aux_sym_1930 : (0 : ℝ) < n := by rw [← h_step_53620]; exact mul_pos (by exact_mod_cast hm.1) hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast aux_sym_1930)
  refine ⟨m, fun j => (γ' ^ (j : ℕ)).toAlgHom.comp N.1.val, ?_, ?_, by rw [h_step_53620]; exact hn1⟩
  · intro i j hij
    have hc : ∀ c ∈ N.1, (⇑γ')^[(i : ℕ)] c = (⇑γ')^[(j : ℕ)] c := fun c hc => by
      have h : (γ' ^ (i : ℕ)) c = (γ' ^ (j : ℕ)) c := DFunLike.congr_fun hij ⟨c, hc⟩
      rwa [hcoe, hcoe] at h
    have key : ∀ i j : ℕ, i < j → j < m → (∀ c ∈ N.1, (⇑γ')^[i] c = (⇑γ')^[j] c) → False := by
      intro i j hij hjm h
      refine aux_sym_2099 (j - i) (Nat.sub_pos_of_lt hij) (by omega) fun c hc => ?_
      have h1 := h c hc
      rw [show j = i + (j - i) by omega, Function.iterate_add_apply] at h1
      exact (Function.Injective.iterate γ'.injective i h1).symm
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact (key _ _ h j.2 hc).elim
    · exact Fin.ext h
    · exact (key _ _ h i.2 fun c hc' => (hc c hc').symm).elim
  · intro j c
    show b.1 ((γ' ^ (j : ℕ)) c) = b.1 c
    rw [hcoe, hgb]

end aux_sym_5167.AuxNs6291.Pair.AuxNs4314
