import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_10478

variable {L : Type} [Field L] {S : AuxNs5357 L}

def aux_sym_283 (β : S.aux_sym_10325) (i : S.ι) : AuxNs84 L (S.K i) :=
  AuxNs84.auxDef_165 fun P => if (⟨i, P⟩ : S.aux_sym_10325) = β then 1 else 0

theorem aux_eq_lem_1627 (β : S.aux_sym_10325) (i : S.ι) (P : aux_sym_9762 L (S.K i)) :
    aux_sym_283 β i P = if (⟨i, P⟩ : S.aux_sym_10325) = β then 1 else 0 := by
  unfold aux_sym_283
  rw [AuxNs84.aux_eq_lem_7444]
  refine Set.Subsingleton.finite ?_
  intro P hP Q hQ
  have hP' : (⟨i, P⟩ : S.aux_sym_10325) = β := by
    by_contra h
    exact hP (if_neg h)
  have hQ' : (⟨i, Q⟩ : S.aux_sym_10325) = β := by
    by_contra h
    exact hQ (if_neg h)
  exact eq_of_heq (Sigma.mk.inj (hP'.trans hQ'.symm)).2

theorem aux_eq_lem_8405 (β : S.aux_sym_10325) : aux_sym_283 β β.1 β.2 = 1 := by
  rw [aux_eq_lem_1627]
  exact if_pos rfl

theorem aux_le_lem_10083 (β : S.aux_sym_10325) (i : S.ι) : 0 ≤ aux_sym_283 β i := by
  intro P
  rw [aux_eq_lem_1627]
  split_ifs <;> simp

theorem aux_le_lem_6120 (β : S.aux_sym_10325) (i : S.ι) : (aux_sym_283 β i).aux_sym_377 ≤ 1 := by
  obtain ⟨j, Q⟩ := β
  by_cases h : i = j
  · subst h
    have e : aux_sym_283 ⟨i, Q⟩ i = Finsupp.single Q 1 := by
      ext P
      rw [aux_eq_lem_1627, Finsupp.single_apply]
      by_cases hP : P = Q
      · subst hP
        simp
      · have h1 : ¬((⟨i, P⟩ : S.aux_sym_10325) = ⟨i, Q⟩) :=
          fun h' => hP (eq_of_heq (Sigma.mk.inj h').2)
        have h2 : ¬(Q = P) := fun h' => hP h'.symm
        rw [if_neg h1, if_neg h2]
    rw [e, AuxNs84.aux_sym_377, Finsupp.sum_single_index rfl]
  · have e : aux_sym_283 ⟨j, Q⟩ i = 0 := by
      ext P
      have h1 : ¬((⟨i, P⟩ : S.aux_sym_10325) = ⟨j, Q⟩) := fun h' => h (congrArg Sigma.fst h')
      rw [aux_eq_lem_1627, if_neg h1]
      rfl
    rw [e, AuxNs84.aux_sym_377, Finsupp.sum_zero_index]
    norm_num

theorem aux_le_lem_9231 (i : S.ι) (P : aux_sym_9762 L (S.K i)) : 0 ≤ S.aux_sym_5043 i P := by
  unfold AuxNs5357.aux_sym_5043
  by_cases h : (Function.support fun P : aux_sym_9762 L (S.K i) =>
      (if (⟨i, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 then (1 : ℤ) else 0)).Finite
  · rw [AuxNs84.aux_eq_lem_7444 _ h]
    split_ifs <;> simp
  · unfold AuxNs84.auxDef_165
    rw [dif_neg h]
    simp

theorem aux_eq_lem_15493 {β : S.aux_sym_10325} (hβ : β ∈ S.aux_decl_114) : S.aux_sym_5043 β.1 β.2 = 1 := by
  unfold AuxNs5357.aux_sym_5043
  rw [AuxNs84.aux_eq_lem_7444]
  · exact if_pos hβ
  · refine (Set.Finite.preimage sigma_mk_injective.injOn S.aux_decl_114.finite_toSet).subset ?_
    intro Q hQ
    by_contra h
    exact hQ (if_neg h)

end aux_sym_10478

theorem aux_sym_10478 : auxDef_9264 := by
  intro k hR hO aux_sym_5952 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG β
  have hC : AuxNs2638 := k.aux_sym_5632
  have hMod : AuxNs6188 X b.1 M := k.aux_sym_21 hB X hM
  have hV := hM.toAuxStruct159
  have h_step_20148 := hG.ne β
  have h_step_2180 := hG.ne (S.aux_sym_2786 β)
  have h_step_43892 : G β / G (S.aux_sym_2786 β) ∈ M.AuxStruct4 (S.aux_sym_2786 β) := by
    have h := hG.aux_sym_2786 (S.aux_sym_2786 β)
    rwa [S.aux_sym_5386] at h
  have hA : ∀ c ∈ M.AuxStruct4 β, ∀ γ : S.aux_sym_10325,
      (if γ = β ∨ γ = S.aux_sym_2786 β then c * G β else 0) / G γ ∈ M.AuxStruct4 γ ∧
      (if S.aux_sym_2786 γ = β ∨ S.aux_sym_2786 γ = S.aux_sym_2786 β then c * G β else 0) =
        (if γ = β ∨ γ = S.aux_sym_2786 β then c * G β else 0) := by
    intro c hc γ
    have hsym : (S.aux_sym_2786 γ = β ∨ S.aux_sym_2786 γ = S.aux_sym_2786 β) ↔ (γ = β ∨ γ = S.aux_sym_2786 β) := by
      constructor
      · rintro (h | h)
        · right
          rw [← h, S.aux_sym_5386]
        · left
          exact S.aux_sym_9172 h
      · rintro (h | h)
        · right
          rw [h]
        · left
          rw [h, S.aux_sym_5386]
    by_cases h : γ = β ∨ γ = S.aux_sym_2786 β
    · rw [if_pos h, if_pos (hsym.mpr h)]
      refine ⟨?_, rfl⟩
      rcases h with rfl | rfl
      · rw [mul_div_assoc, div_self h_step_20148, mul_one]
        exact hc
      · rw [mul_div_assoc]
        exact (M.ring hC (S.aux_sym_2786 β)).mul_mem
          (show c ∈ M.AuxStruct4 (S.aux_sym_2786 β) by rw [M.aux_lem_29337]; exact hc) h_step_43892
    · rw [if_neg h, if_neg (mt hsym.mp h), zero_div]
      exact ⟨(M.ring hC γ).zero_mem, rfl⟩
  constructor
  · intro hd
    obtain ⟨φ, hφ, h_step_27191⟩ := aux_sym_5952 L Ω F t hB X b S M hM G (aux_sym_10478.aux_sym_283 β)
      (fun γ => if γ = β ∨ γ = S.aux_sym_2786 β then 1 * G β else 0) hG
      (fun i => ⟨aux_sym_10478.aux_le_lem_10083 β i, by
        have h1 := aux_sym_10478.aux_le_lem_6120 β i
        have h2 := hd i
        omega⟩)
      (hA 1 ((M.ring hC β).one_mem))
    refine ⟨φ, hφ, ?_⟩
    have h1 := h_step_27191 β
    simp only [true_or, if_true, one_mul] at h1
    rw [sub_div, div_self h_step_20148] at h1
    have hi : (1 : ℤ) ≤ aux_sym_10478.aux_sym_283 β β.1 β.2 + S.aux_sym_5043 β.1 β.2 := by
      have := aux_sym_10478.aux_le_lem_9231 β.1 β.2
      rw [aux_sym_10478.aux_eq_lem_8405]
      omega
    show β.2.val (M.red β.1 (φ / G β)) = 1
    apply β.2.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
    rw [map_one, ← hV.aux_lem_22769 β.1, ← hV.aux_eq_lem_5028 (hφ β).2.1 (by simp)]
    exact β.2.aux_lem_27824 hi h1
  · intro hd
    have aux_sym_5649 := hM.par β
    obtain ⟨φ, hφ, h_step_27191⟩ := aux_sym_5952 L Ω F t hB X b S M hM G
      (fun i => aux_sym_10478.aux_sym_283 β i + aux_sym_10478.aux_sym_283 (S.aux_sym_2786 β) i)
      (fun γ => if γ = β ∨ γ = S.aux_sym_2786 β then M.par β * G β else 0) hG
      (fun i => ⟨add_nonneg (aux_sym_10478.aux_le_lem_10083 β i) (aux_sym_10478.aux_le_lem_10083 _ i), by
        have h1 := aux_sym_10478.aux_le_lem_6120 β i
        have h2 := aux_sym_10478.aux_le_lem_6120 (S.aux_sym_2786 β) i
        have h3 := hd i
        show S.d i + (aux_sym_10478.aux_sym_283 β i + aux_sym_10478.aux_sym_283 (S.aux_sym_2786 β) i).aux_sym_377 < auxDef_3817 M G i
        rw [AuxNs84.aux_lem_25787]
        omega⟩)
      (hA _ aux_sym_5649.1)
    refine ⟨φ, hφ, ?_, ?_⟩
    · have h1 := h_step_27191 β
      simp only [true_or, if_true, Finsupp.coe_add, Pi.add_apply] at h1
      have hi : (2 : ℤ) ≤
          aux_sym_10478.aux_sym_283 β β.1 β.2 + aux_sym_10478.aux_sym_283 (S.aux_sym_2786 β) β.1 β.2 + S.aux_sym_5043 β.1 β.2 := by
        have e1 := aux_sym_10478.aux_eq_lem_8405 β
        have e2 := aux_sym_10478.aux_le_lem_10083 (S.aux_sym_2786 β) β.1 β.2
        have aux_sym_7858 := aux_sym_10478.aux_le_lem_9231 β.1 β.2
        by_cases hn : β ∈ S.aux_decl_114
        · have aux_sym_755 := aux_sym_10478.aux_eq_lem_15493 hn
          simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
          omega
        · have ho : S.aux_sym_2786 β = β := S.aux_iff_lem_272.mp hn
          rw [ho, e1]
          omega
      rw [sub_div, mul_div_assoc, div_self h_step_20148, mul_one,
        hV.aux_eq_lem_5028 (hφ β).2.1 aux_sym_5649.1.2.1] at h1
      have aux_sym_4352 := β.2.aux_lem_27824 hi h1
      have hp1 : β.2.aux_decl_218 1 (M.red β.1 (M.par β)) := Or.inr aux_sym_5649.2.1.ge
      have hs1 : β.2.aux_decl_218 1 (M.red β.1 (φ / G β)) := by
        have h := hC.aux_sym_3120 _ _ β.2 1 _ _ (β.2.aux_lem_27824 (by norm_num) aux_sym_4352) hp1
        rwa [sub_add_cancel] at h
      have hp0 : M.red β.1 (M.par β) ≠ 0 := by
        intro h
        have h' := aux_sym_5649.2.1
        rw [h, aux_sym_9762.aux_sym_210] at h'
        norm_num at h'
      by_contra aux_sym_8036
      have aux_sym_4074 : β.2.aux_decl_218 2 (M.red β.1 (φ / G β)) := by
        rcases hs1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have h := β.2.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 aux_sym_4074 aux_sym_4352
      rw [sub_sub_cancel] at h
      rcases h with h | h
      · exact hp0 h
      · have h' := aux_sym_5649.2.1
        omega
    · intro hn
      obtain ⟨c, hc0, hcb, aux_sym_7610⟩ := aux_sym_5649.2.2 hn
      have hpo := hM.par (S.aux_sym_2786 β)
      have hvo : M.v (S.aux_sym_2786 β).1 (M.par (S.aux_sym_2786 β)) = 1 := by
        have hle := hpo.1.2.1
        rcases hle.lt_or_eq with h | h
        · exfalso
          have h0 := (hV.aux_sym_2057 _ _ hle).mpr h
          have h' := hpo.2.1
          rw [h0, aux_sym_9762.aux_sym_210] at h'
          norm_num at h'
        · exact h
      have hvp : M.v (S.aux_sym_2786 β).1 (M.par β) < 1 := by
        have h := congrArg (M.v (S.aux_sym_2786 β).1) aux_sym_7610
        rw [Valuation.map_mul, hvo, mul_one, hV.ext] at h
        rw [h]
        exact hcb
      have h2 := h_step_27191 (S.aux_sym_2786 β)
      simp only [or_true, if_true, Finsupp.coe_add, Pi.add_apply] at h2
      have hi : (2 : ℤ) ≤ aux_sym_10478.aux_sym_283 β (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2 +
          aux_sym_10478.aux_sym_283 (S.aux_sym_2786 β) (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2 + S.aux_sym_5043 (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2 := by
        have e1 := aux_sym_10478.aux_eq_lem_8405 (S.aux_sym_2786 β)
        have e2 := aux_sym_10478.aux_le_lem_10083 β (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2
        have aux_sym_755 := aux_sym_10478.aux_eq_lem_15493 (S.aux_sym_1375.mpr hn)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
        omega
      have hq : M.v (S.aux_sym_2786 β).1 ((φ - M.par β * G β) / G (S.aux_sym_2786 β)) ≤ 1 := by
        rw [sub_div, mul_div_assoc]
        exact hV.aux_le_lem_7799 (hφ (S.aux_sym_2786 β)).2.1 (hV.aux_le_lem_6363 aux_sym_5649.1.2.2 h_step_43892.2.1)
      have hu : M.v (S.aux_sym_2786 β).1 (G (S.aux_sym_2786 β) / G β) ≤ 1 := (hG.aux_sym_2786 β).2.2
      have h_step_11422 : G (S.aux_sym_2786 β) / G β ∈ M.AuxStruct4 (S.aux_sym_2786 β) := by
        rw [M.aux_lem_29337]
        exact hG.aux_sym_2786 β
      have heq : φ / G β =
          M.par β + (φ - M.par β * G β) / G (S.aux_sym_2786 β) * (G (S.aux_sym_2786 β) / G β) := by
        field_simp
        ring
      rw [heq, hV.aux_sym_3771 _ _ _ aux_sym_5649.1.2.2 (hV.aux_le_lem_6363 hq hu), hV.aux_sym_6601 _ _ _ hq hu,
        (hV.aux_sym_2057 _ _ hvp.le).mpr hvp, zero_add]
      have h := (S.aux_sym_2786 β).2.aux_sym_1014 hC.aux_sym_7194 ((S.aux_sym_2786 β).2.aux_lem_27824 hi h2)
        (hMod.value (S.aux_sym_2786 β) _ h_step_11422).1
      rwa [add_zero] at h

end aux_sym_5167.AuxNs6225.AuxNs36
