module

public import Proofs.ZMod.ZmodNnreal5

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

section Change
variable {σ Pl h_step_43816 : Type} (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_sym_8636 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.aux_sym_4055 a q (e.up π) = a * q (e.up π) := by
  simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.up]

theorem aux_sym_1770 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.aux_sym_4055 a q (e.lo π) = q (e.lo π) / a := by
  simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.lo]

theorem aux_eq_lem_7825 (a : ℕ) (q : σ → ℕ) (i : h_step_43816) : e.aux_sym_4055 a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp [aux_sym_6449.aux_sym_4055]

theorem aux_eq_lem_1656 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.auxDef_11200 a w X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [aux_sym_6449.ex, aux_sym_6449.up]

theorem aux_lem_1198 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.auxDef_2378 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [aux_sym_6449.ex, aux_sym_6449.lo]

theorem zmod_eq_lem_189 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) (i : h_step_43816) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp [aux_sym_6449.ex]

end Change

section h_step_52424
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_lt_lem_692 {q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.auxDef_2378 a X' π < q (e.lo π) := by
  obtain ⟨aux_sym_4153, aux_sym_2075⟩ := ha
  obtain ⟨m, hm⟩ := aux_sym_2075 π
  have h1 := (ZMod.val_lt (X' (e.lo π))).trans_eq (aux_sym_1770 e a q π)
  rw [hm, Nat.mul_div_cancel_left _ (by omega)] at h1
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by omega)
  unfold aux_sym_6449.auxDef_2378
  rw [hm]
  nlinarith

theorem aux_injective_lem_206 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q)
    (wi : ℤ) : Function.Injective (e.ex (q := q) a wi) := by
  intro X' X'' h
  have hlo : ∀ π, e.auxDef_2378 a X' π = e.auxDef_2378 a X'' π := by
    intro π
    have h1 := congrFun h (e.lo π)
    rw [aux_lem_1198, aux_lem_1198] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (aux_lt_lem_692 e ha X' π), ZMod.val_natCast_of_lt (aux_lt_lem_692 e ha X'' π)] at h2
  have aux_sym_4153 : 0 < a := ha.1
  have hsplit : ∀ π, (X' (e.lo π)).val = (X'' (e.lo π)).val ∧
      (X' (e.up π)).val % a = (X'' (e.up π)).val % a := by
    intro π
    have h1 := hlo π
    unfold aux_sym_6449.auxDef_2378 at h1
    have r1 : (X' (e.up π)).val % a < a := Nat.mod_lt _ aux_sym_4153
    have r2 : (X'' (e.up π)).val % a < a := Nat.mod_lt _ aux_sym_4153
    have d1 := congrArg (· / a) h1
    have m1 := congrArg (· % a) h1
    rw [Nat.mul_add_div aux_sym_4153, Nat.mul_add_div aux_sym_4153, Nat.div_eq_of_lt r1, Nat.div_eq_of_lt r2] at d1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod] at m1
    exact ⟨by simpa using d1, m1⟩
  have aux_sym_1515 : ∀ α, (X' α).val = (X'' α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, i⟩ | i
    · fin_cases i
      ·
        have hu : e (Sum.inl (π, 0)) = e.up π := rfl
        have h1 := congrFun h (e.up π)
        rw [aux_eq_lem_1656, aux_eq_lem_1656] at h1
        have h2 := (ZMod.intCast_eq_intCast_iff' _ _ _).mp h1
        have hlt : ∀ X : Box (e.aux_sym_4055 a q), (X (e.up π)).val / a < q (e.up π) := by
          intro X
          have := (ZMod.val_lt (X (e.up π))).trans_eq (aux_sym_8636 e a q π)
          exact Nat.div_lt_of_lt_mul this
        have hq : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        unfold aux_sym_6449.auxDef_11200 at h2
        rw [(hsplit π).1, hlo π] at h2
        have h3 : (((X' (e.up π)).val / a : ℕ) : ℤ) = (((X'' (e.up π)).val / a : ℕ) : ℤ) := by
          rw [sub_sub, sub_sub] at h2
          have h5 := (show Int.ModEq _ _ _ from h2).add_right (((X'' (e.lo π)).val : ℤ) + wi * ((e.auxDef_2378 a X'' π : ℕ) : ℤ))
          rw [sub_add_cancel, sub_add_cancel] at h5
          unfold Int.ModEq at h5
          have l1 := hlt X'
          have aux_sym_1247 := hlt X''
          rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast aux_sym_1247)] at h5
        have h4 : (X' (e.up π)).val / a = (X'' (e.up π)).val / a := by exact_mod_cast h3
        show (X' (e.up π)).val = (X'' (e.up π)).val
        rw [← Nat.div_add_mod (X' (e.up π)).val a, ← Nat.div_add_mod (X'' (e.up π)).val a, h4, (hsplit π).2]
      · exact (hsplit π).1
    · have h1 := congrFun h (e (Sum.inr i))
      rw [zmod_eq_lem_189, zmod_eq_lem_189] at h1
      have h2 := congrArg ZMod.val h1
      have l1 := (ZMod.val_lt (X' (e (Sum.inr i)))).trans_eq (aux_eq_lem_7825 e a q i)
      have aux_sym_1247 := (ZMod.val_lt (X'' (e (Sum.inr i)))).trans_eq (aux_eq_lem_7825 e a q i)
      rwa [ZMod.val_natCast_of_lt l1, ZMod.val_natCast_of_lt aux_sym_1247] at h2
  funext α
  exact ZMod.val_injective _ (aux_sym_1515 α)

end h_step_52424

section h_step_28663
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  (e : aux_sym_6449 Pl h_step_43816 σ)

theorem prod_eq_lem_22 {q : σ → ℕ} {a : ℕ} (ha : e.AuxNs1035 a q) : ∏ α, e.aux_sym_4055 a q α = ∏ α, q α := by
  rw [← e.prod_comp (e.aux_sym_4055 a q), ← e.prod_comp q]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 : e (Sum.inl (π, 0)) = e.up π := rfl
    have h1 : e (Sum.inl (π, 1)) = e.lo π := rfl
    rw [h0, h1, aux_sym_8636, aux_sym_1770]
    obtain ⟨m, hm⟩ := ha.2 π
    rw [hm, Nat.mul_div_cancel_left _ (by have := ha.1; omega)]
    ring
  · exact Finset.prod_congr rfl fun i _ => aux_eq_lem_7825 e a q i

theorem aux_bijective_lem_29 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q)
    (wi : ℤ) : Function.Bijective (e.ex (q := q) a wi) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨aux_injective_lem_206 e ha wi, ?_⟩
  simp only [Fintype.card_pi, ZMod.card]
  exact prod_eq_lem_22 e ha

end h_step_28663

section h_step_4795
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_eq_lem_2386 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    auxDef_2243 e i c b (e.up π) = if (0 : Fin 2) = i then b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) else b (e.up π) := by
  simp [auxDef_2243, aux_sym_6449.up]

theorem aux_eq_lem_4607 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    auxDef_2243 e i c b (e.lo π) = if (1 : Fin 2) = i then b (e.lo π) + ((c π : ℤ) : ZMod (Q' (e.lo π))) else b (e.lo π) := by
  simp [auxDef_2243, aux_sym_6449.lo]

theorem aux_eq_lem_14732 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (j : h_step_43816) :
    auxDef_2243 e i c b (e (Sum.inr j)) = b (e (Sum.inr j)) := by
  simp [auxDef_2243]

theorem aux_eq_lem_7698 {Q' : σ → ℕ} (i : Fin 2) (c c' : Pl → ℤ) (b : Box Q') :
    auxDef_2243 e i c' (auxDef_2243 e i c b) = auxDef_2243 e i (c + c') b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [auxDef_2243, Equiv.symm_apply_apply]
    split_ifs <;> simp [add_assoc]
  · simp [auxDef_2243]

theorem aux_eq_lem_6382 {Q' : σ → ℕ} (i : Fin 2) (b : Box Q') : auxDef_2243 e i 0 b = b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [auxDef_2243, Equiv.symm_apply_apply]
    split_ifs <;> simp
  · simp [auxDef_2243]

theorem aux_injective_lem_185 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) : Function.Injective (auxDef_2243 e (Q' := Q') i c) := by
  intro b b' h
  have := congrArg (auxDef_2243 e i (-c)) h
  rwa [aux_eq_lem_7698, aux_eq_lem_7698, add_neg_cancel, aux_eq_lem_6382, aux_eq_lem_6382] at this

theorem aux_eq_lem_15167 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.aux_sym_4055 a Q)) (c : Box (e.aux_sym_4055 a q)) (π : Pl) :
    auxDef_8226 e a (auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c)) c π = auxDef_2687 e a b c π := by
  unfold auxDef_8226 auxDef_2687
  rw [aux_eq_lem_2386]
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
  unfold zmodDef_292
  have hN : e.aux_sym_4055 a Q (e.up π) = a * Q (e.up π) := aux_sym_8636 e a Q π
  have hc : (c (e.up π)).val < e.aux_sym_4055 a Q (e.up π) := by
    have := (ZMod.val_lt (c (e.up π))).trans_eq (aux_sym_8636 e a q π)
    rw [hN]
    exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ (hq π))
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  have hdvd : (a : ℤ) ∣ (e.aux_sym_4055 a Q (e.up π) : ℤ) := by rw [hN]; exact_mod_cast Dvd.intro _ rfl
  have key : ((((((b (e.up π)).val + (c (e.up π)).val) % e.aux_sym_4055 a Q (e.up π) : ℕ) : ℤ) -
      ((c (e.up π)).val : ℤ)) % (a : ℤ)) = (((b (e.up π)).val % a : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.sub_emod, Int.emod_emod_of_dvd _ hdvd, ← Int.sub_emod]
    push_cast
    ring_nf
  rw [key, ← Nat.cast_add, ← Int.natCast_div]

end h_step_4795

section h_step_42687
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_eq_lem_4292 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.aux_sym_4055 a Q)) (c : Box (e.aux_sym_4055 a q)) :
    auxDef_2243 e 1 (fun π => -auxDef_8226 e a (auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c)) c π)
      (auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c)) = zmodDef_292 b c := by
  have h : (fun π => -auxDef_8226 e a (auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c)) c π) = -auxDef_2687 e a b c := by
    funext π
    rw [aux_eq_lem_15167 e ha hq]
    rfl
  rw [h, aux_eq_lem_7698, add_neg_cancel, aux_eq_lem_6382]

theorem aux_bijective_lem_11 {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (c : Box q) :
    Function.Bijective fun b : Box Q => zmodDef_292 b c := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [zmodDef_292] using this

theorem aux_bijective_lem_48 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (c : Box (e.aux_sym_4055 a q)) :
    Function.Bijective fun b : Box (e.aux_sym_4055 a Q) => auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  dsimp only at h
  have aux_sym_10764 : ∀ π, b (e.up π) = b' (e.up π) := by
    intro π
    have := congrFun h (e.up π)
    rw [aux_eq_lem_2386, aux_eq_lem_2386] at this
    simpa [zmodDef_292] using this
  have hκ : auxDef_2687 e a b c = auxDef_2687 e a b' c := by
    funext π
    simp [auxDef_2687, aux_sym_10764 π]
  rw [hκ] at h
  exact (aux_bijective_lem_11 c).1 (aux_injective_lem_185 e 1 _ h)

theorem aux_eq_lem_2479 {Q q : σ → ℕ} {a : ℕ} (b : Box (e.aux_sym_4055 a Q)) (c : Box (e.aux_sym_4055 a q)) :
    e.auxDef_439 (auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c)) = zmodDef_292 (e.auxDef_439 b) (e.auxDef_439 c) := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · fin_cases j
    · have hn : ¬ e.auxDef_6190 (e.up π) := by
        rintro ⟨π', h'⟩
        have := e.injective h'
        simp at this
      show e.auxDef_439 (auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c)) (e.up π) =
        zmodDef_292 (e.auxDef_439 b) (e.auxDef_439 c) (e.up π)
      simp only [aux_sym_6449.auxDef_439, hn, if_false, aux_eq_lem_2386, zmodDef_292]
      simp
    · have hl : e.auxDef_6190 (e.lo π) := ⟨π, rfl⟩
      show e.auxDef_439 (auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c)) (e.lo π) =
        zmodDef_292 (e.auxDef_439 b) (e.auxDef_439 c) (e.lo π)
      simp [aux_sym_6449.auxDef_439, hl, zmodDef_292]
  · have hn : ¬ e.auxDef_6190 (e (Sum.inr j)) := by
      rintro ⟨π', h'⟩
      have := e.injective h'
      simp at this
    simp [aux_sym_6449.auxDef_439, hn, aux_eq_lem_14732, zmodDef_292]

theorem aux_eq_lem_1051 {Q q : σ → ℕ} (b : Box Q) (c : Box q) :
    e.aux_sym_1769 (zmodDef_292 b c) = zmodDef_292 (e.aux_sym_1769 b) (e.aux_sym_1769 c) := by
  funext α
  by_cases h : e.auxDef_6190 α <;> simp [aux_sym_6449.aux_sym_1769, h, zmodDef_292]

end h_step_42687

end aux_sym_10207.aux_sym_5838.AuxNs6233
