import Proofs.General.AuxLemmas597

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}

private theorem aux_lt_lem_519 (hU : L.AuxNs220) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.aux_sym_9825.1
  linarith [hU.size.2.2.2]

private theorem aux_le_lem_5144 (hU : L.AuxNs220) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.aux_sym_9825.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := aux_lt_lem_519 hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem aux_le_lem_10118 (hU : L.AuxNs220) : 0 ≤ L.aux_sym_7170 := by
  unfold aux_sym_1884.aux_sym_7170
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [aux_le_lem_5144 hU])) (Nat.cast_nonneg _)

private theorem aux_lem_15846 (hU : L.AuxNs220) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_step_34892 : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.AuxNs149 z a (L.S.κ * D + k' * L.aux_sym_7170) k := by
  refine ⟨hcard, h_step_34892, ha, ?_, hk⟩
  have h_step_655 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.aux_sym_9825.1
  have aux_sym_5952 := aux_le_lem_5144 hU
  have h_step_18868 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have h_step_30725 : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_18868 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.aux_sym_7170 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold aux_sym_1884.aux_sym_7170
    have h_step_17515 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ h_step_30725 h_step_17515.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold aux_sym_1884.top
  nlinarith [mul_le_mul_of_nonneg_left h_step_655 hl]

private theorem sum_le_lem_218 (order : sumDef_146) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (aux_sym_3699 (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem aux_lem_18855 (P : A.aux_sym_7730) : AuxNs6901 P (fun _ _ : Unit => (1 : A.AuxStruct4)) := by
  unfold AuxNs6901 AuxNs564
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem aux_eq_lem_15048 (j : Fin n) :
    aux_sym_3699 (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [aux_sym_3699]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [aux_sym_3699, h', h]

private theorem aux_lem_32739 (basic : AuxNs5493) (h_step_49286 : matrixDetCardDef_6) (hU : L.AuxNs220)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.aux_sym_6479 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.AuxStruct4)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (h_step_49286 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.AuxStruct4)) (fun _ => 0) 0 0).1
        aux_lem_18855
    exact ((h_step_49286 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := aux_lt_lem_519 hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← aux_eq_lem_15048] at hl
    unfold aux_sym_1884.aux_sym_6479
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := aux_le_lem_10118 hU
    push_cast
    linarith

private theorem aux_lem_15945 (basic : AuxNs5493) (h_step_49286 : matrixDetCardDef_6) (hU : L.AuxNs220)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.AuxStruct4) (hδ : δ ≠ 0)
    (aux_sym_5417 : aux_sym_4393 δ ≤ L.J) :
    L.aux_sym_6479 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := aux_lem_32739 basic h_step_49286 hU hB m hm
  have hx := aux_lt_lem_519 hU
  have aux_sym_6395 : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((h_step_49286 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [aux_sym_6395]; exact hδ) (by rw [aux_sym_6395]; exact aux_sym_5417)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.AuxStruct4)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem aux_lem_8096 : auxDef_8530 := by
  intro house basic aux_sym_9506 order aux_sym_8187 aux_sym_5421 h_step_49286 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh h_step_40752 h_step_33477 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := aux_lt_lem_519 hU
  have aux_sym_5952 := aux_le_lem_5144 hU
  have h_step_33655 : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) h_step_40752
  have aux_sym_5417 : aux_sym_4393 δ ≤ L.J := (house δ δ).2.1.trans hlh
  have h_step_45713 := hR.aux_sym_4293
  have hW := aux_lem_15945 basic h_step_49286 hU hB (by omega) m hmn δ hδ aux_sym_5417
  have h_step_34892 : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.aux_sym_7269 l
    · change L.x ≤ 3 * L.x
      linarith
  have h_step_50144 : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have h_step_29386 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have h_step_46680 : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_step_6258 : L.AuxNs149 (Sum.elim z fun _ : Unit => 3 * L.x) (aux_sym_3699 (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.aux_sym_7170) (c + 2) :=
    aux_lem_15846 hU _ _ _ _ _ (by omega) h_step_34892 (sum_le_lem_218 order _ h_step_29386 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have h_step_11705 := ((h_step_49286 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 h_step_6258 hW
  have h_step_27897 : L.AuxNs3684 (Sum.elim z fun _ : Unit => 3 * L.x) (aux_sym_3491 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine aux_sym_8187 L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, aux_sym_2568, aux_sym_4641⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact aux_sym_2568 l
    · rw [aux_sym_4641 β]
      simp
  have h_step_4520 : L.AuxNs1240 (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨h_step_50144, h_step_34892, h_step_29386, h_step_46680, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := aux_sym_5421 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (aux_sym_3491 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) h_step_4520 hm1 h_step_27897
    h_step_40752 h_step_33477 h_step_11705
  have hrows : (aux_sym_3491 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => aux_sym_3491 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => aux_sym_3491 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold aux_sym_1884.aux_sym_6479 at hg
  rw [hrows] at hg
  have aux_sym_6395 : (Matrix.of fun b b' : Unit => aux_sym_198 (fun b => aux_sym_3491 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, aux_sym_198, Fintype.sum_sum_type, aux_sym_3491]
  have h_step_12413 :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have h_step_16644 := aux_lem_15846 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (aux_sym_3699 (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) h_step_34892
    (sum_le_lem_218 order _ (fun β => h_step_29386 _) h_step_12413) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := aux_sym_9506 L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => aux_sym_3491 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => aux_sym_3491 w (fun _ _ : Unit => δ) (Sum.inr b))
    (aux_sym_3699 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ h_step_16644 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [aux_sym_198, Fintype.sum_sum_type, aux_sym_3491])
    (by rw [aux_sym_6395]; exact hδ)
    (by rw [aux_sym_6395]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      aux_sym_3699 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = aux_sym_3699 (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [aux_sym_3699]
    · simp [aux_sym_3699, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.aux_sym_6479 (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => aux_sym_3491 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold aux_sym_1884.aux_sym_6479
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := aux_le_lem_10118 hU
    push_cast
    linarith
  have h_step_28212 : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have h_step_2259 : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((h_step_49286 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [aux_sym_198, Fintype.sum_sum_type, aux_sym_3491]) h_step_34892 (by omega) h_step_28212
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
