import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs2081

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem aux_le_lem_6795 {l : ι} (hτ : τ l ≤ 1) : aux_sym_74 K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem aux_le_lem_582 {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ aux_sym_74 K τ l ∧ aux_sym_74 K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ aux_sym_74 K τ l ∧
      aux_sym_74 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, aux_le_lem_6795 hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem aux_eq_lem_11747 (l : ι) : ∃ c, aux_sym_74 K τ l = c + 1 := ⟨_, rfl⟩

theorem aux_eq_lem_3125 (β : aux_sym_788 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    aux_decl_713 K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem aux_le_lem_6647 {β β' : aux_sym_788 dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    aux_decl_713 K dep β i = aux_decl_713 K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [aux_decl_713, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [aux_decl_713] at h
  | _ + 1, 0, _, _, h => by simp [aux_decl_713] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [aux_eq_lem_3125 β (Nat.le_of_succ_le_succ hi), aux_eq_lem_3125 β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem aux_ne_lem_136 (β β' : aux_sym_788 dep) : ∀ i, aux_decl_713 K dep β i ≠ .inr (β', true)
  | 0 => by simp [aux_decl_713]
  | _ + 1 => by simp [aux_decl_713]

theorem aux_le_lem_8096 (β : aux_sym_788 dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → aux_decl_53 K dep (aux_decl_713 K dep β i) = K.aux_sym_1296 + i * K.L
  | 0, _ => by simp [aux_decl_713, aux_decl_53]
  | i + 1, hi => by
    rw [aux_eq_lem_3125 β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem aux_le_lem_5404 (hτ : ∀ l, τ l ≤ 1) (β : aux_sym_788 dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) → aux_sym_7430 K dep τ (aux_decl_713 K dep β i, j) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [aux_eq_lem_3125 β (Nat.le_of_succ_le_succ (hi.trans (aux_le_lem_6795 (hτ _))))]
    exact if_pos hi

theorem aux_eq_lem_14183 (hτ : ∀ l, τ l ≤ 1) (β : aux_sym_788 dep) (j : Fin n) :
    aux_decl_275 K dep τ (aux_sym_363 K dep τ (β, false), j) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) j := by
  obtain ⟨c, hc⟩ := aux_eq_lem_11747 (K := K) (τ := τ) (G.aux_sym_788.aux_sym_73 β)
  have h_step_36346 : c ≤ K.Q ^ 13 := by
    have := aux_le_lem_6795 (K := K) (hτ (G.aux_sym_788.aux_sym_73 β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show aux_decl_275 K dep τ (aux_decl_713 K dep β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)), j) = _
  rw [hc, aux_eq_lem_3125 β h_step_36346]
  exact if_pos hc.ge

theorem nnreal_lem_58 {o : ℕ} (ho : o < n) (i : ℕ) : (aux_sym_6278 (n := n) o i : Fin n → ℝ≥0) = nnrealDef_31 ⟨o, ho⟩ i := by
  funext j
  unfold aux_sym_6278 nnrealDef_31
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem aux_lem_24126 (hS : AuxNs38 K dep τ) (β : aux_sym_788 dep) (i : ℕ) :
    aux_sym_437 (aux_sym_6278 (n := n) (G.aux_sym_788.aux_decl_404 β) (i + 1)) (aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) i) := by
  have ho : G.aux_sym_788.aux_decl_404 β < n := lt_of_lt_of_le β.2 (hS.fld_1694 (G.aux_sym_788.aux_sym_73 β)).2
  rw [nnreal_lem_58 ho, nnreal_lem_58 ho]
  exact aux_lem_29020 _ i

theorem aux_injective_lem_135 (hτ : ∀ l, τ l ≤ 1) : Function.Injective (aux_sym_363 K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change aux_decl_713 K dep β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) = aux_decl_713 K dep β' (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β')) at h
    rw [(aux_le_lem_6647 (aux_le_lem_6795 (hτ _)) (aux_le_lem_6795 (hτ _)) h).1]
  · exact absurd h (aux_ne_lem_136 (K := K) β β' (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)))
  · exact absurd h.symm (aux_ne_lem_136 (K := K) β' β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β')))
  · change (Sum.inr (β, true) : aux_sym_6119 K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem eq_zero_of_nnreal_lem_16 (ω : ι → ℝ≥0) :
    (∀ α j, nnrealDef_177 K dep τ ω (aux_sym_363 K dep τ α, j) = aux_sym_5344 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (aux_sym_363 K dep τ) → nnrealDef_177 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := aux_eq_lem_11747 (K := K) (τ := τ) (G.aux_sym_788.aux_sym_73 β)
      show nnrealDef_177 K dep τ ω (aux_decl_713 K dep β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)), j) = aux_sym_5344 K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := aux_sym_363 K dep τ) (β, true))).elim

theorem card_le_lem_72 (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) :
    Fintype.card (aux_sym_6119 K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (aux_sym_404 K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (AuxStruct196 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.aux_le_lem_7539 (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (aux_sym_788 dep) * 2 ≤ Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 1) + Fintype.card (aux_sym_788 dep) * 2 =
      Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 3) := by ring
  simp only [aux_sym_6119, aux_sym_404, AuxStruct196, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem aux_le_lem_1768 (o i : ℕ) (j : Fin n) : (aux_sym_6278 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold aux_sym_6278
  split_ifs <;> simp

theorem sum_le_lem_369 (o i : ℕ) : ∑ j : Fin n, (aux_sym_6278 o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (aux_sym_6278 o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => aux_le_lem_1768 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem sum_le_lem_331 (hN : K.AuxNs2514) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (aux_sym_6278 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_le_lem_369 (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.aux_le_lem_7795
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.aux_le_lem_42 (i := 1) (j := 13) (by norm_num)
  have h5 := hN.aux_le_lem_73 13
  linarith

theorem card_sum_le_lem_28 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_le_lem_418 (hN : K.AuxNs2514) (y : aux_sym_404 K dep) : ∑ j, (aux_sym_10625 K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 y.1)
  · simp only [aux_sym_10625, if_pos hc]
    exact sum_le_lem_331 hN (Nat.succ_le_of_lt y.2.2)
  · simp only [aux_sym_10625, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem nnreal_finset_le_lem_4 (hN : K.AuxNs2514) : ∀ x : aux_sym_6119 K dep, ∑ j, (aux_sym_7430 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_le_lem_418 hN y
  | .inr (β, false) => sum_le_lem_331 hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem nnreal_finset_le_lem_9 (hN : K.AuxNs2514) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : AuxStruct196 dep, ∑ j, (aux_sym_5344 K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)
    · simp only [aux_sym_5344, if_pos hc]
      exact sum_le_lem_331 hN (aux_le_lem_6795 (hτ _))
    · simp only [aux_sym_5344, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem aux_le_lem_85 (hN : K.AuxNs2514) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.aux_le_lem_3416]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem aux_lem_23216 (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) : AuxNs2081 K dep τ where
  aux_sym_9259 _ := aux_le_lem_582 (hS.tau _)
  aux_sym_10164 _ _ _ _ hi hi' h := aux_le_lem_6647 hi hi' h
  fld_2405 β β' i := aux_ne_lem_136 β β' i
  fld_261 x := aux_eq_lem_3125 x.1 (Nat.le_of_lt_succ x.2.2)
  fld_2521 β i hi := aux_le_lem_8096 β i hi
  fld_2136 β i j hi := aux_le_lem_5404 hS.tau β i j hi
  fld_22 β j := aux_eq_lem_14183 hS.tau β j
  aux_sym_10025 β i := aux_lem_24126 hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change AuxNs75.int (aux_decl_713 K dep β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β))) = false
      cases aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) <;> rfl
    | (_, true) => rfl⟩
  aux_sym_11033 := aux_injective_lem_135 hS.tau
  fld_2426 ω := eq_zero_of_nnreal_lem_16 ω
  card := by
    obtain ⟨h1, h2, h3⟩ := card_le_lem_72 hN hS
    have h_step_8262 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.fld_374])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans h_step_8262, h2.trans h_step_8262, h3.trans h_step_8262⟩
  size x := by
    have hzs := hN.aux_sym_9445
    have aux_sym_5952 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.aux_lt_lem_956.le (hN.aux_lt_lem_883 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.aux_sym_9445.2.2.2.2.2) (Nat.cast_nonneg _)
    have hW : K.aux_sym_10236 ≤ K.aux_sym_1296 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.aux_sym_10236 ≤ K.aux_sym_1296 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.aux_sym_9473.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.aux_sym_1296 = K.aux_sym_1296 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, h_step_10881⟩ := card_le_lem_72 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (card_sum_le_lem_28 _ _ (sum_le_lem_418 hN)).trans (aux_le_lem_85 hN hY)
    · exact (card_sum_le_lem_28 _ _ (nnreal_finset_le_lem_4 hN)).trans (aux_le_lem_85 hN hI)
    · exact (card_sum_le_lem_28 _ _ (nnreal_finset_le_lem_9 hN hS.tau ω)).trans (aux_le_lem_85 hN h_step_10881)

end AuxNs2081

theorem aux_lem_19770 : auxDef_2061 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact AuxNs2081.aux_lem_23216 hN hS

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
