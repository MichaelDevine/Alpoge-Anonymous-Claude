import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

theorem le_of_ennreal_lem_3 {a m e l w : ℕ} {μ : ENNReal} (hμ : μ = (l : ENNReal) / w)
    (h : (a : ENNReal) + m / (e * μ) ≤ m) : a ≤ m ∧ m * w ≤ (m - a) * e * l := by
  have ham : a ≤ m := by
    have : (a : ENNReal) ≤ m := le_trans le_self_add h
    exact_mod_cast this
  refine ⟨ham, ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  subst hμ
  have h1 : (m : ENNReal) / (e * ((l : ENNReal) / w)) ≤ ((m - a : ℕ) : ENNReal) := by
    rw [ENNReal.natCast_sub]
    exact ENNReal.le_sub_of_add_le_left (ENNReal.natCast_ne_top _) h
  have hw0 : (w : ENNReal) ≠ 0 := by exact_mod_cast hw.ne'
  have aux_sym_8036 : (e : ENNReal) * ((l : ENNReal) / w) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hw0)
  rw [ENNReal.div_le_iff_le_mul (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl aux_sym_8036)] at h1
  have h2 : (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * e * l :=
    calc (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * (e * ((l : ENNReal) / w)) * w := by gcongr
      _ = ((m - a : ℕ) : ENNReal) * e * l := by
        rw [mul_assoc, mul_assoc, mul_assoc, ENNReal.div_mul_cancel hw0 (ENNReal.natCast_ne_top _)]
  exact_mod_cast h2

theorem aux_le_lem_894 {a m e l w k : ℕ} (hl : 0 < l) (hwl : w ≤ l) (aux_sym_9143 : k ≤ m)
    (ham : a ≤ m) (h : m * w ≤ (m - a) * e * l) : a * e + k ≤ m * e + k * (l - w) / l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hwl
  simp only [Nat.add_sub_cancel_left] at h ⊢
  have aux_sym_2075 := Nat.div_add_mod (k * v) (w + v)
  have aux_sym_3024 := Nat.mod_lt (k * v) hl
  by_contra hc
  push Not at hc
  have h3 : d * e + k * v / (w + v) + 1 ≤ k := by nlinarith
  nlinarith [Nat.mul_le_mul_left (w + v) h3, Nat.mul_le_mul_right w aux_sym_9143]

theorem aux_le_lem_7647 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {γ x : Γ₀}
    (h0 : γ ≠ 0) (h1 : γ ≤ 1) {N M : ℕ} (hNM : N ≤ M) (h : γ ^ N * x ≤ γ ^ M) : x ≤ 1 :=
  (pow_ne_zero N h0).isUnit.le_of_mul_le_mul_left
    (by rw [mul_one]; exact h.trans (pow_le_pow_right_of_le_one' h1 hNM))

theorem det_mem_of_matrix_lem_5 {K : Type} [Field K] (O : ValuationSubring K) {p : ℕ}
    (M : Matrix (Fin p) (Fin p) K) (h : ∀ a i, M a i ∈ O) : M.det ∈ O := by
  have hM : M = (O.subtype : O →+* K).mapMatrix (Matrix.of fun a i => (⟨M a i, h a i⟩ : O)) := by
    ext a i; rfl
  rw [hM, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a i => (⟨M a i, h a i⟩ : O))).2

theorem sum_le_of_prod_lem {K : Type} [Field K] (O : ValuationSubring K) {π U G : K}
    {t m a e : ℕ} {c : Fin t → K} (M : Fin t → Fin m → K) (cf : Fin m → ℕ)
    (hU : O.valuation U = O.valuation π ^ e) (heq : U ^ a * G = ∑ i, c i * ∏ j, M i j)
    (hc : ∀ i, c i ∈ O)
    (hM : ∀ i j, O.valuation (M i j) * O.valuation π ^ cf j ≤ O.valuation π ^ e) :
    O.valuation π ^ (a * e + ∑ j, cf j) * O.valuation G ≤ O.valuation π ^ (m * e) := by
  have hs : O.valuation ((∑ i, c i * ∏ j, M i j) * π ^ ∑ j, cf j) ≤ O.valuation π ^ (m * e) := by
    rw [Finset.sum_mul]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_mul, map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
      ← Finset.prod_mul_distrib]
    calc _ ≤ 1 * ∏ j : Fin m, O.valuation π ^ e :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (hc i)) (Finset.prod_le_prod fun j _ => hM i j)
      _ = _ := by
        rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [← heq, map_mul, map_mul, map_pow, map_pow, hU] at hs
  convert hs using 1
  rw [← pow_mul, pow_add, mul_comm e a, mul_right_comm]

theorem finset_card_eq_lem_21 {m p n : ℕ} (J : Fin m → Fin p → Fin n) (i : Fin n) :
    Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} =
      ∑ e, (Finset.univ.filter fun a => J e a = i).card := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

theorem aux_lem_5841 : auxDef_5296 := by
  intro h_step_47409 h_step_47720 h_step_28508 h_step_40647 h_step_19381 h_step_12883 h_step_46249 L K _ _ _ _ X Δ n p m E Y τ g b q z ι h_step_16059 h_step_27539 hτ
    h_step_15554 hq aux_sym_5150
  obtain ⟨hn, h_step_3637, hwl, -⟩ := h_step_16059
  obtain ⟨D, h_step_35907, h_step_13365⟩ := h_step_28508 L K X n b q z hn hq aux_sym_5150.parameters
  have h_step_18726 : ∀ j i, ι j = some i → z i ≠ 0 := by
    intro j i hji hz
    obtain ⟨l, hl⟩ := Δ.proper j
    have hmem := aux_mem_lem_1708 q (aux_sym_4716 Δ b j) l
    rw [aux_sym_5150.ideal j, hji] at hmem
    obtain ⟨c, -, hc⟩ := hmem
    simp only [Option.elim, hz, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero] at hc
    simp only [aux_sym_4716, div_eq_zero_iff, pow_eq_zero_iff', X.x_ne b, false_and, or_false] at hc
    exact hl hc
  refine ⟨fun J => (g : K) * (∏ e, aux_sym_14 (D ∘ J e) fun a => (τ a : K)) / (p.factorial : K) ^ m *
    ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) / Δ.level),
    fun J => ?_, ?_⟩
  swap
  · rw [h_step_40647 L K n p m D z (fun a => (τ a : K)) (g : K) h_step_35907]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_div_cancel_right₀]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    cases hj : ι j with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero _ (h_step_18726 j i hj)
  apply h_step_47720 L K X n b q _ hn h_step_3637
  intro O p' h_step_44625 hp' h_step_7839
  have hmem : ∀ w, w ∈ O ↔ w ∈ X.aux_sym_5398 b p' := fun w => by rw [← h_step_7839]; rfl
  have h_step_46242 : ∀ c : L, algebraMap L K c ∈ O := fun c =>
    (hmem _).2 (aux_mem_lem_2205 p' ((X.aux_sym_7565 b).algebraMap_mem c))
  have aux_sym_9857 : ∀ i, ∀ w ∈ O, D i w ∈ O := fun i w hw => (hmem _).2 (h_step_13365 p' hp' i w ((hmem w).1 hw))
  have h_step_54392 : X.aux_sym_5398 b q ⊆ O := fun w hw => (hmem w).2 (aux_subset_lem_173 hp' hw)
  have h_step_27609 : ∀ i, z i ∈ O := fun i =>
    h_step_54392 (aux_subset_lem_78 q (by rw [← aux_sym_5150.parameters]; exact aux_mem_lem_1708 q z i))
  have h_step_49761 : AuxNs4105 X O := ⟨h_step_44625, b, p', h_step_7839⟩
  have hfac : ((p.factorial : K) ^ m)⁻¹ ∈ O := by
    have := h_step_46242 (((p.factorial : L) ^ m)⁻¹)
    simpa using this
  have h_step_16025 : ∀ (j) (f : Fin n → ℕ), (ι j).elim 1 (fun i => z i ^ f i) ∈ O := by
    intro j f
    cases ι j with
    | none => exact O.one_mem
    | some i => exact pow_mem (h_step_27609 i) _
  have h_step_32768 : ∀ f : Fin Δ.count → Fin n → ℕ, (∏ j, (ι j).elim 1 fun i => z i ^ f j i) ∈ O :=
    fun f => prod_mem fun j _ => h_step_16025 j (f j)
  beta_reduce
  rw [div_eq_mul_inv, mul_right_comm]
  refine mul_mem ?_ hfac
  rcases h_step_27539 O h_step_49761 with hW | hW
  · have hE : ∀ x : E, (x : K) ∈ O := fun x => by
      have : x ∈ O.comap (algebraMap E K) := hW ▸ ValuationSubring.mem_top x
      exact ValuationSubring.mem_comap.1 this
    refine mul_mem (mul_mem (hE g) (prod_mem fun e _ => ?_)) (h_step_32768 _)
    exact det_mem_of_matrix_lem_5 O _ fun a i => aux_sym_9857 _ _ (hE _)
  obtain ⟨u, a, hu, ham, hreg⟩ := h_step_15554 _ hW
  have h_step_30317 : auxDef_11757 L p m (O.comap (algebraMap E K) : Set E) (aux_decl_196 L m τ (u ^ a * g)) := by
    simpa only [aux_decl_196, smul_smul] using hreg
  obtain ⟨t, c, y, hc, hy, hpb⟩ := h_step_19381 L K E p m τ (u ^ a * g) _ hτ h_step_30317
  have h_step_29086 : ∀ i, (c i : K) ∈ O := fun i => ValuationSubring.mem_comap.1 (hc i)
  have h_step_33697 : ∀ i e i', (y i e i' : K) ∈ O := fun i e i' => ValuationSubring.mem_comap.1 (hy i e i')
  have heq : ∀ J : Fin m → Fin p → Fin n,
      (u : K) ^ a * ((g : K) * ∏ e, aux_sym_14 (D ∘ J e) fun a => (τ a : K)) =
      ∑ i, (c i : K) * ∏ e, aux_sym_14 (D ∘ J e) fun i' => (y i e i' : K) := fun J => by
    have h := hpb fun e => D ∘ J e
    push_cast at h
    rw [← h, mul_assoc]
  obtain ⟨-, π, hπ, hdisc⟩ := h_step_47409 L K X O h_step_49761
  have hu0 : (u : K) ≠ 0 := by simpa using hu.1
  have h_step_5487 : O.valuation (u : K) < 1 := (comap_iff_of_ring_hom_lem_4 (algebraMap E K) O u).1 hu.aux_lem_166
  obtain ⟨j, hj⟩ := hdisc _ hu0
  have aux_sym_5293 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1
  have h_step_13317 : O.valuation π < 1 := hπ.aux_lem_166
  have h_step_32107 : 0 ≤ j := by
    by_contra hneg
    push Not at hneg
    have := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 aux_sym_5293) h_step_13317.le hneg.le
    rw [← hj] at this
    exact absurd h_step_5487 (not_lt.2 this)
  obtain ⟨e0, rfl⟩ := Int.eq_ofNat_of_zero_le h_step_32107
  rw [zpow_natCast] at hj
  have h_step_18955 : AuxNs5204 E O (O.comap (algebraMap E K)) e0 := ⟨rfl, π, u, hπ, hu, hj⟩
  have he0 := h_step_18955.aux_sym_233
  have aux_sym_4348 : intermediateFieldEnnrealNnrealDef X (ennrealNnrealISupDef Δ) E (O.comap (algebraMap E K)) ≤
      e0 * ennrealNnrealISupDef Δ O :=
    iInf_le_of_le O (iInf_le_of_le e0 (iInf_le_of_le ⟨h_step_49761, h_step_18955⟩ le_rfl))
  have h_step_20952 : (a : ENNReal) + m / (e0 * ennrealNnrealISupDef Δ O) ≤ m :=
    le_trans (add_le_add_right (ENNReal.div_le_div_left aux_sym_4348 _) _) ham
  have h_step_19766 : HasTrdeg2 L E p := ⟨τ, hτ⟩
  rcases h_step_46249 L K X Δ n b q z ι D O aux_sym_5150 h_step_35907 h_step_49761 h_step_54392 aux_sym_9857 with hμ | ⟨aux_sym_3336, i0, hj0, hzi, hμ⟩
  · obtain ⟨ha, aux_sym_7472⟩ := le_of_ennreal_lem_3 (l := 1) (w := 1) (by rw [hμ]; simp) h_step_20952
    refine mul_mem ?_ (h_step_32768 _)
    rw [← O.valuation_le_one_iff]
    refine aux_le_lem_7647 aux_sym_5293 h_step_13317.le (N := a * e0 + ∑ _e : Fin m, 1) (M := m * e0) ?_
      (sum_le_of_prod_lem O _ (fun _ => 1) hj (heq J) h_step_29086 fun i e => ?_)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at aux_sym_7472 ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
      simp only [Nat.add_sub_cancel_left] at aux_sym_7472
      nlinarith
    · rw [pow_one, ← hj]
      exact (h_step_12883 L K E p e0 O π u (D ∘ J e) (y i e) h_step_19766 h_step_46242 hπ hu hj (fun a' => aux_sym_9857 _)
        (h_step_33697 i e)).1
  have hγ : O.valuation π = O.valuation (z i0) := hπ.eq hzi
  rw [hγ] at hj
  have h_step_19906 : O.valuation (z i0) ≠ 0 := (Valuation.ne_zero_iff _).2 hzi.1
  obtain ⟨ha, aux_sym_7472⟩ := le_of_ennreal_lem_3 hμ h_step_20952
  by_cases hinj : ∀ e, Function.Injective (J e)
  swap
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨e, a1, a2, h12, aux_sym_8036⟩ := hinj
    have aux_sym_6395 : aux_sym_14 (D ∘ J e) (fun a => (τ a : K)) = 0 :=
      Matrix.det_zero_of_row_eq aux_sym_8036 (funext fun i => by simp [h12])
    rw [Finset.prod_eq_zero (Finset.mem_univ e) aux_sym_6395, mul_zero, zero_mul]
    exact O.zero_mem
  set cf : Fin m → ℕ := fun e => (Finset.univ.filter fun a => J e a = i0).card with hcf
  have h_step_31606 : ∀ e, cf e ≤ 1 := fun e => Finset.card_le_one.2 fun a1 h1 a2 h2 => hinj e (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2])
  have hk : ∑ e, cf e ≤ m :=
    calc ∑ e, cf e ≤ ∑ _e : Fin m, 1 := Finset.sum_le_sum fun e _ => h_step_31606 e
      _ = m := by simp
  have hcard : Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i0} = ∑ e, cf e :=
    finset_card_eq_lem_21 J i0
  have aux_sym_7917 := sum_le_of_prod_lem O _ cf hj (heq J) h_step_29086 fun i e => by
    by_cases hce : cf e = 0
    · rw [hce, pow_zero, mul_one, ← hj]
      refine (h_step_12883 L K E p e0 O (z i0) u (D ∘ J e) (y i e) h_step_19766 h_step_46242 hzi hu hj (fun a' => aux_sym_9857 _)
        (h_step_33697 i e)).2 fun a' => ?_
      have aux_sym_8036 : J e a' ≠ i0 := Finset.card_filter_eq_zero_iff.1 hce a' (Finset.mem_univ _)
      simp [h_step_35907.1, aux_sym_8036]
    · rw [le_antisymm (h_step_31606 e) (Nat.pos_of_ne_zero hce), pow_one, ← hj]
      exact (h_step_12883 L K E p e0 O (z i0) u (D ∘ J e) (y i e) h_step_19766 h_step_46242 hzi hu hj (fun a' => aux_sym_9857 _)
        (h_step_33697 i e)).1
  have h_step_43784 : O.valuation (∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) /
        Δ.level)) ≤
      O.valuation (z i0) ^ ((∑ e, cf e) * (Δ.level - Δ.weight aux_sym_3336) / Δ.level) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ aux_sym_3336), hj0, map_mul, Option.elim_some, map_pow,
      hcard]
    refine le_trans (mul_le_mul' le_rfl (d := 1) ?_) (le_of_eq (mul_one _))
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => (O.valuation_le_one_iff _).2 (h_step_16025 j _)
  rw [← O.valuation_le_one_iff, map_mul]
  refine aux_le_lem_7647 h_step_19906 hzi.aux_lem_166.le (N := a * e0 + ∑ e, cf e)
    (M := m * e0 + (∑ e, cf e) * (Δ.level - Δ.weight aux_sym_3336) / Δ.level)
    (aux_le_lem_894 Δ.aux_sym_1705 (hwl aux_sym_3336) hk ha aux_sym_7472) ?_
  rw [← mul_assoc, pow_add _ (m * e0)]
  exact mul_le_mul' aux_sym_7917 h_step_43784


end aux_sym_5167.AuxNs4562
