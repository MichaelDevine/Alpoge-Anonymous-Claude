import Proofs.WittVector.WittMvpolyMatrix31

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

private lemma finsupp_sum_lem {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : aux_sym_87 fun _ : κ => n) :
    ∑ k, aux_sym_8248 p I k = Finsupp.weight (fun v : aux_sym_384 fun _ : κ => n => p ^ v.1.2) I := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma finsupp_eq_of_prime_lem_5 {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : aux_sym_87 fun _ : ζ => m + 1) :
    aux_sym_377 p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : aux_sym_384 fun _ : ζ => m + 1 => p ^ v.1.2) b : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma finsupp_le_lem_2 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : aux_sym_87 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : aux_sym_384 fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma finsupp_mem_of_witt_matrix_lem (hS : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (aux_sym_6589 : ∀ l a, AuxNs1362 p K (m + 1) w (C : ℕ) (v l a)) (I : aux_sym_87 fun _ : κ => m + 1)
    (M : AuxNs536 K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, aux_sym_8248 p b (i, k) = aux_sym_8248 p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ submoduleDef_114 p K (m + 1) w
      (C * ((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m)) := by
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have aux_sym_8921 : M ∈ submoduleDef_45 p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [submoduleDef_45, mem_restrictSupport_iff]
    intro b hb
    have h1 := finsupp_eq_of_prime_lem_5 (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : aux_sym_384 fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← finsupp_sum_lem, ← finsupp_sum_lem, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change aux_sym_377 p 1 b ≤ _
    rw [le_div_iff₀ aux_sym_6094, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ submoduleDef_114 p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem aux_sym_8921
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => aux_sym_6589 q.1 q.2) hmem

private lemma aux_lem_4412 (hS : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ submoduleDef_114 p K n w a) (r : ℕ) : z ^ r ∈ submoduleDef_114 p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring


private lemma coeff_mem_of_witt_prime_lem_2 (hS : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : AuxNs1362 p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ submoduleDef_114 p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := aux_lem_4412 hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem aux_lem_17758 : auxDef_9833 := by
  intro hS hL hId h_step_54536 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w h_step_10179 hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, aux_sym_6589, hu, -, hy⟩ := h_step_10179
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have aux_sym_6094 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_step_14950 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast aux_sym_6094
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have h_step_27127 : v = wittMatrixOptionDef p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [wittMatrixOptionDef, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, aux_sym_6589 l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨aux_sym_9774, h_step_20100, h_step_3569⟩ := hL p m Γ K (Option ι) κ (by omega)
  have h_step_2226 : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) ≠ 0 → index p m Γ J' ≤ index p m Γ I := by
    intro J' I h
    have aux_sym_8036 : aux_sym_9774 J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (aux_sym_9774 J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (h_step_20100 J' I b hb).2.2
    omega
  have h_step_34286 : ∀ J J', (ev K _ (aux_sym_2457 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := h_step_54536 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : aux_sym_87 fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤ θ + 1 := by
    intro I hI
    have := finsupp_le_lem_2 (p := p) hΓ I
    rw [div_le_iff₀ h_step_14950]
    have hle : Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I ≤ (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (aux_sym_6637 p m x (wittMatrixOptionDef p x u₁ e δ) Q).support,
      (ev K _ (aux_sym_2457 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [h_step_27127, (h_step_3569 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) = 0
    · simp [h2]
    · have hle := h_step_2226 J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp aux_sym_8036
      exact (h_step_34286 _ _ h1).trans (h_step_2226 _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_step_2226 J' I h2
    obtain ⟨-, hP⟩ := h_step_54536 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have aux_sym_2075 : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [aux_sym_2075, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have h_step_5868 := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', h_step_11465, h_step_39742⟩ := hu.2
    have h_step_42899 : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [h_step_11465, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have h_step_38285 : AuxNs1362 p K (m + 1) w (c : ℕ) u₁ := by rw [h_step_42899]; exact h_step_39742
    have hb := coeff_mem_of_witt_prime_lem_2 hS h_step_38285 (δ * (θ + 1))
    have aux_sym_989 : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (aux_sym_2457 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (aux_sym_2457 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), aux_sym_989, one_pow, one_mul]
    have h_step_2566 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb h_step_5868
    rw [← hM₁] at h_step_2566
    have h_step_53988 := finsupp_mem_of_witt_matrix_lem (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (aux_sym_9774 J' I) fun b hb k => (h_step_20100 J' I b hb).2.1 k
    have hua := coeff_mem_of_witt_prime_lem_2 hS hu.1 a
    have aux_sym_3246 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ h_step_2566 h_step_53988)
    refine (hS p K (m + 1) η S w).1 ?_ aux_sym_3246
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have aux_sym_1276 : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have h_step_20721 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have h_step_37944 : (c : ℝ) * (((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have h_step_31322 : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast aux_sym_1276
    push_cast at h_step_31322 h_step_37944 ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_step_2226 J' I h2
    obtain ⟨-, hP⟩ := h_step_54536 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have aux_sym_2075 : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt h_step_14950)
    rw [aux_sym_2075] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : AuxNs1362 p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have h_step_50015 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have h_step_32864 := finsupp_mem_of_witt_matrix_lem (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (aux_sym_9774 J' I)
      fun b hb k => (h_step_20100 J' I b hb).2.1 k
    have aux_sym_3246 := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ h_step_50015 h_step_32864
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ aux_sym_3246
    have hW := hWr I hI
    have aux_sym_1276 : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have h_step_31322 : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast aux_sym_1276
    push_cast at h_step_31322 ⊢
    linarith

end aux_sym_5167.AuxNs1036
