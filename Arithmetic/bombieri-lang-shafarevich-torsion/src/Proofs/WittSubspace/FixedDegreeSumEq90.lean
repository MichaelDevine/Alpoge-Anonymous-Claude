import Proofs.WittSubspace.FixedDegreeDefsWittMatrixWitt

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

private lemma sum_eq_lem_90 {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : CombinatoricsGraphNs4 fun _ : κ => n) :
    ∑ k, absDef_436 p I k = Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : κ => n => p ^ v.1.2) I := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma witt_subspace_eq_of_prime_lem_62 {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : CombinatoricsGraphNs4 fun _ : ζ => m + 1) :
    deg_ne_lem p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ζ => m + 1 => p ^ v.1.2) b : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma witt_subspace_le_lem_82 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma witt_subspace_mem_of_witt_matrix_lem_8 (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (core_arithmetic_eq_lem_15176 : ∀ l a, ArtinGaloisNs544 p K (m + 1) w (C : ℕ) (v l a)) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1)
    (M : MatrixLinearNs166 K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, absDef_436 p b (i, k) = absDef_436 p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ wittSubmoduleWittDef_2 p K (m + 1) w
      (C * ((Finsupp.weight (fun z : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m)) := by
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have IsPolyCoeffNatDegLePred6 : M ∈ IsSubmoduleAbsLePred p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
    intro b hb
    have h1 := witt_subspace_eq_of_prime_lem_62 (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← sum_eq_lem_90, ← sum_eq_lem_90, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change deg_ne_lem p 1 b ≤ _
    rw [le_div_iff₀ matrix_linear_eq_lem_7668, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ wittSubmoduleWittDef_2 p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem IsPolyCoeffNatDegLePred6
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => core_arithmetic_eq_lem_15176 q.1 q.2) hmem

private lemma witt_subspace_eq_of_witt_abs_lem (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ wittSubmoduleWittDef_2 p K n w a) (r : ℕ) : z ^ r ∈ wittSubmoduleWittDef_2 p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring


private lemma coeff_mem_of_witt_prime_lem_6 (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : ArtinGaloisNs544 p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := witt_subspace_eq_of_witt_abs_lem hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem witt_subspace_eq_lem_1896 : IsWittSubspaceEqPred1110 := by
  intro hS hL hId h_sum_hyp_356 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w h_closed_hyp_32 hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, core_arithmetic_eq_lem_15176, hu, -, hy⟩ := h_closed_hyp_32
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have matrix_linear_eq_lem_7668 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_lt_hyp_568 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast matrix_linear_eq_lem_7668
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have h_step_hyp_30728 : v = wittMatrixWittDef p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [wittMatrixWittDef, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, core_arithmetic_eq_lem_15176 l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨IsExpNormAbsExistsPred2, h_step_hyp_22720, h_step_hyp_4052⟩ := hL p m Γ K (Option ι) κ (by omega)
  have h_step_hyp_2578 : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (IsExpNormAbsExistsPred2 J' I) ≠ 0 → index p m Γ J' ≤ index p m Γ I := by
    intro J' I h
    have coeff_ne_zero_of_val_lem : IsExpNormAbsExistsPred2 J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (IsExpNormAbsExistsPred2 J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (h_step_hyp_22720 J' I b hb).2.2
    omega
  have h_step_hyp_38804 : ∀ J J', (ev K _ (wittDef_14 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := h_sum_hyp_356 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : CombinatoricsGraphNs4 fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤ θ + 1 := by
    intro I hI
    have := witt_subspace_le_lem_82 (p := p) hΓ I
    rw [div_le_iff₀ h_lt_hyp_568]
    have hle : Finsupp.weight (fun z : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ z.1.2) I ≤ (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (mvpolyPolyDerivDef_50 p m x (wittMatrixWittDef p x u₁ e δ) Q).support,
      (ev K _ (wittDef_14 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (IsExpNormAbsExistsPred2 J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [h_step_hyp_30728, (h_step_hyp_4052 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (IsExpNormAbsExistsPred2 J' I) = 0
    · simp [h2]
    · have hle := h_step_hyp_2578 J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp coeff_ne_zero_of_val_lem
      exact (h_step_hyp_38804 _ _ h1).trans (h_step_hyp_2578 _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (IsExpNormAbsExistsPred2 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_step_hyp_2578 J' I h2
    obtain ⟨-, hP⟩ := h_sum_hyp_356 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have log_height_le_lem_26 : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [log_height_le_lem_26, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have h_eq_hyp_998 := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', h_step_hyp_13002, h_step_hyp_45008⟩ := hu.2
    have h_step_hyp_48470 : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [h_step_hyp_13002, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have h_step_hyp_43350 : ArtinGaloisNs544 p K (m + 1) w (c : ℕ) u₁ := by rw [h_step_hyp_48470]; exact h_step_hyp_45008
    have hb := coeff_mem_of_witt_prime_lem_6 hS h_step_hyp_43350 (δ * (θ + 1))
    have polynomial_rings_eq_lem_496 : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (wittDef_14 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (wittDef_14 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), polynomial_rings_eq_lem_496, one_pow, one_mul]
    have h_eq_hyp_394 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb h_eq_hyp_998
    rw [← hM₁] at h_eq_hyp_394
    have h_eq_hyp_9454 := witt_subspace_mem_of_witt_matrix_lem_8 (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (IsExpNormAbsExistsPred2 J' I) fun b hb k => (h_step_hyp_22720 J' I b hb).2.1 k
    have hua := coeff_mem_of_witt_prime_lem_6 hS hu.1 a
    have core_arithmetic_eq_lem_7230 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ h_eq_hyp_394 h_eq_hyp_9454)
    refine (hS p K (m + 1) η S w).1 ?_ core_arithmetic_eq_lem_7230
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have log_height_abs_le_lem : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have h_step_hyp_23412 : δ * (θ + 1) ≤ θ + 1 := by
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
    have h_step_hyp_42952 : (c : ℝ) * (((Finsupp.weight (fun z : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have h_le_hyp_8752 : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast log_height_abs_le_lem
    push_cast at h_le_hyp_8752 h_step_hyp_42952 ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (IsExpNormAbsExistsPred2 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_step_hyp_2578 J' I h2
    obtain ⟨-, hP⟩ := h_sum_hyp_356 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have log_height_le_lem_26 : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt h_lt_hyp_568)
    rw [log_height_le_lem_26] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : ArtinGaloisNs544 p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have h_step_hyp_56518 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have h_eq_hyp_5718 := witt_subspace_mem_of_witt_matrix_lem_8 (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (IsExpNormAbsExistsPred2 J' I)
      fun b hb k => (h_step_hyp_22720 J' I b hb).2.1 k
    have core_arithmetic_eq_lem_7230 := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ h_step_hyp_56518 h_eq_hyp_5718
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ core_arithmetic_eq_lem_7230
    have hW := hWr I hI
    have log_height_abs_le_lem : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have h_le_hyp_8752 : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast log_height_abs_le_lem
    push_cast at h_le_hyp_8752 ⊢
    linarith

end Arithmetic2.FixedDegree
