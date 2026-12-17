import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe12

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs5044.C
open IntermediateField Set Module Submodule Filter aux_sym_9017
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_sym_1111 (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (U : Submodule k K) (i : ℕ) : span F (U : Set K) ^ i = span F ((U ^ i :) : Set K) := by
  rw [span_pow, pow_eq_span_pow_set U, span_span_of_tower]
theorem aux_decl_49 [CharZero k] (aux_sym_1193 : auxDef_3595) {n : ℕ} {U : Submodule k K} {τ : ℕ → ℝ} {c : ℝ} (c0 : 0 ≤ c) (t0 : ∀ d, 0 < τ d) (aux_sym_5420 : Antitone τ)
    (h : ∀ (F : IntermediateField k K) (d j N : ℕ), AuxNs360 F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j)
    (aux_sym_3409 : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K], ∀ d ≤ n, AuxNs360 F K → Algebra.trdeg F K = (d : ℕ) → 0 < d →
      ∃ F' : IntermediateField F K, F' ≠ ⊥ ∧ AuxNs360 F' K ∧ ∃ j > 0, ∃ r ≥ (0 : ℝ), (∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j ∣ i →
        (aux_sym_332 F ((U ^ i :) : Set K) : ℝ) ≤ (r * i + 1) ^ q * aux_sym_332 E ((U ^ i :) : Set K)) ∧ ∃ J > 0, ∃ N > 0, Box F F' ((span F (U : Set K) ^ J :) : Set K) N ∧ r * J ≤ c * N)
    (d : ℕ) (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (aux_sym_9054 : d ≤ n) (g : AuxNs360 F K) (e : Algebra.trdeg F K = d) (j J N : ℕ) (ρ : ℝ) (aux_sym_3336 : 0 < j)
    (aux_sym_3759 : 0 < N) (aux_sym_9724 : 0 ≤ ρ) (b : Box k F ((U ^ J :) : Set K) N) (l : ρ * J ≤ (n - d) * c * N)
    (a0 : ∀ i > 0, j ∣ i → (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico d n, (n * c * i / τ x + 1)) * aux_sym_332 F ((U ^ i :) : Set K))
    (a1 : J ≠ 0 → ∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j ∣ i →
      (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico d n, (n * c * i / τ x + 1)) * ((ρ * i + 1) ^ q * aux_sym_332 E ((U ^ i :) : Set K))) :
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ x ∈ Finset.range n, (n * c * i / τ x + 1) := by
  have p0 : ∀ (s : Finset ℕ) (i : ℕ), 0 ≤ ∏ x ∈ s, (n * c * i / τ x + 1) := fun s i => Finset.prod_nonneg fun x _ => by have := t0 x; positivity
  induction d using Nat.strong_induction_on generalizing F j J N ρ with
  | _ d ih =>
  rcases d.eq_zero_or_pos with rfl | d0
  · have al : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    have f1 : finrank F K = 1 := bot_eq_top_iff_finrank_eq_one.1 (top_le_iff.1 fun x _ => g x (al.isAlgebraic x))
    have := Module.finite_of_finrank_eq_succ f1
    refine frequently_atTop.2 fun m => ⟨j * (m + 1), m.le_succ.trans (Nat.le_mul_of_pos_left _ aux_sym_3336), (a0 _ (by positivity) (dvd_mul_right _ _)).trans ?_⟩
    rw [Finset.range_eq_Ico]
    exact mul_le_of_le_one_right (p0 _ _) (Nat.cast_le_one.2 ((finrank_le _).trans f1.le))
  obtain ⟨F', ne, g', j', aux_sym_7167, r, aux_sym_6612, cn, J', aux_sym_6704, N', aux_sym_10678, b', l'⟩ := aux_sym_3409 F d aux_sym_9054 g e d0
  obtain ⟨d', lt, e'⟩ := AuxNs1228.drop g F' ne e
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  have aux_sym_2 : Algebra.trdeg F F' = p := by
    have a := trdeg_add_eq F F' (A := K)
    rw [e, e', Nat.cast_add] at a
    exact (Cardinal.add_nat_inj d').1 a
  have h_step_32349 : ((p + d' : ℕ) : ℝ) ≤ n := Nat.cast_le.2 aux_sym_9054
  obtain ⟨s, s0, s1, s2, aux_sym_7098⟩ : ∃ s ≥ (0 : ℝ), s ≤ r ∧ s * J ≤ (n - (p + d' : ℕ)) * c * N ∧ ∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j * j' ∣ i →
      (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico (p + d') n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ q * aux_sym_332 E ((U ^ i :) : Set K)) := by
    by_cases z : r * J ≤ ρ * J
    · exact ⟨r, aux_sym_6612, le_rfl, z.trans l, fun E q t i i0 v => (a0 i i0 (dvd_of_mul_right_dvd v)).trans (mul_le_mul_of_nonneg_left (cn E q t i i0 (dvd_of_mul_left_dvd v)) (p0 _ _))⟩
    · exact ⟨ρ, aux_sym_9724, (lt_of_mul_lt_mul_right (not_le.1 z) J.cast_nonneg).le, l, fun E q t i i0 v => a1 (fun y => z (by simp [y])) E q t i i0 (dvd_of_mul_right_dvd v)⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have aux_sym_8407 := ((aux_sym_1193 F F' K _ _).2 b').1 N (N' * N) (mul_comm _ _).le
  rw [← pow_mul, aux_sym_1111] at aux_sym_8407
  have aux_sym_6691 := ((aux_sym_1193 k F K _ _).2 (((aux_sym_1193 k F K _ _).2 b).1 N' _ le_rfl)).2.2 F' _ aux_sym_8407
  rw [← pow_mul, ← pow_add] at aux_sym_6691
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have n0 : (0 : ℝ) < (N' * N : ℕ) := by positivity
  have aux_sym_1247 : s * (J * N' + J' * N : ℕ) ≤ (n - d') * c * (N' * N : ℕ) := by
    have u1 := mul_le_mul_of_nonneg_right s2 N'.cast_nonneg
    have aux_sym_8753 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s1 J'.cast_nonneg).trans l') N.cast_nonneg
    have aux_sym_10939 := mul_le_mul_of_nonneg_right p1 (mul_nonneg c0 n0.le)
    push_cast at u1 aux_sym_10939 ⊢
    linarith
  have aux_sym_2187 : s * τ d' ≤ n * c := by
    have u1 := mul_le_mul_of_nonneg_left (h (F'.restrictScalars k) d' _ _ g' e' (by omega) (by positivity) aux_sym_6691) s0
    have aux_sym_8753 : 0 ≤ d' * c * (N' * N : ℕ) := by positivity
    exact le_of_mul_le_mul_right (by linarith) n0
  have key : ∀ (i q : ℕ) (x : ℝ), 0 ≤ x → (∏ x ∈ Finset.Ico (p + d') n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ (p + q) * x) ≤
      (∏ x ∈ Finset.Ico d' n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ q * x) := fun i q x x0 => by
    rw [← Finset.prod_Ico_consecutive _ lt.le aux_sym_9054, pow_add, mul_assoc _ _ x, mul_left_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => s * i + 1) (fun _ _ => by positivity) fun y m => ?_))
      (p0 _ _)) (by positivity)
    rw [add_le_add_iff_right, le_div_iff₀ (t0 y), mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (aux_sym_5420 (Finset.mem_Ico.1 m).1) s0).trans aux_sym_2187) i.cast_nonneg
  have : IsScalarTower k F' K := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k F F', ← IsScalarTower.algebraMap_apply F F' K, ← IsScalarTower.algebraMap_apply]
  refine ih d' lt F' (by omega) g' e' (j * j') _ _ s (by positivity) (by positivity) s0 aux_sym_6691 aux_sym_1247
    (fun i i0 v => ((aux_sym_7098 F' p aux_sym_2 i i0 v).trans (key i 0 _ (Nat.cast_nonneg _))).trans_eq (by rw [pow_zero, one_mul])) fun _ E q t i i0 v =>
      (aux_sym_7098 (E.restrictScalars F) (p + q) ?_ i i0 v).trans (key i q _ (Nat.cast_nonneg _))
  have := (faithfulSMul_iff_algebraMap_injective F' E).2 (algebraMap F' E).injective
  rw [Nat.cast_add, ← aux_sym_2, ← t]
  exact (trdeg_add_eq F F' (A := E)).symm
end AuxNs2186.AuxNs5044.C
