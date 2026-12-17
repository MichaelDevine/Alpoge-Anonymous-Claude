import Mathlib
import Proofs.MvPolynomial.MvpolyDetFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6402

open Set

namespace AuxNs57

theorem aux_sym_5942 {φ ψ : ℝ → ℝ} {l M t : ℝ} (h : ∀ t ∈ Icc (-l) l, HasDerivAt φ (ψ t) t) (hM : ∀ t ∈ Ioo (-l) l, |ψ t| ≤ M)
    (ht : |t| ≤ l) : |φ 0 - φ t| ≤ M * |t| := by
  have key : ∀ a b, -l ≤ a → a < b → b ≤ l → |φ b - φ a| ≤ M * |b - a| := fun a b h1 h2 h3 => by
    obtain ⟨c, c1, c2⟩ := exists_hasDerivAt_eq_slope φ ψ h2 (fun x hx => (h x (Icc_subset_Icc h1 h3
      hx)).continuousAt.continuousWithinAt) fun x hx => h x (Icc_subset_Icc h1 h3 (Ioo_subset_Icc_self hx))
    rw [← div_le_iff₀ (abs_pos.2 (sub_pos.2 h2).ne'), ← abs_div, ← c2]
    exact hM c (Ioo_subset_Ioo h1 h3 c1)
  have aux_sym_7933 := (abs_nonneg t).trans ht
  rcases lt_trichotomy t 0 with a | rfl | a
  · simpa using key t 0 (abs_le.1 ht).1 a aux_sym_7933
  · simp
  · simpa [abs_sub_comm] using key 0 t (by linarith) a (abs_le.1 ht).2

theorem aux_decl_367 (hL : derivFinsetSumDef) {κ : ℕ} {φ : ℕ → ℝ → ℝ} {l aux_sym_7933 t ρ : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) (r2 : ρ ≤ 1 / 2)
    (hd : ∀ i, ∀ t ∈ Icc (-l) l, HasDerivAt (φ i) (φ (i + 1) t) t) (aux_sym_3389 : ∀ t ∈ Ioo (-l) l, |φ 0 t| ≤ 1)
    (aux_sym_8407 : ∀ t ∈ Ioo (-l) l, |φ 1 t| ≤ 2)
    (aux_sym_6691 : (∀ t ∈ Ioo (-l) l, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-l) l, φ (κ + 2) t ≤ 1) (ht : |t| = l - aux_sym_7933)
    (hl : aux_sym_7933 = 0 ∧ l ≤ ρ ^ (κ + 1) ∨ 0 < aux_sym_7933 ∧ l ≤ aux_sym_7933 * (1 + ρ)) :
    (∀ i ≤ κ, |φ i t| * aux_sym_7933 ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧ |φ 0 0 - ∑ i ∈ Finset.range (κ + 1),
      φ i t * (-t / aux_sym_7933 * aux_sym_7933) ^ i / i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1) := by
  have c : (2 : ℝ) ^ 2 ≤ 2 ^ (κ + 5) ^ 2 := pow_le_pow_right₀ one_le_two
    (le_trans (by omega) (Nat.le_self_pow two_ne_zero _))
  have t0 := abs_nonneg t
  rcases hl with ⟨rfl, hl⟩ | ⟨a, hl⟩
  · have h2 := aux_sym_5942 (hd 0) aux_sym_8407 (ht.trans (sub_zero l)).le
    have h3 := aux_sym_3389 0 ⟨by linarith, h0⟩
    refine ⟨fun i _ => ?_, ?_⟩
    · rcases i with _ | i
      · rw [abs_sub_comm] at h2
        linarith [abs_sub_abs_le_abs_sub (φ 0 t) (φ 0 0)]
      · simp
    · simpa [Finset.sum_range_succ'] using h2.trans (mul_le_mul (le_trans (by norm_num) c) (by linarith) t0
        (by positivity) : _ ≤ _ * ρ ^ (κ + 1))
  · obtain ⟨h2, h3⟩ := hL κ φ l h0 h1 (fun i t h => hd i t (Ioo_subset_Icc_self h)) aux_sym_3389 aux_sym_6691 t (by nlinarith)
    rw [div_mul_cancel₀ _ a.ne']
    refine ⟨fun i hi => le_trans (by gcongr; linarith) (h2 i (by omega)), h3.trans ?_⟩
    gcongr
    rw [div_le_iff₀ h0]
    nlinarith [le_of_mul_le_mul_left (show aux_sym_7933 * 0 ≤ aux_sym_7933 * ρ by linarith) a]

theorem aux_sym_7090 {ρ : ℝ} (r1 : 0 < ρ) (r2 : ρ ≤ 1) {n : ℕ} (hn : 1 ≤ n) : ∃ Λ : Finset ℝ, (Λ.card : ℝ) ≤ 3 * n / ρ ^ 2 ∧
    ∀ l ≤ 1, ∃ aux_sym_7933 ∈ Λ, aux_sym_7933 = 0 ∧ l ≤ ρ ^ n ∨ (0 < aux_sym_7933 ∧ l ≤ aux_sym_7933 * (1 + ρ)) ∧ aux_sym_7933 ≤ l := by
  have a1 : 1 ≤ (ρ ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ r1.le r2)
  have a2 := Nat.le_ceil (ρ ^ 2)⁻¹
  have a3 := Nat.ceil_lt_add_one (zero_le_one.trans a1)
  have aux_sym_6438 : (1 + ρ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  generalize ⌈(ρ ^ 2)⁻¹⌉₊ = m at a2 a3
  refine ⟨insert 0 ((Finset.range (m * n)).image fun e => (1 + ρ)⁻¹ ^ (e + 1)), (Nat.cast_le.2
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))).trans ?_, fun l hl => ?_⟩
  · rw [Finset.card_range, div_eq_mul_inv]; push_cast; nlinarith
  rcases le_or_gt l (ρ ^ n) with h | h
  · exact ⟨0, Finset.mem_insert_self _ _, .inl ⟨rfl, h⟩⟩
  obtain ⟨e, e1, e2⟩ := exists_nat_pow_near_of_lt_one ((pow_pos r1 n).trans h) hl (by positivity) aux_sym_6438
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 ?_)), .inr ⟨⟨by positivity,
    by rwa [pow_succ, inv_mul_cancel_right₀ (by positivity)]⟩, e1.le⟩⟩
  refine (pow_lt_pow_iff_right_of_lt_one₀ (by positivity) aux_sym_6438).1 (lt_of_le_of_lt ?_ (h.trans_le e2))
  rw [pow_mul, inv_pow]
  refine pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ r1 (le_trans ?_ (one_add_mul_le_pow (by linarith) m))) n
  rw [show ρ⁻¹ = (ρ ^ 2)⁻¹ * ρ by field_simp]
  nlinarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (aux_sym_6047 ι)} {D E : ℕ} {f g s : aux_sym_6047 ι} {v : ι → aux_sym_6047 ι}

omit [Fintype ι] [DecidableEq ι] in
theorem mul (h : f ∈ W L ^ D) (h' : g ∈ W L ^ E) : f * g ∈ W L ^ (D + E) := pow_add (W L) D E ▸ Submodule.mul_mem_mul h h'

omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_9569 (h : f ∈ W L ^ D) (n : ℕ) : f ^ n ∈ W L ^ (D * n) := pow_mul (W L) D n ▸ Submodule.pow_mem_pow _ h n

theorem mono (hA : auxDef_9491) (h : f ∈ W L ^ D) (l : D ≤ E) : f ∈ W L ^ E := (hA.1 ι L 0 D).1 E l h

theorem aux_sym_2745 (hA : auxDef_9491) (c : ℝ) : (fun _ => c) ∈ W L ^ D := by
  simpa using (hA.1 ι L 0 D).2.2.2.2.1 (MvPolynomial.C c) (by simp)

theorem aux_sym_1184 (hA : auxDef_9491) (i : ι) : (fun x => x i) ∈ W L ^ 1 := by
  simpa using (hA.1 ι L 0 1).2.2.2.2.1 (MvPolynomial.X i) (by simp)

theorem aux_sym_6637 (hA : auxDef_9491) {γ : ℝ → ι → ℝ} {t : ℝ} (h : HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t) (hg : aux_sym_10453 g) :
    HasDerivAt (fun t => g (γ t)) (aux_sym_3308 v g (γ t) / s (γ t)) t := by
  refine (((hg 1).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t h).congr_deriv (Eq.symm ?_)
  rw [(hA.1 ι [] 0 0).2.2.2.2.2.1, div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
  exact congrArg _ (funext fun j => (div_eq_inv_mul _ _).symm)

omit [DecidableEq ι] in
theorem deriv_lem_6 {κ : Type} [Fintype κ] (e : ι → κ) (hg : aux_sym_10453 g) (x : κ → ℝ) : HasFDerivAt (pull e g)
    ((fderiv ℝ g (x ∘ e)).comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i))) x :=
  ((hg 1).differentiable (by simp) (x ∘ e)).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (e i)).hasFDerivAt

noncomputable def aux_sym_373 (v : ι → aux_sym_6047 ι) (s g : aux_sym_6047 ι) : ℕ → aux_sym_6047 ι
  | 0 => g
  | i + 1 => s * aux_sym_3308 v (aux_sym_373 v s g i) - (2 * i : ℝ) • (aux_sym_373 v s g i * aux_sym_3308 v s)

noncomputable def aux_sym_2528 {μ : Type} (v : ι → aux_sym_6047 ι) (s : aux_sym_6047 ι) (G : μ → aux_sym_6047 ι) (ε : μ → Bool) (R : ℝ) (n : ℕ) :
    Option (Fin 3 × μ) → aux_sym_6047 ι
  | none => (fun _ => R : aux_sym_6047 ι) - ∑ i, (fun x => x i : aux_sym_6047 ι) ^ 2
  | some (k, l) => ![(fun _ => 1 : aux_sym_6047 ι) - G l ^ 2, (4 : ℝ) • s ^ 2 - aux_sym_3308 v (G l) ^ 2,
      (if ε l then 1 else -1 : ℝ) • aux_sym_373 v s (G l) n + s ^ (2 * n)] k

theorem aux_sym_296 (hA : auxDef_9491) (hL : derivFinsetSumDef) {μ : Type} {G : μ → aux_sym_6047 ι} {ε : μ → Bool} {R ρ η a b : ℝ} {κ : ℕ} {j : μ}
    (hs : s = aux_sym_3308 v (G j)) (aux_sym_10448 : aux_sym_10453 s) (hN : ∀ l i, aux_sym_10453 (aux_sym_373 v s (G l) i)) (r2 : ρ ≤ 1 / 2) {Λ : Finset ℝ}
    (hΛ : ∀ l ≤ 1, ∃ aux_sym_7933 ∈ Λ, aux_sym_7933 = 0 ∧ l ≤ ρ ^ (κ + 1) ∨ (0 < aux_sym_7933 ∧ l ≤ aux_sym_7933 * (1 + ρ)) ∧ aux_sym_7933 ≤ l) {γ : ℝ → ι → ℝ}
    (ha : a < 0) (hb : 0 < b) (tr : aux_sym_1065 v s γ a b) (hη : 0 < η)
    (h1 : ∀ t ∈ Ioo a b, ∀ k, η < aux_sym_2528 v s G ε R (κ + 2) k (γ t)) :
    ∃ σ ∈ ({1, -1} : Finset ℝ), ∃ aux_sym_7933 ∈ Λ, ∃ (u t θ : ℝ), (u = a ∨ u = b) ∧ 0 ≤ aux_sym_7933 ∧ |θ| ≤ 1 ∧ s (γ t) ≠ 0 ∧
      G j (γ t) - G j (γ u) + σ * aux_sym_7933 = 0 ∧ (∀ g, aux_sym_10453 g → aux_sym_3308 v g = 0 → g (γ u) = g (γ 0) ∧ g (γ t) = g (γ 0)) ∧
      ∀ l, (∀ i ≤ κ, |aux_sym_373 v s (G l) i (γ t) / s (γ t) ^ (2 * i)| * aux_sym_7933 ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧
        |G l (γ 0) - ∑ i ∈ Finset.range (κ + 1), aux_sym_373 v s (G l) i (γ t) / s (γ t) ^ (2 * i) * (θ * aux_sym_7933) ^ i /
          i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1) := by
  obtain ⟨σ, l, s1, s2, aux_sym_7098, l1, aux_sym_1247, aux_sym_2187⟩ : ∃ σ l : ℝ, σ ∈ ({1, -1} : Finset ℝ) ∧ |σ| = 1 ∧ (σ * l = a ∨ σ * l = b) ∧
      0 < l ∧ a ≤ -l ∧ l ≤ b := (le_total b (-a)).elim (fun h => ⟨1, b, by simp, by simp, by simp, hb, by linarith,
        le_rfl⟩) fun h => ⟨-1, -a, by simp, by simp, by simp, by linarith, by simp, h⟩
  have tr := fun t ht => tr t (Icc_subset_Icc aux_sym_1247 aux_sym_2187 ht)
  have h1 := fun t ht k => hη.trans (h1 t (Ioo_subset_Ioo aux_sym_1247 aux_sym_2187 ht) k)
  have aux_sym_3389 : ∀ m, ∀ t ∈ Ioo (-l) l, |G m (γ t)| < 1 := fun m t ht => by simpa [aux_sym_2528] using h1 t ht (some (0, m))
  have lin : ∀ t, |t| ≤ l → G j (γ t) = G j (γ 0) + t := fun t ht => by
    have := aux_sym_5942 (M := 0) (fun t ht => (aux_sym_6637 hA (tr t ht).2 (hN j 0)).sub (hasDerivAt_id t)) (fun t ht => by
      simp [aux_sym_373, ← hs, (tr t (Ioo_subset_Icc_self ht)).1]) ht
    simp only [zero_mul, abs_nonpos_iff, Pi.sub_apply, aux_sym_373, id] at this
    linarith
  have aux_sym_3490 : l ≤ 1 := not_lt.1 fun h => by
    linarith [lin 1 (by simpa using h.le), lin (-1) (by simpa using h.le), abs_lt.1 (aux_sym_3389 j 1 ⟨by linarith, h⟩),
      abs_lt.1 (aux_sym_3389 j (-1) ⟨by linarith, by linarith⟩)]
  obtain ⟨aux_sym_7933, m1, aux_sym_1112⟩ := hΛ l aux_sym_3490
  have aux_sym_9946 : 0 ≤ aux_sym_7933 ∧ aux_sym_7933 ≤ l := aux_sym_1112.elim (fun h => ⟨h.1.ge, h.1.trans_le l1.le⟩) fun h => ⟨h.1.1.le, h.2⟩
  have t1 : |σ * (l - aux_sym_7933)| = l - aux_sym_7933 := by rw [abs_mul, s2, one_mul, abs_of_nonneg (sub_nonneg.2 aux_sym_9946.2)]
  have t2 : |σ * (l - aux_sym_7933)| ≤ l := by linarith
  have aux_sym_9222 : |σ * l| ≤ l := by rw [abs_mul, s2, one_mul, abs_of_pos l1]
  refine ⟨σ, s1, aux_sym_7933, m1, σ * l, σ * (l - aux_sym_7933), -(σ * (l - aux_sym_7933)) / aux_sym_7933, aux_sym_7098, aux_sym_9946.1, ?_, (tr _ (abs_le.1 t2)).1,
    by rw [lin _ t2, lin _ aux_sym_9222]; ring, fun g g1 g2 => ?_, fun m => ?_⟩
  · rcases aux_sym_1112 with ⟨rfl, -⟩ | ⟨⟨h, h'⟩, -⟩
    · simp
    · rw [abs_div, abs_neg, t1, abs_of_pos h, div_le_one h]; nlinarith
  · have := fun t => aux_sym_5942 (t := t) (M := 0) (fun t ht => aux_sym_6637 hA (tr t ht).2 g1) fun t _ => by simp [g2]
    simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at this
    exact ⟨(this _ aux_sym_9222).symm, (this _ t2).symm⟩
  have sp := fun t (ht : t ∈ Ioo (-l) l) => (tr t (Ioo_subset_Icc_self ht)).1
  have := aux_decl_367 hL (φ := fun i t => aux_sym_373 v s (G m) i (γ t) / s (γ t) ^ (2 * i)) l1 aux_sym_3490 r2 (fun i t ht => by
      have s0 := (tr t ht).1
      refine ((aux_sym_6637 hA (tr t ht).2 (hN m i)).div ((aux_sym_6637 hA (tr t ht).2 aux_sym_10448).pow (2 * i))
        (pow_ne_zero _ s0)).congr_deriv ?_
      rcases i with _ | i <;> simp [aux_sym_373.eq_2 v s (G m) (_ + 1), aux_sym_373.eq_2 v s (G m) 0, mul_add] <;> field_simp
      ring)
    (fun t ht => by simpa [aux_sym_373] using (aux_sym_3389 m t ht).le) (fun t ht => by
      have h2 : aux_sym_3308 v (G m) (γ t) ^ 2 < 4 * s (γ t) ^ 2 := by simpa [aux_sym_2528] using h1 t ht (some (1, m))
      have h3 := sp t ht
      rw [show aux_sym_373 v s (G m) 1 (γ t) / s (γ t) ^ (2 * 1) = aux_sym_3308 v (G m) (γ t) / s (γ t) by simp [aux_sym_373]; field_simp]
      exact abs_le_of_sq_le_sq (by rw [div_pow, div_le_iff₀ (by positivity)]; linarith) zero_le_two) (by
      have h2 := fun t ht => h1 t ht (some (2, m))
      have h3 := fun t ht => (even_two_mul (κ + 2)).pow_pos (sp t ht)
      cases e : ε m <;> simp only [aux_sym_2528, e] at h2
      · exact .inr fun t ht => (div_le_one (h3 t ht)).2 (by simpa using (h2 t ht).le)
      · exact .inl fun t ht => (le_div_iff₀ (h3 t ht)).2 (by simpa [neg_le_iff_add_nonneg] using (h2 t ht).le))
    t1 (aux_sym_1112.imp_right And.left)
  simpa only [aux_sym_373, mul_zero, pow_zero, div_one] using this

theorem aux_decl_373 (hA : auxDef_9491) {S : ℕ} (hS : 16 ≤ S) {m κ : ℕ} (hm : m ≤ S) (hκ : κ < S) :
    (m + 1) * 2 ^ (m + 1) * (2 * ((3 * (m + 1) + 1) * (3 * (κ + 1)))) ≤ aux_sym_8248 2 S ∧
      (κ + 1) * (2 * 2 ^ (κ + 5) ^ 2) ≤ aux_sym_8248 2 S ∧ 16 * S ^ 3 ≤ 2 ^ S := by
  have h1 := (hA.2.2 0 0 S 0).2.2 hS
  have h2 : S < 2 ^ S := Nat.lt_two_pow_self
  have h3 : 16 * S ^ 3 ≤ 2 ^ S := ((Nat.mul_le_mul_right _ hS).trans_eq (by ring)).trans h1
  have h4 : 16 * S ^ 2 ≤ S ^ 3 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  refine ⟨le_trans ?_ ((hA.2.2 0 0 (2 ^ S) 0).2.2 (by omega)), ?_, h3⟩
  · calc _ ≤ 2 ^ S * 2 ^ (S + S) * 2 ^ S := by
          gcongr
          exacts [by omega, by omega, le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (show _ ≤ 4 * S by omega) (show _ ≤ 3 * S by omega))) (by nlinarith)]
      _ = _ := by ring
  · refine (Nat.mul_le_mul_right _ (show κ + 1 ≤ 2 ^ S by omega)).trans ?_
    rw [← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ S by nlinarith)

end AuxNs57

open AuxNs57 in
theorem AuxNs532 : auxDef_9491 → auxDef_3123 → derivFinsetSumDef → auxDef_10267 := by
  classical
  intro hA hE hL c K ι A μ _ _ _ S κ ρ L H aux_sym_5591 F pt P ⟨ok, hH, hP⟩ ⟨m1, hF, aux_sym_1112⟩ ⟨a, ha⟩ hκ r1 r2 ne
  obtain ⟨hS, hι, aux_sym_9531, -, h_step_52206, -⟩ := K.out ok
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_decl_373 hA hS m1 hκ
  have aux_sym_6603 : 16 * S ^ 2 ≤ S ^ 3 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  have h_step_14060 : 16 * S ≤ S ^ 2 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  have h_step_36088 : ∀ i ≤ κ + 2, (i + 1) * (7 * S ^ 2) ≤ 8 * S ^ 3 := fun i hi =>
    (Nat.mul_le_mul_right _ (show i + 1 ≤ S + 2 by omega)).trans (by nlinarith)
  have aux_sym_10448 := fun D => ((hA.1 ι L S D).2.2.2.2.2.2.2 aux_sym_9531).1
  have dq := (hA.1 ι L 0 0).2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3⟩ := ((hA.1 ι L S S).2.2.2.2.2.2.2 aux_sym_9531).2 H a fun i _ => hH i
  have aux_sym_3558 : ∀ {D f}, f ∈ W L ^ D → aux_sym_3308 v f ∈ W L ^ (D + 3 * S ^ 2) := fun h => sum_mem fun j _ =>
    mono hA (mul (v1 j) ((aux_sym_10448 _ _ h).2 j)) (by nlinarith)
  obtain ⟨M, hM⟩ := (P.image fun p => |H a (pt p)|).bddAbove
  obtain ⟨R, hR⟩ := (P.image fun p => ∑ i, pt p i ^ 2).bddAbove
  obtain ⟨G, g1, g2, aux_sym_8244, aux_sym_10718⟩ : ∃ G : Option μ → aux_sym_6047 ι, (∀ l, G (some l) = F l) ∧ (∀ l, G l ∈ W L ^ S) ∧
      (∀ p ∈ P, ∀ l, |G l (pt p)| < 1) ∧ ∀ p ∈ P, aux_sym_3308 v (G none) (pt p) ≠ 0 := by
    have M0 : 0 < |M| + 1 := by positivity
    refine ⟨fun o => o.elim ((|M| + 1)⁻¹ • H a) F, fun _ => rfl, Option.forall.2 ⟨Submodule.smul_mem _ _ (hH a), hF⟩,
      fun p hp => Option.forall.2 ⟨?_, aux_sym_1112 p hp⟩, fun p hp => ?_⟩
    · show |(_ * _ : ℝ)| < 1
      rw [abs_mul, abs_of_pos (inv_pos.2 M0), inv_mul_lt_one₀ M0]
      linarith [hM (Finset.mem_image_of_mem _ hp), le_abs_self M]
    · have := (v3 (H a) _).1 ((Function.update_eq_self a H).symm ▸ (hP p hp).2)
      rw [dq] at this ⊢
      simpa [fderiv_const_smul_field, M0.ne'] using this
  obtain ⟨⟨j, ε⟩, -, aux_sym_918, ⟨p1, p2⟩, aux_sym_838⟩ := hA.2.1 A (Option μ × (Option μ → Bool)) P Finset.univ (fun p b => ∀ l,
    |aux_sym_3308 v (G l) (pt p)| ≤ |aux_sym_3308 v (G b.1) (pt p)| ∧ 0 ≤ (if b.2 l then 1 else -1 : ℝ) * aux_sym_373 v (aux_sym_3308 v (G b.1)) (G l) (κ + 2)
      (pt p)) (fun p _ => (Finite.exists_max fun l => |aux_sym_3308 v (G l) (pt p)|).elim fun j hj => ⟨(j, fun l => decide
        (0 ≤ aux_sym_373 v (aux_sym_3308 v (G j)) (G l) (κ + 2) (pt p))), Finset.mem_univ _, fun l => ⟨hj l, by
          split_ifs with h <;> simp only [decide_eq_true_eq, not_le] at h <;> linarith⟩⟩) ne
  obtain ⟨s, hs⟩ : ∃ s, s = aux_sym_3308 v (G j) := ⟨_, rfl⟩
  simp only [← hs] at aux_sym_838
  have s1 : s ∈ W L ^ (S + 3 * S ^ 2) := hs ▸ aux_sym_3558 (g2 j)
  have n1 : ∀ l i, aux_sym_373 v s (G l) i ∈ W L ^ ((i + 1) * (7 * S ^ 2)) := fun l i => by
    induction i with
    | zero => exact mono hA (g2 l) (by omega)
    | succ i ih =>
      exact sub_mem (mono hA (mul s1 (aux_sym_3558 ih)) (by rw [add_one_mul (i + 1)]; omega))
        (Submodule.smul_mem _ _ (mono hA (mul ih (aux_sym_3558 s1)) (by rw [add_one_mul (i + 1)]; omega)))
  have aux_sym_8407 : ∀ k, aux_sym_2528 v s G ε (R + 1) (κ + 2) k ∈ W L ^ 2 ^ S := by
    rintro (_ | ⟨k, l⟩)
    · exact sub_mem (aux_sym_2745 hA _) (sum_mem fun i _ => mono hA (aux_sym_9569 (aux_sym_1184 hA i) 2) (by omega))
    fin_cases k
    exacts [sub_mem (aux_sym_2745 hA _) (mono hA (aux_sym_9569 (g2 l) 2) (by omega)), sub_mem (Submodule.smul_mem _ _ (mono hA (aux_sym_9569 s1 2)
      (by omega))) (mono hA (aux_sym_9569 (aux_sym_3558 (g2 l)) 2) (by omega)), add_mem (Submodule.smul_mem _ _ (mono hA (n1 l _)
        ((h_step_36088 _ le_rfl).trans (by omega)))) (mono hA (aux_sym_9569 s1 _) ((Nat.mul_le_mul (show _ ≤ 4 * S ^ 2 by omega)
          (show _ ≤ 4 * S by omega)).trans (le_trans (le_of_eq (by ring)) aux_sym_2634)))]
  obtain ⟨η, e0, e1⟩ := (hE ι v fun j => (aux_sym_10448 _ _ (v1 j)).1).2 _ _ (G j) (aux_sym_918.image pt) (fun k => (aux_sym_10448 _ _ (aux_sym_8407 k)).1)
    (aux_sym_10448 _ _ (g2 j)).1 (isBounded_iff_forall_norm_le.2 ⟨|R| + 2, fun x hx => (pi_norm_le_iff_of_nonneg
      (by positivity)).2 fun i => by
        have h1 : ∑ i, x i ^ 2 < R + 1 := by simpa [aux_sym_2528] using hx none
        have h2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i)
        exact abs_le.2 ⟨by nlinarith [le_abs_self R], by nlinarith [le_abs_self R]⟩⟩)
    (fun x hx e => by simpa [aux_sym_2528, hs, e] using hx (some (1, j))) (Finset.forall_mem_image.2 fun p hp => by
      have h1 := abs_pos.1 ((abs_pos.2 (aux_sym_10718 p (p1 hp))).trans_le (aux_sym_838 p hp none).1)
      rintro (_ | ⟨k, l⟩)
      · simpa [aux_sym_2528] using (hR (Finset.mem_image_of_mem _ (p1 hp))).trans_lt (lt_add_one R)
      fin_cases k
      · simpa [aux_sym_2528] using aux_sym_8244 p (p1 hp) l
      · have := sq_le_sq.2 (aux_sym_838 p hp l).1
        show 0 < 4 * s (pt p) ^ 2 - aux_sym_3308 v (G l) (pt p) ^ 2
        linarith [sq_pos_of_ne_zero h1]
      · exact add_pos_of_nonneg_of_pos (aux_sym_838 p hp l).2 ((even_two_mul _).pow_pos h1))
  obtain ⟨Λ, l1, aux_sym_1247⟩ := aux_sym_7090 r1 (by linarith) κ.succ_pos
  obtain ⟨⟨σ, k, aux_sym_7933⟩, -, aux_sym_3199, ⟨aux_sym_1323, aux_sym_1492⟩, aux_sym_4257⟩ := hA.2.1 A (ℝ × Option (Fin 3 × Option μ) × ℝ) aux_sym_918
    ({1, -1} ×ˢ Finset.univ ×ˢ Λ) (fun p b => ∃ (x y : ι → ℝ) (θ : ℝ), aux_sym_2528 v s G ε (R + 1) (κ + 2) b.2.1 x = η ∧
      aux_sym_3308 v (aux_sym_2528 v s G ε (R + 1) (κ + 2) b.2.1) x ≠ 0 ∧ 0 ≤ b.2.2 ∧ |θ| ≤ 1 ∧ s y ≠ 0 ∧
      G j y - G j x + b.1 * b.2.2 = 0 ∧ (∀ g, aux_sym_10453 g → aux_sym_3308 v g = 0 → g x = g (pt p) ∧ g y = g (pt p)) ∧
      ∀ l, (∀ i ≤ κ, |aux_sym_373 v s (G l) i y / s y ^ (2 * i)| * b.2.2 ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧
        |G l (pt p) - ∑ i ∈ Finset.range (κ + 1), aux_sym_373 v s (G l) i y / s y ^ (2 * i) * (θ * b.2.2) ^ i /
          i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1)) (fun p hp => by
      obtain ⟨γ, a, b, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327⟩ := e1 _ (Finset.mem_image_of_mem _ hp)
      obtain ⟨σ, d1, aux_sym_7933, d2, u, t, θ, d3, aux_sym_5663⟩ := aux_sym_296 hA hL hs (aux_sym_10448 _ _ s1).1 (fun l i => (aux_sym_10448 _ _ (n1 l i)).1) r2 aux_sym_1247
        c1 c2 (hs ▸ aux_sym_10046) e0 aux_sym_4544
      obtain ⟨k, aux_sym_6133, aux_sym_7310⟩ := aux_sym_6327 u d3
      exact ⟨(σ, k, aux_sym_7933), by simpa [d2] using d1, γ u, γ t, θ, aux_sym_6133, aux_sym_7310, aux_sym_10146 ▸ aux_sym_5663⟩) (Finset.nonempty_iff_ne_empty.2
        fun e => by simp [e, ne.ne_empty] at p2)
  choose! x y θ x1 aux_sym_9368 aux_sym_9616 aux_sym_647 aux_sym_3929 aux_sym_3541 aux_sym_3114 aux_sym_8301 using aux_sym_4257
  have aux_sym_6691 := sub_mem (aux_sym_8407 k) (aux_sym_2745 hA η)
  dsimp only at x1 aux_sym_9368 aux_sym_9616 aux_sym_3541 aux_sym_8301
  generalize aux_sym_2528 v s G ε (R + 1) (κ + 2) k = h at x1 aux_sym_9368 aux_sym_6691
  have up : ∀ f ∈ W L ^ 2 ^ S, ∀ i, Function.update H a f i ∈ W L ^ 2 ^ S := fun f hf =>
    (Function.forall_update_iff H fun _ g => g ∈ W L ^ 2 ^ S).2 ⟨hf, fun i _ => mono hA (hH i) (by omega)⟩
  have u0 := up _ aux_sym_6691
  have u1 := up _ (mono hA (g2 j) (by omega))
  have w := fun D => (hA.1 (Option (ι ⊕ ι)) (L.map (pull (some ∘ .inl))) 0 D).2.1 (L.map (pull (some ∘ .inr)))
  have aux_sym_6643 := fun D f hf => (w D).1 ((hA.1 ι L 0 D).2.2.1 _ _ f hf)
  have aux_sym_3055 := fun D f hf => (w D).2 ((hA.1 ι L 0 D).2.2.1 _ _ f hf)
  have C0 : (0 : ℝ) < 2 ^ (κ + 5) ^ 2 := by positivity
  have C1 : (κ + 1 : ℝ) * (2 * 2 ^ (κ + 5) ^ 2) ≤ aux_sym_8248 2 S := by exact_mod_cast aux_sym_619
  generalize (2 : ℝ) ^ (κ + 5) ^ 2 = C at aux_sym_8301 C0 C1
  refine ⟨_, fun o => o.elim ((fun z => z none) * pull (some ∘ .inr) s - fun _ => 1) (Sum.elim
      (fun i => pull (some ∘ .inl) (Function.update H a (h - fun _ => η) i)) fun i => pull (some ∘ .inr)
        (Function.update H a (G j) i) - pull (some ∘ .inl) (Function.update H a (G j) i) +
          fun _ => if i = a then σ * aux_sym_7933 else 0), (aux_sym_5591.erase a).image (some ∘ .inl),
    fun q => (aux_sym_7933 ^ (q.1 : ℕ) / (2 * C)) • (pull (some ∘ .inr) (aux_sym_373 v s (F q.2) q.1) * (fun z => z none) ^ (2 * (q.1 : ℕ))),
    fun p o => o.elim (s (y p))⁻¹ (Sum.elim (x p) (y p)), aux_sym_3199, ⟨aux_sym_1323.trans p1, p2.trans ((mul_le_mul_of_nonneg_left aux_sym_1492
      (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))⟩,
    ⟨(K.out h_step_52206).2.2.2.1 _ (by omega), ?_, fun p hp => ⟨?_, fun ξ hξ => ?_⟩⟩, ⟨?_, fun q => Submodule.smul_mem _ _
      (mono hA (mul (aux_sym_3055 _ _ (g1 q.2 ▸ n1 _ _)) (aux_sym_9569 (aux_sym_1184 hA none) _)) (by have := h_step_36088 q.1 (by omega); omega)),
      fun p hp q => ?_⟩, ?_, fun p hp => ⟨fun i => 2 * C * θ p ^ (i : ℕ) / (i : ℕ).factorial, ?_, fun l => ?_⟩⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 aux_sym_7014) (by positivity))
    have : (({1, -1} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    simp only [Finset.card_univ, Finset.card_product, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, mul_div_assoc, Nat.cast_ofNat] at l1 ⊢
    gcongr
  · rintro (_ | i | i)
    exacts [sub_mem (mono hA (mul (aux_sym_1184 hA none) (aux_sym_3055 _ _ s1)) (by omega)) (aux_sym_2745 hA _), aux_sym_6643 _ _ (u0 i),
      add_mem (sub_mem (aux_sym_3055 _ _ (u1 i)) (aux_sym_6643 _ _ (u1 i))) (aux_sym_2745 hA _)]
  · rintro (_ | i | i) hi
    · exact sub_eq_zero.2 (inv_mul_cancel₀ (aux_sym_3929 p hp))
    · show Function.update H a _ i (x p) = 0
      by_cases e : i = a
      · simp [e, x1 p hp]
      · rw [Function.update_of_ne e, (aux_sym_3114 p hp _ (aux_sym_10448 _ _ (hH i)).1 (v2 i e)).1]
        exact (hP p (p1 (aux_sym_1323 hp))).1 i fun m => hi (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨e, m⟩))
    · show Function.update H a _ i (y p) - Function.update H a _ i (x p) + _ = 0
      by_cases e : i = a
      · simpa [e] using aux_sym_3541 p hp
      · simp [e, aux_sym_3114 p hp _ (aux_sym_10448 _ _ (hH i)).1 (v2 i e)]
  · have aux_sym_1305 : (fun i => ξ (some (.inl i))) = 0 := (v3 (h - fun _ => η) (x p)).2 (by
      have := aux_sym_9368 p hp
      rwa [dq, ← fderiv_sub_const η, ← dq] at this) _ fun i =>
        (congrArg (· ξ) (deriv_lem_6 _ (aux_sym_10448 _ _ (u0 i)).1 _).fderiv).symm.trans (hξ (some (.inl i)))
    have f1 : (fun i => ξ (some (.inr i))) = 0 := (v3 (G j) (y p)).2 (hs ▸ aux_sym_3929 p hp) _ fun i => by
      have : fderiv ℝ _ (y p) (fun i => ξ (some (.inr i))) - fderiv ℝ _ (x p) (fun i => ξ (some (.inl i))) = (0 : ℝ) :=
        (congrArg (· ξ) (((deriv_lem_6 _ (aux_sym_10448 _ _ (u1 i)).1 _).sub (deriv_lem_6 _ (aux_sym_10448 _ _ (u1 i)).1 _)).add_const
          _).fderiv).symm.trans (hξ (some (.inr i)))
      rwa [aux_sym_1305, map_zero, sub_zero] at this
    have f2 : (s (y p))⁻¹ * fderiv ℝ s (y p) (fun i => ξ (some (.inr i))) + s (y p) * ξ none = 0 :=
      (congrArg (· ξ) (((hasFDerivAt_apply none _).mul (deriv_lem_6 _ (aux_sym_10448 _ _ s1).1 _)).sub_const (1 : ℝ)).fderiv).symm.trans
        (hξ none)
    funext o
    rcases o with _ | i | i
    exacts [by simpa [f1, aux_sym_3929 p hp] using f2, congrFun aux_sym_1305 i, congrFun f1 i]
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul hκ m1).trans (by nlinarith)
  · have := (aux_sym_8301 p hp (some q.2)).1 q.1 (by omega)
    show |_ * (aux_sym_373 v s (F q.2) q.1 (y p) * (s (y p))⁻¹ ^ _)| < 1
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (aux_sym_9616 p hp) _) (by positivity)), inv_pow, ← div_eq_mul_inv,
      ← g1, div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  · rw [Finset.card_image_of_injective _ ((Option.some_injective _).comp Sum.inl_injective),
      Finset.card_erase_add_one ha]
  · refine (Finset.sum_le_card_nsmul _ _ (2 * C) fun i _ => ?_).trans (by simpa using C1)
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity), Nat.abs_cast]
    exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (aux_sym_647 p hp)))
  · refine le_trans (le_of_eq ?_) ((aux_sym_8301 p hp (some l)).2.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [κ.cast_nonneg (α := ℝ)]) (by positivity)))
    rw [Finset.sum_range, g1]
    refine congrArg (|_ - ·|) (Finset.sum_congr rfl fun i _ => ?_)
    show _ * (_ * (aux_sym_373 v s (F l) i (y p) * (s (y p))⁻¹ ^ _)) = _
    rw [inv_pow, ← div_eq_mul_inv, mul_pow]
    field_simp

end AuxNs6402
