import Proofs.Derivation.DerivationMvpolyMatrix81
import Proofs.Derivation.DerivationMvpolyPolyEqZero5

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_9728.A
open MvPolynomial Classical
open W (aux_decl_190)
open aux_sym_2639 (complexDef_150 AuxNs5727 AuxNs3832)

theorem aux_sym_5331 (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hp hq
    refine ⟨a + b + 1, fun X h => ?_⟩
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_right a b)
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_left b a)
    rw [map_add, pow_succ]
    nlinarith [ha X h, hb X h, pow_nonneg (zero_le_two.trans h) (a + b)]
  | monomial n a =>
    refine ⟨a + n, fun X h => ?_⟩
    rw [Polynomial.aeval_monomial, pow_add]
    exact mul_le_mul_of_nonneg_right ((show (a : ℝ) ≤ 2 ^ a by exact_mod_cast a.lt_two_pow_self.le).trans
      (pow_le_pow_left₀ zero_le_two h a)) (pow_nonneg (zero_le_two.trans h) n)
variable {S : aux_sym_10109} {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {M w k : ℕ} {y : aux_sym_3583 D.n ℝ} {f g h : aux_sym_3583 D.n ℝ → ℂ} {s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ}
  {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {x : aux_sym_8644 D → aux_sym_7723 D M w} {δ : aux_sym_8644 D → Derivation ℂ (aux_sym_7723 D M w) (aux_sym_7723 D M w)}
theorem aux_le_lem_2449 (D : AuxStruct54) : aux_decl_190 D ≤ D.n := (Nat.div_le_self _ _).trans (Matrix.rank_le_width _)
theorem aux_decl_16 {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 M) (u : aux_sym_47 γ y ∈ D.X) : y ∈ D.X := by
  have mul : ∀ (a b : aux_sym_5527 D.n) y, aux_sym_47 (a * b) y = aux_sym_47 a (aux_sym_47 b y) := fun a b y => by
    rw [aux_sym_47, aux_sym_47, aux_sym_47, Matrix.mulVec_mulVec]; exact congrArg (Matrix.mulVec · y) (Matrix.map_mul (f := Int.castRingHom ℝ))
  have one : ∀ y : aux_sym_3583 D.n ℝ, aux_sym_47 1 y = y := fun y => by simp [aux_sym_47]
  have k : ∀ y, aux_sym_47 γ y ∈ D.X ↔ y ∈ D.X := by
    clear u
    induction g using Subgroup.closure_induction with
    | mem γ a => exact fun y => ⟨fun u => (a.1.2.ge u).elim fun z e => by
        rw [← one y, ← inv_mul_cancel γ, mul, ← e.2, ← mul, inv_mul_cancel, one]; exact e.1, fun u => a.1.2.le ⟨y, u, rfl⟩⟩
    | one => exact fun y => by rw [one]
    | mul a b _ _ p q => exact fun y => by rw [mul, p, q]
    | inv a _ p => exact fun y => by rw [← p, ← mul, mul_inv_cancel, one]
  exact (k y).1 u
theorem aux_eq_lem_12398 (m : y ∈ D.X) (r : aux_sym_7723 D M w) : aux_sym_262 r y = aux_sym_1812 ⟨y, m⟩ 1 r := dif_pos m
theorem aux_sym_3469 (d : aux_sym_4818 s β h x δ) (y : D.X) : aux_sym_1812 y 1 ∘ x = s y := funext fun i => (congrFun (d i).1 _).trans (by simp [hat])
theorem aux_eq_lem_884 (d : aux_sym_4818 s β h x δ) (y : D.X) (P : MvPolynomial (aux_sym_8644 D) ℂ) : aux_sym_1812 y 1 (aeval x P) = eval (s y) P :=
  (comp_aeval_apply _ _ _).trans (congrArg (aeval · P) (aux_sym_3469 d y))
theorem aux_lem_32089 (e : Set.EqOn f g D.X) (o : aux_sym_7836.aux_sym_83 D f y k) : aux_sym_7836.aux_sym_83 D g y k :=
  o.congr' (eventually_mem_nhdsWithin.mono e) Filter.EventuallyEq.rfl
theorem mk (l : AuxNs5727 D Γ M) (m : complexDef_150 D Γ (w * k) f) : ∃ r ∈ complexDef_360 M w Γ k, ∀ y : D.X, aux_sym_1812 y 1 r = f y :=
  ⟨⟨_, Algebra.subset_adjoin ⟨k, f, ⟨m.1, fun γ a => m.2 γ (l.2.2.1 a)⟩, rfl⟩⟩, Submodule.subset_span ⟨f, m, rfl⟩,
    fun y => (congrArg (· * f y) (one_pow k)).trans (one_mul _)⟩
theorem aux_decl_53 {Ξ Y 𝔇} (c : AuxStruct76 S D Γ M w Ξ Y s 𝔇 β h) : 0 < w ∧ w ≤ Y ∧ ((𝔇.totalDegree - 1 : ℕ) : ℝ) ≤ Y ∧
    (∀ μ, W.aux_sym_1830 Y (𝔇.coeff μ)) ∧ ∀ b ∈ Ξ, eval (s b) 𝔇 ≠ 0 := by
  obtain ⟨r, Δ, z, a, e, -, c⟩ := c.emb
  exact ⟨e.pos.2.2.2.1, (Nat.cast_le.2 ((Nat.le_add_right _ _).trans e.pos.2.2.2.2)).trans a,
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩

theorem aux_lem_90 (aux_sym_3750 : auxDef_2501) (h_step_14792 : finsetISupSumDef) (aux_sym_2134 : auxDef_4428 S) (h_step_50843 : auxDef_1462) (h_step_16220 : auxDef_13303 S) (tan : auxDef_12293 S) : auxDef_1254 S := fun n => by
  obtain ⟨⟨_, h_step_16220⟩, _, tan⟩ := And.intro (h_step_16220 n) (tan n)
  refine ⟨2 * n, fun D Γ M w Ξ Y s 𝔇 β h aux_sym_9054 c h_step_54160 sub d ⟨m, U, x₀, d', sd, aux_sym_4565, aux_sym_5928⟩ k j => ?_⟩
  obtain ⟨x, δ, dl, aux_sym_1009⟩ := aux_sym_2134 D Γ M w Ξ Y s 𝔇 β h c
  obtain ⟨aux_sym_7230, aux_sym_9748⟩ := h_step_16220 D Γ M w Ξ Y s 𝔇 β h x δ aux_sym_9054 c dl aux_sym_1009
  obtain ⟨_, aux_sym_3750⟩ := aux_sym_3750 (aux_decl_190 D)
  obtain ⟨-, aux_sym_3055, d1, -, nz⟩ := aux_decl_53 c
  obtain ⟨lv, -, y2, aux_sym_10903, -⟩ := c.aux_sym_5807
  have aux_sym_4243 := fun k r => ((h_step_14792 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have t1 : (1 : ℝ) ≤ k + j + 1 := le_add_of_nonneg_left (by positivity)
  have aux_sym_2778 : 1 ≤ Y ^ 2 := by nlinarith
  have one : ∀ i, ∃ (ρ : ℕ) (Λ : aux_sym_7723 D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d' i * ((k + j + 1) * Y ^ 2) ^ aux_decl_190 D ∧ ∀ r ∈ complexDef_360 M w Γ k,
      Λ r = 0 → ∀ y ∈ D.aux_sym_179 (U i) (x₀ i), aux_sym_262 (aeval x 𝔇) y ≠ 0 → aux_sym_7836.aux_sym_83 D (aux_sym_262 r) y j := fun i => by
    by_cases e : ∃ y ∈ D.aux_sym_179 (U i) (x₀ i), aux_sym_262 (aeval x 𝔇) y ≠ 0
    swap
    · exact ⟨0, 0, by rw [Nat.cast_zero]; positivity, fun _ _ _ y a b => absurd ⟨y, a, b⟩ e⟩
    obtain ⟨J, aux_sym_7167, aux_sym_4350⟩ := tan D Γ M w Ξ Y s 𝔇 β h x δ aux_sym_9054 c dl aux_sym_1009 _ _ (aux_sym_4565 i).1 e
    obtain ⟨𝔭, hp⟩ : ∃ 𝔭 : Ideal (aux_sym_7723 D M w), ∀ r, r ∈ 𝔭 ↔ ∀ y ∈ D.aux_sym_179 (U i) (x₀ i), aux_sym_262 r y = 0 :=
      ⟨⨅ y : D.aux_sym_179 (U i) (x₀ i), RingHom.ker (aux_sym_1812 ⟨y.1, y.2.1⟩ 1), fun r => Ideal.mem_iInf.trans
        ⟨fun a y b => (aux_eq_lem_12398 b.1 r).trans (a ⟨y, b⟩), fun a y => (aux_eq_lem_12398 y.2.1 r).symm.trans (a y y.2)⟩⟩
    obtain ⟨Λ, hΛ⟩ := aux_sym_3750 _ _ x δ 𝔇 _ aux_sym_1009 𝔭 J (fun k => d' i * (w * k + 1) ^ D.aux_sym_5355 (U i) (x₀ i)) (fun a b l => by dsimp only; gcongr)
      (fun k g a b c l => (hp _).2 (aux_sym_4350 k g a (fun y u => ⟨(hp _).1 b y u, fun l v => (hp _).1 (c l v) y u⟩) l))
      (fun k f a => ((aux_sym_4565 i).2.2 (w * k) (fun l => aux_sym_262 (f l)) fun l => (aux_sym_4243 _ _ (a l)).1).imp fun a b => ⟨b.1, (hp _).2 fun y u => by
        simpa only [aux_eq_lem_12398 u.1, map_sum, map_smul, smul_eq_mul] using b.2 y u⟩) k j
    refine ⟨_, Λ, ?_, fun r a b y u v => (aux_sym_9748 r ⟨y, u.1⟩ j).1 ((((aux_sym_6199 _).choose_spec _ _ x δ 𝔇 _ aux_sym_1009).2.2.2 _ _ _ aux_sym_7230 _ k j r a).2
      (aux_eq_lem_12398 u.1 _ ▸ v) fun l e => (aux_eq_lem_12398 u.1 _).symm.trans ((hp _).1 (hΛ r a b l e) y u))⟩
    generalize 𝔇.totalDegree - 1 = e at d1
    have aux_sym_5270 : (0 : ℝ) ≤ k := k.cast_nonneg
    have aux_sym_3336 : (0 : ℝ) ≤ j := j.cast_nonneg
    have a1 : (j : ℝ) ≤ (k + j + 1) * Y ^ 2 := by nlinarith
    have a2 : (w : ℝ) * (k + j * e) + 1 ≤ (k + j + 1) * Y ^ 2 := by
      nlinarith [mul_le_mul aux_sym_3055 (show (k : ℝ) + j * e ≤ (k + j) * Y by nlinarith) (by positivity) (by linarith)]
    push_cast
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le t1 aux_sym_2778) aux_sym_7167)) (by positivity)
    rw [pow_add]; gcongr
  choose ρ Λ l1 aux_sym_1247 using one
  refine ⟨∑ i, ρ i, .pi fun t => .proj (finSigmaFinEquiv.symm t).2 ∘ₗ Λ (finSigmaFinEquiv.symm t).1, ?_, fun r a z b hb => ?_⟩
  · rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => l1 i).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, mul_pow, ← mul_assoc, pow_mul]
    have := (aux_le_lem_2449 D).trans aux_sym_9054
    gcongr
  obtain ⟨i, γ, g, y, u, rfl⟩ := aux_sym_5928 b hb
  refine ((h_step_50843 D).2.2 Γ lv.2.2.2 _ _ (aux_sym_4243 _ _ a).1 γ g y u.1 j).2 (aux_sym_1247 i r a (funext fun t => ?_) y u fun e => nz _ (sub hb) ?_)
  · exact (finSigmaFinEquiv.symm.surjective.forall (p := fun u => Λ u.1 r u.2 = 0)).2 (congrFun z) ⟨i, t⟩
  · rw [← aux_eq_lem_884 dl ⟨_, aux_sym_10903 (sub hb)⟩, ← aux_eq_lem_12398, (aux_sym_4243 _ _ (aux_lem_22980 aux_sym_1009 aux_sym_1009.aux_sym_4684.1)).1.2 γ g y u.1, e, mul_zero]

set_option maxHeartbeats 1000000 in
theorem aux_lem_72 : auxDef_8993 S := fun _ aux_sym_9991 aux_sym_5480 aux_sym_10830 aux_sym_1193 h_step_39757 h_step_14792 aux_sym_2134 h_step_50843 h_step_16220 aux_sym_9845 span abs aux_sym_7967 n => by
  choose c₂ aux_sym_5480 using aux_sym_5480
  obtain ⟨C₂, hC⟩ := ((Set.finite_le_nat n).image c₂).bddAbove
  obtain ⟨⟨_, h_step_16220⟩, ⟨c₁, aux_sym_9845⟩, ⟨_, span⟩, ⟨c₃, abs⟩, c₄, aux_sym_7967⟩ := And.intro (h_step_16220 n) (And.intro (aux_sym_9845 n) (And.intro (span n)
    (And.intro (abs n) (aux_sym_7967 n))))
  obtain ⟨c, hc⟩ := aux_sym_5331 ((2 * (2 * .X + 2 * .X ^ c₁ + n ^ 2 * .X) ^ C₂ + 2 + (.X + 1) * .X) + .X * (.X * (2 * .X ^ c₄)) ^ n * .X ^ c₃ +
    .X * ((n + 1) * (.X ^ c₁ * .X ^ n ^ 2)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h aux_sym_9054 ch h_step_54160 sub h_step_45176 d Z R m k₀ hp aux_sym_1303 lt => ?_⟩
  obtain ⟨x, δ, dl, aux_sym_1009⟩ := aux_sym_2134 D Γ M w Ξ Y s 𝔇 β h ch
  obtain ⟨aux_sym_7230, aux_sym_9748⟩ := h_step_16220 D Γ M w Ξ Y s 𝔇 β h x δ aux_sym_9054 ch dl aux_sym_1009
  obtain ⟨Δ, h_step_29804, cl⟩ := aux_sym_9845 D Γ M w Ξ Y s 𝔇 β h x δ aux_sym_9054 ch dl aux_sym_1009
  obtain ⟨q, q0, span⟩ := span D Γ M w Ξ Y s 𝔇 β h x δ aux_sym_9054 ch dl aux_sym_1009
  replace abs := abs D Γ M w Ξ Y s 𝔇 β h aux_sym_9054 ch h_step_54160 sub d aux_sym_1303
  obtain ⟨aux_sym_6643, aux_sym_3055, d1, hz, nz⟩ := aux_decl_53 ch
  obtain ⟨lv, aux_sym_2908, y2, aux_sym_10903, al⟩ := ch.aux_sym_5807
  obtain ⟨x', δ', h_step_29627, h_step_20292⟩ := aux_sym_2134 D _ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.aux_sym_3870, ⟨lv.1, lv.2.1, lv.2.2.1.trans lv.2.2.2, le_rfl⟩, aux_sym_2908, y2, aux_sym_10903, al⟩
  obtain rfl : x = x' := funext fun i => Subtype.ext ((dl i).1.trans (h_step_29627 i).1.symm)
  generalize 𝔇.totalDegree - 1 = e at d1 aux_sym_1009
  have aux_sym_4243 := fun k r => ((h_step_14792 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have en := (aux_le_lem_2449 D).trans aux_sym_9054
  have aux_sym_3129 : 0 ≤ Y := by linarith
  have aux_sym_2778 : 1 ≤ Y := by linarith
  have aux_sym_1090 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 lv.1
  have h_step_47767 : ∀ b : D.X, b.1 ∈ Ξ → aux_sym_1812 b 1 (aeval x 𝔇) ≠ 0 := fun b a => aux_eq_lem_884 dl b 𝔇 ▸ nz _ a
  obtain ⟨Y₁, hY⟩ : ∃ Y₁, Y₁ = 2 * Y + 2 * Y ^ c₁ + n ^ 2 * Y := ⟨_, rfl⟩
  have aux_sym_6754 : Y ≤ Y₁ := by rw [hY, two_mul, add_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m', φ, κ, N, C, K, op⟩ := aux_sym_5480 (aux_decl_190 D) _ _ x δ 𝔇 e aux_sym_1009 Δ _ Y₁ cl (fun μ => ⟨(hz μ).1, fun τ => ((hz μ).2 τ).trans
    (Real.exp_le_exp.2 aux_sym_6754)⟩) (by
      have : Real.log (Δ * M ^ D.n ^ 2 : ℕ) ≤ Δ + n ^ 2 * Y := by
        obtain rfl | z := eq_or_ne Δ 0
        · simp; positivity
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (Nat.cast_ne_zero.2 z) (by positivity), Real.log_pow, Nat.cast_pow]
        exact add_le_add (Real.log_le_self Δ.cast_nonneg) (mul_le_mul (by gcongr) aux_sym_2908 (Real.log_nonneg aux_sym_1090) (by positivity))
      linarith)
  have aux_sym_918 : Y₁ ^ c₂ (aux_decl_190 D) ≤ Y₁ ^ C₂ := pow_le_pow_right₀ (aux_sym_2778.trans aux_sym_6754) (hC ⟨_, en, rfl⟩)
  have P0 : 0 ≤ Y₁ ^ c₂ (aux_decl_190 D) := pow_nonneg (aux_sym_3129.trans aux_sym_6754) _
  generalize Y₁ ^ c₂ (aux_decl_190 D) = P at op P0 aux_sym_918
  have aux_sym_8407 : 2 * P + 2 + (Y + 1) * Y ≤ Y ^ c := by
    refine le_trans ?_ (hc Y y2)
    rw [← hY, add_assoc (_ + _ + _)]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  obtain ⟨𝒯, h_step_12787⟩ : ∃ 𝒯 : Finset (Finset (aux_sym_3583 D.n ℝ)), ∀ T, T ∈ 𝒯 ↔ T ⊆ h_step_45176 ∧ ∃ h_step_14826 : Finset _, R ≤ h_step_14826.card ∧ AuxNs3832 D Γ Z h_step_14826 ∧
      ∀ b ∈ h_step_14826, ∃ γ ∈ Γ, ∃ a ∈ T, a ∈ D.X ∧ b = aux_sym_47 γ a :=
    ⟨h_step_45176.powerset.filter _, fun T => Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)⟩
  obtain ⟨C', aux_sym_10830⟩ := (aux_sym_10830 (aux_decl_190 D)).choose_spec _ _ x δ 𝔇 e aux_sym_1009 m' φ κ N P C K _ _ _ (h_step_54160.subtype (· ∈ D.X)) Y 𝒯.card op aux_sym_7230 P0 aux_sym_3129
    fun b a => ⟨h_step_47767 b (sub (Finset.mem_subtype.1 a)), aux_sym_3469 dl b ▸ hp _ (Finset.mem_subtype.1 a)⟩
  obtain ⟨C'', aux_sym_1193⟩ := (aux_sym_1193 (aux_decl_190 D)).choose_spec _ _ x δ 𝔇 e aux_sym_1009 Ξ.card
  obtain ⟨t, ht⟩ := exists_nat_ge (C'' + C')
  obtain ⟨j₀, hj⟩ : ∃ j₀, j₀ = q * (t + k₀ + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (Z + 2) ^ c₄ * j₀ := ⟨_, rfl⟩
  have aux_sym_7167 : t + k₀ + 1 ≤ j₀ := hj ▸ Nat.le_mul_of_pos_left _ q0
  have aux_sym_4350 : j₀ ≤ k := hk ▸ Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ρ, Λ, h_step_16186, hΛ⟩ := abs k (m * k)
  have aux_sym_4293 : (m + 1 + 1) * ρ < R * j₀ ^ aux_decl_190 D := by
    have aux_sym_8753 : 2 ≤ Y + Z + m := by linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have aux_sym_10939 : Y ≤ Y + Z + m ∧ (m + 1 + 1 : ℝ) ≤ Y + Z + m ∧ (Z + 2 : ℝ) ≤ Y + Z + m := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have u4 := hc _ aux_sym_8753
    generalize Y + Z + m = U at aux_sym_8753 aux_sym_10939 u4 lt
    have u0 : 0 < U := by linarith
    have aux_sym_5336 : (k + (m * k : ℕ) + 1 : ℝ) ≤ U * (2 * U ^ c₄) * j₀ :=
      calc _ ≤ (m + 1 + 1) * (k : ℝ) := by push_cast; linarith [(Nat.one_le_cast.2 (by omega) : (1 : ℝ) ≤ k)]
        _ = (m + 1 + 1) * (2 * (Z + 2) ^ c₄) * (j₀ : ℝ) := by rw [hk]; push_cast; ring
        _ ≤ _ := by gcongr; exacts [aux_sym_10939.2.1, aux_sym_10939.2.2]
    have aux_sym_5555 : (U * (2 * U ^ c₄)) ^ aux_decl_190 D ≤ (U * (2 * U ^ c₄)) ^ n := pow_le_pow_right₀ (by
      nlinarith [one_le_pow₀ (show 1 ≤ U by linarith) (n := c₄)]) en
    have aux_sym_3336 : (0 : ℝ) < j₀ := Nat.cast_pos.2 (by omega)
    refine Nat.cast_lt (α := ℝ).1 ?_
    push_cast
    calc _ ≤ U * (d * (U * (2 * U ^ c₄) * j₀) ^ aux_decl_190 D * U ^ c₃) := mul_le_mul aux_sym_10939.2.1 (h_step_16186.trans (by gcongr; exact aux_sym_10939.1))
          ρ.cast_nonneg u0.le
      _ = d * (U * (U * (2 * U ^ c₄)) ^ aux_decl_190 D * U ^ c₃) * j₀ ^ aux_decl_190 D := by ring
      _ ≤ d * U ^ c * j₀ ^ aux_decl_190 D := by
        gcongr
        exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (by gcongr)) (by positivity)) u4
      _ < _ := by gcongr
  obtain ⟨E, hE⟩ : ∃ E : Finset (aux_sym_3583 D.n ℝ) → Submodule ℂ (aux_sym_7723 D M w), ∀ T r, r ∈ E T ↔ ∀ b : D.X, b.1 ∈ T → r ∈ aux_sym_4312 b (w * k) :=
    ⟨fun T => ⨅ (b : D.X) (_ : b.1 ∈ T), (aux_sym_4312 b (w * k)).restrictScalars ℂ, fun T r => by simp [Submodule.mem_iInf]⟩
  obtain ⟨F, f1, f2, aux_sym_2616⟩ := aux_sym_10830 k (m * k) (m + 1) ρ Λ (fun i => E (𝒯.equivFin.symm i)) m.succ_pos
    (span k (hk ▸ (hj ▸ dvd_mul_right q _).mul_left _)) (fun r a z b u => (aux_sym_9748 r b _).2 (hΛ r a z _ (Finset.mem_subtype.1 u))) fun i => by
      obtain ⟨-, h_step_14826, a1, a2, a3⟩ := (h_step_12787 _).1 (𝒯.equivFin.symm i).2
      obtain ⟨f, p1, p2⟩ := aux_sym_7967 D Γ M Z h_step_14826 aux_sym_9054 lv a2 j₀ (w * k) (le_trans (by
        rw [hk, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left k aux_sym_6643))
      choose r r1 r2 using fun i => mk lv (p1 i)
      have li : LinearIndependent ℂ ((E (𝒯.equivFin.symm i)).mkQ ∘ r) := Fintype.linearIndependent_iff.2 fun a z =>
        congrFun (p2 a fun b hb => by
          obtain ⟨γ, g, b, u, v, rfl⟩ := a3 b hb
          have m := sum_mem fun i (_ : i ∈ Finset.univ) => (complexDef_360 M w Γ k).smul_mem (a i) (r1 i)
          refine aux_lem_32089 (fun y u => ?_) (((h_step_50843 D).2.2 Γ lv.2.2.2 _ _ (aux_sym_4243 _ _ m).1 γ g b v _).2 ((aux_sym_9748 _ ⟨b, v⟩ _).1
            ((hE _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 (.trans ?_ z)) _ u)))
          · simp only [aux_eq_lem_12398 u, map_sum, map_smul, smul_eq_mul, r2]
          · exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
      have le := Nat.succ_le_of_lt (aux_sym_4293.trans_le (Nat.mul_le_mul_right _ a1))
      refine ⟨r ∘ Fin.castLE le, fun i => r1 _, fun a z => funext (Fintype.linearIndependent_iff.1
        (li.comp _ (Fin.castLE_injective le)) a (.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 z)))⟩
      exact ((map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).symm
  refine ⟨k, by omega, aux_sym_262 F, (aux_sym_4243 _ _ f1.1).1, fun b a => (aux_sym_9748 F ⟨b, aux_sym_10903 (sub a)⟩ _).1 (f2 _ (Finset.mem_subtype.2 a)),
    fun h_step_14826 a1 a2 a3 => ?_, fun j T a1 a2 => ?_, fun ⟨y, u, v⟩ => ?_⟩
  · by_contra! o
    have aux_sym_6869 : ∀ γ ∈ Γ, ∀ a, aux_sym_47 γ a ∈ D.X → a ∈ D.X := fun γ g a u => aux_decl_16 (lv.2.2.2 g) u
    refine (𝒯.equivFin.symm.surjective.forall (p := fun T => F ∉ E T)).2 aux_sym_2616 ⟨h_step_45176.filter fun a => ∃ γ ∈ Γ, aux_sym_47 γ a ∈ h_step_14826, (h_step_12787 _).2 ⟨Finset.filter_subset _ _,
      h_step_14826, a2, a3, fun b hb => ?_⟩⟩ ((hE _ _).2 fun b hb => ?_)
    · obtain ⟨γ, g, a, u, rfl⟩ := a1 hb
      exact ⟨γ, g, a, Finset.mem_filter.2 ⟨u, γ, g, hb⟩, aux_sym_6869 γ g a (a3 _ hb).1, rfl⟩
    · obtain ⟨γ, g, u⟩ := (Finset.mem_filter.1 hb).2
      exact (aux_sym_9748 F b _).2 (((h_step_50843 D).2.2 Γ lv.2.2.2 _ _ (aux_sym_4243 _ _ f1.1).1 γ g b b.2 _).1 (o _ u))
  · obtain ⟨G, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := aux_sym_1193 _ _ _ (T.subtype (· ∈ D.X)) N P _ k F j aux_sym_7230 ((Finset.card_subtype _ _).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card a1))) op.pos.1 P0 f1 fun b a =>
        ⟨h_step_47767 b (a1 (Finset.mem_subtype.1 a)), mt (aux_sym_9748 F b j).1 (a2 _ (Finset.mem_subtype.1 a))⟩
    have aux_sym_5270 : (0 : ℝ) ≤ k := k.cast_nonneg
    have aux_sym_3336 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨_, aux_sym_262 G, by push_cast; nlinarith, (aux_sym_4243 _ _ g1).1, ((aux_sym_9991 (aux_decl_190 D)).choose_spec _ _ x δ 𝔇 e aux_sym_1009).1 _ _ G g2 (fun τ χ a =>
      (aux_sym_8244 τ χ a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity))) _ _ _ _ fun y u =>
      ⟨aux_sym_1812 ⟨y, u⟩ 1, (aux_eq_lem_12398 u G).symm, aux_sym_3469 dl _⟩, fun b a => aux_eq_lem_12398 (aux_sym_10903 (a1 a)) G ▸ aux_sym_10718 _ (Finset.mem_subtype.2 a),
      fun y u i o => (aux_sym_9748 G ⟨y, u⟩ i).1 (aux_sym_1654 _ i ((aux_sym_9748 F ⟨y, u⟩ _).2 o))⟩
    rw [show ((k : ℝ) + (m * k : ℕ)) * (P + (e + 1) * Y) / (m + 1 : ℕ) = k * (P + (e + 1) * Y) by push_cast; field_simp; ring]
    have aux_sym_4982 : (t : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_8407 (add_nonneg aux_sym_5270 aux_sym_3336), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d1 aux_sym_3129) aux_sym_5270,
      mul_nonneg aux_sym_3336 P0, mul_nonneg aux_sym_3336 (mul_nonneg aux_sym_3129 aux_sym_3129), mul_nonneg aux_sym_3336 aux_sym_3129]
  obtain ⟨j, a1, Ψ, a2, a3, aux_sym_6438⟩ := (h_step_39757 (aux_decl_190 D)).choose_spec _ _ x δ 𝔇 e aux_sym_1009 _ _ _
    ((Ξ.filter (aux_sym_7836.aux_sym_83 D (aux_sym_262 F) · k)).subtype (· ∈ D.X)) _ k F f1.1 aux_sym_7230 cl.1 (by omega) (fun z => v (by rw [aux_eq_lem_12398 u, z, map_zero]))
    fun b a => (Finset.mem_filter.1 (Finset.mem_subtype.1 a)).imp (h_step_47767 b) (aux_sym_9748 F b k).2
  obtain ⟨g1, g2⟩ := ((h_step_14792 D M w).2.2.2.2 _ le_rfl j _).1 (aux_lem_22980 h_step_20292 a3)
  refine ⟨w * j, _, ?_, g1, by_contra fun z => a2 (aux_lem_150 aux_sym_1009 (Subtype.ext (g2.trans (funext fun p => ?_)) |>.trans (map_zero _).symm)),
    fun b a o => (aux_eq_lem_12398 (aux_sym_10903 a) _).trans (aux_sym_6438 _ (Finset.mem_subtype.2 (Finset.mem_filter.2 ⟨a, o⟩)))⟩
  · have v1 : Y ≤ Y * M := le_mul_of_one_le_right aux_sym_3129 aux_sym_1090
    have v2 : M ≤ Y * M := le_mul_of_one_le_left (by linarith) aux_sym_2778
    refine le_trans (le_add_of_nonneg_of_le (by positivity) ?_) (hc _ (y2.trans v1))
    push_cast
    refine mul_le_mul (aux_sym_3055.trans v1) ((Nat.cast_le.2 a1).trans ?_) j.cast_nonneg (by positivity)
    push_cast
    exact mul_le_mul (by gcongr) (mul_le_mul (h_step_29804.trans (by gcongr)) ((pow_le_pow_left₀ (by positivity) v2 _).trans
      (pow_le_pow_right₀ (aux_sym_2778.trans v1) (by gcongr))) (by positivity) (by positivity)) (by positivity) (by positivity)
  · exact mul_eq_zero_of_right _ (not_not.1 fun a => z ⟨_, p.1.2, a⟩)

end aux_sym_6671.aux_sym_9728.A
