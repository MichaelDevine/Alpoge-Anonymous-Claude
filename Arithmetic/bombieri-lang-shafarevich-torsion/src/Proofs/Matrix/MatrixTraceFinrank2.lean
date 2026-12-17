import Proofs.IntermediateField.IntermediateFieldMatrixTrace2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_9112 {P Q : ℕ → Prop} (p : AuxNs1460 P) (q : AuxNs1460 Q) : AuxNs1460 fun M => P M ∧ Q M := by
  obtain ⟨a, ha, p⟩ := p
  obtain ⟨b, hb, q⟩ := q
  exact ⟨a * b, by positivity, fun M h d =>
    ⟨p M h ((dvd_mul_right a b).trans d), q M h ((dvd_mul_left b a).trans d)⟩⟩

theorem aux_lem_6749 {P Q : ℕ → Prop} (p : AuxNs1460 P) (h : ∀ M, 0 < M → P M → Q M) : AuxNs1460 Q :=
  p.imp fun _ p => ⟨p.1, fun M a b => h M a (p.2 M a b)⟩

theorem aux_le_lem_4116 {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem aux_le_lem_1669 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

theorem aux_lem_28396 : auxDef_3359 := by
  intro aux_sym_421 aux_sym_712 aux_sym_6827 lt ht g
  refine aux_lem_6749 (aux_lem_9112 (aux_sym_6827 g) (aux_lem_9112 (lt g) (ht g))) ?_
  rintro M hM ⟨⟨c₁, aux_sym_6827⟩, ⟨c₂, lt⟩, c₃, ht⟩
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ (τ : aux_sym_3628 g) k, AuxStruct101 M k τ → Module.finrank ℚ (aux_decl_364 τ) < r →
      ∃ N, AuxStruct232 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := aux_sym_712.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun τ k hk hr => ?_⟩
      have e := (aux_sym_421 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, aux_sym_10535, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := aux_sym_6827 τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 p2 (aux_le_lem_4116 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((aux_sym_421 g τ hk.1).2.2.2.2 𝔫 aux_sym_10535 nm nn) nm n0 nd
        obtain ⟨N₁, c1, aux_sym_8407⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast aux_sym_8407).trans
          (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 p2 (aux_le_lem_4116 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (Module.finrank ℚ (AuxNs196 g ℚ) + 1)
  refine ⟨(8 * M ^ 2 + 2) ^ b, b, fun d τ hτ hd => ?_⟩
  obtain ⟨d0, k, hk, aux_sym_6987⟩ := aux_sym_712.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (aux_decl_364 τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (aux_sym_421 g τ hτ).2.1 𝔥 a, D, hN.trans ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem aux_eq_lem_16242 {g : ℕ} (γ : aux_sym_5458 g) : aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = 1 :=
  ((Int.castRingHom ℚ).mapMatrix.map_mul _ _).symm.trans (by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one])

theorem aux_sym_3653 (aux_sym_1247 : AuxNs459) {g : ℕ} (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 γ⁻¹.1 (aux_sym_47 γ.1 τ) = τ := by
  obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := aux_sym_1247 g
  rw [l1, l1, ← ((aux_sym_3490 _ (aux_sym_1247 γ).1).2 τ h).2.2 _ (aux_sym_1247 γ⁻¹).1, aux_eq_lem_16242, (aux_sym_2187 τ).1]

theorem aux_lem_4512 {m : ℕ} (m0 : 0 < m) : ex (1 / (8 * ((4 * m : ℕ) : ℂ) ^ 2)) ^ (2 * (4 * m) ^ 2) = I := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  rw [ex, ← exp_nat_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  field_simp
  ring

theorem aux_lem_30798 : auxDef_12343 := by
  intro base red aux_sym_1247 aux_sym_10256 aux_sym_5655 aux_sym_3693 d2 d0 d3 aux_sym_6595 g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 aux_sym_421 aux_sym_9160 g
  obtain ⟨c, c0, red⟩ := red g
  refine aux_lem_6749 (aux_lem_9112 (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, aux_sym_1654⟩ := aux_sym_1654 g _ c 𝒯 B c0
  obtain ⟨κ, aux_sym_9160⟩ := aux_sym_9160 g c c0
  obtain ⟨a, aux_sym_6595⟩ := aux_sym_6595 (aux_sym_6975 g)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| + (g + Fintype.card (aux_sym_6975 g))) (one_lt_two (α := ℝ))
  suffices h : ∀ (τ : aux_sym_3628 g) k η, AuxNs143 c τ → AuxStruct101 (4 * m) k τ → AuxNs211 (4 * m) k τ η → ∃ N, AuxStruct232 τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (aux_sym_10718 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, aux_sym_3653 aux_sym_1247 γ hk.1 ▸ (aux_sym_10718 g γ⁻¹ _).1 N cN, hN⟩
  intro τ k η hr hk hh
  have aux_sym_5952 := aux_sym_1654 τ k η hr hk hh
  obtain ⟨aux_sym_5940, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (aux_sym_421 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (aux_sym_10256 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (aux_sym_3693 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := aux_lem_4512 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-aux_sym_822 τ) _ s s0).2.1 g (d2 g τ hk.1)) hI aux_sym_5940 (fun c => by
    have : (s • auxDef_4665 τ) (aux_sym_2859.aux_sym_8482 c) = s * aux_sym_9136 (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [aux_sym_9136, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [aux_sym_2859.aux_sym_8482]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_step_42966 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := aux_sym_6595 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (aux_sym_3693 g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (aux_sym_5952 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((aux_sym_5655 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | aux_sym_822 τ ∈ aux_sym_4713 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-aux_sym_822 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-aux_sym_822 τ) _ s s0).2.2 _ _ fun σ hσ N aux_sym_3759 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have aux_sym_3308 : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (aux_sym_8244 g σ τ u N mk aux_sym_3759).1, fun ψ h i j => aux_sym_3308.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((aux_sym_8244 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => aux_sym_3308.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := aux_sym_9160 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have aux_sym_9551 : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have aux_sym_3843 : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd aux_sym_9551 aux_sym_3843 ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have aux_sym_2030 : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have aux_sym_6713 : (0 : ℝ) ≤ g + Fintype.card (aux_sym_6975 g) := by positivity
  refine aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 (aux_le_lem_4116 p2
    (aux_le_lem_4116 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact aux_le_lem_4116 p2 aux_sym_9551 (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) aux_sym_3843 x0 (by positivity)

theorem sum_le_lem_201 {κ : Type} [Fintype κ] {f : κ → ℤ} {b : ℤ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ Fintype.card κ * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun q _ => h q).trans_eq (by simp))

theorem trace_card_le_lem_2 {g : ℕ} (v : aux_decl_822 g ℤ) {b : ℤ} (aux_sym_6589 : ∀ p q, |v p q| ≤ b) :
    |(aux_sym_387 v (J (Fin g) ℤ) * aux_sym_387 v (J (Fin g) ℤ)).trace| ≤ Fintype.card (aux_sym_6975 g) ^ 6 * b ^ 2 := by
  have aux_sym_5952 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := by
    rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have ht : ∀ i j, |aux_sym_387 v (J (Fin g) ℤ) i j| ≤ Fintype.card (aux_sym_6975 g × aux_sym_6975 g) * b := fun i j => by
    rw [aux_sym_387, of_apply]
    refine sum_le_lem_201 fun q => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (aux_sym_5952 _ _)).trans (aux_sym_6589 _ _)
  generalize aux_sym_387 v (J (Fin g) ℤ) = t at ht
  simp only [Matrix.trace, diag_apply, mul_apply]
  refine (sum_le_lem_201 fun i => sum_le_lem_201 (b := (Fintype.card (aux_sym_6975 g × aux_sym_6975 g) * b) ^ 2) fun j => ?_).trans_eq ?_
  · rw [abs_mul, sq]
    exact mul_le_mul (ht i j) (ht j i) (abs_nonneg _) ((abs_nonneg _).trans (ht i j))
  · rw [Fintype.card_prod]
    push_cast
    ring

theorem aux_lem_451 {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem aux_lem_12959 : auxDef_4158 := by
  intro base red aux_sym_1247 aux_sym_6849 aux_sym_7881 g1 aux_sym_10718 t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 aux_sym_7625 g
  obtain ⟨c, c0, red⟩ := red g
  refine aux_lem_6749 (aux_lem_9112 (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨-, 𝒯, B⟩, g1⟩
  obtain ⟨C, aux_sym_7881⟩ := aux_sym_7881 g c c0
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨κ, aux_sym_9222⟩ := aux_sym_9222 g c c0
  obtain ⟨C₄, aux_sym_8421⟩ := aux_sym_8421 g M c 𝒯 B hM
  obtain ⟨κ', aux_sym_7625⟩ := aux_sym_7625 g
  refine ⟨C₄ + (Fintype.card (aux_sym_6975 g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', fun τ₀ k h_step_15120 X hk₀ h_step_35773 h_step_44909 aux_sym_1576 h_step_33260 => ?_⟩
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((aux_sym_10718 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, aux_sym_7858⟩ := aux_sym_6849 g _ ((aux_sym_1247 g).2.1 γ).1
  obtain ⟨𝔫, aux_sym_4629⟩ := e1 h_step_15120
  have cm := (e2 τ₀ hk₀.1).1
  have aux_sym_1530 := ((aux_sym_7858 _ _ aux_sym_4629).2.2 τ₀ hk₀.1).2.1 h_step_35773
  have de := (aux_sym_7858 _ _ aux_sym_4629).2.1 γ rfl X h_step_33260
  have aux_sym_4243 := (aux_sym_7858 _ _ cm).1
  have fn := (aux_sym_7858 _ _ aux_sym_4629).1
  rw [← (aux_sym_1247 g).1] at cm aux_sym_1530 aux_sym_4243
  have back := fun N h => aux_sym_3653 aux_sym_1247 γ hk₀.1 ▸ (aux_sym_10718 g γ⁻¹ (aux_sym_47 γ.1 τ₀)).1 N h
  have aux_sym_1850 : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (aux_eq_lem_16242 γ)
  have le : 𝔫 ≤ aux_decl_364 (aux_sym_47 γ.1 τ₀) := fun Y hY => by
    have e : aux_sym_345 γ.1 * (aux_sym_345 γ⁻¹.1 * Y * aux_sym_345 γ.1) * (aux_sym_345 γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv aux_sym_1850, ← mul_assoc, ← mul_assoc, aux_sym_1850, one_mul, mul_assoc, aux_sym_1850, mul_one]
    exact e ▸ (cm _).1 (h_step_44909 ((aux_sym_4629 _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine aux_sym_1576 (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (AuxNs196 g ℚ)
  generalize aux_sym_47 γ.1 τ₀ = τ at *
  obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := aux_sym_7881 𝔫 τ X hr aux_sym_1530.1 de
  obtain ⟨τ₁, w, aux_sym_6069⟩ := t1 g 𝔫 τ X _ aux_sym_1530.1 de.1 (aux_sym_2167 _).1 (aux_sym_2167 _).2
  obtain ⟨S, cS, hS⟩ := aux_sym_9222 τ X (Fintype.card (aux_sym_6975 g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := trace_card_le_lem_2 v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (aux_sym_6589 p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := aux_sym_8421 τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨h_step_31483, t', τ', u', a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk aux_sym_1530 de w aux_sym_6069
    obtain ⟨δ, hδ⟩ := red τ' aux_sym_6438.tgt
    exact ⟨τ', u', δ, aux_sym_6438, hS h_step_31483 t' τ' δ a1 a2 a3 aux_sym_6135 (by rw [aux_sym_1912]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((aux_lem_451 cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), aux_sym_4243 ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (aux_decl_364 τ₁).toSubmodule) (t := (aux_decl_364 τ).toSubmodule) (aux_sym_9739 g 𝔫 _ τ τ₁ aux_sym_1530 le ne w aux_sym_6069), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := aux_sym_7625 𝔫 τ τ₁ X N₁ aux_sym_1530.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end aux_sym_9078.aux_sym_7320
