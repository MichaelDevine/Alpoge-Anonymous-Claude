import Proofs.NumberField.NumberFieldMatrixFinrank41

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

namespace AuxNs3078

theorem norm_of_number_field_prime_lem {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have aux_sym_8036 : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ aux_sym_8036)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by
          rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

theorem aux_le_lem_6854 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ}
    {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

theorem log_le_of_number_field_lem_14 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ aux_sym_4393 (s - (c : 𝓞 F)) ∧ aux_sym_4393 (s - (c : 𝓞 F)) ≤
        Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F,
      w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => aux_le_lem_6854 w h1 h2 hs
  have aux_sym_5406 : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← aux_sym_5406]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤
      (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← aux_sym_5406]
    gcongr with w
    linarith [(hb w).2]
  unfold aux_sym_4393 aux_sym_5167.aux_sym_17
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity)
        (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith

theorem aux_sym_9458 {A : AuxStruct6} {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) : aux_sym_2804 y ≤ R :=
  (aux_iff_lem_984.2 hy).aux_sym_7862.aux_sym_9458 R.cast_nonneg A.aux_sym_127.le

theorem aux_le_lem_2853 {A : AuxStruct6} {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) : aux_sym_2804 y.aux_sym_2728 ≤ R :=
  (aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.aux_sym_127 y).trans (aux_sym_9458 hy)

theorem aux_le_lem_5372 {A : AuxStruct6} {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) : |y.aux_sym_181| ≤ R :=
  (aux_sym_6440.aux_le_lem_4862 (L := A.M.Sub Unit) A.aux_sym_127 y).trans (aux_sym_9458 hy)

theorem sum_le_lem_431 {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L)
    (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem aux_le_lem_7763 (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), numberFieldFinrankLogDef_81 F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K),
        numberFieldFinrankLogDef_81 F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * aux_sym_9945 (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with h_step_249
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have aux_sym_6613 : 0 ≤ aux_sym_9945 (4 * K + 1) := by
    unfold aux_sym_9945
    exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), numberFieldFinrankLogDef_81 F (j + 2) 1 + numberFieldFinrankLogDef_81 F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * aux_sym_9945 (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have h_step_39851 : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := aux_lem_27594 (show j + 2 ≤ 4 * K + 1 by omega)
    have aux_sym_1112 := aux_lem_27594 (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold numberFieldFinrankLogDef_81 numberFieldFinrankLogDef_17
    push_cast
    rw [← h_step_249]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left h_step_39851 (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have aux_sym_6438 := mul_le_mul_of_nonneg_left h_step_39851 (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem log_le_lem_543 (K : ℕ) : (K : ℝ) * aux_sym_9945 (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : aux_sym_9945 (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [aux_sym_9945, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

theorem aux_lem_15197 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ}
    (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (h_step_39626 : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have aux_sym_1175 : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at h_step_39626; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (aux_sym_1175.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem aux_eq_lem_7196 (A : AuxStruct6) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] :
    A.B.aux_sym_2528 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (AuxNs2181.aux_eq_lem_7948 AuxNs2181.aux_lem_25738 (A.B.fld_288 ℓ ⊥).1 bot_le
    (by rw [(A.B.fld_288 ℓ ⊥).2, AuxNs2181.aux_eq_zero_lem_1615, aux_sym_3844.aux_eq_zero_lem_1398])).symm

end AuxNs3078

open AuxNs3078 in
theorem aux_lem_27879 : AuxNs3078 := by
  intro h_step_5812 h_step_6888 hDiv h_step_54047 aux_sym_7774 h_step_54099 h_step_21885 A hA
  refine ⟨fun C s Q hs hQ => ⟨(aux_sym_7774 A C s Q hs hQ).1, (aux_sym_7774 A C s Q hs hQ).2.1⟩, ?_, fun C =>
      h_step_21885 A C⟩
  intro k R H N z C q m R' s y hy hyR h_step_16007 hN hcop h_step_6378
  set Q : ℕ := (q : ℕ) ^ m with h_step_49587
  set n := (A.aux_sym_68 q).aux_sym_344 y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have h_step_37700 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have aux_sym_9943 : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [h_step_49587]
  have aux_sym_1930 : (A.aux_sym_68 q).aux_sym_10069 n = 0 := ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem y y).2.1
  have hst : A.B.aux_decl_355 q n := hA.1.nu q y hy
  have aux_sym_8602 := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.AuxStruct4) * (Q : A.AuxStruct4) : A.AuxStruct4) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_step_37700] at h1
    rw [← aux_sym_9943] at h_step_6378
    nlinarith
  have h_step_16615 : IsCoprime s (Q : A.AuxStruct4) := by simpa [h_step_49587] using hcop
  have aux_sym_7731 : house (s : A.F) ≤ Q := by rw [aux_sym_9943]; linarith
  have h_step_33896 : ∀ e, A.B.toAuxStruct53.AuxNs457 (C.E.aux_decl_973 e) :=
      fun e => (C.E.aux_lem_23312 (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, aux_sym_5829, mean, steps, h_step_34972⟩ := aux_sym_7774 A C s Q hs hQ
  obtain ⟨𝔓, x, h_step_56202, hx, tor⟩ := h_step_54099 A C s Q hA hs hQ h_step_16615
  have h_step_33719 : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, aux_sym_6589⟩ := h_step_56202 q hq
    have hu : s - (N v : A.AuxStruct4) * (Q : A.AuxStruct4) ≠ 0 := sub_ne_zero.2 (hs v)
    refine norm_of_number_field_prime_lem q.2 hu ?_ aux_sym_6589
    exact aux_lem_15197 q.2 h_step_16007 (hN v) (C.le v) hcop h_step_6378
  have hsum := h_step_5812 A q n (aux_decl_476 C s Q) (k * R) aux_sym_1930 fin aux_sym_5829
  have h_step_6366 := h_step_6888 A C.E q n aux_sym_1930
  have ev := fun j => h_step_54047 A q n s Q j (C.E.aux_decl_973 (j + 1)) 𝔓 hA hst hQ h_step_16615 aux_sym_7731 (h_step_33896 _) h_step_33719
  have aux_sym_3308 := fun j => hDiv A q n s Q j (C.E.aux_decl_973 j) hA hst hQ h_step_16615 aux_sym_7731 (h_step_33896 _)
  have step : ∀ j : ℕ, -auxDef_9464 A q n ((aux_decl_476 C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      auxDef_9464 A q n (C.E.aux_decl_973 j) - auxDef_9464 A q n (C.E.aux_decl_973 (j + 1)) -
      Real.log Q * (aux_sym_3844.aux_sym_6360 (C.E.aux_decl_973 j) - j * aux_sym_3844.aux_sym_6360
          ((aux_decl_476 C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.matrixEnnrealNnrealDef_3 ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1))
          (C.E.aux_decl_973 (j + 1))).toReal +
      (numberFieldFinrankLogDef_81 A.F (j + 2) 1 + numberFieldFinrankLogDef_81 A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := aux_sym_3308 j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at A1
  have aux_sym_749 : ∑ j ∈ Finset.range (2 * (k * R)), auxDef_9464 A q n (C.E.aux_decl_973 j) -
      ∑ j ∈ Finset.range (2 * (k * R)), auxDef_9464 A q n (C.E.aux_decl_973 (j + 1)) =
      auxDef_9464 A q n (C.E.aux_decl_973 0) - auxDef_9464 A q n (C.E.aux_decl_973 (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at h_step_34972
  rw [← hsum, aux_sym_749, h_step_34972] at A1
  have h_step_10213 : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  rw [h_step_10213, C.aux_sym_7207] at h_step_6366
  simp only [C.aux_sym_5829, Finset.sum_neg_distrib] at h_step_6366
  have aux_sym_3747 : auxDef_9464 A q n (C.E.aux_decl_973 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (h_step_33896 0)
    have aux_sym_3389 : A.B.aux_sym_7820 q (C.E.aux_decl_973 0) n = 0 := by
      rw [AuxStruct26.Sub.aux_eq_lem_13290 (C.E.aux_decl_973 0) ⊥, AuxNs4244.aux_sym_7820, aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]
    unfold auxDef_9464
    rw [aux_sym_3389, mul_zero, add_zero]
    exact d0
  have aux_sym_5452 := aux_le_lem_7763 A.F (k * R)
  have h_step_5806 := log_le_lem_543 (k * R)
  set f := aux_decl_476 C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with h_step_47527
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at h_step_6366 aux_sym_5452 h_step_5806
  have h_step_36988 : ∀ v, aux_sym_10033.AuxNs2652 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.aux_sym_5829, C.range] at this
  have hmf := aux_le_lem_5372 aux_sym_5829
  have aux_sym_6672 := aux_le_lem_2853 aux_sym_5829
  rw [hK] at hmf aux_sym_6672
  have h_step_14704 : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_step_25383 : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have h_step_34140 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have h_step_3066 : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have aux_sym_1247 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_step_37700]
      exact le_mul_of_one_le_left h_step_37700.le h_step_34140
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_step_37700]
      exact mul_le_mul_of_nonneg_right h_step_3066 h_step_37700.le
    obtain ⟨lo, hi⟩ := log_le_of_number_field_lem_14 (s := s) hQ h1 h2 (by rw [aux_sym_9943]; exact h_step_6378)
    have cast : s - ((N v * Q : ℤ) : A.AuxStruct4) = s - (N v : A.AuxStruct4) * (Q : A.AuxStruct4) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, aux_sym_9368⟩ := hx v
    have := mul_nonneg aux_sym_6142 h_step_14704
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.aux_sym_181) * (R - (z v).aux_sym_181) - aux_sym_2804 f.aux_sym_2728 * aux_sym_2804 (z v).aux_sym_2728| ≤
      5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.aux_sym_181| ≤ 2 * (k * R) :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).aux_sym_181| ≤ 2 * R :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg h_step_12408]; linarith [aux_le_lem_5372 (h_step_36988 v)])
    have a3 := aux_le_lem_2853 (h_step_36988 v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul aux_sym_6672 a3 (aux_sym_6881 _) (by positivity)
    have aux_sym_838 := mul_nonneg (aux_sym_6881 f.aux_sym_2728) (aux_sym_6881 (z v).aux_sym_2728)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg aux_sym_838]
    linarith
  have key := sum_le_lem_431 t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.aux_sym_181) * (R - (z v).aux_sym_181) - aux_sym_2804 f.aux_sym_2728 * aux_sym_2804 (z v).aux_sym_2728) h_step_25383 hM
  have aux_sym_5377 : ∑ v, ((k * R + f.aux_sym_181) * (R - (z v).aux_sym_181) - aux_sym_2804 f.aux_sym_2728 * aux_sym_2804 (z v).aux_sym_2728) =
      (k * R + f.aux_sym_181) * (k * R - f.aux_sym_181) - aux_sym_2804 f.aux_sym_2728 * ∑ v, aux_sym_2804 (z v).aux_sym_2728 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [aux_sym_5377] at key
  have h_step_14260 := aux_sym_6440.aux_eq_lem_10909 (L := A.M.Sub Unit) A.aux_sym_127 f
  have alg : -t * (aux_sym_2804 f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.aux_sym_181) * (k * R - f.aux_sym_181) -
      aux_sym_2804 f.aux_sym_2728 * ∑ v, aux_sym_2804 (z v).aux_sym_2728) = t * (aux_sym_2804 f.aux_sym_2728 * (∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 f.aux_sym_2728)) := by
    rw [show aux_sym_2804 f ^ 2 = aux_sym_2804 f.aux_sym_2728 ^ 2 + f.aux_sym_181 ^ 2 by linarith]
    ring
  have h_step_6634 : t = m * Real.log (q : ℕ) := by rw [ht, aux_sym_9943, Real.log_pow]
  have aux_sym_969 : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 aux_sym_969) (mul_nonneg (sq_nonneg (R : ℝ)) h_step_14704)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) =
        5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have h_step_9681 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) h_step_14704
      rw [this]
      linarith
    · have aux_sym_6640 : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, aux_sym_6640⟩)).trans (C.le ⟨0, aux_sym_6640⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [h_step_47527, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) :=
          Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left aux_sym_969 (mul_nonneg (sq_nonneg (R : ℝ)) h_step_14704)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have h_step_1806 : 0 ≤ logDef_7 2000 k R H := by unfold logDef_7; positivity
  have h_step_26559 : logDef_7 2000 k R H ≤ (k + 1) * logDef_7 2000 k R H :=
      le_mul_of_one_le_left h_step_1806 (by linarith)
  have h_step_32201 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * aux_sym_5225 A.F := by unfold aux_sym_5225; positivity
  have h_step_42924 : logDef_7 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 *
      (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold logDef_7; ring
  have h_step_47690 : ((k : ℝ) * R) ^ 2 * aux_sym_5225 A.F =
      100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold aux_sym_5225; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at h_step_5806
  rw [← h_step_6634]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
