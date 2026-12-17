import Proofs.NumberField.NumberFieldMatrixFinrank53
import Proofs.Padic.PadicPolyMatrixNeZero2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open Matrix
open Polynomial aux_sym_2639.AuxNs3977 aux_sym_6671.L
open aux_sym_7836 (aux_sym_3395 aux_sym_10647)
theorem aux_le_lem_9122 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (D : AuxStruct54) (hn : D.n ≤ aux_sym_6930) {mm : ℕ} (_ : mm ≤ aux_sym_6930) (h_step_25378 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_10054 ((mm + 1) * (1 + D.n + D.n)) c) :
    ∃ c ≤ aux_sym_4729.A 14 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_10139 D mm c := by
  obtain ⟨c, _, h_step_25378⟩ := h_step_25378
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, aux_sym_5187⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨(mm + 1) * (c + e1 + e2 * D.n), by subst aux_sym_5187 he1; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun 𝔱 x B₀ a f d aux_sym_1012 hT mp => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = mm * B₀ := ⟨_, rfl⟩
  set ι := Int.castRingHom ℂ
  set h_step_47922 := ad D.L ℤ a
  set aux_sym_8442 := h_step_47922.map ι
  have aux_sym_1323 : ad D.L ℚ (aux_sym_7755 a) = aux_sym_3395 h_step_47922 := (aux_sym_2962.AuxNs5446.aux_eq_lem_10227 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (aux_sym_7755 a)).map (Rat.cast : ℚ → ℂ) = aux_sym_8442 := aux_sym_1323 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := aux_sym_1012.1
  have H : aux_sym_2902.aux_sym_8701 D x (aux_sym_7755 a) := by
    show ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0) ?_ ?_ ?_ ?_ aux_sym_1012.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [aux_eq_lem_10312, aux_eq_lem_11692, eq_of_matrix_lem_481, show ad D.L ℚ (aux_sym_7755 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [aux_sym_8218]
    · rw [aux_eq_zero_lem_1359, zero_mulVec]
    · intro y z _ _ hy hz; rw [aux_sym_5935, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [aux_sym_8511, smul_mulVec, hy, smul_zero]
  have aux_sym_7337 := @ex D x hx (aux_sym_7755 a) H aux_sym_8442 hA
  have ex' : ∀ aux_sym_1090 M2 : aux_sym_5046 D.n ℂ, (∀ μ ∈ aux_sym_5458 aux_sym_8442, ∀ v, aux_sym_8442 *ᵥ v = μ • v → aux_sym_1090 *ᵥ v = M2 *ᵥ v) → aux_sym_1090 = M2 :=
    fun aux_sym_1090 M2 hh => aux_sym_7337 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_sym_251 h_step_47922
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → aux_sym_8442 *ᵥ v = μ • v → ‖μ‖ ≤ B₀ := fun μ v z e => by
    have t := aux_lem_13016 e (f.map ι)
    rw [← of_ring_hom_lem_48, hT.aux_sym_5331.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.aux_sym_5331.2.2.2.2 μ (mem_rootSet.2 ⟨hT.aux_sym_5331.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_step_43592 : ∀ μ ∈ aux_sym_5458 aux_sym_8442, ‖μ‖ ≤ B₀ := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨𝓡, hR⟩ : ∃ 𝓡 : Set ℂ, 𝓡 = (fun p : ℕ × ℂ => p.1 * p.2) '' Set.Iic mm ×ˢ aux_sym_5458 aux_sym_8442 := ⟨_, rfl⟩
  have sk : ∀ k ≤ mm, ∀ {μ}, μ ∈ aux_sym_5458 aux_sym_8442 → k * μ ∈ 𝓡 := fun k h μ m => hR.ge ⟨(k, μ), ⟨h, m⟩, rfl⟩
  have aux_sym_6682 : ∀ {μ}, μ ∈ aux_sym_5458 aux_sym_8442 → μ ∈ 𝓡 := fun m => by simpa using sk 1 mp m
  have aux_sym_10448 : ((mm : ℂ) * ·) '' aux_sym_5458 aux_sym_8442 ⊆ 𝓡 := Set.forall_mem_image.2 fun _ => sk mm le_rfl
  have fn := (Set.finite_Iic mm).prod s1
  have hRb : ∀ μ ∈ 𝓡, IsIntegral ℤ μ ∧ ‖μ‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ 𝓡 := fun μ m₀ => by
    obtain ⟨⟨k, μ⟩, ⟨h, m⟩, rfl⟩ := hR.le m₀
    refine ⟨(isIntegral_natCast k).mul (aux_sym_7098 μ m).1, ?_, fun σ => by simpa using sk k h ((aux_sym_7098 μ m).2 σ)⟩
    rw [norm_mul, Complex.norm_natCast, hB, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 h) (h_step_43592 μ m) (norm_nonneg _) mm.cast_nonneg
  obtain ⟨aux_sym_998, h_step_5902⟩ : ∃ aux_sym_998, aux_sym_998 = mm • h_step_47922 := ⟨_, rfl⟩
  have eg : ∀ (μ : ℂ) v, aux_sym_8442 *ᵥ v = μ • v → aux_sym_998.map ι *ᵥ v = (mm * μ) • v := fun μ v k => by
    rw [h_step_5902, ← RingHom.mapMatrix_apply, map_nsmul, smul_mulVec, mul_smul, Nat.cast_smul_eq_nsmul]; exact congrArg _ k
  obtain ⟨P, q, m, z₀, u⟩ := h_step_25378 𝓡 B (hR ▸ fn.image _) (by
    rw [hR]
    refine (Set.ncard_image_le fn).trans ?_
    rw [Set.ncard_prod, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    exact Nat.mul_le_mul_left _ s2) hRb
  obtain ⟨h_step_28935, hPc, hqs, hm0, hz₀, aux_sym_2439, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ ((mm : ℂ) * ·) '' aux_sym_5458 aux_sym_8442, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [complex_eval_of_poly_lem, Int.cast_natCast, ← u.zero (aux_sym_6682 (.inl rfl)), sub_eq_zero]
    exact ⟨fun t => u.inj (aux_sym_10448 hμ) (aux_sym_6682 (.inl rfl)) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_step_22640, h_step_24407, h_step_32240, h_step_46986⟩ := complex_norm_ne_zero_of_poly_lem_3 aux_sym_998 _ (s1.image _) (fun aux_sym_1090 M2 hh => ex' aux_sym_1090 M2 fun μ m v k => hh _ ⟨μ, m, rfl⟩ v (eg μ v k)) _ hy0
  obtain ⟨C1, h_step_19797⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_step_19797 ▸ eval_le_of_poly_coeff_lem hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_step_19797 ▸ eval_le_of_poly_coeff_lem (hPc k).1 (hPc k).2 hz₀
  have h_step_33282 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_step_28935) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨aux_sym_5701, h_step_36785⟩ : ∃ aux_sym_5701 : ℕ, aux_sym_5701 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_step_15403 : 0 < C1 := by rw [h_step_19797]; positivity
  have h_step_18076 : 0 < aux_sym_5701 := by rw [h_step_36785]; positivity
  have h_step_54782 : ρ.natAbs ≤ aux_sym_5701 ^ D.n := by
    have t := h_step_46986 aux_sym_5701 (by exact_mod_cast h_step_18076) fun μ hμ => (complex_norm_le_of_poly_lem h_step_33282 hyc (hRb μ (aux_sym_10448 hμ)).2.1).trans_eq (by rw [h_step_36785]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (aux_sym_5701 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero aux_sym_2439 hqz) h_step_22640), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have aux_sym_6691 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have aux_sym_9197 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_step_19797, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (aux_le_lem_2846 _ _) le_rfl) (Nat.pow_le_pow_left (aux_le_lem_2846 _ _) _)
    have h_step_14542 : aux_sym_5701 ≤ (B + 2) ^ e2 := by
      calc aux_sym_5701 = (c + 1) * (2 * C1) * (B + 1) ^ c := h_step_36785
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (aux_le_lem_2846 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact aux_sym_6691) aux_sym_9197)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [aux_sym_5187, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans aux_sym_9197)) (h_step_54782.trans (Nat.pow_le_pow_left h_step_14542 _))
      _ = (B + 2) ^ (c + e1 + e2 * D.n) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by have := @Nat.lt_pow_self mm (B₀ + 2) (by omega); rw [hB, pow_succ]; nlinarith) _
  · intro l _ N hl hN h_step_13391
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_step_55770 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_step_20305 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_step_30785 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_step_18021 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_step_13391)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_step_18021 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_step_14006 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_step_20305
    have h_step_10853 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_step_14006 (by rw [h, map_zero])
    obtain ⟨aux_sym_2730, h_step_3248⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_step_22354 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * aux_sym_2730) := by linear_combination h_step_3248
    have hu0 : (1 + N * w * aux_sym_2730 : ℤ) ≠ 0 := fun h => h_step_10853 (by rw [h_step_22354, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_eval_eq_of_poly_lem]; exact Int.cast_ne_zero.2 h_step_10853
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have aux_sym_5270 : aeval (0 : ℂ) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aux_sym_9077 P q _ 0).1, u.zero (aux_sym_6682 (.inl rfl)), ← (aux_sym_9077 P q _ 0).2, inv_mul_cancel₀ n']
    have aux_sym_2765 : ∀ μ ∈ 𝓡, ∀ ν ∈ 𝓡, μ + ν ∈ 𝓡 → aeval (μ + ν) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        aeval μ (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) * aeval ν (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := fun μ m ν m' aux_sym_7560 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' aux_sym_7560)
      rw [eval_mul, eval_mul, ← (aux_sym_9077 P q _ 0).2] at this
      rw [(aux_sym_9077 P q _ _).1, (aux_sym_9077 P q _ _).1, (aux_sym_9077 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    obtain ⟨Is, inv, fix⟩ := aux_sym_369 hx H hA aux_sym_5270 fun μ m ν m' h => aux_sym_2765 μ (aux_sym_6682 m) ν (aux_sym_6682 m') (aux_sym_6682 h)
    have aux_sym_8905 : ∀ μ ∈ aux_sym_5458 aux_sym_8442, ∀ k ≤ mm, aeval (k * μ) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = aeval μ (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ k := fun μ m k => by
      induction k with
      | zero => intro; rw [Nat.cast_zero, zero_mul, aux_sym_5270, pow_zero]
      | succ k i =>
        intro h
        have := sk _ h m
        rw [Nat.cast_succ, add_one_mul] at this ⊢
        rw [aux_sym_2765 _ (sk k (by omega) m) μ (aux_sym_6682 m) this, i (by omega), pow_succ]
    have aux_sym_4595 : aeval (ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ mm = aeval (aux_sym_3395 aux_sym_998) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) :=
      Matrix.map_injective (algebraMap ℚ ℂ).injective (aux_sym_7337 fun μ m _ v k => by
        simp only [← map_pow, of_ring_hom_lem_48]
        rw [aux_lem_13016 (M := (ad D.L ℚ (aux_sym_7755 a)).map (algebraMap ℚ ℂ)) (hA.symm ▸ k :), aux_lem_13016 (M := (aux_sym_3395 aux_sym_998).map (algebraMap ℚ ℂ))
          ((congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Rat.cast_intCast _)).trans (eg μ v k)), eval_map_algebraMap, eval_map_algebraMap,
          map_pow, aux_sym_8905 μ m mm le_rfl])
    set s := aeval (ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have aux_sym_5952 : ∀ (A' : aux_sym_5046 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, aux_sym_8442 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ aux_sym_5458 aux_sym_8442, -μ ∈ aux_sym_5458 aux_sym_8442 → sg μ ∈ aux_sym_5458 aux_sym_8442) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_step_44587 h_step_21217 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (aux_sym_7337 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : aux_sym_5046 D.n ℤ)).map ι) fun μ m m' v k => (aux_sym_5930 P 0 (h_step_44587 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.aux_sym_3864 _ (aux_sym_6682 (h_step_21217 μ m m'))).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have aux_sym_10825 := aux_sym_5952 h_step_47922 id (fun μ v k => k) fun μ m _ => m
    have G2 := aux_sym_5952 (-h_step_47922) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, h_step_6656⟩ := aeval_eval_exists_of_poly_lem _ _ aux_sym_10825 N w q _ h_step_22354 hu0 aux_sym_2439
    obtain ⟨H2, h_step_43708⟩ := aeval_eval_exists_of_poly_lem _ _ G2 N w q _ h_step_22354 hu0 aux_sym_2439
    have hs : s = ((1 + N * w * aux_sym_2730 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • aux_sym_3395 H1) := by
      rw [← h_step_6656, ← aeval_eval_eq_of_poly_lem, ← aux_sym_7609, ← aux_sym_1323]
    have hs' : aeval (-ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * aux_sym_2730 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • aux_sym_3395 H2) := by
      rw [← h_step_43708, ← aeval_eval_eq_of_poly_lem, ← aux_sym_7609, aux_sym_1323, aux_sym_3395, aux_sym_3395, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_step_47922.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (aux_sym_7755 a)) _ = _
      rw [aux_sym_1323]; exact aux_sym_7609 P q _ h_step_47922
    generalize hu : (1 + N * w * aux_sym_2730 : ℤ) = u at hs hs' h_step_22354 hu0
    obtain ⟨ε, aux_sym_3785, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_step_19954 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, aux_sym_3785, Int.cast_mul]
    have aux_sym_1952 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - aux_sym_2730 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, aeval_mem_adjoin_singleton ℚ _, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_step_14006 ?_)
        rw [h_step_22354, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) aux_sym_2730)
          rwa [show u - ↑N * w * aux_sym_2730 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      have hu' : (u : ℚ) = 1 + N * w * aux_sym_2730 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro aux_sym_1878 _
      set aux_sym_8455 := aeval aux_sym_998 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set aux_sym_2361 := aeval aux_sym_998 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set aux_sym_3623 : aux_sym_5046 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • aux_sym_3395 (V * aux_sym_8455)
      have h_step_25401 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_step_22640
      have h_step_38187 : ∀ A X : aux_sym_5046 D.n ℤ, aux_sym_3395 A * aux_sym_3395 X = aux_sym_3395 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_step_14678 : aux_sym_3395 aux_sym_998 * aux_sym_3623 = 0 := by
        have e : aux_sym_3623 = (ρ : ℚ)⁻¹ • aux_sym_3395 (ρ • 1 - V * aux_sym_8455) := Matrix.ext fun i j => by
          simp only [aux_sym_3623, aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_step_38187, h_step_32240]
        ext i j; simp [aux_sym_3395]
      have hcol : ∀ j, ad D.L ℚ (aux_sym_7755 a) *ᵥ (fun k => aux_sym_3623 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_step_14678 i) j
        rw [h_step_5902, show aux_sym_3395 (mm • h_step_47922) = (mm : ℚ) • aux_sym_3395 h_step_47922 from (map_nsmul (Int.castRingHom ℚ).mapMatrix mm h_step_47922).trans
          (Nat.cast_smul_eq_nsmul ℚ mm _).symm, Matrix.smul_mul] at this
        rw [aux_sym_1323]; exact ((mul_eq_zero (a := (mm : ℚ)) (b := (aux_sym_3395 h_step_47922 * aux_sym_3623) i j)).1 this).resolve_left (Nat.cast_ne_zero.2 mp.ne')
      have hsP : s * aux_sym_3623 = aux_sym_3623 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      replace hsP : s ^ mm * aux_sym_3623 = aux_sym_3623 := Nat.rec (motive := fun k => s ^ k * aux_sym_3623 = aux_sym_3623) (by rw [pow_zero, one_mul])
        (fun k i => by rw [pow_succ, mul_assoc, hsP, i]) mm
      have hmem : (E.aux_sym_274 aux_sym_3623 : aux_sym_5046 D.n ℚ_[l]) *ᵥ aux_sym_1878 ∈ aux_sym_1211 l 𝔱 := by
        have e : (E.aux_sym_274 aux_sym_3623 : aux_sym_5046 D.n ℚ_[l]) *ᵥ aux_sym_1878 = ∑ j, aux_sym_1878 j • aux_sym_2639.aux_sym_9275 (fun k => aux_sym_3623 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.aux_sym_274, aux_sym_2639.aux_sym_9275, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_step_15310 : aux_sym_3395 aux_sym_2361 = (aeval (aux_sym_998.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_step_44587 := of_ring_hom_lem_48 (evalRingHom (q.eval 0 * N * w)) (aux_sym_998.map C) P
        rw [show (aux_sym_998.map C).map (evalRingHom (q.eval 0 * N * w)) = aux_sym_998 from Matrix.ext fun i j => by simp] at h_step_44587
        ext i j
        simp only [aux_sym_2361, map_sub, aeval_C, ← h_step_44587, Algebra.algebraMap_eq_smul_one, aux_sym_3395, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_eval_eq_of_poly_lem, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_step_36126 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s ^ mm - 1) = aux_sym_3395 aux_sym_2361 := by
        rw [h_step_15310, aux_sym_4595, aux_sym_7609, aeval_eval_eq_of_poly_lem, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_step_10853), one_smul]
      have hS := eq_of_prime_lem_40 (l := l) h_step_36126
      rw [eq_of_prime_lem_83] at hS
      have h_step_8840 : ((ρ : ℤ) : ℚ) • (1 - aux_sym_3623) = aux_sym_3395 (V * aux_sym_8455) := by
        simp only [aux_sym_3623, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_step_25401, one_smul]
      have hP := eq_of_prime_lem_40 (l := l) h_step_8840
      rw [eq_of_prime_lem_83] at hP
      have hK : V * aux_sym_2361 * (V * aux_sym_8455) = (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)) * (V * aux_sym_8455) := by
        calc V * aux_sym_2361 * (V * aux_sym_8455) = V * aux_sym_8455 * (V * aux_sym_8455) + V * (aux_sym_2361 - aux_sym_8455) * (V * aux_sym_8455) := by noncomm_ring
          _ = _ := by rw [h_step_24407, add_mul, smul_mul, one_mul]
      have h_step_24546 : aux_sym_2361.map φ = aux_sym_8455.map φ := by
        simp only [aux_sym_2361, aux_sym_8455]
        rw [of_ring_hom_lem_48, of_ring_hom_lem_48, ring_hom_eval_eq_of_poly_lem, ring_hom_eval_eq_of_poly_lem, hφt]
      have h_step_38958 : φ.mapMatrix (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)) = φ ρ • (1 : aux_sym_5046 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ aux_sym_2361, RingHom.mapMatrix_apply φ aux_sym_8455, h_step_24546, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have aux_sym_6395 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_step_38958, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_step_30785 e
      have hSP : (E.aux_sym_274 (s ^ mm) : aux_sym_5046 D.n ℚ_[l]) * E.aux_sym_274 aux_sym_3623 = E.aux_sym_274 aux_sym_3623 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.aux_sym_274 aux_sym_3623 *ᵥ aux_sym_1878, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_le_of_det_prime_lem _ _ _ V aux_sym_2361 (V * aux_sym_8455) _ ρ h_step_10853 h_step_22640 hS hP hK aux_sym_6395 hSP aux_sym_1878
end aux_sym_6671.aux_sym_3065
