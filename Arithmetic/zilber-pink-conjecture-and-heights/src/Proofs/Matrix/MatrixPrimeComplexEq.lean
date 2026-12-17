import Proofs.Matrix.MatrixRingHomComplex6

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs2418
open Matrix Complex aux_sym_9078.aux_sym_918
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open aux_sym_9078.aux_sym_6091 Filter Topology
open aux_sym_9078.aux_sym_5475 (AuxNs14)

theorem aux_lem_32162 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, exp_add]
theorem aux_lem_30449 {x : ℚ} (h : ex x = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  rw [mul_comm] at hn
  exact ⟨n, by exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hn⟩
theorem eq_of_complex_lem_1089 {f : ℂ → ℂ} {ρ w : ℚ} {T : ℕ} (h : complexTendstoNhdsDef_5 f ρ) (e : ∀ u ∈ AuxNs14, f u = ex w * f (u + T)) :
    ∃ n : ℤ, ρ * T + w = n := by
  obtain ⟨c, c0, hc⟩ := h
  have : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective
  have t : Tendsto (fun u : ℂ => u + T) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have := tendsto_nhds_unique (((hc.comp t).const_mul (ex (ρ * T + w : ℚ))).congr' (by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with u hu
    have a := aux_ne_zero_lem_866 (ρ * u)
    have b := aux_ne_zero_lem_866 (ρ * T)
    rw [e u hu, Function.comp, mul_add]
    push_cast
    rw [aux_lem_32162, aux_lem_32162]
    field_simp)) hc
  exact aux_lem_30449 ((mul_eq_right₀ c0).1 this)
theorem aux_sym_382 {l : ℕ} (lp : l.Prime) (aux_sym_1247 : ¬ l ∣ 2) {X : AuxNs196 g ℤ} (s : aux_sym_4569 l (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X))
    (h : ∀ a, (l : ℤ) ∣ aux_sym_251 (X *ᵥ a) a) : aux_sym_4569 l X := by
  have aux_sym_2220 : ∀ a b, (l : ℤ) ∣ aux_sym_251 (X *ᵥ a) b - aux_sym_251 (X *ᵥ b) a := fun a b => by
    have : aux_sym_251 (X *ᵥ a) b - aux_sym_251 (X *ᵥ b) a = a ⬝ᵥ (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X) *ᵥ b := by
      rw [aux_sym_6397.aux_eq_lem_10861 a, sub_neg_eq_add, aux_sym_251, aux_sym_251, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Xᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  intro i j
  have := aux_sym_6397.aux_lem_24424 (l := l) (d := X *ᵥ Pi.single j 1) (fun n => by
    have k := dvd_add (dvd_sub (dvd_sub (h (Pi.single j 1 + n)) (h n)) (h (Pi.single j 1))) (aux_sym_2220 (Pi.single j 1) n)
    rw [aux_sym_6397.aux_eq_lem_10861, dvd_neg]
    refine ((Nat.prime_iff_prime_int.1 lp).dvd_or_dvd (a := 2) ?_).resolve_left fun e => aux_sym_1247 (by exact_mod_cast e)
    convert k using 1
    simp only [mulVec_add, aux_sym_6397.aux_eq_lem_9358, aux_sym_6397.aux_eq_lem_2747]
    ring) i
  simpa using this

theorem aux_lem_31489 (ac : auxDef_8036) (sys : auxDef_11178) : primeComplexDef_16 := by
  intro g M lv c₀ τ z R e l s₀ N s lp lt e0 hR aux_sym_10046 sq sk hu az aux_sym_2809 h
  obtain ⟨𝒯, ⟨M0, ⟨q, hq⟩, -⟩, -⟩ := lv.2.1
  have aux_sym_7933 := lp.pos
  have aux_sym_2908 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
  have aux_sym_1247 : ¬ l ∣ 2 := fun e => aux_sym_2908 (e.trans ⟨2 * q, by omega⟩)
  have aux_sym_7392 := Nat.prime_iff_prime_int.1 lp
  obtain ⟨-, κ, hκ⟩ := ac g M lv c₀ R hR aux_sym_10046
  obtain ⟨m, hm⟩ := eq_of_complex_lem_1089 (w := 0) az fun u a => by rw [(hu u a).2.2.2, ← Int.cast_zero, Rat.cast_intCast, aux_lem_5761, one_mul]
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq sk ⊢
  have up : ∀ n : ℕ, ∀ u ∈ AuxNs14, u + n ∈ AuxNs14 := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ AuxNs14, aux_decl_215 l c₀ (τ u) x =
      (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * aux_decl_215 l c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := hu _ (up (n * e) u a)
      rw [ih, ((hκ _ aux_sym_8407 aux_sym_6691).2.2 l aux_sym_7933).1, ← aux_sym_5404, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have aux_sym_7014 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (aux_lem_30912 (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨-2 * m, aux_sym_382 lp aux_sym_1247 (fun i j => ?_) fun a => ?_⟩
  · rw [show (s • ν - (-2 * m) • N)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (s • ν - (-2 * m) • N) =
      s • (νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν) + (2 * m) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) by
        simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
      show νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν = 0 from sk, smul_zero, zero_add]
    exact (aux_sym_2809 i j).mul_left _
  obtain ⟨η, D, k, ρ, aux_sym_1531, h_step_29242, e1, b, t, ht, e2⟩ := h a
  generalize hx : (4 : ℤ) • a + (2 * l : ℤ) • η = x at h_step_29242
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast aux_sym_7933.ne'
  obtain ⟨c, hc⟩ := eq_of_complex_lem_1089 (w := (4 * q ^ 2 * aux_sym_251 (ν *ᵥ x) x : ℤ) / l) (T := 8 * M ^ 2 * l * e) h_step_29242 fun u a => by
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := hu _ (up (8 * M ^ 2 * l * e) u a)
    rw [it (8 * M ^ 2 * l) x u a, pow_right_comm, pow_mul, aux_sym_7014, one_pow, one_pow, one_mul,
      show ((8 * M ^ 2 * l : ℕ) : ℤ) • ν *ᵥ x = (4 * (2 * l) : ℤ) • ((M : ℤ) ^ 2) • ν *ᵥ x by push_cast; module,
      aux_sym_6397.aux_eq_lem_15237 (aux_lem_4344 sys aux_sym_7933 aux_sym_8407 aux_sym_6691).1, aux_sym_6397.aux_eq_lem_6916, aux_sym_10798]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have aux_sym_7858 : 8 * M ^ 2 * m * l ^ 2 * k = D * (l * c - 4 * q ^ 2 * aux_sym_251 (ν *ᵥ x) x) := by
    have l1 : (l : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * l ^ 2 * e * e1 - 8 * M ^ 2 * l ^ 2 * k * hm
  have aux_sym_755 : t * s * (l * c - 4 * q ^ 2 * aux_sym_251 (ν *ᵥ x) x) = 8 * M ^ 2 * m * (t * aux_sym_251 (N *ᵥ a) a + l * b) :=
    mul_left_cancel₀ (show (D : ℤ) ≠ 0 by positivity) (by linear_combination 8 * M ^ 2 * m * e2 - t * s * aux_sym_7858)
  have aux_sym_6595 : (l : ℤ) ∣ t * ((2 * M) ^ 2 * aux_sym_251 ((s • ν - (-2 * m) • N) *ᵥ a) a) := by
    refine ⟨t * s * c - 8 * M ^ 2 * m * b - t * s * 4 * q ^ 2 *
      (8 * aux_sym_251 (ν *ᵥ a) η + 8 * aux_sym_251 (ν *ᵥ η) a + 4 * l * aux_sym_251 (ν *ᵥ η) η), ?_⟩
    rw [← hx] at aux_sym_755
    simp only [sub_mulVec, smul_mulVec, mulVec_add, mulVec_smul, aux_sym_6397.aux_eq_lem_9358, aux_sym_6397.aux_eq_lem_2747, aux_sym_6397.aux_eq_lem_6916, aux_sym_6397.aux_eq_lem_12349,
      aux_sym_6397.aux_eq_lem_3595, hq] at aux_sym_755 ⊢
    push_cast at aux_sym_755 ⊢
    linear_combination -aux_sym_755
  exact (aux_sym_7392.dvd_or_dvd ((aux_sym_7392.dvd_or_dvd aux_sym_6595).resolve_left ht)).resolve_left fun d =>
    lp.not_dvd_mul aux_sym_1247 aux_sym_2908 (by exact_mod_cast aux_sym_7392.dvd_of_dvd_pow d)

end aux_sym_9078.AuxNs2418
