import Proofs.Matrix.MatrixSubmoduleLinearMap97

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs525
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex Metric Filter Topology K aux_sym_4730.aux_sym_5800
open aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54} (c : AuxStruct68 D) {R b : ℕ}

def aux_sym_9593 (u : ℝ) : Prop := ∀ v₀ v y, G c v₀ D.y₀ → G c v y → ‖v - v₀‖ ≤ u ∧ ∀ η : ℝ, u * ‖v - v₀‖ ≤ η → 2 * η ≤ 1 → ∀ x,
  x ⬝ᵥ D.aux_sym_6532 y *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ x) ∧ x ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.aux_sym_6532 y *ᵥ x)
theorem aux_sym_755 : ∀ᶠ u in atTop, aux_sym_9593 c u := by
  obtain ⟨K, -, h⟩ := aux_decl_367 c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (C + C)] with u l l' v₀ v y m m'
  refine ⟨(norm_sub_le _ _).trans ((add_le_add (hC _ m'.aux_sym_208) (hC _ m.aux_sym_208)).trans l'), fun η k k' => ?_⟩
  exact m'.aux_sym_283 ▸ h v η (m.aux_decl_368 ▸ (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans k) (by linarith)
theorem aux_sym_5663 {s : Sc} [aux_sym_5171 auxDef_4665 s] [aux_sym_4596 s D 0] [K.aux_sym_8737 ℝ s c.B 1] : aux_sym_6662 (s.aux_sym_326 99) (aux_sym_9593 c) := by
  unfold aux_sym_9593
  exact aux_lem_13881 s 99

theorem aux_sym_302 {K : ℝ} (K0 : 0 < K) (h : aux_sym_9593 c K) (β : ℂ → aux_sym_3583 D.n ℝ) (z : ℂ) (R : ℝ) (m : Set.MapsTo β (ball z R) D.X)
    (aux_sym_5420 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R)) (t : ℂ) (ht : t ∈ ball z R) (l : K * K * (‖t - z‖ / R) ≤ 1 / 2) :
    H.Eqv D (1 + 2 * (K * K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c
  obtain ⟨a, ha, e⟩ := aux_sym_79 (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := aux_sym_10665.P.aux_lem_2217 ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (aux_eq_lem_111 ha.1 _).1
  have k := fun u hu => h _ _ _ (aux_lem_13609 aux_sym_298.aux_sym_9507.aux_mem_lem_1004) (aux_lem_13609 (ha'.2 (β u) (m hu)))
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((aux_sym_2902.Ab.aux_sym_3635 c L.aux_lem_25823 L.aux_lem_31058 ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 F _).comp (aux_sym_5420 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) d (fun u hu => by
    beta_reduce; rw [e']; exact mem_closedBall_iff_norm.2 (k u hu).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := aux_sym_10225 ha.1 (y := D.y₀) (y' := a⁻¹ *ᵥ β t) (κ := 1 + 2 * (K * K * (‖t - z‖ / R)))
    ((k t ht).2 _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) (by linarith))
  rwa [e, (aux_eq_lem_111 ha.1 _).2] at this

open H (Eqv) in
theorem aux_decl_49 {K : ℝ} (K0 : 0 < K) (h : ∀ (β : ℂ → aux_sym_3583 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      H.Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t)) {c : ℕ} (hc : 2 * K ≤ c) : complexDistNormDef_9 D c := fun β z R m aux_sym_5420 t ht => by
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have aux_sym_10648 : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [aux_sym_10648] at l hn ⊢
  have aux_sym_6643 := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → H.Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact aux_lem_4105
  | succ k ih =>
    have aux_sym_5336 := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) aux_sym_6643
    have aux_sym_5555 : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have aux_sym_6612 : 0 < r := by linarith
    have aux_sym_7579 : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, aux_sym_10648]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (aux_sym_5420.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ aux_sym_6612]; linarith)
    rw [add_sub_cancel_left] at this
    have := aux_lem_5444 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (aux_sym_3812 (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self aux_sym_6612))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div aux_sym_6612.ne', div_le_div_iff₀ aux_sym_6612 r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ aux_sym_6612.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]


theorem aux_lem_9456 (h : aux_sym_2788 D R) (l : A 208 R ≤ b) : complexDistNormDef_9 D b := by
  obtain ⟨c, a⟩ := small h
  have h' := aux_lem_30134 h (AuxNs4961.aux_sym_151 le_rfl (j := 106))
  have := AuxNs366.aux_lem_6265.aux_sym_10768 h'.1
  have : aux_sym_4596 (aux_sym_10768 h'.1) D 0 := ⟨h'⟩
  have := of_complex_lem_460 (s := aux_sym_10768 h'.1) (j := 0) a
  have K0 : (0 : ℝ) < A 206 R := Nat.cast_pos.2 (AuxNs4961.aux_sym_2745 h.1 (a := 1) (by omega))
  refine aux_decl_49 (mul_pos K0 K0) (aux_sym_302 c K0 (aux_lem_25851 (AuxNs4961.aux_sym_7269 h'.1 (j := 99)) (aux_sym_5663 c (s := aux_sym_10768 h'.1)) (aux_sym_755 c) (by rw [AuxNs4961.aux_eq_lem_6854, AuxNs4961.aux_eq_lem_6854]))) ?_
  exact_mod_cast (aux_sym_5 (aux_sym_10768 h.1) (2 * ((aux_sym_10768 h.1).aux_sym_326 206 * (aux_sym_10768 h.1).aux_sym_326 206)) 208).trans l
theorem aux_lem_5512 {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_8825 (aux_sym_8270 F) := fun _ R _ h l => aux_lem_9456 h ((aux_sym_4136 g (n := 99) (by omega) R).trans l)

end aux_sym_4729.aux_sym_3388.AuxNs525
