import Proofs.NumberField.NumberFieldPolyMatrixMem3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_iff_lem_1028 aux_sym_3742 aux_sym_6326)
open B (aux_iff_lem_440 aux_sym_1319)
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {𝔱 V : aux_sym_5898 D.n} {N d : ℕ} {z : aux_sym_3583 D.n ℤ} {f : Polynomial ℤ}

theorem aux_sym_6495 (aux_sym_1457 : aux_sym_8136 → auxDef_1838) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_10565 : auxDef_13979) (aux_sym_4826 : auxDef_146) (aux_sym_1282 : auxDef_13874) (wf : AuxNs406) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (ta : aux_sym_9778) (aux_sym_7869 : auxDef_10196)
    (sl : auxDef_11408) (aux_sym_2297 : finrankNormDef) (aux_sym_4711 : aux_sym_6929.auxDef_2625) (S : aux_sym_10109) : auxDef_329 S := by
  intro ch ty aux_sym_1032 f₀ D
  obtain ⟨c₁, ch⟩ := aux_sym_1457 ch
  obtain ⟨c₂, aux_sym_1032⟩ := aux_sym_1032 D
  obtain ⟨c₃, tr⟩ := tor ta D
  obtain ⟨c₄, wf⟩ := wf D.n
  obtain ⟨h_step_17870, aux_sym_4711⟩ := aux_sym_4711 ((D.n + 1) ^ (D.n + 1))
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * h_step_17870 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h aux_sym_4002 => ?_⟩
  have aux_sym_1372 := (ty D U y G.aux_sym_3986.1).1
  obtain ⟨s1, -, aux_sym_7098⟩ := st D U y G.aux_sym_3986.1.1
  obtain ⟨aux_sym_10448, -, cm, -⟩ := aux_sym_7098 e F
  obtain ⟨le, B', z, f, d, b', T⟩ := tr h
  obtain ⟨-, aux_sym_741, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.aux_sym_3986.1.1 F T le
  obtain ⟨fd, fr, aux_sym_638, st'⟩ := aux_sym_4696 T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := aux_sym_1319 F₁
  have aux_sym_5884 := aux_sym_4711 F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.aux_sym_5331.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.aux_sym_5331.2.2.2.2 _ (aux_sym_638 σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, aux_sym_3338, aux_sym_3044, aux_sym_1032⟩ := aux_sym_1032 k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  obtain ⟨h_step_2047, nb, aux_sym_9054⟩ := G.aux_sym_3986.2
  obtain ⟨⟨Ω, aux_sym_1860, aux_sym_9003, aux_sym_5928⟩, -⟩ := wf D.L e _ (det_ne_zero_lem_7 D.mem) aux_sym_10448 aux_sym_741
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * h_step_2047 := ⟨_, rfl⟩
  have aux_sym_838 := h.1
  have aux_sym_6612 : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.aux_sym_6495.1; have := aux_sym_9054.1; rw [hr]; positivity
  have aux_sym_5270 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => aux_sym_4002 _ (aux_sym_9003 ω.2)
  choose l u _ l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 using fun ω : Ω => ch (aux_sym_2949 F₁ ⊓ aux_sym_2949 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (aux_sym_3065.B.aux_le_lem_4969 le_sup_left) (aux_sym_3065.B.aux_le_lem_4969 le_sup_right)⟩ (fun ρ m => ⟨aux_iff_lem_440.2 fun a i => (congrArg (τ ω)
      (aux_iff_lem_440.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (aux_sym_2949 K).mul_mem ((aux_sym_2949 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(h_step_21356 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (h_step_21356 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have aux_sym_3308 : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' h_step_6848 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := tr h'
    obtain ⟨-, ca', -, aux_sym_2758, -⟩ := sl D U y e h_step_6848 _ z' f' d' G.aux_sym_3986.1.1 F T' le'
    have lv := aux_sym_862 v.hp.1 aux_sym_838 fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have aux_sym_5988 := aux_sym_862 v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin aux_sym_1282 (a := aux_sym_9701 (aux_sym_3395 (w (3 * N)).1)) (a' := (aux_sym_9701 (aux_sym_3395 (w' (3 * N)).1))⁻¹) aux_sym_10448 aux_sym_741 aux_sym_5928 fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := aux_sym_1319 (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', aux_sym_7769, aux_sym_4870⟩, -⟩ := aux_sym_10565 _ (u ω) (F₁ ⊔ K)
    have h_step_40670 : ∀ {A : AuxStruct297}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ aux_sym_2949 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (aux_sym_4870 a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (aux_iff_lem_440.1 j a m))
    exact aux_sym_302 aux_sym_4826 aux_sym_3262 aux_sym_10007 st aux_sym_7869 aux_sym_2297 R G aux_sym_1372 F s s' h h' T T' aux_sym_741 ca' aux_sym_2758 aux_sym_9054 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (aux_sym_3308 ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (aux_sym_3308 ω) cn
      (fun W => aux_sym_1032 _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (aux_sym_1247 ω)) lv aux_sym_5988 aux_sym_7769
      (aux_iff_lem_440.2 fun a m => (h_step_40670 le_sup_right (aux_sym_2187 ω).2 a m).trans (aux_iff_lem_440.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => h_step_40670 le_sup_left (aux_sym_2187 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have aux_sym_7933 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have h_step_47956 := Real.log_nonneg q0
    have aux_sym_3389 : (0 : ℝ) ≤ B := B.cast_nonneg
    have aux_sym_2778 : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux_sym_5884.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.aux_sym_6495.2.1.trans ‹_›)) (aux_sym_3338.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have h_step_28263 := Real.log_le_log (Nat.cast_pos.2 aux_sym_6612) (Nat.cast_le.2 y2)
    have aux_sym_9215 := Real.log_le_log (by positivity) (Nat.cast_le.2 (aux_sym_3044.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at h_step_28263 aux_sym_9215
    have h_step_20990 : ((aux_sym_2949 F₁ ⊓ aux_sym_2949 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((h_step_21356 F₁).1.trans_le fr) ((h_step_21356 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at aux_sym_3490
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have aux_sym_9368 : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using aux_sym_1860)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((aux_sym_3490 ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (aux_sym_3065.B.aux_sym_7853 aux_sym_9368 _) (by linarith))) _)) _
    push_cast at aux_sym_9215 h_step_28263 aux_sym_2778 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]

end aux_sym_6671.aux_sym_3065.aux_sym_2249
