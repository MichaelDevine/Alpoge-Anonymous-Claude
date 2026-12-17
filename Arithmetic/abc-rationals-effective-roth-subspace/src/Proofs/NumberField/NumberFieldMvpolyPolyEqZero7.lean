import Proofs.WittVector.WittNumberFieldMvpoly55

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

private theorem aux_eq_zero_lem_2157 : aux_sym_5167.aux_sym_17 0 = 0 := by simp [aux_sym_5167.aux_sym_17]

private theorem aux_le_lem_3195 (x y : ℤ) : aux_sym_5167.aux_sym_17 (x * y) ≤ aux_sym_5167.aux_sym_17 x + aux_sym_5167.aux_sym_17 y := by
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private theorem aux_le_lem_5449 {x y : ℤ} (h : |x| ≤ |y|) : aux_sym_5167.aux_sym_17 x ≤ aux_sym_5167.aux_sym_17 y := by
  unfold aux_sym_5167.aux_sym_17
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem aux_le_lem_3017 (x : ℤ) (n : ℕ) : aux_sym_5167.aux_sym_17 (x ^ n) ≤ n * aux_sym_5167.aux_sym_17 x := by
  induction n with
  | zero => simp [aux_sym_5167.aux_sym_17]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [aux_le_lem_3195 (x ^ n) x]

private theorem aux_eq_lem_8314 (x : ℤ) : aux_sym_5167.aux_sym_17 |x| = aux_sym_5167.aux_sym_17 x := by simp [aux_sym_5167.aux_sym_17]

private theorem aux_eq_lem_2184 (b : Prop) [Decidable b] (x : ℤ) :
    aux_sym_5167.aux_sym_17 ((if b then 1 else -1) * x) = aux_sym_5167.aux_sym_17 x := by
  split_ifs <;> simp [aux_sym_5167.aux_sym_17]

private theorem aux_le_lem_4573 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold aux_sym_5167.aux_sym_349.aux_sym_7133
  linarith [Real.log_nonneg h]

private theorem aux_le_lem_7203 {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * auxDef_2466 d ≤ auxDef_10304 k ∧
      auxDef_4141 d k + 1 ≤ auxDef_10304 k ∧
      auxDef_13275 d ≤ auxDef_10304 k ∧
      20 * d * auxDef_2466 d ≤ auxDef_10304 k ∧
      2 * k + 2 ≤ auxDef_10304 k ∧
      auxDef_2466 d ≤ auxDef_10304 k := by
  have hP : auxDef_2466 d ≤ auxDef_2466 k := by
    unfold auxDef_2466; gcongr
  have hN : auxDef_13275 d ≤ auxDef_13275 k := by unfold auxDef_13275; gcongr
  have hB : auxDef_4141 d k ≤ auxDef_4141 k k := by
    unfold auxDef_4141; gcongr
  have h1 : 0 < auxDef_2466 k := by unfold auxDef_2466; positivity
  have hS : auxDef_4141 k k + auxDef_13275 k + auxDef_2466 k ≤
      auxDef_10304 k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * auxDef_2466 d ≤ auxDef_10304 k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * auxDef_2466 d ≤ 20 * k ^ 2 * auxDef_2466 d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ auxDef_10304 k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem eval_eq_lem_100 {σ R : Type} [CommRing R] (x : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem aux_sym_4309 {σ τ R : Type} [CommRing R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem eval_eq_of_mvpoly_lem {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R)
    (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (aux_sym_45 Δ e P) = Δ ^ e * eval x P := by
  unfold aux_sym_45
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have aux_sym_8921 : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel aux_sym_8921]
  rw [this]
  ring

private theorem finrank_norm_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

theorem prime_lt_of_number_field_mvpoly_lem (F : Type) [Field F] [NumberField F] (d : ℕ)
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : NumberFieldPolyFinrankStruct F d θ f Δ co) (hdk : d ≤ k) (aux_sym_1930 : 0 < n) (hnk : n ≤ k)
    (h_step_52726 : Nf.totalDegree ≤ d) (h_step_26207 : ∀ a, aux_sym_5167.aux_sym_17 (Nf.coeff a) ≤ auxDef_13275 d *
        aux_sym_5167.aux_sym_349.aux_sym_7133 F)
    (h_step_53245 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (h_step_46014 : ∀ q, (ρ' q).totalDegree ≤ k)
    (h_step_14722 : ∀ q a, aux_sym_5167.aux_sym_17 ((ρ' q).coeff a) ≤
      J / (((Q + 1) * auxDef_10304 k : ℕ) : ℝ) + auxDef_4141 d k *
          aux_sym_5167.aux_sym_349.aux_sym_7133 F)
    (h_step_28712 : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (aux_sym_45 (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : aux_sym_5167.AuxStruct12 (ι × Fin d) (κ × Fin d) Unit n s (auxDef_10304 k) J₀ Q)
    (hJ₀ : J₀ ≤ J) (aux_sym_5952 : (((Q + 1) * auxDef_10304 k : ℕ) : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * auxDef_10304 k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (h_step_19980 : aux_sym_5167.aux_sym_17 M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ auxDef_10304 k < p ∧
      mvpolyPrimeAevalDef_20 p n s (auxDef_10304 k) ρ' (fun q => τ q.1 + auxDef_4297 k)
        (fun j => γ j + auxDef_4297 k * k) (numberFieldMvpolyEvalDef_7 co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨h_step_52753, hrel, aux_sym_6672, h_step_43454, h_step_10441, hpe⟩ := aux_le_lem_7203 hdk
  set B := auxDef_10304 k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := aux_le_lem_4573 F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have h_step_14152 : aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have h_step_25508 : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have h_step_6785 : (Q : ℝ) * (B * x) ≤ J := by linarith
  have h_step_24503 : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg h_step_25508]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) h_step_14152 (by linarith) (by positivity)
  have h_step_35628 : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans h_step_6785
  have hws : auxDef_4297 k * (20 * k ^ 2) = 1 := by unfold auxDef_4297; field_simp
  have h_step_6991 : 0 ≤ auxDef_4297 k := by unfold auxDef_4297; positivity
  have h_step_46711 : auxDef_4297 k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have h_step_53663 : aux_sym_5167.aux_sym_17 (M * Δ) ≤ B * J := by
    have := hc _ hpe
    have h_step_50299 : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) h_step_35628
    linarith [aux_le_lem_3195 M Δ, hT.fld_2940]
  have h_step_12597 : ∀ j, eval z' (numberFieldMvpolyEvalDef_7 co Nf z u j) = |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have h_step_37524 : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [h_step_53245, ← hT.aux_sym_684, map_mul, finrank_norm_eq_of_number_field_lem, hT.finrank_eq]
    rw [numberFieldMvpolyEvalDef_7, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [h_step_37524]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => numberFieldMvpolyEvalDef_7 co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + auxDef_4297 k) (fun j => γ j + auxDef_4297 k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) h_step_53663
  ·
    intro q
    have h1 : (auxDef_2466 d : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_4297 k * J := by
      have := hc _ h_step_52753
      push_cast at this
      have e : (auxDef_2466 d : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F =
          auxDef_4297 k * (20 * k ^ 2 * auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F) := by
        linear_combination (-(auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans h_step_24503) h_step_6991
    exact ⟨by linarith [hT.log_le_of_number_field_poly_lem (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  ·
    intro q
    refine ⟨⟨(h_step_46014 q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (auxDef_4141 d k : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_4141 d k *
        x := by
        gcongr
      have h2 : ((auxDef_4141 d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrel) (by linarith)
      push_cast at h2
      linarith [h_step_14722 q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (h_step_28712 i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.aux_sym_684, mul_comm]
      rw [aux_sym_4309, hl, eval_eq_of_mvpoly_lem _ _ _ _ ((hρ i).1.trans k.le_succ), (hρ i).2.2,
        mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, eval_eq_lem_100, mul_comm]
  ·
    intro j hj
    obtain ⟨hgk, h_step_18732, h_step_29846, aux_sym_3898⟩ := hu j hj
    have aux_sym_6804 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, aux_eq_zero_lem_2157, zero_div, mul_zero] at aux_sym_3898
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have aux_sym_8976 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (u j))) ≤ aux_sym_5167.aux_sym_17 (Δ ^ d * Algebra.norm ℤ (z (u j))) :=
        by
      apply aux_le_lem_5449
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have aux_sym_10764 : aux_sym_5167.aux_sym_17 (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * aux_sym_5167.aux_sym_17 Δ ≤ d * (auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F) := by
        gcongr; exact hT.fld_2940
      have e2 := hc _ h_step_43454
      push_cast at e2
      linarith [aux_le_lem_3195 (Δ ^ d) (Algebra.norm ℤ (z (u j))), aux_le_lem_3017 Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold numberFieldMvpolyEvalDef_7
      rw [coeff_C_mul, aux_eq_lem_2184]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : aux_sym_5167.aux_sym_17 ((rename
          (fun a => (u j, a)) Nf).coeff m) ≤ auxDef_13275 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h_step_26207 b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, aux_eq_zero_lem_2157]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ aux_sym_6672)
    · rw [h_step_12597]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) aux_sym_6804)
    · rw [h_step_12597, aux_eq_lem_8314]
      exact aux_sym_10764
    · rw [Fintype.sum_unique, h_step_12597, aux_eq_lem_8314]
      have e1 : auxDef_4297 k * k = 1 / 20 * (1 / k) := by unfold auxDef_4297; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have aux_sym_7858 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (aux_sym_5167.aux_sym_17 (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end aux_sym_4781.AuxNs4956
