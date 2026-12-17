module
public import Proofs.MvPolynomial.MvpolyMatrixRingHom2
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxStruct51

variable {g : ℕ}

private theorem aux_lem_18771 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (auxDef_11426 M) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  exact h

private theorem eq_of_complex_lem_410 {M d : ℕ} {r : auxDef_11693 g M}
    (hr : r.IsWeightedHomogeneous (optionDef_9 g M) d) (t : ℂ) (v : aux_sym_10374 g M → ℂ) :
    complexDef_56 (fun a => t * v a) r = t ^ d * complexDef_56 v r := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq hp' hq' => rw [map_add, map_add, hp', hq', mul_add]
  | monomial m c hm =>
    subst hm
    simp only [complexDef_56, aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      ← Finset.prod_pow_eq_pow_sum]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o with
    | none => simp [optionDef_9]
    | some a => simp [optionDef_9, mul_pow]

private theorem of_complex_lem_315 {M : ℕ} (s : auxDef_4282 g M) (v : aux_sym_10374 g M → ℂ)
    (r : auxDef_11693 g M) :
    complexDef_56 v (algHomAevalDef_9 s r) =
      complexDef_56 (fun a => auxDef_11426 M ^ (s.2 a : ℕ) * v (s.1 a)) r := by
  rw [algHomAevalDef_9, ← AlgHom.comp_apply, comp_aeval, complexDef_56]
  refine congrArg (fun f => aeval f r) (funext fun o => ?_)
  cases o <;> simp

private theorem aux_lem_16275 {M d : ℕ} (s : auxDef_4282 g M) {r : auxDef_11693 g M}
    (hr : r.IsWeightedHomogeneous (optionDef_9 g M) d) :
    (algHomAevalDef_9 s r).IsWeightedHomogeneous (optionDef_9 g M) d := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q hp hq hp' hq' => rw [map_add]; exact hp'.add hq'
  | monomial m c hm =>
    subst hm
    have hX : ∀ o, (Option.elim o (X none) fun a =>
        (X none : auxDef_11693 g M) ^ (s.2 a : ℕ) * X (some (s.1 a))).IsWeightedHomogeneous
          (optionDef_9 g M) (optionDef_9 g M o) := by
      intro o
      cases o with
      | none => exact isWeightedHomogeneous_X ℚ _ none
      | some a =>
        have h := ((isWeightedHomogeneous_X ℚ (optionDef_9 g M) none).pow (s.2 a : ℕ)).mul
          (isWeightedHomogeneous_X ℚ (optionDef_9 g M) (some (s.1 a)))
        simpa [optionDef_9] using h
    rw [aux_sym_5167.aux_sym_6953.algHomAevalDef_9, aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum m _), algebraMap_eq]
    exact (isWeightedHomogeneous_C _ c).mul (IsWeightedHomogeneous.prod _ _ _ fun o _ => (hX o).pow _)

private theorem aux_lem_4444 {M : ℕ} (q : auxDef_11693 g M) (x : aux_sym_1936 g) :
    (algHomComplexAevalDef_3 g M q).1 x = complexDef_56 (fun a => x.1 none * matrixComplexDef_138 M (matrixDef_67 x.1) a) q := by
  change ((AuxNs6910.aux_sym_42 x).restrictScalars ℚ) (algHomComplexAevalDef_3 g M q) = _
  rw [algHomComplexAevalDef_3, ← AlgHom.comp_apply, comp_aeval, complexDef_56]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (AuxNs6910.aux_sym_42 x).commutes _
  | some a => exact aux_eq_lem_710 M a x

private theorem aux_eq_zero_lem_85 {g' M : ℕ} (j : Fin (g' + 1)) (q : auxDef_11693 (g' + 1) M) (y : aux_sym_1936 g') :
    (algHomComplexAevalDef_2 M j q).1 y = complexDef_56 (fun a => if (a.1 j : ℕ) = 0 then
      y.1 none * matrixComplexDef_138 M (matrixDef_67 y.1) (a.erase j) else 0) q := by
  change ((AuxNs6910.aux_sym_42 y).restrictScalars ℚ) (algHomComplexAevalDef_2 M j q) = _
  rw [algHomComplexAevalDef_2, ← AlgHom.comp_apply, comp_aeval, complexDef_56]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (AuxNs6910.aux_sym_42 y).commutes _
  | some a =>
    simp only [Option.elim_some]
    split_ifs
    · exact aux_eq_lem_710 M _ y
    · exact map_zero _

private theorem aux_lem_18977 {M d : ℕ} {q : auxDef_11693 g M}
    (hq : q.IsWeightedHomogeneous (optionDef_9 g M) d) : AuxNs6355 d (algHomComplexAevalDef_3 g M q) :=
  ⟨fun τ => complexDef_56 (matrixComplexDef_138 M τ) q, fun x => by
    rw [aux_lem_4444, eq_of_complex_lem_410 hq]⟩

private theorem AuxNs6355.pow' {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) (n : ℕ) :
    AuxNs6355 (n * d) (F ^ n) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => f τ ^ n, fun x => ?_⟩
  change AuxNs6910.aux_sym_42 x (F ^ n) = _
  rw [map_pow]
  change F.1 x ^ n = _
  rw [hf, mul_pow, ← pow_mul, mul_comm d n]

private theorem complex_norm_le_lem_17 {M : ℕ} (q : auxDef_11693 g M) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : aux_sym_10374 g M → ℂ, ‖v‖ ≤ R → ‖complexDef_56 v q‖ ≤ B := by
  have hc : Continuous fun v : aux_sym_10374 g M → ℂ => complexDef_56 v q := by
    have h : (fun v : aux_sym_10374 g M → ℂ => complexDef_56 v q) =
        (fun w => eval w (map (algebraMap ℚ ℂ) q)) ∘ fun v o => Option.elim o (auxDef_11426 M) v := by
      funext v
      rw [Function.comp_apply, complexDef_56, aeval_def, eval₂_eq_eval_map]
    rw [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun o => ?_)
    cases o with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : aux_sym_10374 g M → ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun v aux_sym_6589 => (hB v (by simpa using aux_sym_6589)).trans (le_max_left _ _)⟩

private theorem aux_eq_zero_lem_1585 {g' M : ℕ} {q : auxDef_11693 (g' + 1) M} (s : auxDef_4282 (g' + 1) M)
    (j : Fin (g' + 1)) (hq : q.IsWeightedHomogeneous (optionDef_9 (g' + 1) M) 0)
    (h : algHomComplexAevalDef_2 M j (algHomAevalDef_9 s q) = 0) : algHomComplexAevalDef_3 (g' + 1) M q = 0 := by
  have hconst : ∀ v, complexDef_56 v q = complexDef_56 (fun _ => 0) q := fun v => by
    have h0 := eq_of_complex_lem_410 hq 0 v
    simp only [zero_mul, pow_zero, one_mul] at h0
    exact h0.symm
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g')
  have hy := congrArg (fun F : aux_sym_765 g' => F.1 ⟨fun o => o.elim 0 t, ht⟩) h
  simp only [aux_eq_zero_lem_85, of_complex_lem_315] at hy
  rw [hconst] at hy
  refine Subtype.ext (funext fun x => ?_)
  rw [aux_lem_4444, hconst]
  exact hy

private def prodDef_34 {M : ℕ} (ℓ : ℕ)
    (i : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ} × aux_sym_10374 g M) :
    auxDef_11693 g M :=
  (∏ t, X (some (i.1.1 t))) * X (some i.2) ^ ℓ

private theorem card_lem_100 {M : ℕ} (ℓ : ℕ)
    (i : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ} × aux_sym_10374 g M) :
    (prodDef_34 ℓ i).IsWeightedHomogeneous (optionDef_9 g M) (Fintype.card (aux_sym_10374 g 2) + ℓ) := by
  have h1 := IsWeightedHomogeneous.prod Finset.univ (fun t => (X (some (i.1.1 t)) : auxDef_11693 g M))
    (fun _ => 1) fun t _ => isWeightedHomogeneous_X ℚ (optionDef_9 g M) (some (i.1.1 t))
  have h2 := (isWeightedHomogeneous_X ℚ (optionDef_9 g M) (some i.2)).pow ℓ
  simpa [prodDef_34, optionDef_9] using h1.mul h2

private theorem prod_eq_of_complex_lem_9 {M : ℕ} (ℓ : ℕ)
    (i : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ} × aux_sym_10374 g M)
    (v : aux_sym_10374 g M → ℂ) :
    complexDef_56 v (prodDef_34 ℓ i) = (∏ t, v (i.1.1 t)) * v i.2 ^ ℓ := by
  simp [prodDef_34, complexDef_56, map_prod]

private theorem aux_eq_lem_13488 {M : ℕ} (ℓ : ℕ)
    (i : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ} × aux_sym_10374 g M) :
    algHomComplexAevalDef_3 g M (prodDef_34 ℓ i) = (prodDef_72 M i.1.1).1 * aux_sym_3115 M i.2 ^ ℓ := by
  rw [prodDef_72, SubmonoidClass.coe_finsetProd]
  simp [prodDef_34, algHomComplexAevalDef_3, map_prod]

private theorem norm_exp_le_of_matrix_lem_16 {M : ℕ} [DecidableEq (auxDef_4282 g M)] {c c' C₀ : ℝ}
    (r : auxDef_4282 g M → Fin g → auxDef_11693 g M) (aux_sym_8737 : auxDef_4282 g M → Fin g → ℝ)
    (B : auxDef_4282 g M → auxDef_4282 g M → Fin g → ℝ) (hB0 : ∀ s s' j, 0 ≤ B s s' j)
    (hCs : ∀ s j τ, AuxNs1503 c τ →
      ‖complexDef_56 (matrixComplexDef_138 M τ) (algHomAevalDef_9 s (r s j))‖ ≤ aux_sym_8737 s j * Real.exp (-c' * (τ j j).im / M ^ 2))
    (hB : ∀ s s' j (v : aux_sym_10374 g M → ℂ), ‖v‖ ≤ C₀ → ‖complexDef_56 v (algHomAevalDef_9 s (r s' j))‖ ≤ B s s' j)
    (hC₀ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → ‖matrixComplexDef_138 M τ‖ ≤ C₀) (s : auxDef_4282 g M)
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1503 c τ) :
    ‖complexDef_56 (matrixComplexDef_138 M τ) (algHomAevalDef_9 s (∏ s', ∏ j, r s' j))‖ ≤
      (∑ s, (∏ j, max (aux_sym_8737 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * matrixComplexSumDef_3 τ / M ^ 2) := by
  classical
  rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [map_prod, norm_prod]
  have hE : 0 ≤ Real.exp (-c' * matrixComplexSumDef_3 τ / M ^ 2) := (Real.exp_pos _).le
  have hA : ∀ s, 0 ≤ (∏ j, max (aux_sym_8737 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j := fun s =>
    mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  have h1 : ∏ j, ‖complexDef_56 (matrixComplexDef_138 M τ) (algHomAevalDef_9 s (r s j))‖ ≤
      (∏ j, max (aux_sym_8737 s j) 0) * Real.exp (-c' * matrixComplexSumDef_3 τ / M ^ 2) := by
    have aux_sym_4200 : Real.exp (-c' * matrixComplexSumDef_3 τ / M ^ 2) = ∏ j, Real.exp (-c' * (τ j j).im / M ^ 2) := by
      rw [← Real.exp_sum, matrixComplexSumDef_3, Finset.mul_sum, Finset.sum_div]
    rw [aux_sym_4200, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
      (hCs s j τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : ∏ s' ∈ Finset.univ.erase s, ∏ j, ‖complexDef_56 (matrixComplexDef_138 M τ) (algHomAevalDef_9 s (r s' j))‖ ≤
      ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.prod_le_prod₀ (fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _) fun s' _ =>
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hB s s' j _ (hC₀ τ hτ)
  have h3 := Finset.single_le_sum (f := fun s => (∏ j, max (aux_sym_8737 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j)
    (fun s _ => hA s) (Finset.mem_univ s)
  calc _ ≤ ((∏ j, max (aux_sym_8737 s j) 0) * Real.exp (-c' * matrixComplexSumDef_3 τ / M ^ 2)) *
        ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _) hE)
    _ = ((∏ j, max (aux_sym_8737 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * matrixComplexSumDef_3 τ / M ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE

private theorem norm_le_of_exp_card_lem {M : ℕ} [DecidablePred (auxDef_13019 (g := g) (M := M))]
    (hM : 0 < M) (h2 : 2 ∣ M) {c c' K C₁ A : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (h_step_37854 : 0 ≤ A) (h_step_23599 : AuxNs4809 g M c)
    (aux_sym_8976 : ∀ τ, AuxNs1503 c τ → ∀ s : aux_sym_10374 g M, ∃ a, auxDef_4810 a s ∧
      C₁ * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ≤ ‖matrixComplexDef_138 M τ a‖)
    (h_step_6520 : ∀ τ, AuxNs1503 c τ → ∃ a : aux_sym_10374 g M, 1 / 2 ≤ ‖matrixComplexDef_138 M τ a‖)
    {p : auxDef_11693 g M} {D ℓ n₂ : ℕ} (hn₂ : Fintype.card (aux_sym_10374 g 2) = n₂)
    (hp : p.IsWeightedHomogeneous (optionDef_9 g M) D)
    (h_step_17066 : ∀ s τ, AuxNs1503 c τ →
      ‖complexDef_56 (matrixComplexDef_138 M τ) (algHomAevalDef_9 s p)‖ ≤ A * Real.exp (-c' * matrixComplexSumDef_3 τ / M ^ 2))
    (h_step_48542 : (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c') (x : aux_sym_1936 g) :
    ‖(algHomComplexAevalDef_3 g M p ^ (n₂ + ℓ)).1 x‖ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D *
      ‖fun i : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ} × aux_sym_10374 g M =>
        (algHomComplexAevalDef_3 g M (prodDef_34 ℓ i)).1 x‖ ^ D := by
  have aux_sym_5102 := aux_lem_18771 hM
  have h_step_21241 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have h_step_22768 : ‖auxDef_11426 M‖ = 1 := aux_sym_5102.norm'_eq_one h_step_21241
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨Γ, hΓ⟩ := h_step_23599 (matrixDef_67 x.1) x.2
  set τ := matrixDef_67 x.1 with h_step_20118
  set τ' := Γ.act τ with hτ'
  set h_step_43865 := Γ.factor τ with h_step_53105
  set κ := x.1 none with hκ
  let h_step_45140 : auxDef_4282 g M :=
    (Γ.perm, fun a => ⟨Γ.exponent a % (8 * M ^ 2), Nat.mod_lt _ (Nat.pos_of_ne_zero h_step_21241)⟩)
  have hθ : matrixComplexDef_138 M τ =
      fun a => h_step_43865 * (auxDef_11426 M ^ (h_step_45140.2 a : ℕ) * matrixComplexDef_138 M τ' (h_step_45140.1 a)) := by
    funext a
    rw [Γ.aux_sym_3965 τ x.2 a]
    have aux_sym_5406 : auxDef_11426 M ^ Γ.exponent a = auxDef_11426 M ^ (Γ.exponent a % (8 * M ^ 2)) := by
      conv_lhs => rw [← Nat.div_add_mod (Γ.exponent a) (8 * M ^ 2), pow_add, pow_mul, aux_sym_5102.pow_eq_one,
        one_pow, one_mul]
    show _ = h_step_43865 * (auxDef_11426 M ^ (Γ.exponent a % (8 * M ^ 2)) * matrixComplexDef_138 M τ' (Γ.perm a))
    rw [aux_sym_5406]
    ring
  have hnorm : ∀ a, ‖matrixComplexDef_138 M τ a‖ = ‖h_step_43865‖ * ‖matrixComplexDef_138 M τ' (Γ.perm a)‖ := by
    intro a
    simp only [hθ, norm_mul, norm_pow, h_step_22768, one_pow, one_mul]
    rfl
  set V := complexDef_56 (matrixComplexDef_138 M τ') (algHomAevalDef_9 h_step_45140 p) with h_step_49860
  have hPx : (algHomComplexAevalDef_3 g M p).1 x = κ ^ D * (h_step_43865 ^ D * V) := by
    rw [aux_lem_4444, ← h_step_20118, ← hκ, eq_of_complex_lem_410 hp, hθ, eq_of_complex_lem_410 hp, h_step_49860,
      of_complex_lem_315]
  have h_step_20749 : (algHomComplexAevalDef_3 g M p ^ (n₂ + ℓ)).1 x = (algHomComplexAevalDef_3 g M p).1 x ^ (n₂ + ℓ) :=
    map_pow (AuxNs6910.aux_sym_42 x) _ _
  have hV : ‖V‖ ≤ A * Real.exp (-c' * matrixComplexSumDef_3 τ' / M ^ 2) := h_step_17066 h_step_45140 τ' hΓ
  let lift : aux_sym_10374 g 2 → aux_sym_10374 g M := fun t =>
    (fun j => ⟨t.1 j, by have := (t.1 j).isLt; omega⟩, fun j => ⟨t.2 j, by have := (t.2 j).isLt; omega⟩)
  choose σ' h_step_39895 h_step_11890 using fun t => aux_sym_8976 τ' hΓ (lift t)
  have h_step_26398 : auxDef_13019 σ' := fun t j =>
    ⟨(h_step_39895 t j).1.trans (Nat.mod_eq_of_lt (t.1 j).isLt), (h_step_39895 t j).2.trans (Nat.mod_eq_of_lt (t.2 j).isLt)⟩
  obtain ⟨e, he⟩ := Γ.aux_iff_lem_1922 h2
  let σ : aux_sym_10374 g 2 → aux_sym_10374 g M := fun t => Γ.perm.symm (σ' (e.symm t))
  have hσ : auxDef_13019 σ := by
    rw [he σ]
    convert h_step_26398 using 1
    funext t
    simp [σ]
  obtain ⟨a₀, ha₀⟩ := h_step_6520 τ' hΓ
  let i₀ : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ} × aux_sym_10374 g M :=
    (⟨σ, hσ⟩, Γ.perm.symm a₀)
  have h_step_36299 : ‖(algHomComplexAevalDef_3 g M (prodDef_34 ℓ i₀)).1 x‖ =
      (‖κ‖ * ‖h_step_43865‖) ^ (n₂ + ℓ) * ((∏ t, ‖matrixComplexDef_138 M τ' (σ' t)‖) * ‖matrixComplexDef_138 M τ' a₀‖ ^ ℓ) := by
    rw [aux_lem_4444, ← h_step_20118, ← hκ, eq_of_complex_lem_410 (card_lem_100 ℓ i₀),
      prod_eq_of_complex_lem_9]
    simp only [norm_mul, norm_pow, norm_prod, hnorm, i₀, σ, Equiv.apply_symm_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hn₂]
    rw [Equiv.prod_comp e.symm (fun t => ‖matrixComplexDef_138 M τ' (σ' t)‖), pow_add]
    ring
  have aux_sym_8200 : (C₁ * Real.exp (-K * matrixComplexSumDef_3 τ' / M ^ 2)) ^ n₂ ≤ ∏ t, ‖matrixComplexDef_138 M τ' (σ' t)‖ := by
    calc (C₁ * Real.exp (-K * matrixComplexSumDef_3 τ' / M ^ 2)) ^ n₂
        = ∏ _t : aux_sym_10374 g 2, C₁ * Real.exp (-K * matrixComplexSumDef_3 τ' / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, hn₂]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC₁.le (Real.exp_pos _).le) fun t _ => h_step_11890 t
  have hT : 0 ≤ matrixComplexSumDef_3 τ' := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
  have aux_sym_4200 : Real.exp (-c' * matrixComplexSumDef_3 τ' / M ^ 2) ^ (n₂ + ℓ) ≤ Real.exp (-K * matrixComplexSumDef_3 τ' / M ^ 2) ^ (n₂ * D) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hu : 0 ≤ matrixComplexSumDef_3 τ' / M ^ 2 := div_nonneg hT (pow_nonneg (Nat.cast_nonneg _) _)
    have e1 : ((n₂ + ℓ : ℕ) : ℝ) * (-c' * matrixComplexSumDef_3 τ' / M ^ 2) =
        -(((n₂ + ℓ : ℕ) : ℝ) * c') * (matrixComplexSumDef_3 τ' / M ^ 2) := by ring
    have e2 : ((n₂ * D : ℕ) : ℝ) * (-K * matrixComplexSumDef_3 τ' / M ^ 2) = -(D * n₂ * K) * (matrixComplexSumDef_3 τ' / M ^ 2) := by
      push_cast
      ring
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_right h_step_48542 hu
    linarith
  have hy : 0 ≤ ‖κ‖ * ‖h_step_43865‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h_step_42099 : (0 : ℝ) ≤ (1 / 2) ^ ℓ := pow_nonneg (by norm_num) _
  have h_step_16022 : (‖κ‖ * ‖h_step_43865‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * matrixComplexSumDef_3 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) ≤
      ‖(algHomComplexAevalDef_3 g M (prodDef_34 ℓ i₀)).1 x‖ := by
    rw [h_step_36299]
    exact mul_le_mul_of_nonneg_left (mul_le_mul aux_sym_8200 (pow_le_pow_left₀ (by norm_num) ha₀ ℓ)
      h_step_42099 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hy _)
  have hC : 0 ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D :=
    div_nonneg (pow_nonneg h_step_37854 _) (pow_nonneg (mul_nonneg (pow_nonneg hC₁.le _) h_step_42099) _)
  have h_step_54573 : 0 ≤ (‖κ‖ * ‖h_step_43865‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * matrixComplexSumDef_3 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) :=
    mul_nonneg (pow_nonneg hy _) (mul_nonneg (pow_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) _) h_step_42099)
  calc ‖(algHomComplexAevalDef_3 g M p ^ (n₂ + ℓ)).1 x‖ = ((‖κ‖ * ‖h_step_43865‖) ^ D * ‖V‖) ^ (n₂ + ℓ) := by
        rw [h_step_20749, hPx, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
    _ ≤ ((‖κ‖ * ‖h_step_43865‖) ^ D * (A * Real.exp (-c' * matrixComplexSumDef_3 τ' / M ^ 2))) ^ (n₂ + ℓ) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hy D) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hV (pow_nonneg hy D)) _
    _ = (‖κ‖ * ‖h_step_43865‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-c' * matrixComplexSumDef_3 τ' / M ^ 2) ^ (n₂ + ℓ) := by
        ring
    _ ≤ (‖κ‖ * ‖h_step_43865‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-K * matrixComplexSumDef_3 τ' / M ^ 2) ^ (n₂ * D) :=
        mul_le_mul_of_nonneg_left aux_sym_4200 (mul_nonneg (pow_nonneg hy _) (pow_nonneg h_step_37854 _))
    _ = A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ((‖κ‖ * ‖h_step_43865‖) ^ (n₂ + ℓ) *
          ((C₁ * Real.exp (-K * matrixComplexSumDef_3 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ)) ^ D := by
        field_simp
        ring
    _ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ‖(algHomComplexAevalDef_3 g M (prodDef_34 ℓ i₀)).1 x‖ ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_54573 h_step_16022 D) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm (fun i : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ} ×
          aux_sym_10374 g M => (algHomComplexAevalDef_3 g M (prodDef_34 ℓ i)).1 x) i₀) D) hC

private theorem mem_of_mvpoly_ideal_lem_14 {R ι : Type*} [CommRing R] [Algebra ℚ R] (I : Ideal R) (F : ι → R)
    (hF : ∀ i, F i ∈ I) {P : R} {m T : ℕ} (hT : 0 < T) (Q : ℕ → MvPolynomial ι ℚ)
    (hQ : ∀ j, (Q j).IsHomogeneous (j * T))
    (heq : P ^ m + ∑ j ∈ Finset.range m, aeval F (Q (m - j)) * P ^ j = 0) : P ^ m ∈ I := by
  have h_step_38780 : ∀ n, 0 < n → aeval F (Q n) ∈ I := fun n hn => by
    have hmem : Q n ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial ι ℚ)) := by
      rw [mem_ideal_span_X_image]
      intro mm hmm
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      have h0 : mm = 0 := Finsupp.ext fun i => aux_sym_8036 i (Set.mem_univ i)
      have h1 := hQ n (mem_support_iff.mp hmm)
      rw [h0, map_zero] at h1
      exact Nat.mul_ne_zero hn.ne' hT.ne' h1.symm
    have h := Ideal.mem_map_of_mem (aeval F) hmem
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at h
    refine Ideal.span_le.2 ?_ (by simpa only [aeval_X] using h)
    rintro _ ⟨i, rfl⟩
    exact hF i
  rw [eq_neg_of_add_eq_zero_left heq]
  exact I.neg_mem (I.sum_mem fun j hj => I.mul_mem_right _ (h_step_38780 _ (by simp at hj; omega)))

theorem ideal_prod_eq_zero_lem {g' M : ℕ} {c : ℝ} (hg : 1 ≤ g')
    (hL : AuxNs805 (g' + 1) c M) (hF : ∀ g'' ≤ g' + 1, auxDef_1692 g'' M) :
    ∀ r : auxDef_4282 (g' + 1) M → Fin (g' + 1) → auxDef_11693 (g' + 1) M,
      (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (optionDef_9 (g' + 1) M) d) →
      (∀ s j, algHomComplexAevalDef_2 M j (algHomAevalDef_9 s (r s j)) = 0) →
      (⟨algHomComplexAevalDef_3 (g' + 1) M (∏ s, ∏ j, r s j), aux_mem_lem_257 M _⟩ : aux_sym_7552 (g' + 1) M) ∈
        (Ideal.span (Set.range fun σ : {σ : aux_sym_10374 (g' + 1) 2 → aux_sym_10374 (g' + 1) M //
          auxDef_13019 σ} => prodDef_72 M σ.1)).radical := by
  classical
  have hc := hL.aux_lem_7816
  have hM := hL.aux_sym_233
  have h4 := hL.aux_sym_909
  have hA := hL.aux_lem_2385
  obtain ⟨-, -, -, hBI, -⟩ := hF (g' + 1) le_rfl
  obtain ⟨c', hc', h_step_41736⟩ := norm_exp_eq_zero_lem g' hc
  obtain ⟨K, hK, h_step_37040⟩ := matrix_complex_le_lem_25 (g' + 1) hc
  obtain ⟨C₀, hC₀⟩ := matrix_complex_le_lem_6 (g' + 1) hc
  intro r hhom aux_sym_8921
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have h_step_21241 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  obtain ⟨C₁, hC₁, aux_sym_8976⟩ := h_step_37040 M hM hL.aux_lem_7955 h2
  have h_step_6520 := matrix_complex_le_lem_10 (Nat.le_of_dvd hM h2) hA
  choose d hd using hhom
  have hp : (∏ s, ∏ j, r s j).IsWeightedHomogeneous (optionDef_9 (g' + 1) M) (∑ s, ∑ j, d s j) :=
    IsWeightedHomogeneous.prod _ _ _ fun s _ => IsWeightedHomogeneous.prod _ _ _ fun j _ => hd s j
  set Pm : aux_sym_7552 (g' + 1) M := ⟨algHomComplexAevalDef_3 (g' + 1) M (∏ s, ∏ j, r s j), aux_mem_lem_257 M _⟩
    with h_step_1237
  rcases Nat.eq_zero_or_pos (∑ s, ∑ j, d s j) with hD0 | h_step_19598
  ·
    obtain ⟨s₀⟩ : Nonempty (auxDef_4282 (g' + 1) M) := ⟨(1, fun _ => ⟨0, Nat.pos_of_ne_zero h_step_21241⟩)⟩
    have aux_sym_6653 : d s₀ 0 = 0 :=
      Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 hD0) s₀ (Finset.mem_univ _)) 0 (Finset.mem_univ _)
    have hr0 := hd s₀ 0
    rw [aux_sym_6653] at hr0
    have h0 : algHomComplexAevalDef_3 (g' + 1) M (r s₀ 0) = 0 := aux_eq_zero_lem_1585 s₀ 0 hr0 (aux_sym_8921 s₀ 0)
    have hP0 : Pm = 0 := by
      refine Subtype.ext ?_
      show algHomComplexAevalDef_3 (g' + 1) M (∏ s, ∏ j, r s j) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    rw [hP0]
    exact Ideal.zero_mem _
  generalize hD : ∑ s, ∑ j, d s j = D at hp h_step_19598
  generalize hn₂ : Fintype.card (aux_sym_10374 (g' + 1) 2) = n₂
  have h_step_30264 : 0 < n₂ := hn₂ ▸ Fintype.card_pos
  choose aux_sym_8737 hCs using fun (s : auxDef_4282 (g' + 1) M) (j : Fin (g' + 1)) =>
    h_step_41736 M hM j _ (d s j) (aux_lem_16275 s (hd s j)) (aux_sym_8921 s j)
  choose B hB0 hB using fun (s s' : auxDef_4282 (g' + 1) M) (j : Fin (g' + 1)) =>
    complex_norm_le_lem_17 (algHomAevalDef_9 s (r s' j)) C₀
  have h_step_37854 : 0 ≤ ∑ s, (∏ j, max (aux_sym_8737 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c' := by
    refine ⟨⌈(D : ℝ) * n₂ * K / c'⌉₊, ?_⟩
    have h := Nat.le_ceil ((D : ℝ) * n₂ * K / c')
    rw [div_le_iff₀ hc'] at h
    have : (0 : ℝ) ≤ n₂ * c' := mul_nonneg (Nat.cast_nonneg _) hc'.le
    push_cast
    nlinarith
  have hbound := norm_le_of_exp_card_lem hM h2 hc hC₁ h_step_37854 (hL.aux_lem_20195 le_rfl) aux_sym_8976 h_step_6520 hn₂ hp
    (fun s τ hτ => norm_exp_le_of_matrix_lem_16 r aux_sym_8737 B hB0 hCs hB (hC₀ M) s hτ) hℓ
  have aux_sym_4336 : ∀ i : {σ : aux_sym_10374 (g' + 1) 2 → aux_sym_10374 (g' + 1) M // auxDef_13019 σ} ×
      aux_sym_10374 (g' + 1) M, AuxNs6355 (n₂ + ℓ) (algHomComplexAevalDef_3 (g' + 1) M (prodDef_34 ℓ i)) := by
    intro i
    rw [← hn₂]
    exact aux_lem_18977 (card_lem_100 ℓ i)
  obtain ⟨m, Q, hQ, heq⟩ := hBI _ (n₂ + ℓ) D (fun i => algHomComplexAevalDef_3 (g' + 1) M (prodDef_34 ℓ i))
    (algHomComplexAevalDef_3 (g' + 1) M (∏ s, ∏ j, r s j) ^ (n₂ + ℓ)) (fun i => ⟨aux_mem_lem_257 M _, aux_sym_4336 i⟩)
    (by omega) (pow_mem (aux_mem_lem_257 M _) _) ((aux_lem_18977 hp).pow' _)
    ⟨_, hbound⟩
  let F' : {σ : aux_sym_10374 (g' + 1) 2 → aux_sym_10374 (g' + 1) M // auxDef_13019 σ} ×
      aux_sym_10374 (g' + 1) M → aux_sym_7552 (g' + 1) M :=
    fun i => ⟨algHomComplexAevalDef_3 (g' + 1) M (prodDef_34 ℓ i), aux_mem_lem_257 M _⟩
  have hF' : ∀ i, F' i = prodDef_72 M i.1.1 *
      ⟨aux_sym_3115 M i.2, aux_sym_4061 M i.2⟩ ^ ℓ := fun i =>
    Subtype.ext (by push_cast; exact aux_eq_lem_13488 ℓ i)
  have hcoe : ∀ q : MvPolynomial ({σ : aux_sym_10374 (g' + 1) 2 → aux_sym_10374 (g' + 1) M //
      auxDef_13019 σ} × aux_sym_10374 (g' + 1) M) ℚ,
      ((aeval F' q : aux_sym_7552 (g' + 1) M) : aux_sym_765 (g' + 1)) =
        aeval (fun i => algHomComplexAevalDef_3 (g' + 1) M (prodDef_34 ℓ i)) q := fun q => by
    change (aux_sym_7552 (g' + 1) M).val (aeval F' q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have heq' : (Pm ^ (n₂ + ℓ)) ^ m + ∑ j ∈ Finset.range m, aeval F' (Q (m - j)) * (Pm ^ (n₂ + ℓ)) ^ j = 0 := by
    apply Subtype.val_injective
    push_cast [hcoe]
    exact heq
  refine ⟨(n₂ + ℓ) * m, ?_⟩
  rw [pow_mul]
  refine mem_of_mvpoly_ideal_lem_14 _ F' (fun i => ?_) h_step_19598 Q hQ heq'
  rw [hF' i]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.1, rfl⟩)

theorem ideal_prod_eq_zero_lem_2 (hr : auxDef_358) (hf : auxDef_8410) (g' : ℕ) (hg : 1 ≤ g') :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
      ∀ r : auxDef_4282 (g' + 1) M → Fin (g' + 1) → auxDef_11693 (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (optionDef_9 (g' + 1) M) d) →
        (∀ s j, algHomComplexAevalDef_2 M j (algHomAevalDef_9 s (r s j)) = 0) →
        (⟨algHomComplexAevalDef_3 (g' + 1) M (∏ s, ∏ j, r s j), aux_mem_lem_257 M _⟩ : aux_sym_7552 (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : aux_sym_10374 (g' + 1) 2 → aux_sym_10374 (g' + 1) M //
            auxDef_13019 σ} => prodDef_72 M σ.1)).radical := by
  classical
  obtain ⟨c, M₀, hL⟩ := aux_le_lem_2818 hr (g' + 1)
  choose Mf hMf using hf
  refine ⟨M₀ + ∑ i ∈ Finset.range (g' + 2), Mf i, fun M hM h_step_7816 h4 => ?_⟩
  refine ideal_prod_eq_zero_lem hg (hL M (by omega) hM h4) fun g'' h_step_55590 => ?_
  have h := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega : g'' < g' + 2))
  exact hMf g'' M hM (by omega) h4

end aux_sym_5167.aux_sym_6953
