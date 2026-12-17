module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal19
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def auxDef_13019 {M : ℕ} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def prodDef_72 (M : ℕ) (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) : aux_sym_7552 g M :=
  ∏ s, ⟨aux_sym_3115 M (σ s), aux_sym_4061 M (σ s)⟩

private theorem aux_iff_lem_1360 {M : ℕ} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) :
    auxDef_13019 σ ↔ ∀ s, auxDef_12536 (σ s) = s := by
  simp [auxDef_13019, auxDef_12536, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]

theorem AuxStruct158.aux_iff_lem_1922 {M : ℕ} (h2 : 2 ∣ M) (Γ : AuxStruct158 g M) :
    ∃ e : Equiv.Perm (aux_sym_10374 g 2), ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M,
      (auxDef_13019 σ ↔ auxDef_13019 (Γ.perm ∘ σ ∘ e)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, fun σ => ⟨fun _ s j => ((σ s).1 j).elim0, fun _ s j => ((σ s).1 j).elim0⟩⟩
  have h_step_50112 : 2 ≤ M := Nat.le_of_dvd hM h2
  set p : aux_sym_10374 g 2 → aux_sym_10374 g 2 := fun t => auxDef_12536 (Γ.perm (auxDef_2739 h_step_50112 t)) with hp
  have hcomm : ∀ a, auxDef_12536 (Γ.perm a) = p (auxDef_12536 a) := fun a => by
    have h : auxDef_4810 a (auxDef_2739 h_step_50112 (auxDef_12536 a)) :=
      (aux_iff_lem_1792 _ _).2 (aux_eq_lem_15508 h_step_50112 _).symm
    exact (aux_iff_lem_1792 _ _).1 (Γ.fld_1841 _ _ h)
  have hsurj : Function.Surjective p := fun t => ⟨auxDef_12536 (Γ.perm.symm (auxDef_2739 h_step_50112 t)), by
    rw [← hcomm, Equiv.apply_symm_apply, aux_eq_lem_15508]⟩
  have hinj : Function.Injective p := Finite.injective_iff_surjective.2 hsurj
  refine ⟨(Equiv.ofBijective p ⟨hinj, hsurj⟩).symm, fun σ => ?_⟩
  have hpe : ∀ s, p ((Equiv.ofBijective p ⟨hinj, hsurj⟩).symm s) = s :=
    (Equiv.ofBijective p ⟨hinj, hsurj⟩).apply_symm_apply
  simp only [aux_iff_lem_1360, Function.comp_apply, hcomm]
  constructor
  · intro h s
    rw [h, hpe]
  · intro h s
    obtain ⟨t, rfl⟩ := (Equiv.ofBijective p ⟨hinj, hsurj⟩).symm.surjective s
    exact hinj ((h t).trans (hpe t).symm)
theorem matrix_complex_le_lem_17 (g : ℕ) {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {c : ℝ}
    (hc : 0 < c) : ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
      ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, auxDef_13019 σ →
        ‖matrixComplexProdDef_3 M τ σ‖ ≤ C * Real.exp (-c' * matrixComplexSumDef_3 τ) := by
  obtain ⟨C₀, hC₀⟩ := matrix_complex_le_lem_6 g hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := max C₀ 1
  set B : aux_sym_10374 g M → ℝ := fun x => ∑' n : Fin g → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + ((x.1 j : ℕ) : ℝ) / M) ^ 2) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨(∑ x, B x) * K ^ Fintype.card (aux_sym_10374 g 2), Real.pi * c * (1 / M) ^ 2 / 2, by positivity,
    fun τ hτ σ hσ => ?_⟩
  set s₀ : aux_sym_10374 g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖matrixComplexDef_138 M τ (σ s₀)‖ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * matrixComplexSumDef_3 τ) * ∑ x, B x := by
    have hθ : matrixComplexDef_138 M τ (σ s₀) = matrixComplexMultisetDef_5 0 τ (fun j => (((σ s₀).1 j : ℕ) : ℝ) / M)
        fun j => ((((((σ s₀).2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
      rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196, matrixComplexMultisetDef_6]
      congr 1
      funext j
      simp
    rw [hθ]
    refine (complex_norm_le_of_matrix_lem_5 hc (by positivity) hτ _ _ fun j n =>
      aux_le_lem_793 hM h2 (hσ s₀ j).1 n).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun x _ => hB0 x) (Finset.mem_univ (σ s₀)))
      (Real.exp_pos _).le
  have h₁ : ∀ s, ‖matrixComplexDef_138 M τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (matrixComplexDef_138 M τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have h_step_12352 : ∏ s ∈ Finset.univ.erase s₀, ‖matrixComplexDef_138 M τ (σ s)‖ ≤
      K ^ Fintype.card (aux_sym_10374 g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (aux_sym_10374 g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [matrixComplexProdDef_3, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * matrixComplexSumDef_3 τ) * (∑ x, B x) *
        K ^ Fintype.card (aux_sym_10374 g 2) :=
        mul_le_mul h₀ h_step_12352 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

def matrixIdealComplexDef (g M : ℕ) : Prop :=
  (∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, auxDef_13019 σ →
    prodDef_72 M σ ∈ (Ideal.span (Set.range fun f : Frame g M =>
      (⟨auxDef_10476 M f, aux_mem_lem_1733 M f⟩ : aux_sym_7552 g M))).radical ∧
    prodDef_72 M σ ∈ (Ideal.span (Set.range fun E : Fin g → aux_sym_10374 g M =>
      (⟨matrixDetDef_33 M E, aux_mem_lem_2077 M E⟩ : aux_sym_7552 g M))).radical) ∧
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∃ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, auxDef_13019 σ ∧ matrixComplexProdDef_3 M τ σ ≠ 0

private theorem aux_eq_lem_11170 (M : ℕ) (σ : aux_sym_10374 g 2 → aux_sym_10374 g M)
    (x : aux_sym_1936 g) :
    (prodDef_72 M σ).1.1 x = x.1 none ^ 4 ^ g * matrixComplexProdDef_3 M (matrixDef_67 x.1) σ := by
  have h : (prodDef_72 M σ).1 = ∏ s, aux_sym_3115 M (σ s) := by
    simp [prodDef_72]
  change AuxNs6910.aux_sym_42 x (prodDef_72 M σ).1 = _
  rw [h, map_prod]
  change ∏ s, (aux_sym_3115 M (σ s)).1 x = _
  simp only [aux_eq_lem_710, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    card_eq_lem_184, matrixComplexProdDef_3]

private theorem ideal_mem_of_matrix_complex_lem_2 {M : ℕ} (hB : mvpolyNormFinsetDef g M) {ι : Type}
    [Fintype ι] {N : ℕ} (hN : 0 < N) (G : ι → aux_sym_765 g) (hG : ∀ i, G i ∈ aux_sym_7552 g M)
    (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hGf : ∀ i (x : aux_sym_1936 g), (G i).1 x = x.1 none ^ (N * 4 ^ g) * f (matrixDef_67 x.1) i)
    (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ‖matrixComplexProdDef_3 M τ σ‖ ^ N ≤ C * ‖f τ‖) :
    prodDef_72 M σ ∈ (Ideal.span (Set.range fun i => (⟨G i, hG i⟩ : aux_sym_7552 g M))).radical := by
  have hχ : ∀ x : aux_sym_1936 g, ((prodDef_72 M σ).1 ^ N).1 x =
      x.1 none ^ (N * 4 ^ g * 1) * matrixComplexProdDef_3 M (matrixDef_67 x.1) σ ^ N := fun x => by
    change AuxNs6910.aux_sym_42 x ((prodDef_72 M σ).1 ^ N) = _
    rw [map_pow]
    change ((prodDef_72 M σ).1.1 x) ^ N = _
    rw [aux_eq_lem_11170, mul_pow, ← pow_mul, mul_one, mul_comm (4 ^ g) N]
  have hbound : ∀ x : aux_sym_1936 g, ‖((prodDef_72 M σ).1 ^ N).1 x‖ ≤
      C * ‖fun i => (G i).1 x‖ ^ 1 := fun x => by
    have aux_sym_6589 : (fun i => (G i).1 x) = x.1 none ^ (N * 4 ^ g) • f (matrixDef_67 x.1) :=
      funext fun i => by rw [hGf, Pi.smul_apply, smul_eq_mul]
    rw [hχ, aux_sym_6589, pow_one]
    simp only [norm_smul, norm_mul, norm_pow, mul_one]
    calc ‖x.1 none‖ ^ (N * 4 ^ g) * ‖matrixComplexProdDef_3 M (matrixDef_67 x.1) σ‖ ^ N
        ≤ ‖x.1 none‖ ^ (N * 4 ^ g) * (C * ‖f (matrixDef_67 x.1)‖) :=
          mul_le_mul_of_nonneg_left (hC _ x.2) (by positivity)
      _ = C * (‖x.1 none‖ ^ (N * 4 ^ g) * ‖f (matrixDef_67 x.1)‖) := by ring
  obtain ⟨m, Q, hQ, heq⟩ := hB ι (N * 4 ^ g) 1 G ((prodDef_72 M σ).1 ^ N)
    (fun i => ⟨hG i, fun τ => f τ i, hGf i⟩) (by positivity)
    ((aux_sym_7552 g M).pow_mem (prodDef_72 M σ).2 N)
    ⟨fun τ => matrixComplexProdDef_3 M τ σ ^ N, hχ⟩ ⟨C, hbound⟩
  set G' : ι → aux_sym_7552 g M := fun i => ⟨G i, hG i⟩ with hG'
  have aux_sym_1515 : ∀ R : MvPolynomial ι ℚ, (aux_sym_7552 g M).val (MvPolynomial.aeval G' R) =
      MvPolynomial.aeval G R := fun R =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (f := G') (aux_sym_7552 g M).val) R
  have heq' : (prodDef_72 M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval G' (Q (m - j)) * (prodDef_72 M σ ^ N) ^ j = 0 := by
    have hc : ∀ R : MvPolynomial ι ℚ, ((MvPolynomial.aeval G' R : aux_sym_7552 g M) : aux_sym_765 g) =
        MvPolynomial.aeval G R := aux_sym_1515
    have key : (((prodDef_72 M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
        MvPolynomial.aeval G' (Q (m - j)) * (prodDef_72 M σ ^ N) ^ j : aux_sym_7552 g M) : aux_sym_765 g) =
          ((0 : aux_sym_7552 g M) : aux_sym_765 g) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, hc]
      exact heq
    exact Subtype.val_injective key
  have hmem : ∀ j ∈ Finset.range m, MvPolynomial.aeval G' (Q (m - j)) * (prodDef_72 M σ ^ N) ^ j ∈
      Ideal.span (Set.range G') := fun j hj =>
    Ideal.mul_mem_right _ _ (mvpoly_ideal_mem_lem_12 G' (hQ (m - j))
      (by have := Finset.mem_range.1 hj; rw [mul_one]; omega))
  refine ⟨N * m, ?_⟩
  rw [pow_mul, eq_neg_of_add_eq_zero_left heq']
  exact neg_mem (Ideal.sum_mem _ hmem)

private theorem ideal_mem_of_matrix_complex_lem {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hB : mvpolyNormFinsetDef g M)
    {c : ℝ} (hc : 0 < c) (h_step_23599 : AuxNs4809 g M c) {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k)
    (F : ι → aux_sym_765 g) (hF : ∀ i, F i ∈ aux_sym_7552 g M) (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hFf : ∀ i (x : aux_sym_1936 g), (F i).1 x = x.1 none ^ k * f (matrixDef_67 x.1) i)
    (hf : ∀ (Γ : AuxStruct158 g M) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∀ i', ∃ i,
      ‖f τ i‖ = ‖Γ.factor τ‖ ^ k * ‖f (Γ.act τ) i'‖)
    {C₃ K : ℝ} (h_step_28926 : 0 < C₃)
    (aux_sym_8976 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → C₃ * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ≤ ‖f τ‖)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → 1 / 2 ≤ ‖matrixComplexDef_138 M τ‖)
    {σ : aux_sym_10374 g 2 → aux_sym_10374 g M} (hσ : auxDef_13019 σ) :
    prodDef_72 M σ ∈ (Ideal.span (Set.range fun i => (⟨F i, hF i⟩ : aux_sym_7552 g M))).radical := by
  have : Nonempty (aux_sym_10374 g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  obtain ⟨C₁, c', hc', hχ₁⟩ := matrix_complex_le_lem_17 g hM h2 hc
  obtain ⟨D, hD0, hχ⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M,
      auxDef_13019 σ → ‖matrixComplexProdDef_3 M τ σ‖ ≤ D * Real.exp (-c' * matrixComplexSumDef_3 τ) :=
    ⟨max C₁ 0, le_max_right _ _, fun τ hτ σ hσ =>
      (hχ₁ τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  obtain ⟨N, h_step_47642, h_step_16341⟩ : ∃ N : ℕ, k ≤ N * 4 ^ g ∧ K / M ^ 2 ≤ N * c' := by
    refine ⟨k + ⌈K / M ^ 2 / c'⌉₊, (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    have h1 := Nat.le_ceil (K / M ^ 2 / c')
    rw [div_le_iff₀ hc'] at h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hc'.le]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at h_step_47642
      omega
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, k + r = N * 4 ^ g := ⟨N * 4 ^ g - k, by omega⟩
  let G : ι × aux_sym_10374 g M → aux_sym_765 g := fun p => F p.1 * aux_sym_3115 M p.2 ^ r
  have hG : ∀ p, G p ∈ aux_sym_7552 g M := fun p =>
    (aux_sym_7552 g M).mul_mem (hF p.1) ((aux_sym_7552 g M).pow_mem (aux_sym_4061 M p.2) r)
  let aux_sym_4045 : Matrix (Fin g) (Fin g) ℂ → ι × aux_sym_10374 g M → ℂ := fun τ p =>
    f τ p.1 * matrixComplexDef_138 M τ p.2 ^ r
  have hGf : ∀ p (x : aux_sym_1936 g), (G p).1 x = x.1 none ^ (N * 4 ^ g) * aux_sym_4045 (matrixDef_67 x.1) p := by
    intro p x
    change AuxNs6910.aux_sym_42 x (F p.1 * aux_sym_3115 M p.2 ^ r) = _
    rw [map_mul, map_pow]
    change (F p.1).1 x * ((aux_sym_3115 M p.2).1 x) ^ r = _
    rw [hFf, aux_eq_lem_710, ← hr]
    ring
  have hbound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ‖matrixComplexProdDef_3 M τ σ‖ ^ N ≤ D ^ N / C₃ * 2 ^ r * ‖aux_sym_4045 τ‖ := by
    intro τ hτ
    obtain ⟨Γ, hΓ⟩ := h_step_23599 τ hτ
    obtain ⟨e, he⟩ := Γ.aux_iff_lem_1922 h2
    have hμ : 0 < ‖Γ.factor τ‖ := norm_pos_iff.2 (Γ.aux_sym_4023 τ hτ)
    have h_step_51760 : ∀ a, ‖matrixComplexDef_138 M τ a‖ = ‖Γ.factor τ‖ * ‖matrixComplexDef_138 M (Γ.act τ) (Γ.perm a)‖ := fun a => by
      rw [Γ.aux_sym_3965 τ hτ a, norm_mul, norm_mul, norm_pow, norm_eq_lem_33, one_pow, one_mul]
    have h_step_43629 := norm_eq_of_matrix_complex_lem_5 Γ.perm e.symm h_step_51760 σ
    rw [Equiv.symm_symm] at h_step_43629
    have hσ' : auxDef_13019 fun s => Γ.perm (σ (e s)) := (he σ).1 hσ
    have ht : 0 ≤ matrixComplexSumDef_3 (Γ.act τ) := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
    have h1 : ‖matrixComplexProdDef_3 M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N ≤
        D ^ N * Real.exp (-K * matrixComplexSumDef_3 (Γ.act τ) / M ^ 2) := by
      calc _ ≤ (D * Real.exp (-c' * matrixComplexSumDef_3 (Γ.act τ))) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (hχ _ hΓ _ hσ') N
        _ = D ^ N * Real.exp (-c' * matrixComplexSumDef_3 (Γ.act τ)) ^ N := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : -K * matrixComplexSumDef_3 (Γ.act τ) / M ^ 2 = -(K / M ^ 2) * matrixComplexSumDef_3 (Γ.act τ) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right h_step_16341 ht]
    have h2' : C₃ * Real.exp (-K * matrixComplexSumDef_3 (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ := aux_sym_8976 _ hΓ
    have h3 : 1 ≤ (2 * ‖matrixComplexDef_138 M (Γ.act τ)‖) ^ r := one_le_pow₀ (by linarith [hθ _ hΓ])
    obtain ⟨i', hi'⟩ := norm_le_of_complex_lem_9 (f (Γ.act τ))
    obtain ⟨a', ha'⟩ := norm_le_of_complex_lem_9 (matrixComplexDef_138 M (Γ.act τ))
    obtain ⟨i, hi⟩ := hf Γ τ hτ i'
    have hg : ‖aux_sym_4045 τ (i, Γ.perm.symm a')‖ ≤ ‖aux_sym_4045 τ‖ := norm_le_pi_norm _ _
    have h_step_31969 : ‖aux_sym_4045 τ (i, Γ.perm.symm a')‖ = ‖Γ.factor τ‖ ^ (N * 4 ^ g) *
        (‖f (Γ.act τ) i'‖ * ‖matrixComplexDef_138 M (Γ.act τ) a'‖ ^ r) := by
      change ‖f τ i * matrixComplexDef_138 M τ (Γ.perm.symm a') ^ r‖ = _
      rw [norm_mul, norm_pow, hi, h_step_51760, Equiv.apply_symm_apply, ← hr]
      ring
    have hE : Real.exp (-K * matrixComplexSumDef_3 (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ / C₃ := by
      rw [le_div_iff₀ h_step_28926]
      linarith
    rw [h_step_43629, mul_pow, ← pow_mul]
    calc ‖Γ.factor τ‖ ^ (4 ^ g * N) * ‖matrixComplexProdDef_3 M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N
        ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * Real.exp (-K * matrixComplexSumDef_3 (Γ.act τ) / M ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hD0 _)) (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) *
            (2 * ‖matrixComplexDef_138 M (Γ.act τ)‖) ^ r :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hD0 _) (div_nonneg (norm_nonneg _) h_step_28926.le))) h3
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ) i'‖ / C₃)) *
            (2 * ‖matrixComplexDef_138 M (Γ.act τ) a'‖) ^ r := by
          gcongr
      _ = D ^ N / C₃ * 2 ^ r * (‖Γ.factor τ‖ ^ (N * 4 ^ g) *
            (‖f (Γ.act τ) i'‖ * ‖matrixComplexDef_138 M (Γ.act τ) a'‖ ^ r)) := by
          rw [mul_comm (4 ^ g) N]
          ring
      _ ≤ D ^ N / C₃ * 2 ^ r * ‖aux_sym_4045 τ‖ := by
          rw [← h_step_31969]
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg (div_nonneg (pow_nonneg hD0 _) h_step_28926.le) (by positivity))
  refine Ideal.radical_mono ?_ (ideal_mem_of_matrix_complex_lem_2 hB hN G hG aux_sym_4045 hGf σ hbound)
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  have hp : (⟨G p, hG p⟩ : aux_sym_7552 g M) =
      ⟨F p.1, hF p.1⟩ * ⟨aux_sym_3115 M p.2, aux_sym_4061 M p.2⟩ ^ r :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow])
  exact Set.mem_of_eq_of_mem hp (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩))

theorem aux_lem_16847 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M)
    (hF : ∀ g' ≤ g, auxDef_1692 g' M) : matrixIdealComplexDef g M := by
  have hc := hL.aux_lem_7816
  have hM := hL.aux_sym_233
  have h4 := hL.aux_sym_909
  have hA := hL.aux_lem_2385
  have h_step_41480 : AuxNs4809 g M c := hL.aux_lem_20195 le_rfl
  obtain ⟨K₁, -, hW⟩ := matrix_complex_le_lem_22 g hc
  obtain ⟨K₂, -, hD⟩ := matrix_complex_le_lem_21 g hc
  obtain ⟨K₃, -, hP⟩ := matrix_complex_le_lem_25 g hc
  have h_step_35176 : AuxNs1631 g c (1 / 2) M :=
    (hA g le_rfl).1.mono (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast aux_le_lem_9677 g))
  have h2 : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have h_step_50112 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hB := (hF g le_rfl).2.2.2.1
  have : Nonempty (aux_sym_10374 g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → 1 / 2 ≤ ‖matrixComplexDef_138 M τ‖ := fun τ hτ => by
    obtain ⟨l, aux_sym_2961, hl⟩ := matrix_complex_le_lem_13 (g := g) hM 0
    have h := h_step_35176 τ hτ 0 (fun j => by simp) 0 (by simp)
    rw [hl 0 τ hτ.1 0] at h
    have ht : aux_sym_8395 τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by simp [aux_sym_8395]
    have hw : auxDef_3497 (0 : Multiset (Fin g)) (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
      simp [auxDef_3497]
    rw [ht, hw, norm_one] at h
    simp only [mul_one] at h
    have h_step_21305 : ∀ a, matrixComplexMultisetDef_6 0 M τ 0 a = matrixComplexDef_138 M τ a := fun a => by
      rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196]
    simp only [h_step_21305] at h
    have hS : ‖∑ a, l a * matrixComplexDef_138 M τ a‖ ≤ ‖matrixComplexDef_138 M τ‖ :=
      calc ‖∑ a, l a * matrixComplexDef_138 M τ a‖ ≤ ∑ a, ‖l a * matrixComplexDef_138 M τ a‖ := norm_sum_le _ _
        _ ≤ ∑ a, ‖l a‖ * ‖matrixComplexDef_138 M τ‖ := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
        _ = (∑ a, ‖l a‖) * ‖matrixComplexDef_138 M τ‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖matrixComplexDef_138 M τ‖ := mul_le_mul_of_nonneg_right aux_sym_2961 (norm_nonneg _)
        _ = ‖matrixComplexDef_138 M τ‖ := one_mul _
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * matrixComplexDef_138 M τ a)
    rw [norm_sub_rev, norm_one] at h1
    linarith
  obtain ⟨C₃, h_step_28926, h_step_44292⟩ := hW M hM hA
  obtain ⟨C₄, h_step_30400, h_step_12838⟩ := hD M hM hA
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · exact ideal_mem_of_matrix_complex_lem hM h2 hB hc (h_step_41480) (k := auxDef_4242 g)
      (by unfold auxDef_4242; positivity) (auxDef_10476 M) (aux_mem_lem_1733 M) (auxDef_8630 M)
      (aux_eq_lem_10688 M) (fun Γ τ hτ f' => ⟨Γ.perm.symm ∘ f', by
        rw [Γ.aux_eq_lem_4962 hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_eq_lem_33, one_pow, one_mul,
          show Γ.perm ∘ (Γ.perm.symm ∘ f') = f' from funext fun x => Γ.perm.apply_symm_apply (f' x)]⟩)
      h_step_28926 h_step_44292 hθ hσ
  · exact ideal_mem_of_matrix_complex_lem hM h2 hB hc (h_step_41480) (k := g + 2) (by omega) (matrixDetDef_33 M)
      (aux_mem_lem_2077 M) (matrixDetComplexDef_47 M) (aux_eq_lem_9482 M) (fun Γ τ hτ E => ⟨Γ.perm.symm ∘ E, by
        rw [Γ.aux_sym_10466 τ hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_eq_lem_33, one_pow,
          one_mul, show Γ.perm ∘ (Γ.perm.symm ∘ E) = E from funext fun x => Γ.perm.apply_symm_apply (E x)]⟩)
      h_step_30400 h_step_12838 hθ hσ
  · obtain ⟨Γ, hΓ⟩ := h_step_41480 τ hτ
    obtain ⟨e, he⟩ := Γ.aux_iff_lem_1922 h2
    obtain ⟨C₅, h_step_22597, h_step_25930⟩ := hP M hM hL.aux_lem_7955 h2
    choose σ' h_step_24565 h_step_31094 using fun t : aux_sym_10374 g 2 => h_step_25930 (Γ.act τ) hΓ (auxDef_2739 h_step_50112 t)
    have hσ' : auxDef_13019 σ' := (aux_iff_lem_1360 σ').2 fun t =>
      ((aux_iff_lem_1792 _ _).1 (h_step_24565 t)).trans (aux_eq_lem_15508 h_step_50112 t)
    refine ⟨fun s => Γ.perm.symm (σ' (e.symm s)), (he _).2 ?_, ?_⟩
    · have hcomp : (Γ.perm ∘ (fun s => Γ.perm.symm (σ' (e.symm s))) ∘ e) = σ' := funext fun s => by simp
      rw [hcomp]
      exact hσ'
    · rw [matrixComplexProdDef_3, Finset.prod_ne_zero_iff]
      intro s _
      rw [Γ.aux_sym_3965 τ hτ, Equiv.apply_symm_apply]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (Γ.aux_sym_4023 τ hτ)) fun h0 => ?_
      · have h1 := norm_eq_lem_33 M
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · have h1 := h_step_31094 (e.symm s)
        rw [h0, norm_zero] at h1
        exact absurd h1 (not_le.2 (mul_pos h_step_22597 (Real.exp_pos _)))

theorem aux_le_lem_4360 (hr : auxDef_358) (hf : auxDef_8410) (g : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → matrixIdealComplexDef g M := by
  obtain ⟨c, M₀, hL⟩ := aux_le_lem_2818 hr g
  choose M₁ hM₁ using hf
  refine ⟨M₀ + ∑ g' ∈ Finset.range (g + 1), M₁ g', fun M hM h_step_24407 h4 => ?_⟩
  refine aux_lem_16847 (hL M (by omega) hM h4) fun g' hg' => ?_
  have hle : M₁ g' ≤ ∑ g' ∈ Finset.range (g + 1), M₁ g' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))
  exact hM₁ g' M hM (by omega) h4

end aux_sym_5167.aux_sym_6953
