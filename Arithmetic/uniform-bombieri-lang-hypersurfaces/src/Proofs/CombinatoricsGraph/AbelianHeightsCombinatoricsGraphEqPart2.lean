module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLe
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def IsCombinatoricsGraphEqPred32 {M : ℕ} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def IsProdIffPred4 (M : ℕ) (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) : IsAbsMemPred30 g M :=
  ∏ s, ⟨matrixSumMatrixDef_10 M (σ s), matrix_linear_mem_lem_1004 M (σ s)⟩

private theorem combinatorics_graph_iff_lem_298 {M : ℕ} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) :
    IsCombinatoricsGraphEqPred32 σ ↔ ∀ s, IsPolynomialRingsLePred184 (σ s) = s := by
  simp [IsCombinatoricsGraphEqPred32, IsPolynomialRingsLePred184, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]

theorem MatrixLinearNs1210.combinatorics_graph_iff_lem_466 {M : ℕ} (h2 : 2 ∣ M) (Γ : MatrixLinearNs1210 g M) :
    ∃ e : Equiv.Perm (CoreArithmeticNs3768 g 2), ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M,
      (IsCombinatoricsGraphEqPred32 σ ↔ IsCombinatoricsGraphEqPred32 (Γ.perm ∘ σ ∘ e)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, fun σ => ⟨fun _ s j => ((σ s).1 j).elim0, fun _ s j => ((σ s).1 j).elim0⟩⟩
  have h_ne_hyp_404 : 2 ≤ M := Nat.le_of_dvd hM h2
  set p : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g 2 := fun t => IsPolynomialRingsLePred184 (Γ.perm (IsPolynomialRingsLePred36 h_ne_hyp_404 t)) with hp
  have hcomm : ∀ a, IsPolynomialRingsLePred184 (Γ.perm a) = p (IsPolynomialRingsLePred184 a) := fun a => by
    have h : IsMatrixLinearEqPred618 a (IsPolynomialRingsLePred36 h_ne_hyp_404 (IsPolynomialRingsLePred184 a)) :=
      (polynomial_rings_iff_lem_488 _ _).2 (polynomial_rings_eq_lem_6928 h_ne_hyp_404 _).symm
    exact (polynomial_rings_iff_lem_488 _ _).1 (Γ.prop_fld_1462 _ _ h)
  have hsurj : Function.Surjective p := fun t => ⟨IsPolynomialRingsLePred184 (Γ.perm.symm (IsPolynomialRingsLePred36 h_ne_hyp_404 t)), by
    rw [← hcomm, Equiv.apply_symm_apply, polynomial_rings_eq_lem_6928]⟩
  have hinj : Function.Injective p := Finite.injective_iff_surjective.2 hsurj
  refine ⟨(Equiv.ofBijective p ⟨hinj, hsurj⟩).symm, fun σ => ?_⟩
  have hpe : ∀ s, p ((Equiv.ofBijective p ⟨hinj, hsurj⟩).symm s) = s :=
    (Equiv.ofBijective p ⟨hinj, hsurj⟩).apply_symm_apply
  simp only [combinatorics_graph_iff_lem_298, Function.comp_apply, hcomm]
  constructor
  · intro h s
    rw [h, hpe]
  · intro h s
    obtain ⟨t, rfl⟩ := (Equiv.ofBijective p ⟨hinj, hsurj⟩).symm.surjective s
    exact hinj ((h t).trans (hpe t).symm)
theorem exp_norm_le_of_matrix_lem_10 (g : ℕ) {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {c : ℝ}
    (hc : 0 < c) : ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
      ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, IsCombinatoricsGraphEqPred32 σ →
        ‖prodMatrixDef_2 M τ σ‖ ≤ C * Real.exp (-c' * matrixSumMatrixDef_2 τ) := by
  obtain ⟨C₀, hC₀⟩ := matrix_norm_le_lem_6 g hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := max C₀ 1
  set B : CoreArithmeticNs3768 g M → ℝ := fun x => ∑' n : Fin g → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + ((x.1 j : ℕ) : ℝ) / M) ^ 2) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨(∑ x, B x) * K ^ Fintype.card (CoreArithmeticNs3768 g 2), Real.pi * c * (1 / M) ^ 2 / 2, by positivity,
    fun τ hτ σ hσ => ?_⟩
  set s₀ : CoreArithmeticNs3768 g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖matrixDef_668 M τ (σ s₀)‖ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * matrixSumMatrixDef_2 τ) * ∑ x, B x := by
    have hθ : matrixDef_668 M τ (σ s₀) = matrixSumMatrixDef_30 0 τ (fun j => (((σ s₀).1 j : ℕ) : ℝ) / M)
        fun j => ((((((σ s₀).2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
      rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, matrixDef_900]
      congr 1
      funext j
      simp
    rw [hθ]
    refine (exp_sum_prop_of_matrix_lem_2 hc (by positivity) hτ _ _ fun j n =>
      abs_le_lem_198 hM h2 (hσ s₀ j).1 n).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun x _ => hB0 x) (Finset.mem_univ (σ s₀)))
      (Real.exp_pos _).le
  have h₁ : ∀ s, ‖matrixDef_668 M τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (matrixDef_668 M τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have h_prod_mem_hyp_4 : ∏ s ∈ Finset.univ.erase s₀, ‖matrixDef_668 M τ (σ s)‖ ≤
      K ^ Fintype.card (CoreArithmeticNs3768 g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (CoreArithmeticNs3768 g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [prodMatrixDef_2, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * matrixSumMatrixDef_2 τ) * (∑ x, B x) *
        K ^ Fintype.card (CoreArithmeticNs3768 g 2) :=
        mul_le_mul h₀ h_prod_mem_hyp_4 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

def IsIdealMatrixExistsPred (g M : ℕ) : Prop :=
  (∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, IsCombinatoricsGraphEqPred32 σ →
    IsProdIffPred4 M σ ∈ (Ideal.span (Set.range fun f : Frame g M =>
      (⟨combinatoricsGraphDef_520 M f, matrix_linear_mem_lem_1772 M f⟩ : IsAbsMemPred30 g M))).radical ∧
    IsProdIffPred4 M σ ∈ (Ideal.span (Set.range fun E : Fin g → CoreArithmeticNs3768 g M =>
      (⟨matrixDetDef_70 M E, matrix_linear_mem_lem_2110 M E⟩ : IsAbsMemPred30 g M))).radical) ∧
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, IsCombinatoricsGraphEqPred32 σ ∧ prodMatrixDef_2 M τ σ ≠ 0

private theorem combinatorics_graph_eq_lem_4222 (M : ℕ) (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M)
    (x : absDef_104 g) :
    (IsProdIffPred4 M σ).1.1 x = x.1 none ^ 4 ^ g * prodMatrixDef_2 M (matrixDef_182 x.1) σ := by
  have h : (IsProdIffPred4 M σ).1 = ∏ s, matrixSumMatrixDef_10 M (σ s) := by
    simp [IsProdIffPred4]
  change MatrixLinearNs2920.value_2 x (IsProdIffPred4 M σ).1 = _
  rw [h, map_prod]
  change ∏ s, (matrixSumMatrixDef_10 M (σ s)).1 x = _
  simp only [combinatorics_graph_eq_lem_210, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    matrix_card_norm_exists_lem, prodMatrixDef_2]

private theorem ideal_mem_of_matrix_norm_lem {M : ℕ} (hB : MvpolyPolyNormStruct2 g M) {ι : Type}
    [Fintype ι] {N : ℕ} (hN : 0 < N) (G : ι → combinatoricsGraphDef_64 g) (hG : ∀ i, G i ∈ IsAbsMemPred30 g M)
    (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hGf : ∀ i (x : absDef_104 g), (G i).1 x = x.1 none ^ (N * 4 ^ g) * f (matrixDef_182 x.1) i)
    (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ‖prodMatrixDef_2 M τ σ‖ ^ N ≤ C * ‖f τ‖) :
    IsProdIffPred4 M σ ∈ (Ideal.span (Set.range fun i => (⟨G i, hG i⟩ : IsAbsMemPred30 g M))).radical := by
  have hχ : ∀ x : absDef_104 g, ((IsProdIffPred4 M σ).1 ^ N).1 x =
      x.1 none ^ (N * 4 ^ g * 1) * prodMatrixDef_2 M (matrixDef_182 x.1) σ ^ N := fun x => by
    change MatrixLinearNs2920.value_2 x ((IsProdIffPred4 M σ).1 ^ N) = _
    rw [map_pow]
    change ((IsProdIffPred4 M σ).1.1 x) ^ N = _
    rw [combinatorics_graph_eq_lem_4222, mul_pow, ← pow_mul, mul_one, mul_comm (4 ^ g) N]
  have hbound : ∀ x : absDef_104 g, ‖((IsProdIffPred4 M σ).1 ^ N).1 x‖ ≤
      C * ‖fun i => (G i).1 x‖ ^ 1 := fun x => by
    have core_arithmetic_eq_lem_15176 : (fun i => (G i).1 x) = x.1 none ^ (N * 4 ^ g) • f (matrixDef_182 x.1) :=
      funext fun i => by rw [hGf, Pi.smul_apply, smul_eq_mul]
    rw [hχ, core_arithmetic_eq_lem_15176, pow_one]
    simp only [norm_smul, norm_mul, norm_pow, mul_one]
    calc ‖x.1 none‖ ^ (N * 4 ^ g) * ‖prodMatrixDef_2 M (matrixDef_182 x.1) σ‖ ^ N
        ≤ ‖x.1 none‖ ^ (N * 4 ^ g) * (C * ‖f (matrixDef_182 x.1)‖) :=
          mul_le_mul_of_nonneg_left (hC _ x.2) (by positivity)
      _ = C * (‖x.1 none‖ ^ (N * 4 ^ g) * ‖f (matrixDef_182 x.1)‖) := by ring
  obtain ⟨m, Q, hQ, heq⟩ := hB ι (N * 4 ^ g) 1 G ((IsProdIffPred4 M σ).1 ^ N)
    (fun i => ⟨hG i, fun τ => f τ i, hGf i⟩) (by positivity)
    ((IsAbsMemPred30 g M).pow_mem (IsProdIffPred4 M σ).2 N)
    ⟨fun τ => prodMatrixDef_2 M τ σ ^ N, hχ⟩ ⟨C, hbound⟩
  set G' : ι → IsAbsMemPred30 g M := fun i => ⟨G i, hG i⟩ with hG'
  have zmodDef_48 : ∀ R : MvPolynomial ι ℚ, (IsAbsMemPred30 g M).val (MvPolynomial.aeval G' R) =
      MvPolynomial.aeval G R := fun R =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (f := G') (IsAbsMemPred30 g M).val) R
  have heq' : (IsProdIffPred4 M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval G' (Q (m - j)) * (IsProdIffPred4 M σ ^ N) ^ j = 0 := by
    have hc : ∀ R : MvPolynomial ι ℚ, ((MvPolynomial.aeval G' R : IsAbsMemPred30 g M) : combinatoricsGraphDef_64 g) =
        MvPolynomial.aeval G R := zmodDef_48
    have key : (((IsProdIffPred4 M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
        MvPolynomial.aeval G' (Q (m - j)) * (IsProdIffPred4 M σ ^ N) ^ j : IsAbsMemPred30 g M) : combinatoricsGraphDef_64 g) =
          ((0 : IsAbsMemPred30 g M) : combinatoricsGraphDef_64 g) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, hc]
      exact heq
    exact Subtype.val_injective key
  have hmem : ∀ j ∈ Finset.range m, MvPolynomial.aeval G' (Q (m - j)) * (IsProdIffPred4 M σ ^ N) ^ j ∈
      Ideal.span (Set.range G') := fun j hj =>
    Ideal.mul_mem_right _ _ (mvpoly_poly_ideal_mem_lem_36 G' (hQ (m - j))
      (by have := Finset.mem_range.1 hj; rw [mul_one]; omega))
  refine ⟨N * m, ?_⟩
  rw [pow_mul, eq_neg_of_add_eq_zero_left heq']
  exact neg_mem (Ideal.sum_mem _ hmem)

private theorem combinatorics_graph_prop_of_matrix_norm_lem {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hB : MvpolyPolyNormStruct2 g M)
    {c : ℝ} (hc : 0 < c) (h_step_hyp_26672 : CoreArithmeticNs2814 g M c) {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k)
    (F : ι → combinatoricsGraphDef_64 g) (hF : ∀ i, F i ∈ IsAbsMemPred30 g M) (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hFf : ∀ i (x : absDef_104 g), (F i).1 x = x.1 none ^ k * f (matrixDef_182 x.1) i)
    (hf : ∀ (Γ : MatrixLinearNs1210 g M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ i', ∃ i,
      ‖f τ i‖ = ‖Γ.factor τ‖ ^ k * ‖f (Γ.act τ) i'‖)
    {C₃ K : ℝ} (h_lt_hyp_1176 : 0 < C₃)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → C₃ * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ‖f τ‖)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → 1 / 2 ≤ ‖matrixDef_668 M τ‖)
    {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M} (hσ : IsCombinatoricsGraphEqPred32 σ) :
    IsProdIffPred4 M σ ∈ (Ideal.span (Set.range fun i => (⟨F i, hF i⟩ : IsAbsMemPred30 g M))).radical := by
  have : Nonempty (CoreArithmeticNs3768 g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  obtain ⟨C₁, c', hc', hχ₁⟩ := exp_norm_le_of_matrix_lem_10 g hM h2 hc
  obtain ⟨D, hD0, hχ⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M,
      IsCombinatoricsGraphEqPred32 σ → ‖prodMatrixDef_2 M τ σ‖ ≤ D * Real.exp (-c' * matrixSumMatrixDef_2 τ) :=
    ⟨max C₁ 0, le_max_right _ _, fun τ hτ σ hσ =>
      (hχ₁ τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  obtain ⟨N, h_le_hyp_13218, h_le_hyp_4490⟩ : ∃ N : ℕ, k ≤ N * 4 ^ g ∧ K / M ^ 2 ≤ N * c' := by
    refine ⟨k + ⌈K / M ^ 2 / c'⌉₊, (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    have h1 := Nat.le_ceil (K / M ^ 2 / c')
    rw [div_le_iff₀ hc'] at h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hc'.le]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at h_le_hyp_13218
      omega
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, k + r = N * 4 ^ g := ⟨N * 4 ^ g - k, by omega⟩
  let G : ι × CoreArithmeticNs3768 g M → combinatoricsGraphDef_64 g := fun p => F p.1 * matrixSumMatrixDef_10 M p.2 ^ r
  have hG : ∀ p, G p ∈ IsAbsMemPred30 g M := fun p =>
    (IsAbsMemPred30 g M).mul_mem (hF p.1) ((IsAbsMemPred30 g M).pow_mem (matrix_linear_mem_lem_1004 M p.2) r)
  let convexMeasureDef_320 : Matrix (Fin g) (Fin g) ℂ → ι × CoreArithmeticNs3768 g M → ℂ := fun τ p =>
    f τ p.1 * matrixDef_668 M τ p.2 ^ r
  have hGf : ∀ p (x : absDef_104 g), (G p).1 x = x.1 none ^ (N * 4 ^ g) * convexMeasureDef_320 (matrixDef_182 x.1) p := by
    intro p x
    change MatrixLinearNs2920.value_2 x (F p.1 * matrixSumMatrixDef_10 M p.2 ^ r) = _
    rw [map_mul, map_pow]
    change (F p.1).1 x * ((matrixSumMatrixDef_10 M p.2).1 x) ^ r = _
    rw [hFf, combinatorics_graph_eq_lem_210, ← hr]
    ring
  have hbound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ‖prodMatrixDef_2 M τ σ‖ ^ N ≤ D ^ N / C₃ * 2 ^ r * ‖convexMeasureDef_320 τ‖ := by
    intro τ hτ
    obtain ⟨Γ, hΓ⟩ := h_step_hyp_26672 τ hτ
    obtain ⟨e, he⟩ := Γ.combinatorics_graph_iff_lem_466 h2
    have hμ : 0 < ‖Γ.factor τ‖ := norm_pos_iff.2 (Γ.polynomial_rings_ne_zero_lem_186 τ hτ)
    have h_norm_hyp_162 : ∀ a, ‖matrixDef_668 M τ a‖ = ‖Γ.factor τ‖ * ‖matrixDef_668 M (Γ.act τ) (Γ.perm a)‖ := fun a => by
      rw [Γ.sum_eq_of_matrix_lem_112 τ hτ a, norm_mul, norm_mul, norm_pow, norm_eq_lem_94, one_pow, one_mul]
    have h_eq_hyp_7608 := norm_eq_of_matrix_lem_34 Γ.perm e.symm h_norm_hyp_162 σ
    rw [Equiv.symm_symm] at h_eq_hyp_7608
    have hσ' : IsCombinatoricsGraphEqPred32 fun s => Γ.perm (σ (e s)) := (he σ).1 hσ
    have ht : 0 ≤ matrixSumMatrixDef_2 (Γ.act τ) := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
    have h1 : ‖prodMatrixDef_2 M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N ≤
        D ^ N * Real.exp (-K * matrixSumMatrixDef_2 (Γ.act τ) / M ^ 2) := by
      calc _ ≤ (D * Real.exp (-c' * matrixSumMatrixDef_2 (Γ.act τ))) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (hχ _ hΓ _ hσ') N
        _ = D ^ N * Real.exp (-c' * matrixSumMatrixDef_2 (Γ.act τ)) ^ N := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : -K * matrixSumMatrixDef_2 (Γ.act τ) / M ^ 2 = -(K / M ^ 2) * matrixSumMatrixDef_2 (Γ.act τ) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right h_le_hyp_4490 ht]
    have h2' : C₃ * Real.exp (-K * matrixSumMatrixDef_2 (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ := polynomial_rings_le_of_mvpoly_poly_lem_152 _ hΓ
    have h3 : 1 ≤ (2 * ‖matrixDef_668 M (Γ.act τ)‖) ^ r := one_le_pow₀ (by linarith [hθ _ hΓ])
    obtain ⟨i', hi'⟩ := norm_exists_lem_12 (f (Γ.act τ))
    obtain ⟨a', ha'⟩ := norm_exists_lem_12 (matrixDef_668 M (Γ.act τ))
    obtain ⟨i, hi⟩ := hf Γ τ hτ i'
    have hg : ‖convexMeasureDef_320 τ (i, Γ.perm.symm a')‖ ≤ ‖convexMeasureDef_320 τ‖ := norm_le_pi_norm _ _
    have h_norm_hyp_92 : ‖convexMeasureDef_320 τ (i, Γ.perm.symm a')‖ = ‖Γ.factor τ‖ ^ (N * 4 ^ g) *
        (‖f (Γ.act τ) i'‖ * ‖matrixDef_668 M (Γ.act τ) a'‖ ^ r) := by
      change ‖f τ i * matrixDef_668 M τ (Γ.perm.symm a') ^ r‖ = _
      rw [norm_mul, norm_pow, hi, h_norm_hyp_162, Equiv.apply_symm_apply, ← hr]
      ring
    have hE : Real.exp (-K * matrixSumMatrixDef_2 (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ / C₃ := by
      rw [le_div_iff₀ h_lt_hyp_1176]
      linarith
    rw [h_eq_hyp_7608, mul_pow, ← pow_mul]
    calc ‖Γ.factor τ‖ ^ (4 ^ g * N) * ‖prodMatrixDef_2 M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N
        ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * Real.exp (-K * matrixSumMatrixDef_2 (Γ.act τ) / M ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hD0 _)) (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) *
            (2 * ‖matrixDef_668 M (Γ.act τ)‖) ^ r :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hD0 _) (div_nonneg (norm_nonneg _) h_lt_hyp_1176.le))) h3
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ) i'‖ / C₃)) *
            (2 * ‖matrixDef_668 M (Γ.act τ) a'‖) ^ r := by
          gcongr
      _ = D ^ N / C₃ * 2 ^ r * (‖Γ.factor τ‖ ^ (N * 4 ^ g) *
            (‖f (Γ.act τ) i'‖ * ‖matrixDef_668 M (Γ.act τ) a'‖ ^ r)) := by
          rw [mul_comm (4 ^ g) N]
          ring
      _ ≤ D ^ N / C₃ * 2 ^ r * ‖convexMeasureDef_320 τ‖ := by
          rw [← h_norm_hyp_92]
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg (div_nonneg (pow_nonneg hD0 _) h_lt_hyp_1176.le) (by positivity))
  refine Ideal.radical_mono ?_ (ideal_mem_of_matrix_norm_lem hB hN G hG convexMeasureDef_320 hGf σ hbound)
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  have hp : (⟨G p, hG p⟩ : IsAbsMemPred30 g M) =
      ⟨F p.1, hF p.1⟩ * ⟨matrixSumMatrixDef_10 M p.2, matrix_linear_mem_lem_1004 M p.2⟩ ^ r :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow])
  exact Set.mem_of_eq_of_mem hp (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩))

theorem combinatorics_graph_prop_lem_790 {g M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M)
    (hF : ∀ g' ≤ g, IsMatrixLinearEqPred200 g' M) : IsIdealMatrixExistsPred g M := by
  have hc := hL.core_arithmetic_lt_lem_192
  have hM := hL.nat_deg_exists_lem_2
  have h4 := hL.core_arithmetic_le_lem_490
  have hA := hL.core_arithmetic_eq_lem_1726
  have h_step_hyp_46948 : CoreArithmeticNs2814 g M c := hL.core_arithmetic_prop_lem_2412 le_rfl
  obtain ⟨K₁, -, hW⟩ := matrix_exp_norm_le_lem_8 g hc
  obtain ⟨K₂, -, hD⟩ := matrix_exp_norm_le_lem_6 g hc
  obtain ⟨K₃, -, hP⟩ := exp_norm_exists_of_matrix_lem_2 g hc
  have h_step_hyp_39844 : CombinatoricsGraphNs220 g c (1 / 2) M :=
    (hA g le_rfl).1.mono (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast combinatorics_graph_le_lem_2850 g))
  have h2 : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have h_ne_hyp_404 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hB := (hF g le_rfl).2.2.2.1
  have : Nonempty (CoreArithmeticNs3768 g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → 1 / 2 ≤ ‖matrixDef_668 M τ‖ := fun τ hτ => by
    obtain ⟨l, val_fld_1682, hl⟩ := sum_eq_of_matrix_norm_lem (g := g) hM 0
    have h := h_step_hyp_39844 τ hτ 0 (fun j => by simp) 0 (by simp)
    rw [hl 0 τ hτ.1 0] at h
    have ht : matrixDef_738 τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by simp [matrixDef_738]
    have hw : matrixDef_272 (0 : Multiset (Fin g)) (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
      simp [matrixDef_272]
    rw [ht, hw, norm_one] at h
    simp only [mul_one] at h
    have h_step_hyp_24042 : ∀ a, matrixDef_900 0 M τ 0 a = matrixDef_668 M τ a := fun a => by
      rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98]
    simp only [h_step_hyp_24042] at h
    have hS : ‖∑ a, l a * matrixDef_668 M τ a‖ ≤ ‖matrixDef_668 M τ‖ :=
      calc ‖∑ a, l a * matrixDef_668 M τ a‖ ≤ ∑ a, ‖l a * matrixDef_668 M τ a‖ := norm_sum_le _ _
        _ ≤ ∑ a, ‖l a‖ * ‖matrixDef_668 M τ‖ := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
        _ = (∑ a, ‖l a‖) * ‖matrixDef_668 M τ‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖matrixDef_668 M τ‖ := mul_le_mul_of_nonneg_right val_fld_1682 (norm_nonneg _)
        _ = ‖matrixDef_668 M τ‖ := one_mul _
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * matrixDef_668 M τ a)
    rw [norm_sub_rev, norm_one] at h1
    linarith
  obtain ⟨C₃, h_lt_hyp_1176, h_le_hyp_12332⟩ := hW M hM hA
  obtain ⟨C₄, h_le_hyp_8496, h_le_hyp_3528⟩ := hD M hM hA
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · exact combinatorics_graph_prop_of_matrix_norm_lem hM h2 hB hc (h_step_hyp_46948) (k := abelianHeightsDef_282 g)
      (by unfold abelianHeightsDef_282; positivity) (combinatoricsGraphDef_520 M) (matrix_linear_mem_lem_1772 M) (matrixDetMatrixDef_8 M)
      (combinatorics_graph_eq_lem_4014 M) (fun Γ τ hτ f' => ⟨Γ.perm.symm ∘ f', by
        rw [Γ.prod_eq_lem_154 hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_eq_lem_94, one_pow, one_mul,
          show Γ.perm ∘ (Γ.perm.symm ∘ f') = f' from funext fun x => Γ.perm.apply_symm_apply (f' x)]⟩)
      h_lt_hyp_1176 h_le_hyp_12332 hθ hσ
  · exact combinatorics_graph_prop_of_matrix_norm_lem hM h2 hB hc (h_step_hyp_46948) (k := g + 2) (by omega) (matrixDetDef_70 M)
      (matrix_linear_mem_lem_2110 M) (matrixDetMatrixDef_14 M) (combinatorics_graph_eq_lem_3500 M) (fun Γ τ hτ E => ⟨Γ.perm.symm ∘ E, by
        rw [Γ.matrix_det_eq_lem_366 τ hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_eq_lem_94, one_pow,
          one_mul, show Γ.perm ∘ (Γ.perm.symm ∘ E) = E from funext fun x => Γ.perm.apply_symm_apply (E x)]⟩)
      h_le_hyp_8496 h_le_hyp_3528 hθ hσ
  · obtain ⟨Γ, hΓ⟩ := h_step_hyp_46948 τ hτ
    obtain ⟨e, he⟩ := Γ.combinatorics_graph_iff_lem_466 h2
    obtain ⟨C₅, h_le_hyp_6276, h_step_hyp_29356⟩ := hP M hM hL.core_arithmetic_le_lem_1698 h2
    choose σ' h_le_hyp_6834 h_step_hyp_35264 using fun t : CoreArithmeticNs3768 g 2 => h_step_hyp_29356 (Γ.act τ) hΓ (IsPolynomialRingsLePred36 h_ne_hyp_404 t)
    have hσ' : IsCombinatoricsGraphEqPred32 σ' := (combinatorics_graph_iff_lem_298 σ').2 fun t =>
      ((polynomial_rings_iff_lem_488 _ _).1 (h_le_hyp_6834 t)).trans (polynomial_rings_eq_lem_6928 h_ne_hyp_404 t)
    refine ⟨fun s => Γ.perm.symm (σ' (e.symm s)), (he _).2 ?_, ?_⟩
    · have hcomp : (Γ.perm ∘ (fun s => Γ.perm.symm (σ' (e.symm s))) ∘ e) = σ' := funext fun s => by simp
      rw [hcomp]
      exact hσ'
    · rw [prodMatrixDef_2, Finset.prod_ne_zero_iff]
      intro s _
      rw [Γ.sum_eq_of_matrix_lem_112 τ hτ, Equiv.apply_symm_apply]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (Γ.polynomial_rings_ne_zero_lem_186 τ hτ)) fun h0 => ?_
      · have h1 := norm_eq_lem_94 M
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · have h1 := h_step_hyp_35264 (e.symm s)
        rw [h0, norm_zero] at h1
        exact absurd h1 (not_le.2 (mul_pos h_le_hyp_6276 (Real.exp_pos _)))

theorem combinatorics_graph_le_lem_1248 (hr : IsMatrixLinearExistsPred10) (hf : IsMatrixLinearExistsPred362) (g : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → IsIdealMatrixExistsPred g M := by
  obtain ⟨c, M₀, hL⟩ := core_arithmetic_le_lem_1884 hr g
  choose M₁ hM₁ using hf
  refine ⟨M₀ + ∑ g' ∈ Finset.range (g + 1), M₁ g', fun M hM h_le_hyp_6800 h4 => ?_⟩
  refine combinatorics_graph_prop_lem_790 (hL M (by omega) hM h4) fun g' hg' => ?_
  have hle : M₁ g' ≤ ∑ g' ∈ Finset.range (g + 1), M₁ g' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))
  exact hM₁ g' M hM (by omega) h4

end Arithmetic2.AbelianHeights
