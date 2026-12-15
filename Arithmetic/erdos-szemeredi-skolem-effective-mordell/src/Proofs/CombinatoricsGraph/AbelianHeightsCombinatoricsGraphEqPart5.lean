module
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem combinatorics_graph_eq_of_matrix_lem_130 {M M' : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CoreArithmeticNs3768 g M) (c' : CoreArithmeticNs3768 g M')
    (h1 : ∀ j, ((c.1 j : ℕ) : ℂ) / M = ((c'.1 j : ℕ) : ℂ) / M')
    (h2 : ∀ j, ((c.2 j : ℕ) : ℂ) / M = ((c'.2 j : ℕ) : ℂ) / M') :
    matrixDef_668 M τ c = matrixDef_668 M' τ c' := by
  unfold matrixDef_668 matrixDef_362
  simp only [h1, h2]

private theorem MvpolyPolyLinIndepStruct10 (hF : IsMvpolyPolyMatrixExistsPred82) (hC : IsCardExistsPred24)
    (hV : IsMvpolyPolyMatrixExistsPred54) (g M : ℕ) (h2 : 2 ∣ M) (hM : 0 < M) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ (ι : Type) [Fintype ι]
      (v : ι → MvPolynomial (CoreArithmeticNs3768 g M) ℂ), (∀ i, (v i).IsHomogeneous k) →
      LinearIndependent ℂ (fun i => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
        eval (matrixDef_668 M τ.1) (v i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  obtain ⟨L, hL, Φ, h_le_hyp_2018, h_eq_hyp_5178, -, -⟩ := hF g M hM
  obtain ⟨ρ, hρ⟩ := hV g M h2 hM L hL
  obtain ⟨C, h_step_hyp_9860⟩ := hC g
  set n := g * (g + 1) / 2
  set Z : Finset (CoreArithmeticNs3768 g M → ℂ) :=
    Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset
  set R : ℕ := Fintype.card (Equiv.Perm (CoreArithmeticNs3768 g M)) * Z.card
  refine ⟨R * (|C| * max ρ 0 + 1) ^ n, fun k hk ι _ v core_arithmetic_eq_lem_15176 hli => ?_⟩
  set X : ℝ := max ρ 0 * k with h_step_hyp_53260
  have h_step_hyp_61424 : 0 ≤ X := by positivity
  obtain ⟨S, hS, h_card_le_hyp_104⟩ := h_step_hyp_9860 X h_step_hyp_61424
  set I := (Finset.univ : Finset (Equiv.Perm (CoreArithmeticNs3768 g M))) ×ˢ Z ×ˢ S
  let sub : Equiv.Perm (CoreArithmeticNs3768 g M) → (CoreArithmeticNs3768 g M → ℂ) →
      MvPolynomial (CoreArithmeticNs3768 g M) ℂ →ₐ[ℂ] MvPolynomial (CoreArithmeticNs3768 g M) ℂ :=
    fun σ ζ => bind₁ fun c => MvPolynomial.C (ζ c) * MvPolynomial.X (σ c)
  let Λ : (ι → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i : I =>
    LinearMap.proj i.1.2.2 ∘ₗ Φ ∘ₗ (rename Sum.inl).toLinearMap ∘ₗ
      (sub i.1.1 i.1.2.1).toLinearMap ∘ₗ Fintype.linearCombination ℂ v
  have hcard : Fintype.card ι ≤ I.card := by
    by_contra hlt
    rw [not_le] at hlt
    have det_exists_lem_30 : LinearMap.ker Λ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp det_exists_lem_30
    apply ha0
    set G := ∑ j, a j • v j with h_step_hyp_17858
    have hG : G.IsHomogeneous k :=
      (mem_homogeneousSubmodule _ _).mp (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (core_arithmetic_eq_lem_15176 j)))
    have h_mem_hyp_1406 := hρ k G hk hG (by
      intro σ ζ hζ
      have IsConvexMeasureExistsPred82 : ζ ∈ Z := by
        rw [Fintype.mem_piFinset]
        intro c
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]
        exact hζ c
      refine ⟨Φ (rename Sum.inl (sub σ ζ G)), fun T hT => ⟨h_le_hyp_2018 _ _ hT, ?_⟩,
        fun τ hτ => ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        apply hT
        have matrix_linear_mem_lem_1702 : (sumDef_70 T : ℝ) ≤ X :=
          hlt.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hmem : (σ, ζ, T) ∈ I := by
          simp only [I, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨IsConvexMeasureExistsPred82, hS T (h_le_hyp_2018 _ _ hT) matrix_linear_mem_lem_1702⟩
        have := congrFun (LinearMap.mem_ker.mp ha) ⟨(σ, ζ, T), hmem⟩
        simpa [Λ, Fintype.linearCombination_apply, h_step_hyp_17858] using this
      · have := h_eq_hyp_5178 (rename Sum.inl (sub σ ζ G)) τ hτ
        rw [aeval_rename] at this
        convert this using 1
        simp only [sub, aeval_bind₁, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply]
        rfl)
    have hsum : ∑ j, a j • (fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
        eval (matrixDef_668 M τ.1) (v j)) = 0 := by
      funext τ
      have := h_mem_hyp_1406 τ.1 τ.2
      simpa [h_step_hyp_17858, map_sum] using this
    funext j
    exact (Fintype.linearIndependent_iff.mp hli) a hsum j
  have h_step_hyp_20092 : (I.card : ℝ) ≤ R * (C * X + 1) ^ n := by
    simp only [I, Finset.card_product, Finset.card_univ, R]
    push_cast
    rw [mul_assoc]
    gcongr
  have deriv_coeff_nat_deg_le_lem_6 : (C * X + 1) ^ n ≤ ((|C| * max ρ 0 + 1) * k) ^ n := by
    have h1 : (C * X + 1) ^ n ≤ |C * X + 1| ^ n := by
      rw [← abs_pow]
      exact le_abs_self _
    refine h1.trans (pow_le_pow_left₀ (abs_nonneg _) ?_ n)
    have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc |C * X + 1| ≤ |C| * X + 1 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg h_step_hyp_61424, abs_one]
      _ = (|C| * max ρ 0) * k + 1 := by rw [h_step_hyp_53260]; ring
      _ ≤ (|C| * max ρ 0 + 1) * k := by
          have : 0 ≤ |C| * max ρ 0 := by positivity
          nlinarith
  calc (Fintype.card ι : ℝ) ≤ I.card := by exact_mod_cast hcard
    _ ≤ R * (C * X + 1) ^ n := h_step_hyp_20092
    _ ≤ R * ((|C| * max ρ 0 + 1) * k) ^ n := by gcongr
    _ = R * (|C| * max ρ 0 + 1) ^ n * (k : ℝ) ^ n := by rw [mul_pow]; ring
private theorem combinatorics_graph_eq_lem_5846 (g M : ℕ) :
    ∃ M' : ℕ, 2 ∣ M' ∧ 0 < M' ∧ ∃ e : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M',
      ∀ τ c, matrixDef_668 M' τ (e c) = matrixDef_668 M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_rfl, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.2 j).elim0),
      fun τ c => (combinatorics_graph_eq_of_matrix_lem_130 τ c _ (fun j => (c.1 j).elim0)
        (fun j => (c.2 j).elim0)).symm⟩
  · refine ⟨2 * M, dvd_mul_right _ _, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), fun τ c => ?_⟩
    refine (combinatorics_graph_eq_of_matrix_lem_130 τ c _ (fun j => ?_) (fun j => ?_)).symm <;>
    · push_cast
      rw [mul_div_mul_left _ _ two_ne_zero]

theorem combinatorics_graph_eq_lem_704 : IsWittSubspaceEqPred1358 := by
  intro hF hC hV g M
  obtain ⟨M', h2, hM', e, he⟩ := combinatorics_graph_eq_lem_5846 g M
  obtain ⟨K, hK⟩ := MvpolyPolyLinIndepStruct10 hF hC hV g M' h2 hM'
  refine ⟨K, fun k hk s hs hli => ?_⟩
  have := hK k hk s (fun G => rename e G.1) (fun G => (hs G.1 G.2).rename_isHomogeneous) (by
    convert hli using 3 with G τ
    rw [eval_rename]
    have : matrixDef_668 M' τ.1 ∘ e = matrixDef_668 M τ.1 := funext fun c => he τ.1 c
    rw [this])
  simpa using this

end Arithmetic2.AbelianHeights
