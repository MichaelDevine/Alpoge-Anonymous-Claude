module
public import Proofs.MvPolynomial.MvpolyMatrixDet32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem eq_of_matrix_complex_lem_262 {M M' : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : aux_sym_10374 g M) (c' : aux_sym_10374 g M')
    (h1 : ∀ j, ((c.1 j : ℕ) : ℂ) / M = ((c'.1 j : ℕ) : ℂ) / M')
    (h2 : ∀ j, ((c.2 j : ℕ) : ℂ) / M = ((c'.2 j : ℕ) : ℂ) / M') :
    matrixComplexDef_138 M τ c = matrixComplexDef_138 M' τ c' := by
  unfold matrixComplexDef_138 aux_sym_3667
  simp only [h1, h2]

private theorem mvpoly_matrix_le_lem_5 (hF : mvpolyMatrixLinearMapDef_2) (hC : finsetCardDef_12)
    (hV : mvpolyMatrixComplexDef_23) (g M : ℕ) (h2 : 2 ∣ M) (hM : 0 < M) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ (ι : Type) [Fintype ι]
      (v : ι → MvPolynomial (aux_sym_10374 g M) ℂ), (∀ i, (v i).IsHomogeneous k) →
      LinearIndependent ℂ (fun i => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} =>
        eval (matrixComplexDef_138 M τ.1) (v i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  obtain ⟨L, hL, Φ, h_step_7447, h_step_30061, -, -⟩ := hF g M hM
  obtain ⟨ρ, hρ⟩ := hV g M h2 hM L hL
  obtain ⟨C, h_step_8670⟩ := hC g
  set n := g * (g + 1) / 2
  set Z : Finset (aux_sym_10374 g M → ℂ) :=
    Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset
  set R : ℕ := Fintype.card (Equiv.Perm (aux_sym_10374 g M)) * Z.card
  refine ⟨R * (|C| * max ρ 0 + 1) ^ n, fun k hk ι _ v aux_sym_6589 hli => ?_⟩
  set X : ℝ := max ρ 0 * k with h_step_47152
  have h_step_54353 : 0 ≤ X := by positivity
  obtain ⟨S, hS, h_step_15706⟩ := h_step_8670 X h_step_54353
  set I := (Finset.univ : Finset (Equiv.Perm (aux_sym_10374 g M))) ×ˢ Z ×ˢ S
  let sub : Equiv.Perm (aux_sym_10374 g M) → (aux_sym_10374 g M → ℂ) →
      MvPolynomial (aux_sym_10374 g M) ℂ →ₐ[ℂ] MvPolynomial (aux_sym_10374 g M) ℂ :=
    fun σ ζ => bind₁ fun c => MvPolynomial.C (ζ c) * MvPolynomial.X (σ c)
  let Λ : (ι → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i : I =>
    LinearMap.proj i.1.2.2 ∘ₗ Φ ∘ₗ (rename Sum.inl).toLinearMap ∘ₗ
      (sub i.1.1 i.1.2.1).toLinearMap ∘ₗ Fintype.linearCombination ℂ v
  have hcard : Fintype.card ι ≤ I.card := by
    by_contra hlt
    rw [not_le] at hlt
    have aux_sym_5181 : LinearMap.ker Λ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp aux_sym_5181
    apply ha0
    set G := ∑ j, a j • v j with h_step_15761
    have hG : G.IsHomogeneous k :=
      (mem_homogeneousSubmodule _ _).mp (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (aux_sym_6589 j)))
    have h_step_17180 := hρ k G hk hG (by
      intro σ ζ hζ
      have aux_sym_5944 : ζ ∈ Z := by
        rw [Fintype.mem_piFinset]
        intro c
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]
        exact hζ c
      refine ⟨Φ (rename Sum.inl (sub σ ζ G)), fun T hT => ⟨h_step_7447 _ _ hT, ?_⟩,
        fun τ hτ => ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        apply hT
        have aux_sym_6778 : (sumDef_26 T : ℝ) ≤ X :=
          hlt.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hmem : (σ, ζ, T) ∈ I := by
          simp only [I, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨aux_sym_5944, hS T (h_step_7447 _ _ hT) aux_sym_6778⟩
        have := congrFun (LinearMap.mem_ker.mp ha) ⟨(σ, ζ, T), hmem⟩
        simpa [Λ, Fintype.linearCombination_apply, h_step_15761] using this
      · have := h_step_30061 (rename Sum.inl (sub σ ζ G)) τ hτ
        rw [aeval_rename] at this
        convert this using 1
        simp only [sub, aeval_bind₁, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply]
        rfl)
    have hsum : ∑ j, a j • (fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} =>
        eval (matrixComplexDef_138 M τ.1) (v j)) = 0 := by
      funext τ
      have := h_step_17180 τ.1 τ.2
      simpa [h_step_15761, map_sum] using this
    funext j
    exact (Fintype.linearIndependent_iff.mp hli) a hsum j
  have h_step_17777 : (I.card : ℝ) ≤ R * (C * X + 1) ^ n := by
    simp only [I, Finset.card_product, Finset.card_univ, R]
    push_cast
    rw [mul_assoc]
    gcongr
  have aux_sym_5406 : (C * X + 1) ^ n ≤ ((|C| * max ρ 0 + 1) * k) ^ n := by
    have h1 : (C * X + 1) ^ n ≤ |C * X + 1| ^ n := by
      rw [← abs_pow]
      exact le_abs_self _
    refine h1.trans (pow_le_pow_left₀ (abs_nonneg _) ?_ n)
    have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc |C * X + 1| ≤ |C| * X + 1 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg h_step_54353, abs_one]
      _ = (|C| * max ρ 0) * k + 1 := by rw [h_step_47152]; ring
      _ ≤ (|C| * max ρ 0 + 1) * k := by
          have : 0 ≤ |C| * max ρ 0 := by positivity
          nlinarith
  calc (Fintype.card ι : ℝ) ≤ I.card := by exact_mod_cast hcard
    _ ≤ R * (C * X + 1) ^ n := h_step_17777
    _ ≤ R * ((|C| * max ρ 0 + 1) * k) ^ n := by gcongr
    _ = R * (|C| * max ρ 0 + 1) ^ n * (k : ℝ) ^ n := by rw [mul_pow]; ring
private theorem aux_lt_lem_1244 (g M : ℕ) :
    ∃ M' : ℕ, 2 ∣ M' ∧ 0 < M' ∧ ∃ e : aux_sym_10374 g M → aux_sym_10374 g M',
      ∀ τ c, matrixComplexDef_138 M' τ (e c) = matrixComplexDef_138 M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_rfl, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.2 j).elim0),
      fun τ c => (eq_of_matrix_complex_lem_262 τ c _ (fun j => (c.1 j).elim0)
        (fun j => (c.2 j).elim0)).symm⟩
  · refine ⟨2 * M, dvd_mul_right _ _, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), fun τ c => ?_⟩
    refine (eq_of_matrix_complex_lem_262 τ c _ (fun j => ?_) (fun j => ?_)).symm <;>
    · push_cast
      rw [mul_div_mul_left _ _ two_ne_zero]

theorem aux_lem_4203 : auxDef_12099 := by
  intro hF hC hV g M
  obtain ⟨M', h2, hM', e, he⟩ := aux_lt_lem_1244 g M
  obtain ⟨K, hK⟩ := mvpoly_matrix_le_lem_5 hF hC hV g M' h2 hM'
  refine ⟨K, fun k hk s hs hli => ?_⟩
  have := hK k hk s (fun G => rename e G.1) (fun G => (hs G.1 G.2).rename_isHomogeneous) (by
    convert hli using 3 with G τ
    rw [eval_rename]
    have : matrixComplexDef_138 M' τ.1 ∘ e = matrixComplexDef_138 M τ.1 := funext fun c => he τ.1 c
    rw [this])
  simpa using this

end aux_sym_5167.aux_sym_6953
