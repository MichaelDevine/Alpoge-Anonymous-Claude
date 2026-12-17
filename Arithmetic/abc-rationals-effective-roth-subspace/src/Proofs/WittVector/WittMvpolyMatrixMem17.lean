import Proofs.WittVector.WittMvpolyMatrixLe8

section
noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167 AuxNs5226

private theorem aux_mem_lem_886 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω
    : ι → ℝ}
    {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_52 p dep K ω x) (h : y ≤ x) : Q ∈ submoduleDef_52 p dep K ω y :=
  aux_iff_lem_1923.2 fun a ha => h.trans (aux_iff_lem_1923.1 hQ a ha)

private theorem mem_of_prime_lem_20 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : AuxStruct4 K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ submoduleDef_93 p K m N x) (h : y ≤
        x) : Q ∈ submoduleDef_93 p K m N y := by
  rw [submoduleDef_93, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem det_coeff_ne_zero_of_witt_lem_3 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i
        : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (auxDef_11288 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [auxDef_11288, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (aux_sym_1256.aux_sym_7932 p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem aeval_eq_of_mvpoly_prime_lem {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    aux_sym_2528 p dep K (aeval f h) = aeval (fun j => aux_sym_2528 p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem mem_of_witt_mvpoly_lem_10 {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN :
    2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785
        : Fin d → Fin q)
    (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (h_step_49886 : wittMatrixRingHomDef_16)
    (aux_sym_6640 : 1 ≤ aux_decl_965 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ aux_decl_701 N q d t) {δ₁ : ℝ}
    (h_step_2030 : ∏ i, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q
            t + 1) (aux_sym_1256.aux_sym_7932 p) (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' :
                AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁, aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' :
                    AuxNs4022 N q d (aux_decl_916 N t)), i)) j₂] (h i)) ∈
      (wittMvpolySubmoduleDef_30 p N q d (aux_decl_916 N t) σ (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775
          j₁ j₂)
          (sumDef_52 N q d t c h') (aux_sym_3734 N q d t u h') (auxDef_11008 N q d t u) 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932
              p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) * submoduleDef_45 p (fun _ : AuxNs4022 N q d
              (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 δ₁) :
    primeProdDef_2 p N q d t * mvpolyPrimeAevalDef_7 p N q d t (fun i => mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) ∈
      (wittMvpolySubmoduleDef_30 p N q d (aux_decl_916 N t) σ (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775
          j₁ j₂)
          (sumDef_52 N q d t c h') (aux_sym_3734 N q d t u h') (auxDef_11008 N q d t u) 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932
              p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) * submoduleDef_45 p (fun _ : AuxNs4022 N q d
              (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
        (max (δ₁ + d * aux_decl_701 N q d t) (0 + d * ((N + 1) * aux_decl_701 N q d t) + d * (aux_decl_672 N q d t +
            aux_decl_701 N q d t))) := by
  classical
  have h_step_16059 := fun i => mem_of_witt_matrix_lem_5 h_step_49886 σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i aux_sym_6640
  have hX1 : ∀ l, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
      p) (X l) ∈ submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
          p) 1 1 :=
              fun l => AuxNs5226.aux_mem_lem_2213 (p := p) (K := (aux_sym_1256.aux_sym_7932 p)) (aux_sym_10064 N q t) l
  have h_step_18868 : (0 : ℝ) ≤ aux_decl_701 N q d t := Nat.cast_nonneg _
  have aux_sym_4786 : (0 : ℝ) ≤ aux_decl_672 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h_step_22942 : ∀ i, (δ i : ℝ) ≤ aux_decl_701 N q d t := fun i => by exact_mod_cast hle i
  have aux_sym_7699 : primeProdDef_2 p N q d t = ∏ i, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
      1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) ×
          Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g, i)) ^ aux_decl_701 N q d t := by
    simp only [primeProdDef_2, map_prod, map_mul, map_pow]
  have aux_sym_2418 : mvpolyPrimeAevalDef_7 p N q d t (fun i => mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) =
      ∏ i, aeval (fun j => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) ((![X (AuxNs4022.a, i), X (AuxNs4022.aux_sym_135, i)] : Fin 2 → MvPolynomial _
              (aux_sym_1256.aux_sym_7932 p)) j))
        (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) := by
    simp only [mvpolyPrimeAevalDef_7, map_prod, aeval_eq_of_mvpoly_prime_lem]
  have eA : ∀ i, (fun j => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
      (aux_sym_1256.aux_sym_7932 p) ((![X (AuxNs4022.a, i), X (AuxNs4022.aux_sym_135, i)] : Fin 2 → MvPolynomial _ (aux_sym_1256.aux_sym_7932
          p)) j)) =
      ![aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.a, i)), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
              1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at aux_sym_2418
  rw [aux_sym_7699, aux_sym_2418, ← Finset.prod_mul_distrib]
  have eT : ∀ i, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
      p) (X (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q
          t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g, i)) ^ aux_decl_701 N q d t *
      aeval ![aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.a, i)), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
              1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i))] (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) =
      (aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t
              + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g, i)) ^ (aux_decl_701 N q d t - δ i)) *
      (aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g,
          i)) ^ δ i *
        aeval ![aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
            (AuxNs4022.a, i)), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
                1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i))] (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h
                    i))) := by
    intro i
    have e : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.g, i)) ^ aux_decl_701 N q d t =
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.g, i)) ^ (aux_decl_701 N q d t - δ i) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d =>
                    aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1 := fun
      i => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.g, i)) ^ δ i *
    aeval ![aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.a, i)), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
            p) (X (AuxNs4022.aux_sym_135, i))] (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) with hα
  set β : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1 := fun
      i => C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ i *
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aeval ![aux_sym_7919
            (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)),
                i)) j₁, aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)),
                    i)) j₂] (h i)) with hβ
  set aux_sym_918 : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1 :=
      fun i => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t *
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g,
            i)) ^ (aux_decl_701 N q d t - δ i) with hP1
  have h_step_54590 : ∀ i, α i ∈ submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
      1) (aux_sym_1256.aux_sym_7932 p) 1 (((N : ℝ) + 1) * aux_decl_701 N q d t) := by
    intro i
    have h1 := AuxNs5226.aeval_mem_lem_6 (p := p) (ω := 1) ![aux_sym_2528 p
        (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d =>
        aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i)), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) ×
                Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h
          i))
      (of_mvpoly_lem_167 _ (hhom i)).totalDegree_le
    refine aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_552 (aux_sym_10064 N q t) _ (δ i)) h1) ?_
    nlinarith [h_step_22942 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h_step_38061 : ∀ i, β i ∈ submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
      1) (aux_sym_1256.aux_sym_7932 p) 1 (((N : ℝ) + 1) * aux_decl_701 N q d t) := by
    intro i
    have h1 := AuxNs5226.aeval_mem_lem_6 (p := p) (ω := 1)
        (fun j => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) ×
        Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) ((![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b
            j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁, aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' :
                AuxNs4022 N q d (aux_decl_916 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (aux_sym_1256.aux_sym_7932 p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
            p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i))
                j₁) ∈ _
          exact aux_mem_lem_1489 (p := p) (K := (aux_sym_1256.aux_sym_7932 p)) (aux_sym_10064 N q t) N _ j₁
        · show aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
            p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i))
                j₂) ∈ _
          exact aux_mem_lem_1489 (p := p) (K := (aux_sym_1256.aux_sym_7932 p)) (aux_sym_10064 N q t) N _ j₂) (h i) (hhom
              i).totalDegree_le
    rw [← aeval_eq_of_mvpoly_prime_lem] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2473 le_rfl (M₀ : (aux_sym_1256.aux_sym_7932 p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ aux_decl_701 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (h_step_22942 i) hN1 (Nat.cast_nonneg _) h_step_18868
    nlinarith
  have hdiff := prod_mem_lem_6 (aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
      (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) +
          1) * (aux_decl_701 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h_step_18868)
    (fun i _ => mem_of_submodule_lem_71 _ (aeval_mem_of_witt_mvpoly_lem hN σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i (h_step_16059 i).1 (h_step_16059 i).2
        (h i) (hhom i))
      (by nlinarith [h_step_22942 i]))
    (fun i _ => h_step_54590 i) (fun i _ => h_step_38061 i)
  have h_step_14649 : ∏ i, aux_sym_918 i ∈ submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
      1) (aux_sym_1256.aux_sym_7932 p) 1 (∑ _i : Fin d, ((aux_decl_672 N q d t : ℝ) + aux_decl_701 N q d t)) :=
    AuxNs5226.prod_mem_lem_31 _ _ _
        fun i _ => aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_552 (aux_sym_10064 N q t) _ _)
      (aux_mem_lem_552 (aux_sym_10064 N q t) _ _)) (by
        have : ((aux_decl_701 N q d t - δ i : ℕ) : ℝ) ≤ aux_decl_701 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have aux_sym_5370 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [aux_sym_5370] at h_step_14649
  rw [aux_sym_5370] at hdiff
  have e2 : (∏ i, aux_sym_918 i) * ∏ i, α i = (∏ i, aux_sym_918 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ i * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064
          N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g, i)) ^ (aux_decl_701 N q d t - δ i))) *
        ∏ i, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
            (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t *
          aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aeval
                  ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁,
                      aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)),
                              i)) j₂] (h i)) := by
    have : (∏ i, aux_sym_918 i) * ∏ i, β i = (∏ i, (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ i * aux_sym_2528 p (fun _ : AuxNs4022 N
        q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g, i)) ^ (aux_decl_701 N q d t
            - δ i))) *
        ∏ i, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
            (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q
                t + 1) (aux_sym_1256.aux_sym_7932 p) (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' :
                    AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁, aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b
                        j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_of_submodule_lem_58 le_sup_right (aux_sym_6652 (le_max_of_le_right (le_of_eq (by ring))))
      (mem_of_submodule_lem_15 _ h_step_14649 hdiff)
  · have hQ : ∏ i, (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ i * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d
      => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g, i)) ^ (aux_decl_701 N q d t - δ i)) ∈
        submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 (∑ _i :
                Fin d, (aux_decl_701 N q d t : ℝ)) :=
      AuxNs5226.prod_mem_lem_31 _ _ _
          fun i _ => aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2473 le_rfl (M₀ :
          (aux_sym_1256.aux_sym_7932 p))) (δ i))
        (aux_mem_lem_552 (aux_sym_10064 N q t) _ _)) (by
          have : ((aux_decl_701 N q d t - δ i : ℕ) : ℝ) ≤ aux_decl_701 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [aux_sym_5370] at hQ
    exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_15 _ hQ h_step_2030) (le_max_left _ _)

theorem aux_lem_12174 : auxDef_3760 := by
  intro h_step_32164 h_step_3364 h_step_10328 h_step_29849 h_step_49886 h_step_15592 hDiv
  intro N q d t u hN hd p _ hp R _ σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ h_step_34372 hj hM h_step_7816 aux_sym_6395 c h' hc hh'
  classical
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, h_step_42186, aux_sym_10648, h_step_38114⟩ := aux_le_lem_9536 (N := N) (q := q) (d := d) (t := t) (u
      := u) hN hd
  have aux_sym_4786 : (0 : ℝ) ≤ aux_decl_672 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ aux_sym_10064 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ aux_decl_916 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ aux_decl_916 N t := Nat.one_le_iff_ne_zero.2 (by unfold aux_decl_916 aux_decl_895; positivity)
  have h_step_41582 : (4 * aux_sym_10064 N q t + 4) * (aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1) ≤ aux_decl_672 N q d t := by
      unfold aux_decl_672; omega
  have hTm : ((4 * aux_sym_10064 N q t + 4) * (aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1) : ℝ) ≤ aux_decl_672 N q d t := by
      exact_mod_cast h_step_41582
  have aux_sym_2708 : (4 * aux_sym_10064 N q t + 4 : ℝ) ≤ aux_decl_672 N q d t := by
    have h1 : 4 * aux_sym_10064 N q t + 4 ≤ (4 * aux_sym_10064 N q t + 4) * ((aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans h_step_41582
  have h_step_25893 : (aux_sym_10064 N q t + 1) * (aux_sym_10064 N q t + 2) ≤ aux_decl_672 N q d t := by
    have h1 : aux_sym_10064 N q t + 2 ≤ (4 * aux_sym_10064 N q t + 4) * (aux_decl_916 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (aux_sym_10064 N q t), Nat.zero_le (aux_sym_10064 N q t * aux_decl_916 N t)]
    have h2 : (aux_sym_10064 N q t + 1) * (aux_sym_10064 N q t + 2) ≤ (4 * aux_sym_10064 N q t + 4) * (aux_sym_10064 N q t + 1) * (aux_decl_916 N
        t + 1) :=
      calc _ ≤ (aux_sym_10064 N q t + 1) * ((4 * aux_sym_10064 N q t + 4) * (aux_decl_916 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans h_step_41582
  have hb : 8 * (q + 1) * N ≤ 2 ^ aux_sym_949 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((aux_sym_949 N q + 1) * N) ≤ 2 ^ aux_decl_749 N q := by
    have e : 2 ^ aux_decl_749 N q = 2 ^ aux_sym_949 N q * 2 ^ N * 2 ^ ((aux_sym_949 N q + 1) * N) := by
      rw [aux_decl_749, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ h_step_55961 h_step_31430 h_step_34239 h_step_54362 h_step_52595 using fun i : Fin d =>
    h_step_32164 p (aux_sym_1256.aux_sym_7932 p) N q (aux_decl_916 N t) (aux_sym_949 N q) (aux_decl_749 N q) (aux_sym_9521 N q t) (aux_sym_10064 N q t) (aux_decl_672 N q d
        t)
      (auxDef_11288 p N q d σ B i) (by omega) (lt_of_le_of_lt aux_sym_10648 hp) hb hc' rfl h_step_25893
  have hds : ∀ i, γ i ≤ aux_decl_663 N q d t := by
    intro i
    have e : ((aux_decl_663 N q d t : ℕ) : ℝ) = N * (aux_sym_9521 N q t + 3 + (aux_sym_949 N q + 1 + 2 * aux_decl_749 N
        q)) * aux_decl_672 N q d t := by
      simp only [aux_decl_663, aux_decl_901]; push_cast; ring
    have := h_step_34239 i
    rw [e]; linarith
  have h_step_52025 : ∀ I : aux_sym_87 fun _ : Fin N => aux_sym_10064 N q t + 1, 0 ≤ aux_sym_377 p 1 I :=
    fun I => aux_le_lem_931 (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : aux_sym_87 fun _ : Fin N => aux_sym_10064 N q t + 1), aux_sym_377 p 1 I ≤ 4 * (aux_sym_10064 N q t : ℝ) +
      3 → ∀ j,
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t)
          N (auxDef_11288 p N q d σ B i f))
          (D p (aux_sym_1256.aux_sym_7932 p) I (P0 i)) ∈ submoduleDef_52 p (fun _ : Fin N => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
              p) (aux_sym_5845 {j}) (aux_sym_9521 N q t * aux_decl_672 N q d t) := by
    intro i f I hI j
    exact aux_mem_lem_886 (h_step_10328 p (aux_sym_1256.aux_sym_7932 p) N _ _ (P0 i) _ _ (det_coeff_ne_zero_of_witt_lem_3 σ B i f (aux_sym_6395 i f))
        (h_step_54362 i f) I hI j) (by linarith)
  have h_step_206 : ∀ i f (I : aux_sym_87 fun _ : Fin N => aux_sym_10064 N q t + 1), aux_sym_377 p 1 I ≤ 4 * (aux_sym_10064 N q t : ℝ) + 3
      →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ aux_decl_916 N t) →
      ev (aux_sym_1256.aux_sym_7932 p) _ (auxDef_7157 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N e)
          (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i
              f)) (D p (aux_sym_1256.aux_sym_7932 p) I (P0 i))) ∈
        submoduleDef_93 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N ((aux_sym_9521 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - aux_decl_901 N q) *
            aux_decl_672 N q d t +
          (aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : aux_sym_377 p 1 I ≤ ((4 * aux_sym_10064 N q t + 3 : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := h_step_3364 p (aux_sym_1256.aux_sym_7932 p) N (aux_decl_916 N t) (aux_sym_10064 N q t) (4 * aux_sym_10064 N q t + 3) (auxDef_11288 p N q
        d σ
        B i f) e (P0 i) _
      (det_coeff_ne_zero_of_witt_lem_3 σ B i f (aux_sym_6395 i f)) hle (h_step_52595 i f e he hle) I hI'
    refine mem_of_prime_lem_20 h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have h_step_49251 : (aux_decl_901 N q : ℝ) = aux_sym_949 N q + 2 * aux_decl_749 N q + 4 := by simp [aux_decl_901]
    rw [show ((4 * aux_sym_10064 N q t + 3 : ℕ) : ℝ) = 4 * (aux_sym_10064 N q t : ℝ) + 3 by push_cast; ring, h_step_49251]
    nlinarith [mul_le_mul_of_nonneg_right hE aux_sym_4786, hTm]
  have h_step_17527 : ∀ i (I : aux_sym_87 fun _ : Fin N => aux_sym_10064 N q t + 1) (a : Fin (N - 1) → WittVector p
      (aux_sym_1256.aux_sym_7932 p)),
      aux_sym_377 p 1 I ≤ 4 * (aux_sym_10064 N q t : ℝ) + 3 →
      (∃ R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1, R' ∈ submoduleDef_45
          p _ _ 1 (auxDef_13912 N q d t) ∧
        R' ∈ submoduleDef_45 p _ _ (fun x => sumDef_52 N q d t c h' x.1) (aux_sym_3734 N q d t u h' 0 / d) ∧
        wittDef_20 p N q d t (aux_sym_10064 N q t + 1) i a (D p (aux_sym_1256.aux_sym_7932 p) I (P0
                i)) - R' ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) * submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t)) ∧
      wittDef_20 p N q d t (aux_sym_10064 N q t + 1) i a (D p (aux_sym_1256.aux_sym_7932 p) I (P0 i)) ∈
        (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_decl_26, i)) ^ aux_decl_672 N q d
            t} ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) * submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t) ∧
      wittDef_20 p N q d t (aux_sym_10064 N q t + 1) i a (D p (aux_sym_1256.aux_sym_7932 p) I (P0 i)) ∈
        submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 (aux_decl_672 N q
                d t + (aux_decl_663 N q d t : ℝ)) := by
    intro i I a hI
    have h_step_12015 := aux_mem_lem_504 I (h_step_31430 i)
    have hγ' : γ i - aux_sym_377 p 1 I ≤ aux_decl_663 N q d t := by linarith [hds i, h_step_52025 I]
    exact ⟨h_step_15592 N q d t u hN hd p hp R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ aux_sym_6395 c h' hc hh' i a _ _ h_step_12015 hγ'
        (fun f j => hframe i f I hI j),
      hDiv h_step_3364 N q d t u hN hd p hp R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ hM aux_sym_6395 i a _ _ h_step_12015 hγ'
        (fun f e he hle => h_step_206 i f I hI e he hle),
      aux_mem_lem_966 (mem_of_witt_lem_5 i a h_step_12015) (by linarith [h_step_52025 I])⟩
  choose R' hR1 h_step_2433 h_step_49090 using fun i I a hI => (h_step_17527 i I a hI).1
  have h_step_12079 : (d : ℝ) * auxDef_13912 N q d t ≤ aux_decl_965 N q d t u := by exact_mod_cast n1
  have h_step_22335 : (d : ℝ) * (aux_decl_672 N q d t + auxDef_13912 N q d t) ≤ aux_decl_965 N q d t u := by exact_mod_cast aux_sym_6544
  have aux_sym_5024 : ∀ ch : Fin d → (aux_sym_87 (fun _ : Fin N => aux_sym_10064 N q t + 1) × (Fin (N - 1) → WittVector p
      (aux_sym_1256.aux_sym_7932 p))),
      (∀ i, aux_sym_377 p 1 (ch i).1 ≤ 4 * (aux_sym_10064 N q t : ℝ) + 3) →
      ∏ i, wittDef_20 p N q d t (aux_sym_10064 N q t + 1) i (ch i).2 (D p (aux_sym_1256.aux_sym_7932 p) (ch i).1 (P0 i)) ∈
        (wittMvpolySubmoduleDef_30 p N q d (aux_decl_916 N t) σ (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775
            j₁ j₂)
          (sumDef_52 N q d t c h') (aux_sym_3734 N q d t u h') (auxDef_11008 N q d t u) 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932
              p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) * submoduleDef_45 p (fun _ : AuxNs4022 N q d
              (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 (d * (aux_decl_672 N q d t + (aux_decl_663 N
                  q d t : ℝ) + auxDef_13912 N q d t)) := by
    intro ch hch
    exact prod_mem_of_witt_matrix_lem_2 hd σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ c h' (Nat.cast_nonneg _) h_step_12079 h_step_22335 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => h_step_2433 _ _ _ _)
      (fun i => h_step_49090 _ _ _ _) (fun i => (h_step_17527 i _ _ (hch i)).2.1) (fun i => (h_step_17527 i _ _ (hch
          i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((AuxNs4022.y x.1 x.2 : AuxNs4022 N q d (aux_decl_916 N
          t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [AuxNs4022.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, h_step_2030⟩ := mvpoly_prod_mem_of_submodule_lem (p := p) (dep := (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d =>
      aux_sym_10064 N q t + 1)) (K := (aux_sym_1256.aux_sym_7932 p)) (wittMvpolySubmoduleDef_30 p N q d (aux_decl_916 N t) σ (aux_sym_10064 N q t + 1) (aux_decl_965 N
              q d t u) (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂)
              (sumDef_52 N q d t c h') (aux_sym_3734 N q d t u h') (auxDef_11008 N q d t u) 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932
                  p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
              (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)))
    (fun ch : aux_sym_87 (fun _ : Fin N => aux_sym_10064 N q t + 1) × (Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
        =>
      aux_sym_377 p 1 ch.1 ≤ 4 * (aux_sym_10064 N q t : ℝ) + 3)
    (fun i => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t)
    (fun i ch => ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q
        t + 1) i ch.2)
      (D p (aux_sym_1256.aux_sym_7932 p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ aux_decl_701 N q d t})
    (fun i h => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁,
            aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₂] h))
    (δ₀ := d * (aux_decl_672 N q d t + (aux_decl_663 N q d t : ℝ) + auxDef_13912 N q d t)) (b := auxDef_3018 N (aux_sym_10064 N q t)
        (aux_decl_663 N q d t))
    (fun ch hch => aux_sym_5024 ch hch) ⟨(0, 0), by
      simp only [aux_sym_377, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index, map_zero]
      positivity⟩
    (fun i aux_sym_8611 hNN => by
      obtain ⟨hb, h_step_21164, h_step_8747, h_step_29025, h_step_25127, aux_sym_4348⟩ := h_step_29849 p (aux_sym_1256.aux_sym_7932 p) (AuxNs4022 N q d (aux_decl_916 N t) ×
          Fin d) N (aux_sym_10064 N q t)
        (aux_decl_663 N q d t) (fun b j => ((AuxNs4022.y b j : AuxNs4022 N q d (aux_decl_916 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt h_step_42186 hp) (P0 i) (γ i) (h_step_55961 i) (h_step_31430 i) (hds i) aux_sym_8611
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨h_step_8747, h_step_21164, h_step_29025, h_step_25127⟩, aux_sym_4348⟩)
  choose δ h_step_44936 h_step_36597 using fun i => (hG i).2
  refine ⟨fun i => mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i), δ,
    fun i => ⟨ne_zero_of_mvpoly_lem_28 _ (hG i).1, of_mvpoly_lem_167 _ (h_step_44936 i), h_step_36597 i⟩, ?_⟩
  have key := mem_of_witt_mvpoly_lem_10 hN σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ c h' h_step_49886 h_step_38114 h δ h_step_44936 h_step_36597 h_step_2030
  refine mem_of_submodule_lem_71 _ key ?_
  have hn3 : ((d * (aux_decl_672 N q d t + aux_decl_663 N q d t + auxDef_13912 N q d t) + d * auxDef_3018 N (aux_sym_10064 N q t)
      (aux_decl_663 N
      q d t) +
      d * aux_decl_701 N q d t : ℕ) : ℝ) ≤ auxDef_2492 N q d t u := by exact_mod_cast aux_sym_1186
  have h_step_29335 : ((d * ((N + 1) * aux_decl_701 N q d t) + d * (aux_decl_672 N q d t + aux_decl_701 N q d t) : ℕ) :
      ℝ) ≤ auxDef_2492 N q d t u := by
    exact_mod_cast aux_sym_9071
  push_cast at hn3 h_step_29335
  exact max_le (by linarith) (by linarith)

end aux_sym_4781.AuxNs4098
