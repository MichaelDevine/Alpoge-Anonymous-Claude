import Proofs.MvPolynomial.MvpolySubmodulePrime10
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (mvpoly_eq_lem_134)

section h_step_43358
variable {K : Type} [Field K]

theorem mvpoly_le_lem_143 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le

theorem mvpoly_sum_le_of_finset_lem {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem mvpoly_eq_zero_lem_50 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def mvpolyAevalDef_90 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h

theorem ne_zero_of_mvpoly_lem_18 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvpolyAevalDef_90 h ≠ 0 := by
  have aux_sym_8526 : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun aux_sym_8526 h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold mvpolyAevalDef_90 at e
  rw [e, map_zero]

theorem of_mvpoly_lem_165 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvpolyAevalDef_90 h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [mvpolyAevalDef_90] using this

def auxDef_3295 {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → AuxStruct24 r × Fin d := ![(AuxStruct24.a, i), (AuxStruct24.c, i)]

theorem eq_of_mvpoly_lem_164 {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (auxDef_3295 r i) (mvpolyAevalDef_90 h) = aux_sym_4367 K d r h i := by
  have : (rename (auxDef_3295 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (AuxStruct24.a, i), X (AuxStruct24.c, i) - X (AuxStruct24.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [auxDef_3295]
  exact DFunLike.congr_fun this h

end h_step_43358

section h_step_40191
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)

def mvpolyDef_158 : MvPolynomial (AuxStruct24 r × Fin d) K :=
  X (AuxStruct24.t, i) * X (AuxStruct24.a, i) + X (AuxStruct24.s, i) * (X (AuxStruct24.c, i) - X (AuxStruct24.a, i))

def mvpolyDef_123 (G k : ℕ) : MvPolynomial (AuxStruct24 r × Fin d) K :=
  X (AuxStruct24.t, i) ^ k * X (AuxStruct24.s, i) ^ (G - k) * (G.choose k : MvPolynomial (AuxStruct24 r × Fin d) K)

def mvpolyFinsetSumDef_2 (G : ℕ) : MvPolynomial (AuxStruct24 r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (AuxStruct24.m, i) ^ j * mvpolyDef_158 K r i ^ (G - 1 - j)

theorem mvpoly_le_lem_262 : (mvpolyDef_158 K r i).totalDegree ≤ 2 := by
  unfold mvpolyDef_158
  have h1 := totalDegree_mul (X (AuxStruct24.t, i) : MvPolynomial (AuxStruct24 r × Fin d) K) (X (AuxStruct24.a, i))
  have h2 := totalDegree_mul (X (AuxStruct24.s, i) : MvPolynomial (AuxStruct24 r × Fin d) K) (X (AuxStruct24.c, i) - X (AuxStruct24.a, i))
  have h3 := totalDegree_sub (X (AuxStruct24.c, i) : MvPolynomial (AuxStruct24 r × Fin d) K) (X (AuxStruct24.a, i))
  have h4 := totalDegree_add (X (AuxStruct24.t, i) * X (AuxStruct24.a, i) : MvPolynomial (AuxStruct24 r × Fin d) K)
    (X (AuxStruct24.s, i) * (X (AuxStruct24.c, i) - X (AuxStruct24.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (AuxStruct24.t, i) * X (AuxStruct24.a, i) : MvPolynomial (AuxStruct24 r × Fin d) K).totalDegree
      (X (AuxStruct24.s, i) * (X (AuxStruct24.c, i) - X (AuxStruct24.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5

theorem mvpoly_le_lem_338 {G k : ℕ} (hk : k ≤ G) : (mvpolyDef_123 K r i G k).totalDegree ≤ G := by
  unfold mvpolyDef_123
  have h1 := totalDegree_mul (X (AuxStruct24.t, i) ^ k * X (AuxStruct24.s, i) ^ (G - k) : MvPolynomial (AuxStruct24 r × Fin d) K)
    (G.choose k : MvPolynomial (AuxStruct24 r × Fin d) K)
  have h2 := totalDegree_mul (X (AuxStruct24.t, i) ^ k : MvPolynomial (AuxStruct24 r × Fin d) K) (X (AuxStruct24.s, i) ^ (G - k))
  rw [mvpoly_eq_zero_lem_50] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvpoly_le_lem_342 (G j : ℕ) (hj : j < G) :
    (X (AuxStruct24.s, i) * (X (AuxStruct24.m, i) ^ j * mvpolyDef_158 K r i ^ (G - 1 - j)) : MvPolynomial (AuxStruct24 r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (AuxStruct24.m, i) ^ j * mvpolyDef_158 K r i ^ (G - 1 - j) : MvPolynomial (AuxStruct24 r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (AuxStruct24.s, i) : MvPolynomial (AuxStruct24 r × Fin d) K)
    (X (AuxStruct24.m, i) ^ j * mvpolyDef_158 K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (AuxStruct24.m, i) ^ j : MvPolynomial (AuxStruct24 r × Fin d) K) (mvpolyDef_158 K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (mvpolyDef_158 K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (mvpoly_le_lem_262 K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega

theorem mvpoly_le_lem_197 (G : ℕ) : (mvpolyFinsetSumDef_2 K r i G).totalDegree ≤ 2 * G :=
  mvpoly_sum_le_of_finset_lem _ _ _ fun j hj => (mvpoly_le_lem_342 K r i G j (Finset.mem_range.mp hj)).2

theorem mvpoly_le_lem_293 (G : ℕ) : (X (AuxStruct24.s, i) * mvpolyFinsetSumDef_2 K r i G).totalDegree ≤ 2 * G := by
  unfold mvpolyFinsetSumDef_2
  rw [Finset.mul_sum]
  exact mvpoly_sum_le_of_finset_lem _ _ _ fun j hj => (mvpoly_le_lem_342 K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)

end h_step_40191

section h_step_51976
variable {K : Type} [Field K] {d r : ℕ}

theorem aux_eq_lem_6784 (i : Fin d) :
    mvpolyDef_315 K d r 4 i = X (AuxStruct24.c, i) - (X (AuxStruct24.a, i) + X (AuxStruct24.b, i)) := by
  have : rel r 4 = X AuxStruct24.c - (X AuxStruct24.a + X AuxStruct24.b) := rfl
  simp [mvpolyDef_315, this]

theorem aux_eq_lem_1962 (i : Fin d) :
    mvpolyDef_315 K d r 5 i = X (AuxStruct24.m, i) - (X (AuxStruct24.s, i) * X (AuxStruct24.b, i) + X (AuxStruct24.t, i) * X (AuxStruct24.a, i)) := by
  have : rel r 5 = X AuxStruct24.m - (X AuxStruct24.s * X AuxStruct24.b + X AuxStruct24.t * X AuxStruct24.a) := rfl
  simp [mvpolyDef_315, this]

theorem eq_of_mvpoly_lem_270 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (AuxStruct24 r × Fin d) K)
    (hsum : aux_sym_4367 K d r h i * Q₁ + X (AuxStruct24.c, i) ^ G * Q₂ = X (AuxStruct24.c, i) ^ δ * mvpolyDef_158 K r i ^ G) :
    X (AuxStruct24.c, i) ^ δ * X (AuxStruct24.m, i) ^ G = aux_sym_4367 K d r h i * Q₁ + X (AuxStruct24.c, i) ^ G * Q₂ +
      mvpolyDef_315 K d r 4 i * (-(X (AuxStruct24.c, i) ^ δ * (X (AuxStruct24.s, i) * mvpolyFinsetSumDef_2 K r i G))) +
      mvpolyDef_315 K d r 5 i * (X (AuxStruct24.c, i) ^ δ * mvpolyFinsetSumDef_2 K r i G) := by
  have hg : mvpolyFinsetSumDef_2 K r i G * (X (AuxStruct24.m, i) - mvpolyDef_158 K r i) = X (AuxStruct24.m, i) ^ G - mvpolyDef_158 K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [aux_eq_lem_6784, aux_eq_lem_1962]
  unfold mvpolyDef_158 at hsum hg
  linear_combination (-1 : MvPolynomial (AuxStruct24 r × Fin d) K) * hsum - X (AuxStruct24.c, i) ^ δ * hg

theorem mvpoly_le_lem_169 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (AuxStruct24 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      aux_sym_4367 K d r h i * Q₁ + X (AuxStruct24.c, i) ^ G * Q₂ = X (AuxStruct24.c, i) ^ δ * mvpolyDef_158 K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = mvpolyAevalDef_90 h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := mvpoly_eq_lem_134 (ne_zero_of_mvpoly_lem_18 h0) (of_mvpoly_lem_165 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvpolyDef_123 K r i G k * rename (auxDef_3295 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvpolyDef_123 K r i G k * rename (auxDef_3295 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine mvpoly_sum_le_of_finset_lem _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_338 K r i hk')
      ((totalDegree_rename_le _ _).trans (mvpoly_le_lem_143 (h₁ k)))).trans (by omega))
  · refine mvpoly_sum_le_of_finset_lem _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_338 K r i hk')
      ((totalDegree_rename_le _ _).trans (mvpoly_le_lem_143 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvpolyDef_158, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have aux_sym_6527 := congrArg (rename (auxDef_3295 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have aux_sym_1305 : auxDef_3295 r i 0 = (AuxStruct24.a, i) := rfl
    have f1 : auxDef_3295 r i 1 = (AuxStruct24.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, eq_of_mvpoly_lem_164, aux_sym_1305, f1] at aux_sym_6527
    unfold mvpolyDef_123
    simp only [mul_pow]
    linear_combination (-(X (AuxStruct24.t, i) ^ k * X (AuxStruct24.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (AuxStruct24 r × Fin d) K))) * aux_sym_6527

theorem aux_decl_236 : AuxNs629 := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := mvpoly_le_lem_169 (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (AuxStruct24.c, i) ^ δ * (X (AuxStruct24.s, i) * mvpolyFinsetSumDef_2 K r i G)), X (AuxStruct24.c, i) ^ δ * mvpolyFinsetSumDef_2 K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, eq_of_mvpoly_lem_270 h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (AuxStruct24.c, i) ^ δ : MvPolynomial (AuxStruct24 r × Fin d) K) (X (AuxStruct24.s, i) * mvpolyFinsetSumDef_2 K r i G)
    have := mvpoly_le_lem_293 K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (AuxStruct24.c, i) ^ δ : MvPolynomial (AuxStruct24 r × Fin d) K) (mvpolyFinsetSumDef_2 K r i G)
    have := mvpoly_le_lem_197 K r i G
    simp only [totalDegree_X_pow] at *
    omega

end h_step_51976

end aux_sym_5167.A
