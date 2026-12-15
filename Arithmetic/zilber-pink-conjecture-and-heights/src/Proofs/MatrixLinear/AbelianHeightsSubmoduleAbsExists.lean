module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings704
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private def IsSubmoduleAbsExistsPred84 (g M N : ℕ) : Submodule ℂ (combinatoricsGraphDef_64 g) :=
  Submodule.span ℂ {F | F ∈ IsAbsMemPred30 g M ∧ ∃ e < N, WittSubspaceNs1122 e F}

private theorem submodule_le_lem_216 {M A B : ℕ} (h : A ≤ B) : IsSubmoduleAbsExistsPred84 g M A ≤ IsSubmoduleAbsExistsPred84 g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem matrix_linear_mem_lem_346 {M N e : ℕ} {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M)
    (hd : WittSubspaceNs1122 e F) (he : e < N) : F ∈ IsSubmoduleAbsExistsPred84 g M N :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem submodule_eq_lem_56 (g M : ℕ) : IsSubmoduleAbsExistsPred84 g M 0 = ⊥ := by
  rw [IsSubmoduleAbsExistsPred84, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem submodule_abs_eq_lem_24 (g M N : ℕ) : IsSubmoduleAbsExistsPred84 g M (N + 1) = IsSubmoduleAbsExistsPred84 g M N ⊔ submoduleAbsDef_6 g M N := by
  rw [IsSubmoduleAbsExistsPred84, IsSubmoduleAbsExistsPred84, submoduleAbsDef_6, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one N), hd⟩
    · exact ⟨hF, N, Nat.lt_add_one N, hd⟩

private theorem finrank_le_lem_82 {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleAbsDef_6 g M d) ∧
      Module.finrank ℂ (submoduleAbsDef_6 g M d) ≤ C * (d + 1) ^ n) (N : ℕ) :
    FiniteDimensional ℂ (IsSubmoduleAbsExistsPred84 g M N) ∧ Module.finrank ℂ (IsSubmoduleAbsExistsPred84 g M N) ≤ N * (C * N ^ n) := by
  induction N with
  | zero =>
    rw [submodule_eq_lem_56]
    exact ⟨inferInstance, by simp⟩
  | succ N ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨h_prod_hyp_16, hle'⟩ := hC N
    rw [submodule_abs_eq_lem_24]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : N ^ n ≤ (N + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ N) n
    calc Module.finrank ℂ (IsSubmoduleAbsExistsPred84 g M N) + Module.finrank ℂ (submoduleAbsDef_6 g M N)
        ≤ N * (C * N ^ n) + C * (N + 1) ^ n := add_le_add hle hle'
      _ ≤ N * (C * (N + 1) ^ n) + C * (N + 1) ^ n := by gcongr
      _ = (N + 1) * (C * (N + 1) ^ n) := by ring

private theorem matrix_linear_mem_lem_552 {M A B : ℕ} {F G : combinatoricsGraphDef_64 g} (hF : F ∈ IsSubmoduleAbsExistsPred84 g M A)
    (hG : G ∈ IsSubmoduleAbsExistsPred84 g M B) : F * G ∈ IsSubmoduleAbsExistsPred84 g M (A + B) := by
  have h : IsSubmoduleAbsExistsPred84 g M A * IsSubmoduleAbsExistsPred84 g M B ≤ IsSubmoduleAbsExistsPred84 g M (A + B) := by
    rw [IsSubmoduleAbsExistsPred84, IsSubmoduleAbsExistsPred84, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', matrix_linear_eq_zero_lem_1192, hd'⟩, rfl⟩
    exact matrix_linear_mem_lem_346 (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem matrix_linear_mem_lem_580 (g M : ℕ) : (1 : combinatoricsGraphDef_64 g) ∈ IsSubmoduleAbsExistsPred84 g M 1 :=
  matrix_linear_mem_lem_346 (one_mem _) (by simpa using matrix_linear_eq_lem_11614 (g := g) 1) Nat.zero_lt_one

private theorem sum_prod_mem_lem_132 {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → combinatoricsGraphDef_64 g) (A : ι → ℕ)
    (h : ∀ i ∈ s, F i ∈ IsSubmoduleAbsExistsPred84 g M (A i)) : ∏ i ∈ s, F i ∈ IsSubmoduleAbsExistsPred84 g M (∑ i ∈ s, A i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_mem_lem_580 g M
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_assoc]
    exact matrix_linear_mem_lem_552 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem matrix_linear_mem_lem_2486 {M D : ℕ} {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsSubmoduleAbsExistsPred84 g M D) (a : ℕ) :
    F ^ a ∈ IsSubmoduleAbsExistsPred84 g M (D * a + 1) := by
  induction a with
  | zero => simpa using matrix_linear_mem_lem_580 g M
  | succ a ih =>
    rw [pow_succ]
    have h := matrix_linear_mem_lem_552 ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem matrix_linear_exists_lem_932 {M : ℕ} {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M) :
    ∃ D, F ∈ IsSubmoduleAbsExistsPred84 g M D := by
  obtain ⟨D, G, hG, rfl⟩ := matrix_linear_eq_lem_878 g M F hF
  exact ⟨D, Submodule.sum_mem _ fun d hd => matrix_linear_mem_lem_346 (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩

private theorem matrix_linear_exists_lem_1200 {M : ℕ} {F : combinatoricsGraphDef_64 g} (hF : F ∈ polynomialRingsDef_704 g M) :
    ∃ D, F ∈ IsSubmoduleAbsExistsPred84 g M D := by
  rw [polynomialRingsDef_704] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact matrix_linear_exists_lem_932 hF
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (matrix_linear_mem_lem_580 g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (submodule_le_lem_216 (Nat.le_add_right A B) hA) (submodule_le_lem_216 (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, matrix_linear_mem_lem_552 hA hB⟩

private theorem supp_prod_mem_of_lin_indep_lem {m : ℕ} (k : ℕ) {x : Fin m → combinatoricsGraphDef_64 g}
    (hx : AlgebraicIndependent ℂ x) :
    LinearIndependent ℂ (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have h := ((MvPolynomial.basisMonomials (Fin m) ℂ).linearIndependent.comp e he).map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  convert h using 1
  funext f
  simp [e, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

private theorem matrix_linear_not_of_finrank_lem {M C n : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleAbsDef_6 g M d) ∧
      Module.finrank ℂ (submoduleAbsDef_6 g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → combinatoricsGraphDef_64 g) (hxR : ∀ i, x i ∈ polynomialRingsDef_704 g M) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  choose D hD using fun i => matrix_linear_exists_lem_1200 (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → combinatoricsGraphDef_64 g := fun f => ∏ i, x i ^ (f i : ℕ)
  have h_card_hyp_180 : ∀ f, v f ∈ IsSubmoduleAbsExistsPred84 g M N := by
    intro f
    have h_le_hyp_12454 : ∀ i, x i ∈ IsSubmoduleAbsExistsPred84 g M D' := fun i =>
      submodule_le_lem_216 (hD'.symm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)) (hD i)
    have h1 := sum_prod_mem_lem_132 Finset.univ (fun i => x i ^ (f i : ℕ)) (fun i => D' * (f i : ℕ) + 1)
      (fun i _ => matrix_linear_mem_lem_2486 (h_le_hyp_12454 i) _)
    refine submodule_le_lem_216 ?_ h1
    have hf : ∀ i, D' * (f i : ℕ) + 1 ≤ D' * k + 1 := fun i => by
      have := (f i).is_lt
      gcongr
      omega
    calc ∑ i, (D' * (f i : ℕ) + 1) + 1 ≤ ∑ _i : Fin (n + 2), (D' * k + 1) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hf i) 1
      _ = N := by simp [hN]
  have h_eq_hyp_6460 := supp_prod_mem_of_lin_indep_lem k hx
  obtain ⟨hfin, hle⟩ := finrank_le_lem_82 hC N
  have hw : LinearIndependent ℂ (fun f => (⟨v f, h_card_hyp_180 f⟩ : IsSubmoduleAbsExistsPred84 g M N)) :=
    LinearIndependent.of_comp (IsSubmoduleAbsExistsPred84 g M N).subtype h_eq_hyp_6460
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have h_mem_hyp_2742 : N ≤ A * (k + 1) := by
    rw [hN, hA]
    have : D' * k + 1 ≤ (D' + 1) * (k + 1) := by nlinarith
    nlinarith
  have h2 : N * (C * N ^ n) ≤ A * (k + 1) * (C * (A * (k + 1)) ^ n) := by gcongr
  have h3 : A * (k + 1) * (C * (A * (k + 1)) ^ n) = k * (k + 1) ^ (n + 1) := by
    calc A * (k + 1) * (C * (A * (k + 1)) ^ n) = C * A ^ (n + 1) * (k + 1) ^ (n + 1) := by
          rw [mul_pow]
          ring
      _ = k * (k + 1) ^ (n + 1) := by rw [← hk]
  have hP : 0 < (k + 1) ^ (n + 1) := by positivity
  have h4 : k * (k + 1) ^ (n + 1) < (k + 1) ^ (n + 2) := by
    rw [pow_succ (k + 1) (n + 1)]
    nlinarith
  omega

private theorem PolynomialRingsNs1976.coeff_mem_of_inj_lem {M : ℕ} (N : PolynomialRingsNs1976 g M) (i : matrixDef_596 g) :
    N.sum_eq_lem_32 i ∈ polynomialRingsDef_704 g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (matrix_linear_mem_lem_1004 M a)) _

theorem PolynomialRingsNs1976.matrix_linear_mem_lem_1660 {M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∀ (N : PolynomialRingsNs1976 g M) (F : combinatoricsGraphDef_64 g), F ∈ polynomialRingsDef_704 g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.sum_eq_lem_32)) F := by
  intro N F hF
  obtain ⟨C, hC⟩ := finrank_card_le_lem_16 hL
  by_contra h_has_deriv_hyp_4
  have hind : AlgebraicIndependent ℂ (fun o : Option (matrixDef_596 g) => o.elim F N.sum_eq_lem_32) :=
    AlgebraicIndependent.option_iff.2 ⟨N.polynomial_rings_eq_lem_1436, h_has_deriv_hyp_4⟩
  have hcard : Fintype.card (Option (matrixDef_596 g)) = Fintype.card (matrixDef_580 g) + 2 := by
    simp [Fintype.card_option]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine matrix_linear_not_of_finrank_lem hC (fun i => (e i).elim F N.sum_eq_lem_32) (fun i => ?_) (hind.comp e e.injective)
  rcases e i with _ | j
  · exact hF
  · exact N.coeff_mem_of_inj_lem j

theorem PolynomialRingsNs1976.polynomial_rings_prop_lem_1800 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : PolynomialRingsNs1976 g M) (F : combinatoricsGraphDef_64 g), F ∈ polynomialRingsDef_704 g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.sum_eq_lem_32)) F := by
  obtain ⟨c, M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM prop_fld_1538 h4 => PolynomialRingsNs1976.matrix_linear_mem_lem_1660 (h_step_hyp_8892 M hM prop_fld_1538 h4)⟩

end Arithmetic2.AbelianHeights
