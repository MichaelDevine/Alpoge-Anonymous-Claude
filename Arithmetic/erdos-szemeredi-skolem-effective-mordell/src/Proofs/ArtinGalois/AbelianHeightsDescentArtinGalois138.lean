module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyEqPart4
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart3
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

section Descent

variable {ι : Type} [Fintype ι]

private theorem artin_galois_prop_lem_138 {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (n : ℕ) :
    WittSubspaceNs1122 (d * n) (F ^ n) := by
  induction n with
  | zero => simpa using matrix_linear_eq_lem_11614 (g := g) 1
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.mul hF

private theorem sum_prod_mem_lem_144 {κ : Type*} (s : Finset κ) {d : κ → ℕ} {G : κ → combinatoricsGraphDef_64 g}
    (h : ∀ i ∈ s, WittSubspaceNs1122 (d i) (G i)) : WittSubspaceNs1122 (∑ i ∈ s, d i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_11614 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem sum_mem_lem_158 {κ : Type*} (s : Finset κ) {d : ℕ} {G : κ → combinatoricsGraphDef_64 g}
    (h : ∀ i ∈ s, WittSubspaceNs1122 d (G i)) : WittSubspaceNs1122 d (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_8462 (g := g) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem mvpoly_poly_prop_lem_4 {S : Type*} [CommRing S] [Algebra S (combinatoricsGraphDef_64 g)]
    (h0 : ∀ c : S, WittSubspaceNs1122 0 (algebraMap S (combinatoricsGraphDef_64 g) c)) {k : ℕ} {F : ι → combinatoricsGraphDef_64 g}
    (hF : ∀ i, WittSubspaceNs1122 k (F i)) {e : ℕ} {R : MvPolynomial ι S} (hR : R.IsHomogeneous e) :
    WittSubspaceNs1122 (k * e) (MvPolynomial.aeval F R) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine sum_mem_lem_158 _ fun s hs => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, s i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hR.degree_eq_sum_deg_support hs).symm
  have h1 := (h0 (R.coeff s)).mul
    (sum_prod_mem_lem_144 Finset.univ fun i _ => artin_galois_prop_lem_138 (hF i) (s i))
  rwa [zero_add, ← Finset.mul_sum, IsPolyCoeffNatDegLePred6] at h1

omit [Fintype ι] in
private theorem mvpoly_poly_sum_exists_lem_50 {S : Type*} [CommRing S] [Algebra S (combinatoricsGraphDef_64 g)]
    {F : ι → combinatoricsGraphDef_64 g} {P : combinatoricsGraphDef_64 g} (h : IsIntegral (Algebra.adjoin S (Set.range F)) P) :
    ∃ (m : ℕ) (R : ℕ → MvPolynomial ι S),
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0 := by
  obtain ⟨p, hp, hpP⟩ := h
  have hc : ∀ j, ∃ R : MvPolynomial ι S, MvPolynomial.aeval F R = (p.coeff j : combinatoricsGraphDef_64 g) := by
    intro j
    have hj : (p.coeff j : combinatoricsGraphDef_64 g) ∈ (MvPolynomial.aeval (R := S) F).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨R, hR⟩ := hj
    exact ⟨R, hR⟩
  choose R hR using hc
  refine ⟨p.natDegree, R, ?_⟩
  rw [hp.as_sum] at hpP
  simpa [Polynomial.eval₂_finsetSum, hR] using hpP

private theorem mvpoly_poly_sum_mem_lem_24 {S : Type*} [CommRing S] [Algebra S (combinatoricsGraphDef_64 g)]
    (h0 : ∀ c : S, WittSubspaceNs1122 0 (algebraMap S (combinatoricsGraphDef_64 g) c)) {k T : ℕ} (hk : 0 < k)
    {F : ι → combinatoricsGraphDef_64 g} (hF : ∀ i, WittSubspaceNs1122 k (F i)) {P : combinatoricsGraphDef_64 g} (hP : WittSubspaceNs1122 (k * T) P)
    {m : ℕ} {R : ℕ → MvPolynomial ι S}
    (h : P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0) :
    P ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval F (MvPolynomial.homogeneousComponent ((m - j) * T) (R j)) * P ^ j = 0 := by
  classical
  set N := ∑ j ∈ Finset.range m, (R j).totalDegree + 1 with hN
  have h_mem_hyp_1210 : ∀ j ∈ Finset.range m,
      ∑ e ∈ Finset.range N, MvPolynomial.homogeneousComponent e (R j) = R j := by
    intro j hj
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (R j)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun e he matrix_linear_eq_zero_lem_1192 => ?_).symm
    · have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _) hj
      omega
    · refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
      simp only [Finset.mem_range] at matrix_linear_eq_zero_lem_1192
      omega
  let G : ℕ → combinatoricsGraphDef_64 g := fun d => (if d = k * T * m then P ^ m else 0) +
    ∑ j ∈ Finset.range m, ∑ e ∈ Finset.range N,
      if k * e + k * T * j = d then MvPolynomial.aeval F (MvPolynomial.homogeneousComponent e (R j)) * P ^ j
      else 0
  have hG : ∀ d, WittSubspaceNs1122 d (G d) := by
    intro d
    refine WittSubspaceNs1122.add ?_ (sum_mem_lem_158 _ fun j _ => sum_mem_lem_158 _ fun e _ => ?_)
    · split_ifs with hd
      · subst hd
        exact artin_galois_prop_lem_138 hP m
      · exact matrix_linear_eq_lem_8462 d
    · split_ifs with hd
      · subst hd
        exact (mvpoly_poly_prop_lem_4 h0 hF (MvPolynomial.homogeneousComponent_isHomogeneous e (R j))).mul
          (artin_galois_prop_lem_138 hP j)
      · exact matrix_linear_eq_lem_8462 d
  set D := k * T * m + k * N + 1 with hD
  have hsum : ∑ d ∈ Finset.range D, G d = 0 := by
    refine Eq.trans ?_ h
    simp only [G, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range D)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    conv_rhs => rw [← h_mem_hyp_1210 j hj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq, ite_eq_left]
    simp only [Finset.mem_range] at hj he ⊢
    have h1 : k * e < k * N := Nat.mul_lt_mul_of_pos_left he hk
    have h2 : k * T * j ≤ k * T * m := Nat.mul_le_mul_left _ hj.le
    omega
  have hz := matrix_linear_eq_zero_of_sum_lem_20 hG hsum (k * T * m) (by omega)
  simp only [G] at hz
  rw [← hz]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [Finset.sum_eq_single ((m - j) * T)]
  · rw [ite_eq_left]
    have hl : m = j + (m - j) := by omega
    conv_rhs => rw [hl]
    ring
  · intro e _ he
    rw [ite_eq_right]
    intro polynomial_rings_eq_lem_5740
    apply he
    have h4 : e + j * T = m * T := Nat.eq_of_mul_eq_mul_left hk (by linarith)
    rw [Nat.sub_mul]
    omega
  · intro he
    simp only [Finset.mem_range, not_lt] at he
    have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private theorem artin_galois_lt_lem_644 {M : ℕ} (hM : 0 < M) : IsIntegral ℚ (matrixLinearDef_1310 M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : matrixLinearDef_1310 M ^ (8 * M ^ 2) = 1 := by
    rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [show ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by
      push_cast
      field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [h1]
  exact isIntegral_one

private theorem submodule_mem_lem_224 {M : ℕ} (hM : 0 < M) {s : Set (combinatoricsGraphDef_64 g)} (hs : s ⊆ IsAbsMemPred30 g M)
    {x : combinatoricsGraphDef_64 g} (hx : x ∈ IsAbsMemPred30 g M) (h : x ∈ Submodule.span ℂ s) :
    x ∈ Submodule.span (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}) s := by
  set K := IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}
  obtain ⟨t, primeSpectrumIdealPrimeDef, h_mem_hyp_2074, hli⟩ := exists_linearIndependent K s
  rw [← h_mem_hyp_2074]
  by_contra hxt
  have h_step_hyp_22210 : x ∉ t := fun hx' => hxt (Submodule.subset_span hx')
  have hK : LinearIndepOn K id (insert x t) := (linearIndepOn_id_insert h_step_hyp_22210).2 ⟨hli, hxt⟩
  have hmem : ∀ y : ↥(insert x t), (y : combinatoricsGraphDef_64 g) ∈ IsAbsMemPred30 g M := by
    intro y
    rcases y.2 with hy | hy
    · rw [hy]
      exact hx
    · exact hs (primeSpectrumIdealPrimeDef hy)
  have hC : LinearIndepOn ℂ id (insert x t) :=
    artin_galois_eq_lem_5378 (g := g) hM _ (fun y : ↥(insert x t) => (y : combinatoricsGraphDef_64 g)) hmem hK
  refine ((linearIndepOn_id_insert h_step_hyp_22210).1 hC).2 ?_
  refine Submodule.span_le.2 (fun y hy => ?_) h
  have hy' : y ∈ Submodule.span K t := h_mem_hyp_2074 ▸ Submodule.subset_span hy
  exact Submodule.span_le_restrictScalars K ℂ t hy'

private theorem artin_galois_prop_of_submodule_lem_22 {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {x : B}
    {m : ℕ} (h : x ^ m ∈ Submodule.span A (Set.range fun j : Fin m => x ^ (j : ℕ))) : IsIntegral A x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  refine ⟨Polynomial.X ^ m - ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, sub_eq_zero, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Algebra.smul_def]

private theorem artin_galois_prop_lem_2692 {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {x : B} (h : IsIntegral (integralClosure R B) x) : IsIntegral R x :=
  isIntegral_trans x h

private theorem submodule_abs_prod_exists_lem_4 {M : ℕ} (hM : 0 < M) {k T : ℕ} (hk : 0 < k) {F : ι → combinatoricsGraphDef_64 g}
    {P : combinatoricsGraphDef_64 g} (hF : ∀ i, F i ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 k (F i)) (hP : P ∈ IsAbsMemPred30 g M)
    (h_mem_hyp_1110 : WittSubspaceNs1122 (k * T) P) (hInt : IsIntegral (Algebra.adjoin ℂ (Set.range F)) P) :
    ∃ m : ℕ, P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j} := by
  obtain ⟨m, R, hR⟩ := mvpoly_poly_sum_exists_lem_50 hInt
  have hRh := mvpoly_poly_sum_mem_lem_24 (fun c => matrix_linear_eq_lem_11614 c) hk (fun i => (hF i).2) h_mem_hyp_1110 hR
  refine ⟨m, submodule_mem_lem_224 hM ?_ (pow_mem hP m) ?_⟩
  · rintro y ⟨α, j, -, rfl⟩
    exact mul_mem (prod_mem fun i _ => pow_mem (hF i).1 _) (pow_mem hP j)
  · rw [eq_neg_of_add_eq_zero_left hRh]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, j, Finset.mem_range.1 hj, rfl⟩)

private theorem artin_galois_prop_of_submodule_abs_lem_2 {M : ℕ} (hM : 0 < M) {F : ι → combinatoricsGraphDef_64 g} {P : combinatoricsGraphDef_64 g} {m : ℕ}
    (h : P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j}) :
    IsIntegral (Algebra.adjoin ℚ (Set.range F)) P := by
  set C := Algebra.adjoin ℚ (Set.range F)
  have h_step_hyp_1642 : ∀ c : IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}, IsIntegral C (algebraMap ℂ (combinatoricsGraphDef_64 g) c) := by
    intro c
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}) :=
      IntermediateField.adjoin.finiteDimensional (artin_galois_lt_lem_644 hM)
    have h1 : IsIntegral ℚ (c : ℂ) := (Algebra.IsIntegral.isIntegral c).algebraMap
    have h2 : IsIntegral ℚ (algebraMap ℂ (combinatoricsGraphDef_64 g) c) := h1.algebraMap
    exact h2.tower_top
  have h_mem_hyp_2558 : ∀ y ∈ C, IsIntegral C y := fun y hy => isIntegral_algebraMap (x := (⟨y, hy⟩ : C))
  have h_submodule_mem_hyp_34 : P ^ m ∈ Submodule.span (integralClosure C (combinatoricsGraphDef_64 g))
      (Set.range fun j : Fin m => P ^ (j : ℕ)) := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_ h
    · rintro y ⟨α, j, hj, rfl⟩
      have hα : (∏ i, F i ^ α i) ∈ integralClosure C (combinatoricsGraphDef_64 g) :=
        h_mem_hyp_2558 _ (prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _)
      exact Submodule.smul_mem _ (⟨_, hα⟩ : integralClosure C (combinatoricsGraphDef_64 g))
        (Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : Fin m)))
    · intro c y _ hy
      have hc : algebraMap ℂ (combinatoricsGraphDef_64 g) c ∈ integralClosure C (combinatoricsGraphDef_64 g) := h_step_hyp_1642 c
      have h1 := Submodule.smul_mem _ (⟨_, hc⟩ : integralClosure C (combinatoricsGraphDef_64 g)) hy
      convert h1 using 1
      change (c : ℂ) • y = algebraMap ℂ (combinatoricsGraphDef_64 g) c * y
      exact Algebra.smul_def (c : ℂ) y
  exact artin_galois_prop_lem_2692 (artin_galois_prop_of_submodule_lem_22 h_submodule_mem_hyp_34)

end Descent

theorem artin_galois_prop_lem_2254 {g M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    MvpolyPolyNormStruct2 g M := by
  intro ι _ k T F P hF hk hP h_mem_hyp_1110 supp_coeff_le_of_mvpoly_poly_lem_80
  have hM : 0 < M := hL.nat_deg_exists_lem_2
  have hInt := NormStruct34 hL ι k T F P
    (fun i => ⟨Algebra.subset_adjoin (hF i).1, (hF i).2⟩) hk (Algebra.subset_adjoin hP) h_mem_hyp_1110 supp_coeff_le_of_mvpoly_poly_lem_80
  obtain ⟨m, hm⟩ := submodule_abs_prod_exists_lem_4 hM hk hF hP h_mem_hyp_1110 hInt
  obtain ⟨m', R', hR'⟩ := mvpoly_poly_sum_exists_lem_50 (artin_galois_prop_of_submodule_abs_lem_2 hM hm)
  have h_step_hyp_51904 : ∀ c : ℚ, WittSubspaceNs1122 0 (algebraMap ℚ (combinatoricsGraphDef_64 g) c) := fun c => by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (combinatoricsGraphDef_64 g)]
    exact matrix_linear_eq_lem_11614 _
  have h_eq_hyp_4910 := mvpoly_poly_sum_mem_lem_24 h_step_hyp_51904 hk (fun i => (hF i).2) h_mem_hyp_1110 hR'
  refine ⟨m', fun i => MvPolynomial.homogeneousComponent (i * T) (R' (m' - i)),
    fun i => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← h_eq_hyp_4910]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [Nat.sub_sub_self (Finset.mem_range.1 hj).le]

theorem artin_galois_le_lem_2940 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    MvpolyPolyNormStruct2 g M := by
  obtain ⟨c, M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M h_dvd_hyp_10 hM h4 => artin_galois_prop_lem_2254 (h_step_hyp_8892 M h_dvd_hyp_10 hM h4)⟩

end Arithmetic2.AbelianHeights
