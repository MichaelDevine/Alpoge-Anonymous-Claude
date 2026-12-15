module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerPrime

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section h_step_hyp_17188
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem witt_subspace_mem_of_prime_lem_20 (ω : ι → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 :=
  supp_iff_lem_50.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [WittJetPolynomials.PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 ha]
    simp [deg_ne_lem]

theorem witt_subspace_mem_lem_154 (ω : ι → ℝ) (x : K) : (C x : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω 0 :=
  supp_iff_lem_32.2 fun a ha => by
    rw [WittJetPolynomials.PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 ha]
    simp [deg_ne_lem]

theorem mvpoly_poly_supp_mem_lem_18 [Nontrivial K] (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K 1 (val_iff_lem_160 p v) :=
  supp_iff_lem_32.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [deg_ne_lem, Finsupp.weight_single]

theorem mvpoly_poly_coeff_mem_lem_12 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (CoreArithmeticNs16 K dep)).coeff a ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact witt_subspace_mem_of_prime_lem_20 ω
  · exact zero_mem _

variable (p K dep) in
def mvpolyPolyDef_550 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (CoreArithmeticNs16 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ IsSubmoduleAbsLePred p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (CoreArithmeticNs16 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem coeff_iff_of_mvpoly_poly_lem_2 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (CoreArithmeticNs16 K dep)} :
    P ∈ mvpolyPolyDef_550 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ IsSubmoduleAbsLePred p dep K ω t := Iff.rfl

variable (p K dep) in
def mvpolyPolyDef_1146 (σ : Type) (ω : ι → ℝ) (c : ℝ) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ (CoreArithmeticNs16 K dep)) where
  F k := mvpolyPolyDef_550 p K dep σ ω (c * k)
  one := coeff_iff_of_mvpoly_poly_lem_2.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using witt_subspace_mem_of_prime_lem_20 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine coeff_iff_of_mvpoly_poly_lem_2.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := witt_subspace_mem_lem_190 (coeff_iff_of_mvpoly_poly_lem_2.1 hP b.1) (coeff_iff_of_mvpoly_poly_lem_2.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def wittSubspaceDef_574 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 R dep) where
  F k := (submoduleAbsDef_16 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact witt_subspace_mem_lem_154 1 1
  mul := by
    intro x y P Q hP hQ
    have h := witt_subspace_mem_lem_150 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem witt_subspace_iff_lem_52 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : CoreArithmeticNs16 R dep} :
    P ∈ (wittSubspaceDef_574 p R dep c).F k ↔ P ∈ submoduleAbsDef_16 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end h_step_hyp_17188

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem witt_subspace_eq_lem_2854 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1146 p K dep (ConvexMeasureNs106 fun _ : κ => N) ω c) 0 m (threeSiteGhzOrWittVar p (fun _ : κ => N) (CoreArithmeticNs16 K dep) i) := by
  intro k _
  refine coeff_iff_of_mvpoly_poly_lem_2.2 fun a => ?_
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs
  · simpa using mvpoly_poly_coeff_mem_lem_12 (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (ConvexMeasureNs106 fun _ : κ => N) (CoreArithmeticNs16 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem witt_subspace_eq_lem_3262 [Nontrivial K] (N m : ℕ) (i : κ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_574 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (threeSiteGhzOrWittVar p (fun _ : κ => N) K i) := by
  intro k _
  rw [witt_subspace_iff_lem_52]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · have e : val_iff_lem_160 (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [val_iff_lem_160]; push_cast; ring
    rw [← e]
    exact mvpoly_poly_supp_mem_lem_18 _
  · exact zero_mem _

theorem witt_prop_lem_48 {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_574 p R dep c) 0 m (WittVector.map (C : R →+* CoreArithmeticNs16 R dep) Z) := by
  intro k _
  rw [witt_subspace_iff_lem_52, WittVector.map_coeff]
  simpa using witt_subspace_mem_lem_154 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem witt_mvpoly_eq_of_coeff_lem_2 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (MatrixLinearNs166 K (m + 1) ι))
    (IsConvexMeasureExistsPred82 : ∀ k < m + 1, Z.coeff k ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1146 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : MatrixLinearNs166 K (m + 1) ι →+* MvPolynomial σ (MatrixLinearNs166 K (m + 1) ι)) Z) := by
  intro k hk
  refine coeff_iff_of_mvpoly_poly_lem_2.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact IsConvexMeasureExistsPred82 k (by omega)
  · exact zero_mem _

theorem mvpoly_poly_coeff_mem_lem_36 {n : ℕ} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ submoduleAbsDef_16 p (fun _ : κ => n) (MatrixLinearNs166 K n ι) 1 w) :
    MvPolynomial.eval (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      submodulePrimeDef_6 p K n w r * IsSubmoduleAbsLePred p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, supp_iff_lem_32.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact supp_iff_lem_32.1 h2 a ha
  · show MvPolynomial.aeval (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem witt_mvpoly_poly_eq_lem_28 {m : ℕ} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K (m + 1) ι)) (i : κ) (Z : WittVector p (MatrixLinearNs166 K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (MatrixLinearNs166 K (m + 1) ι) i *
        WittVector.map (C : MatrixLinearNs166 K (m + 1) ι →+* CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have IsConvexMeasureExistsPred82 : WittVector.map (MvPolynomial.eval fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : MatrixLinearNs166 K (m + 1) ι →+* CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (MatrixLinearNs166 K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : ConvexMeasureNs106 fun _ : κ => m + 1) : CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : ConvexMeasureNs106 fun _ : κ => m + 1)).symm
  rw [IsConvexMeasureExistsPred82]
  refine WittJetPolynomials.witt_coeff_iff_lem_8.1 ?_ j hj
  rw [map_mul, map_mul, WittJetPolynomials.witt_coeff_iff_lem_8.2 hY]

end Evaluation

theorem witt_subspace_exists_lem_190 : IsWittPrimeCoeffLtPred := by
  intro p _ K _ _ n ι κ r i Z ω γ IsConvexMeasureExistsPred82 j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (witt_subspace_eq_lem_2854 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (witt_mvpoly_eq_of_coeff_lem_2 m (ConvexMeasureNs106 fun _ : κ => m + 1) ω γ Z IsConvexMeasureExistsPred82) j hj'
  have h2 := (witt_subspace_eq_lem_3262 (p := p) (K := MatrixLinearNs166 K (m + 1) ι) (m + 1) m i).mul
    (witt_prop_lem_48 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [witt_mvpoly_poly_eq_lem_28 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [witt_subspace_iff_lem_52, e2] at h2
  have h_eq_hyp_8490 := coeff_iff_of_mvpoly_poly_lem_2.1 h1
  rw [e1] at h_eq_hyp_8490
  exact mvpoly_poly_coeff_mem_lem_36 r ω _ _ _ h_eq_hyp_8490 h2

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
