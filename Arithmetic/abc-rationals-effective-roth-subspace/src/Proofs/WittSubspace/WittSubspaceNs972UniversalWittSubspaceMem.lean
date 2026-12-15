import Proofs.WittSubspace.WittSubspaceNs972RelationsWittSubspaceEq

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section h_step_hyp_17188

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

private theorem witt_subspace_mem_lem_154 (ω : ι → ℝ) (x : K) : (C x : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω 0 :=
  supp_iff_lem_32.2 fun a ha => by
    rw [matrix_linear_eq_zero_of_supp_lem ha]
    simp [deg_ne_lem]

private theorem witt_subspace_mem_lem_552 [Nontrivial K] (v : ConvexMeasureNs106 dep) :
    (X v : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K 1 (val_iff_lem_160 p v) :=
  supp_iff_lem_32.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [deg_ne_lem, Finsupp.weight_single]

private theorem mvpoly_poly_coeff_mem_lem_4 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (CoreArithmeticNs16 K dep)).coeff a ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact witt_subspace_mem_lem_580 le_rfl
  · exact zero_mem _

variable (p K dep) in
private def mvpolyPolyDef_262 (σ : Type) (ω : ι → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ (CoreArithmeticNs16 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ IsSubmoduleAbsLePred p dep K ω t}
  add_mem' hP hQ a := by simpa using add_mem (hP a) (hQ a)
  zero_mem' a := by simp
  neg_mem' hP a := by simpa using neg_mem (hP a)

omit [Fact p.Prime] in
private theorem coeff_iff_of_mvpoly_poly_lem_10 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (CoreArithmeticNs16 K dep)} :
    P ∈ mvpolyPolyDef_262 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ IsSubmoduleAbsLePred p dep K ω t := Iff.rfl

variable (p K dep) in
private def mvpolyPolyDef_506 (σ : Type) (ω : ι → ℝ) (c : ℝ) :
    WittJetPolynomials.FilteredRingGrading (MvPolynomial σ (CoreArithmeticNs16 K dep)) where
  F k := mvpolyPolyDef_262 p K dep σ ω (c * k)
  one := coeff_iff_of_mvpoly_poly_lem_10.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using witt_subspace_mem_lem_580 (p := p) (K := K) (dep := dep) (ω := ω) le_rfl
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine coeff_iff_of_mvpoly_poly_lem_10.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := witt_subspace_mem_lem_190 (coeff_iff_of_mvpoly_poly_lem_10.1 hP b.1) (coeff_iff_of_mvpoly_poly_lem_10.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
private def wittSubspaceDef_1028 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) :
    WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 R dep) where
  F k := (submoduleAbsDef_16 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact witt_subspace_mem_lem_154 1 1
  mul hP hQ := by
    have h := witt_subspace_mem_lem_150 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rwa [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]

private theorem witt_subspace_iff_lem_70 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : CoreArithmeticNs16 R dep} :
    P ∈ (wittSubspaceDef_1028 p R dep c).F k ↔ P ∈ submoduleAbsDef_16 p dep R 1 (c * k) :=
  Submodule.mem_toAddSubgroup _

end h_step_hyp_17188

section Universal

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

private theorem witt_subspace_eq_lem_2974 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_506 p K dep (ConvexMeasureNs106 fun _ : κ => N) ω c) 0 m
      (threeSiteGhzOrWittVar p (fun _ : κ => N) (CoreArithmeticNs16 K dep) i) := by
  classical
  intro k _
  refine coeff_iff_of_mvpoly_poly_lem_10.2 fun a => ?_
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs
  · simpa using mvpoly_poly_coeff_mem_lem_4 (p := p) (K := K) (dep := dep) ω _ a
  · simp

private theorem witt_subspace_eq_lem_2314 [Nontrivial K] (N m : ℕ) (i : κ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_1028 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
      (threeSiteGhzOrWittVar p (fun _ : κ => N) K i) := by
  intro k _
  rw [witt_subspace_iff_lem_70]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · have e : val_iff_lem_160 (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [val_iff_lem_160]
      push_cast
      ring
    rw [← e]
    exact witt_subspace_mem_lem_552 _
  · exact zero_mem _

private theorem witt_prop_lem_34 {R : Type} [CommRing R] (m : ℕ) (c : ℝ)
    (Z : WittVector p R) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_1028 p R dep c) 0 m (WittVector.map (C : R →+* CoreArithmeticNs16 R dep) Z) := by
  intro k _
  rw [witt_subspace_iff_lem_70, WittVector.map_coeff]
  simpa using witt_subspace_mem_lem_154 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

private theorem witt_mvpoly_eq_of_coeff_lem (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι))
    (IsConvexMeasureExistsPred82 : ∀ k < m + 1, Z.coeff k ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WittJetPolynomials.LinearRecurrenceNs54
      (mvpolyPolyDef_506 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι →+* MvPolynomial σ
          (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι)) Z) := by
  classical
  intro k hk
  refine coeff_iff_of_mvpoly_poly_lem_10.2 fun a => ?_
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · convert IsConvexMeasureExistsPred82 k (by omega) using 2
    push_cast
    ring
  · exact zero_mem _

private theorem mvpoly_poly_coeff_mem_lem_40 {n : ℕ} (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι))
    (ω : ι → ℝ) (w γ : ℝ) (P : CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : κ => n)
    (h1 : ∀ a, P.coeff a ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω γ)
    (h2 : P ∈ submoduleAbsDef_16 p (fun _ : κ => n) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) 1 w) :
    MvPolynomial.eval (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      matrix_linear_eq_lem_7632 p K n w r * IsSubmoduleAbsLePred p _ K ω γ := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, supp_iff_lem_32.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact supp_iff_lem_32.1 h2 a ha
  · change MvPolynomial.aeval (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
      (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem witt_mvpoly_poly_eq_lem_28 {m : ℕ} (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι)) (i : κ)
    (Z : WittVector p (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι)) {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j =
      MvPolynomial.eval (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
        ((threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) i *
          WittVector.map (C : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι →+*
            CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  set e := MvPolynomial.eval fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2
  rw [← WittVector.map_coeff, map_mul]
  have IsConvexMeasureExistsPred82 : WittVector.map e (WittVector.map C Z) = Z := by
    ext k
    simp [e, WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k =
      (WittVector.map e
        (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    change (r i).coeff k = e (if h : k < m + 1 then
      (X (⟨(i, k), h⟩ : ConvexMeasureNs106 fun _ : κ => m + 1) :
        CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : ConvexMeasureNs106 fun _ : κ => m + 1)).symm
  rw [IsConvexMeasureExistsPred82]
  refine WittJetPolynomials.witt_coeff_iff_lem_8.1 ?_ j hj
  rw [map_mul, map_mul, WittJetPolynomials.witt_coeff_iff_lem_8.2 hY]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

omit [CharP K p] in
theorem coeff_mem_of_witt_lem_14 {ι κ : Type}
    (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)) (i : κ)
    {Z : WittVector p (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)} {ω : ι → ℝ} {γ : ℝ}
    (IsConvexMeasureExistsPred82 : ∀ j < n, Z.coeff j ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (r i * Z).coeff j ∈ matrix_linear_eq_lem_7632 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r *
      IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (witt_subspace_eq_lem_2974 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1)
    m ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (witt_mvpoly_eq_of_coeff_lem m (ConvexMeasureNs106 fun _ : κ => m + 1) ω γ Z IsConvexMeasureExistsPred82) j hj'
  have h2 := (witt_subspace_eq_lem_2314 (p := p) (K := WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι)
      (m + 1) m i).mul
    (witt_prop_lem_34 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z)
    j hj'
  rw [witt_mvpoly_poly_eq_lem_28 r i Z hj']
  refine mvpoly_poly_coeff_mem_lem_40 r ω _ _ _ (fun a => ?_) ?_
  · convert coeff_iff_of_mvpoly_poly_lem_10.1 h1 a using 2
    push_cast
    ring
  · convert witt_subspace_iff_lem_70.1 h2 using 2
    push_cast
    ring

theorem coeff_mem_of_witt_mvpoly_lem_4 {α β : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) {j : ℕ}
    (hj : j < n) :
    (sumDef_26 p K n den num (.inr l)).coeff j ∈
      matrix_linear_eq_lem_7632 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (WittSubspaceNs940.wittSubspaceDef_40 p K n den num)
          *
        IsSubmoduleAbsLePred p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hD : ∀ j < n, (wittDef_20 p K n (β := β) den).coeff j ∈
      IsSubmoduleAbsLePred p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := fun j hj => by
    simpa using witt_subspace_prop_of_witt_mvpoly_lem_40 (n := n) (β := β) den (τ := 1) hden zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) hj
  exact coeff_mem_of_witt_lem_14 _ _
    (fun j hj => coeff_mem_of_witt_lem_40 hD hj) hj

end ExplicitBounds.WittSubspaceNs972
