import Proofs.WittSubspace.CoreArithmeticNs1322Prime100Part2
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

section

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
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1146 p K dep (ConvexMeasureNs106 fun _ : κ => N) ω c) 0 m
        (threeSiteGhzOrWittVar p (fun _ : κ => N) (CoreArithmeticNs16 K dep) i) := by
  intro k _
  refine coeff_iff_of_mvpoly_poly_lem_2.2 fun a => ?_
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs
  · simpa using mvpoly_poly_coeff_mem_lem_12 (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (ConvexMeasureNs106 fun _ : κ => N) (CoreArithmeticNs16 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem witt_subspace_eq_lem_3262 [Nontrivial K] (N m : ℕ) (i : κ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_574 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
        (threeSiteGhzOrWittVar p (fun _ : κ => N) K i) := by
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

theorem witt_mvpoly_eq_of_coeff_lem_2 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (MatrixLinearNs166 K (m + 1) ι))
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
  · show MvPolynomial.aeval (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
        (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem witt_mvpoly_poly_eq_lem_28 {m : ℕ} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K (m + 1) ι)) (i : κ)
    (Z : WittVector p (MatrixLinearNs166 K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval
        (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (MatrixLinearNs166 K (m + 1) ι) i *
        WittVector.map (C : MatrixLinearNs166 K (m + 1) ι →+* CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  rw [← WittVector.map_coeff, map_mul]
  have IsConvexMeasureExistsPred82 : WittVector.map (MvPolynomial.eval fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) =>
      (r v.1.1).coeff v.1.2)
      (WittVector.map (C : MatrixLinearNs166 K (m + 1) ι →+* CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (MatrixLinearNs166 K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval
        (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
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

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_subspace_eq_lem_1846 {n : ℕ} {ι : Type} (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 a = (primeDef_202 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [deg_ne_lem, primeDef_202, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem witt_subspace_le_lem_750 {n : ℕ} {ι : Type} (hn : 0 < n)
    {a : CombinatoricsGraphNs4 fun _ : ι => n} {b : ℕ}
    (h : deg_ne_lem p 1 a ≤ b) : primeDef_202 p a ≤ p ^ (n - 1) * b := by
  rw [witt_subspace_eq_lem_1846] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (primeDef_202 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (primeDef_202 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (primeDef_202 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem witt_teichmuller_eq_lem_10 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : ArtinGaloisNs1088 p ι S) (a : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ primeDef_202 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [primeDef_202, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_eq_of_mvpoly_lem_54 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    wittMvpolyPolyDef_6 p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (wittMvpolyPolyDef_6 p K z P) := by
  have h : wittMvpolyPolyDef_6 p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (wittMvpolyPolyDef_6 p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [wittMvpolyPolyDef_6]
  exact RingHom.congr_fun h P

private theorem witt_eq_lem_140 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (wittTeichmullerCoeffDef_6 m D) = wittTeichmullerCoeffDef_6 m (WittVector.map f D) := by
  simp [wittTeichmullerCoeffDef_6, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem coeff_eq_of_witt_lem_98 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S}
    (h : PolynomialRingsNs1582 m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate];
                                          exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem witt_subspace_prop_of_witt_lem_90 (hE : IsWittTeichmullerPrimeEqPred) {S : Type} [CommRing S] [Algebra K S]
    [CharP S p]
    (φ : MatrixLinearNs166 K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den) * y =
      WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S)
          (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((sumDef_26 p K n den num (.inr l)).coeff j) =
      (φ ((wittDef_72 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (threeSiteGhzOrWittVar p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (sumDef_26 p K n den num (.inr l)) =
      (y - WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (threeSiteGhzOrWittVar p _ K (.inr l))) *
        (WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den) *
          wittTeichmullerCoeffDef_6 n (WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S)
              (wittDef_72 p K n (β := β) den))) := by
    simp only [sumDef_26, Sum.elim_inr, rel, map_mul, map_neg, map_sub, witt_eq_lem_140]
    rw [← hy]
    simp only [wittDef_72]
    ring
  have h_exp_le_hyp_114 := hE p S n (WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den))
  have hc : φ ((sumDef_26 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (sumDef_26 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeff_eq_of_witt_lem_98 h_exp_le_hyp_114 _ hj, ← map_pow, mul_comm, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30,
      WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α]
  [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem supp_subset_lem_54 {b : ℕ} {A : MatrixLinearNs166 K n (α ⊕ β)} (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 b) :
    (core_arithmetic_eq_of_prime_lem_4 p _ K A).support ⊆ primeDef_20 p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold primeDef_20
  rw [Set.Finite.mem_toFinset]
  show deg_ne_lem p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp coeff_ne_zero_of_val_lem
  have h1 := (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ deg_ne_lem p (1 : α ⊕ β → ℝ) a := witt_subspace_le_lem_98 (fun _ => by simp) a
  linarith

private theorem witt_subspace_prop_of_inj_lem_12 (hE : IsWittTeichmullerPrimeEqPred) {S : Type} [Field S] [Algebra K S]
    [CharP S p]
    (φ : MatrixLinearNs166 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : MatrixLinearNs166 K n (α ⊕ β)}
    (hn : 0 < n)
    (hden : coeffDef_64 p K n (β := β) den ≠ 0) (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 b)
    (hV : IsMvpolyPolyNeZeroPred8 p K n den num A) :
    ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittDef_72 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - primeDef_202 p I)) * ev K _ (sumDef_26 p K n den num)
          (monomial I 1)) = 0 := by
  have hc0 : (wittDef_72 p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (wittDef_72 p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, core_arithmetic_exists_lem_828⟩ : ∃ d0, φ ((wittDef_72 p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have h_ne_zero_hyp_536 : d0 ≠ 0 := fun h => hc0 (hφ (by rw [core_arithmetic_exists_lem_828, h, map_zero]))
  let X : ArtinGaloisNs1088 p (α ⊕ β) S := ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (threeSiteGhzOrWittVar p _ K)
  let AbelianHeightsNs490 : WittVector p S := WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den)
  have h_coeff_hyp_4 : AbelianHeightsNs490.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact core_arithmetic_exists_lem_828
  have hU : IsUnit AbelianHeightsNs490 := WittVector.isUnit_of_coeff_zero_ne_zero AbelianHeightsNs490 (by rw [h_coeff_hyp_4]; exact h_ne_zero_hyp_536)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S)
        (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, AbelianHeightsNs490 * y l =
      WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S)
          (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)) := fun l => by
    show AbelianHeightsNs490 * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : ArtinGaloisNs1088 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a =>
      WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (threeSiteGhzOrWittVar p _ K (.inl a)) := by
    funext a
    simp [η, X, ArtinGaloisNs1088.map]
  have h_le_hyp_9414 : wittMvpolyPolyDef_6 p K ((X + η) ∘ Sum.inl) den = AbelianHeightsNs490 := by
    rw [hxl, witt_eq_of_mvpoly_lem_54]
    all_goals rfl
  have h_mem_hyp_3568 : ∀ l, wittMvpolyPolyDef_6 p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S)
          (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, witt_eq_of_mvpoly_lem_54]
  have h_mem_hyp_1406 : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [h_le_hyp_9414, h_coeff_hyp_4]; exact h_ne_zero_hyp_536) fun l => by
    rw [h_le_hyp_9414, h_mem_hyp_3568, ← hy l]
    simp [η]
  have h_step_hyp_14476 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := witt_eq_lem_238 (p := p) φ (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K) Q
    rwa [witt_subspace_eq_lem_1172] at h
  have h_eq_hyp_9752 : ∀ I : CombinatoricsGraphNs4 fun _ : α ⊕ β => n, φ (ev K _ (sumDef_26 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ primeDef_202 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [witt_eq_lem_238, ← witt_teichmuller_eq_lem_10 (d0 ^ n) η I]
    congr 1
    refine combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [sumDef_26, ArtinGaloisNs1088.map, η]
    · rw [show (ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (sumDef_26 p K n den num) (.inr l)).coeff
          (i : ℕ) =
          φ ((sumDef_26 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        witt_subspace_prop_of_witt_lem_90 den num hE φ l (y l) (hy l) i.2, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, core_arithmetic_exists_lem_828]
      all_goals rfl
  have hP : ∀ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, primeDef_202 p I ≤ p ^ (n - 1) * b :=
      fun I hI => by
    unfold primeDef_20 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact witt_subspace_le_lem_750 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((wittDef_72 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - primeDef_202 p I)) * ev K _ (sumDef_26 p K n den num)
            (monomial I 1)))
      = ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, h_eq_hyp_9752 I, h_step_hyp_14476 (D p K I A), core_arithmetic_exists_lem_828]
        have e : n * (p ^ (n - 1) * b - primeDef_202 p I) + n * primeDef_202 p I =
            n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (primeDef_202 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, deriv_sum_eq_of_mvpoly_poly_lem_4 X η A (supp_subset_lem_54 hA)]
    _ = 0 := by rw [h_mem_hyp_1406, mul_zero]

end

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

theorem Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_eq_lem_1598 : Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.IsWittSubspaceEqPred332 := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K
        (FractionRing (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K n (α ⊕ β)))).injective p
  exact Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_prop_of_inj_lem_12 den num hE
    (IsScalarTower.toAlgHom K (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K n (α ⊕ β))
        (FractionRing (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV

end

end
