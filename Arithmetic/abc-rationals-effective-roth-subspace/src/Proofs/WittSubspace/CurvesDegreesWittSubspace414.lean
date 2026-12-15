import Proofs.PolynomialRings.CurvesMvpolyPolyMvpolyPart2
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

noncomputable section
namespace ExplicitBounds.Curves
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372 (IsPrimeEqPred54 witt_eq_lem_10 witt_subspace_mem_lem_462 matrix_linear_eq_lem_11036)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private abbrev wittSubspaceDef_414 (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

private def wittSubspaceDef_650 (K : Type) [CommRing K] {d : ℕ} (i : Fin d) :
    CoreArithmeticNs16 K wittPrimeDef_14 →ₐ[K] CoreArithmeticNs16 K (wittSubspaceDef_414 d) :=
  rename (IsPrimeEqPred54 (fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_14) (dep := wittSubspaceDef_414 d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

private theorem witt_subspace_mem_lem_394 {x y : ℝ} (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem witt_subspace_mem_lem_580 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

private theorem witt_subspace_le_lem_880 (x y : ℝ) :
    IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y ≤ IsSubmoduleAbsLePred p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => witt_subspace_mem_lem_190 ha hb

private theorem witt_subspace_mem_of_submodule_lem_28 (A B : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ A * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ B * IsSubmoduleAbsLePred p dep K ω y) :
    P * Q ∈ (A * B) * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h
  exact mul_le_mul' le_rfl (witt_subspace_le_lem_880 x y) h

private theorem matrix_linear_mem_of_submodule_lem_122 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω y) :
    P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (witt_subspace_le_lem_880 x y) h

private theorem matrix_linear_mem_of_submodule_lem_132 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P : CoreArithmeticNs16 K dep}
    (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) : P ∈ M * IsSubmoduleAbsLePred p dep K ω y :=
  mul_le_mul' le_rfl (witt_subspace_mem_lem_394 h) hP

private theorem sum_prod_mem_lem_224 {α : Type} (S : Finset α) (f : α → CoreArithmeticNs16 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (c i)) : ∏ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact witt_subspace_mem_lem_190 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem witt_subspace_mem_lem_662 {c γ : ℝ} (hc : 0 ≤ c) {Q : CoreArithmeticNs16 K dep}
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K (fun l => c * ω l) (c * γ) := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  have e : deg_ne_lem p (fun l => c * ω l) a = c * deg_ne_lem p ω a := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ a ha) hc

private theorem card_prod_le_of_submodule_lem {α : Type} (M : Submodule K (CoreArithmeticNs16 K dep))
    (A : α → Submodule K (CoreArithmeticNs16 K dep)) (y : α → CoreArithmeticNs16 K dep) {a b c e β : ℝ} (h_le_hyp_2972 : e + a ≤ β)
    (h_le_hyp_1730 : b ≤ β) (h_le_hyp_13660 : c ≤ β) (hA : ∀ i, A i ≤ IsSubmoduleAbsLePred p dep K ω e)
    (hy : ∀ i, y i ∈ A i * IsSubmoduleAbsLePred p dep K ω a ⊔ M * IsSubmoduleAbsLePred p dep K ω b)
    (hc : ∀ i, y i ∈ IsSubmoduleAbsLePred p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ IsSubmoduleAbsLePred p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * IsSubmoduleAbsLePred p dep K ω (S.card * a) ⊔
      M * IsSubmoduleAbsLePred p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact witt_subspace_mem_lem_580
    · simpa using Submodule.mul_mem_mul (Submodule.one_le.mp le_rfl)
        (witt_subspace_mem_lem_580 (p := p) (ω := ω) (dep := dep) (K := K))
  | insert j S hj ih =>
    obtain ⟨h_step_hyp_39254, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      witt_subspace_mem_lem_394 (by push_cast; linarith) (witt_subspace_mem_lem_190 (hA j hx) (h_step_hyp_39254 hz)), ?_⟩
    obtain ⟨x1, hx1, core_arithmetic_le_lem_5742, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, h_step_hyp_19990⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_hyp_1960 : x1 ∈ IsSubmoduleAbsLePred p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v core_arithmetic_eq_lem_15176 => witt_subspace_mem_lem_190 (h_step_hyp_39254 hu) core_arithmetic_eq_lem_15176) hx1
    have e1 : y j * (x1 + core_arithmetic_le_lem_5742) = core_arithmetic_le_lem_1694 * x1 + y2 * x1 + core_arithmetic_le_lem_5742 * y j := by rw [← h_step_hyp_19990]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_28 _ _ hy1 hx1) (by push_cast; linarith)
    · exact matrix_linear_mem_of_submodule_lem_132 _ (matrix_linear_mem_of_submodule_lem_122 M hy2 h_mem_hyp_1960)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2972 hn])
    · exact matrix_linear_mem_of_submodule_lem_132 _ (matrix_linear_mem_of_submodule_lem_122 M hx2 (hc j)) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

private theorem witt_subspace_eq_lem_2384 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) (z : ArtinGaloisNs1088 p ι S) :
    ev K h_step_hyp_6540 (fun k => z (φ k)) = (ev K dep z).comp (rename (IsPrimeEqPred54 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ideal_eq_lem_354, ideal_eq_lem_354]
  rfl

private theorem matrix_linear_mem_lem_1562 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : CoreArithmeticNs16 K h_step_hyp_6540} (hQ : Q ∈ IsSubmoduleAbsLePred4 p h_step_hyp_6540 K (fun k => ω (φ k)) γ) :
    rename (IsPrimeEqPred54 φ h) Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ deg_ne_lem p ω _
  rw [matrix_linear_eq_lem_11036]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_lem_1810 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial
    (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    mvpolyPolyMvpolyDef_274 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ
      (mvpolyPolyMvpolyDef_274 G m0 q) := by
  fin_cases q
  · simp only [mvpolyPolyMvpolyDef_274, mvpolyPolyMvpolyDef_114, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [mvpolyPolyMvpolyDef_274]

private theorem witt_prop_lem_4 (i : Fin d) :
    (WittVector.map (p := p) (wittSubspaceDef_650 K i : CoreArithmeticNs16 K wittPrimeDef_14 →+* CoreArithmeticNs16 K (wittSubspaceDef_414 d))).comp
      (WittVector.map (p := p) (C : K →+* CoreArithmeticNs16 K wittPrimeDef_14)) =
      WittVector.map (p := p) (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_414 d)) := by
  ext x j
  simp [WittVector.map_coeff, wittSubspaceDef_650]

variable {R : Type} [CommRing R]

private def wittMvpolyDef_40 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K wittPrimeDef_14) :=
  fun q => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p wittPrimeDef_14 K)
    (mvpolyPolyMvpolyDef_274 (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

private def wittMvpolyDef_46 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    ArtinGaloisNs1088 p (Fin 2 × Fin d) (CoreArithmeticNs16 K (wittSubspaceDef_414 d)) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => threeSiteGhzOrWittVar p (wittSubspaceDef_414 d) K (l, q.2))
    (mvpolyPolyMvpolyDef_274 G m0 q.1)

private theorem witt_subspace_eq_of_witt_mvpoly_lem_36 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    ArtinGaloisNs1088.map (wittSubspaceDef_650 K i : CoreArithmeticNs16 K wittPrimeDef_14 →+* CoreArithmeticNs16 K (wittSubspaceDef_414 d))
      (wittMvpolyDef_40 σ G m0 i) = fun j => wittMvpolyDef_46 σ G m0 (j, i) := by
  funext j
  simp only [ArtinGaloisNs1088.map, wittMvpolyDef_40, wittMvpolyDef_46]
  rw [mvpoly_poly_eq_lem_1810, eval₂_comp_left, eval₂_map, witt_prop_lem_4]
  congr 1
  funext l
  exact witt_eq_lem_10 (φ := fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_14)
    (dep := wittSubspaceDef_414 d) (fun _ => rfl) l

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_910 (w : ArtinGaloisNs1088 p (Fin 5 × Fin d) K) (i : Fin d) (P : CoreArithmeticNs16 K wittPrimeDef_14) :
    ev K (wittSubspaceDef_414 d) w (wittSubspaceDef_650 K i P) = ev K wittPrimeDef_14 (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (witt_subspace_eq_lem_2384 (h_step_hyp_6540 := wittPrimeDef_14) (dep := wittSubspaceDef_414 d)
    (fun l : Fin 5 => (l, i)) (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_42 (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ}
    {Q : CoreArithmeticNs16 K wittPrimeDef_14} (hQ : Q ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K (fun l => ω (l, i)) γ) :
    wittSubspaceDef_650 K i Q ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_414 d) K ω γ :=
  witt_subspace_mem_lem_462 (φ := fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_14) (dep := wittSubspaceDef_414 d)
    (fun _ => rfl) hQ

private theorem witt_subspace_eq_lem_1300 (i : Fin d) (l : Fin 5) :
    wittSubspaceDef_650 K i (IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X l)) = IsPolynomialRingsExistsPred102 p (wittSubspaceDef_414 d) K (X (l, i)) := by
  rw [IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← witt_eq_lem_10 (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_14)
    (dep := wittSubspaceDef_414 d) (fun _ => rfl) l, WittVector.map_coeff]
  rfl

private theorem witt_subspace_le_of_witt_mvpoly_lem_4 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (Arithmetic2.submoduleAbsDef_20 p K 2 k (wittMvpolyDef_40 σ G m0 i)).map (wittSubspaceDef_650 K i).toLinearMap ≤
      Arithmetic2.submoduleAbsDef_20 p K 2 k' (wittMvpolyDef_46 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (IsPrimeEqPred54 (fun j : Fin 2 => (j, i)) (h_step_hyp_6540 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A, Submodule.mem_inf.2
      ⟨matrix_linear_mem_lem_1562 (ω := 1) _ _ hA'.1,
        witt_subspace_mem_lem_462 (ω := 1) _ (witt_subspace_mem_lem_394 (by exact_mod_cast hk) hA'.2)⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [witt_eq_lem_238, witt_subspace_eq_of_witt_mvpoly_lem_36]
  exact (DFunLike.congr_fun (witt_subspace_eq_lem_2384 (h_step_hyp_6540 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) (fun j : Fin 2 => (j, i)) (fun _ => rfl)
    (wittMvpolyDef_46 σ G m0)) A).symm

private theorem submodule_mem_of_witt_mvpoly_lem_4 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (n k polynomialRingsDef_192 : ℕ) (hk : polynomialRingsDef_192 ≤ k) (i : Fin d)
    {P : CoreArithmeticNs16 K wittPrimeDef_14}
    (hP : P ∈ (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X 0) ^ (n + 1)} ⊔
      Arithmetic2.submoduleAbsDef_20 p K 2 polynomialRingsDef_192 (wittMvpolyDef_40 σ G m0 i)) * IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 polynomialRingsDef_192) :
    wittSubspaceDef_650 K i P ∈
      Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_414 d) K (X (0, i)) ^ (n + 1)} *
          IsSubmoduleAbsLePred p (wittSubspaceDef_414 d) K 1 polynomialRingsDef_192 ⊔
        Arithmetic2.submoduleAbsDef_20 p K 2 k (wittMvpolyDef_46 σ G m0) * IsSubmoduleAbsLePred p (wittSubspaceDef_414 d) K 1 polynomialRingsDef_192 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X 0) ^ (n + 1)} ⊔
      Arithmetic2.submoduleAbsDef_20 p K 2 polynomialRingsDef_192 (wittMvpolyDef_40 σ G m0 i) ≤
      (Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_414 d) K (X (0, i)) ^ (n + 1)} ⊔
        Arithmetic2.submoduleAbsDef_20 p K 2 k (wittMvpolyDef_46 σ G m0)).comap (wittSubspaceDef_650 K
            i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        AlgHom.toLinearMap_apply, map_pow, witt_subspace_eq_lem_1300]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (witt_subspace_le_of_witt_mvpoly_lem_4 σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 := Submodule.mem_map_of_mem (f := (wittSubspaceDef_650 K i).toLinearMap) hP
  rw [Submodule.map_mul] at h2
  exact mul_le_mul' (Submodule.map_le_iff_le_comap.2 h1)
    (Submodule.map_le_iff_le_comap.2 fun v core_arithmetic_eq_lem_15176 =>
      Submodule.mem_comap.2 (witt_subspace_mem_lem_42 (ω := 1) i core_arithmetic_eq_lem_15176)) h2

end conj

theorem witt_subspace_eq_lem_3144 : IsWittMvpolyPolyExistsPred34 := by
  intro a N d k p _ R _ σ G m0 z h_step_hyp_50668 hτ hk hP
  classical
  choose P hP1 hP2 h_eq_hyp_1636 h_step_hyp_23492 using hP
  set polynomialRingsDef_192 := polynomialRingsDef_564 a N
  set n := polynomialRingsDef_894 a N
  have primeZmodDef_58 : n + 1 ≤ polynomialRingsDef_192 := by simp only [polynomialRingsDef_192, n, polynomialRingsDef_564]; omega
  have hdk : (d : ℝ) * polynomialRingsDef_192 ≤ k :=
    mod_cast (Nat.mul_le_mul_right polynomialRingsDef_192 (by omega : d ≤ 2 * d)).trans hk
  have h_le_hyp_1058 : (d : ℝ) * (2 * polynomialRingsDef_192) ≤ k := by
    exact_mod_cast (show d * (2 * polynomialRingsDef_192) ≤ k by rw [← mul_assoc, mul_comm d 2]; exact hk)
  refine ⟨∏ i, wittSubspaceDef_650 (AlgClosureLoc6 p) i (P i), ?_, ?_⟩
  · have IsPolyCoeffNatDegLePred6 : ∏ i, wittSubspaceDef_650 (AlgClosureLoc6 p) i (P i) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_414 d) (AlgClosureLoc6 p) 1 k :=
      witt_subspace_mem_lem_394 (by simpa using hdk) (sum_prod_mem_lem_224 _ _ (fun _ => (polynomialRingsDef_192 : ℝ))
        fun i _ => witt_subspace_mem_lem_42 (ω := 1) i (hP1 i))
    have hwt : ∏ i, wittSubspaceDef_650 (AlgClosureLoc6 p) i (P i) ∈
        IsSubmoduleAbsLePred p (wittSubspaceDef_414 d) (AlgClosureLoc6 p) (fun q => h_step_hyp_50668 * polynomialRingsDef_428 a q.1) (d * n * h_step_hyp_50668) := by
      refine witt_subspace_mem_lem_394 (le_of_eq ?_) (sum_prod_mem_lem_224 _ _ (fun _ => h_step_hyp_50668 * (n : ℝ)) fun i _ =>
        witt_subspace_mem_lem_42 (ω := fun q => h_step_hyp_50668 * polynomialRingsDef_428 a q.1) i
          (witt_subspace_mem_lem_662 hτ (hP2 i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : ∀ i : Fin d,
        Submodule.span (AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_414 d) (AlgClosureLoc6 p) (X (0, i)) ^ (n + 1)} ≤
          IsSubmoduleAbsLePred p (wittSubspaceDef_414 d) (AlgClosureLoc6 p) 1 ((n + 1 : ℕ) : ℝ) := by
      intro i
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hx : IsPolynomialRingsExistsPred102 p (wittSubspaceDef_414 d) (AlgClosureLoc6 p) (X (0, i)) ∈
          IsSubmoduleAbsLePred p (wittSubspaceDef_414 d) (AlgClosureLoc6 p) 1 ((1 : ℕ) : ℝ) :=
        WittSubspaceNs372.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => by norm_num) (isHomogeneous_X _ _))
      simpa using abs_mem_lem_232 hx (n + 1)
    have hy := fun i : Fin d => submodule_mem_of_witt_mvpoly_lem_4 σ G m0 n k polynomialRingsDef_192
      ((Nat.le_mul_of_pos_left polynomialRingsDef_192 (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_eq_hyp_1636 i)
    have hβ : ((n + 1 : ℕ) : ℝ) + polynomialRingsDef_192 ≤ 2 * polynomialRingsDef_192 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ polynomialRingsDef_192 := by exact_mod_cast primeZmodDef_58
      linarith
    have key := (card_prod_le_of_submodule_lem _ _ _ hβ (by linarith) (by linarith) hA hy
      (fun i => witt_subspace_mem_lem_42 (ω := 1) i (hP1 i)) Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
    have h_eq_hyp_1326 : ∏ i, wittSubspaceDef_650 (AlgClosureLoc6 p) i (P i) ∈
        (Submodule.span (AlgClosureLoc6 p) {(∏ i : Fin d, IsPolynomialRingsExistsPred102 p (wittSubspaceDef_414 d) (AlgClosureLoc6 p) (X (0, i))) ^
          (n + 1)} ⊔ Arithmetic2.submoduleAbsDef_20 p (AlgClosureLoc6 p) 2 k (wittMvpolyDef_46 σ G m0)) *
          IsSubmoduleAbsLePred p (wittSubspaceDef_414 d) (AlgClosureLoc6 p) 1 k := by
      refine SetLike.le_def.1 (sup_le ?_ ?_) key
      exacts [mul_le_mul' le_sup_left (witt_subspace_mem_lem_394 hdk), mul_le_mul' le_sup_right (witt_subspace_mem_lem_394 h_le_hyp_1058)]
    simp only [Arithmetic2.null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨IsPolyCoeffNatDegLePred6, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ =>
      h_eq_hyp_1326⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [witt_subspace_eq_lem_910]; exact h_step_hyp_23492 i

end ExplicitBounds.Curves
