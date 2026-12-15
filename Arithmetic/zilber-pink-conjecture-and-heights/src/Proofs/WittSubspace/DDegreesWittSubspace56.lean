import Proofs.PolynomialRings.DMvpolyPolyMvpoly
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54Part2

noncomputable section
namespace Arithmetic2.D
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372 (IsPrimeEqPred54 witt_eq_lem_10 witt_subspace_mem_lem_462 matrix_linear_eq_lem_11036)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

abbrev wittSubspaceDef_56 (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

def wittSubspaceDef_562 (K : Type) [CommRing K] {d : ℕ} (i : Fin d) : CoreArithmeticNs16 K wittPrimeDef_4 →ₐ[K] CoreArithmeticNs16 K (wittSubspaceDef_56 d) :=
  rename (IsPrimeEqPred54 (fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_4) (dep := wittSubspaceDef_56 d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem matrix_linear_mem_lem_974 {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) : Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_394 {x y : ℝ} (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y := fun _ hQ => matrix_linear_mem_lem_974 hQ h

theorem witt_subspace_mem_lem_580 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

theorem witt_subspace_le_lem_880 (x y : ℝ) : IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y ≤ IsSubmoduleAbsLePred p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => witt_subspace_mem_lem_190 ha hb

theorem witt_subspace_mem_of_submodule_lem_22 {M M' N N' : Submodule K (CoreArithmeticNs16 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem witt_subspace_mem_of_submodule_lem_30 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω y) : P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_le_lem_880 x y) h1

theorem witt_subspace_mem_of_submodule_lem_4 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ M * IsSubmoduleAbsLePred p dep K ω y) : P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact witt_subspace_mem_of_submodule_lem_30 M hQ hP

theorem witt_subspace_mem_of_submodule_lem_28 (A B : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ A * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ B * IsSubmoduleAbsLePred p dep K ω y) : P * Q ∈ (A * B) * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * IsSubmoduleAbsLePred p dep K ω x * (B * IsSubmoduleAbsLePred p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_le_lem_880 x y) h1

theorem matrix_linear_mem_of_submodule_lem_132 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P : CoreArithmeticNs16 K dep} (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x)
    (h : x ≤ y) : P ∈ M * IsSubmoduleAbsLePred p dep K ω y :=
  witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_mem_lem_394 h) hP

theorem sum_prod_mem_lem_224 {α : Type} (S : Finset α) (f : α → CoreArithmeticNs16 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (c i)) : ∏ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact witt_subspace_mem_lem_190 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_subspace_mem_lem_522 {c γ : ℝ} (hc : 0 ≤ c) {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K (fun l => c * ω l) (c * γ) := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := supp_iff_lem_50.1 hQ a ha
  have e : deg_ne_lem p (fun l => c * ω l) a = c * deg_ne_lem p ω a := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem card_prod_le_of_submodule_lem {α : Type} [DecidableEq α] (M : Submodule K (CoreArithmeticNs16 K dep)) (A : α → Submodule K (CoreArithmeticNs16 K dep))
    (y : α → CoreArithmeticNs16 K dep) {a b c e β : ℝ} (h_le_hyp_2972 : e + a ≤ β) (h_le_hyp_1730 : b ≤ β) (h_le_hyp_13660 : c ≤ β)
    (hA : ∀ i, A i ≤ IsSubmoduleAbsLePred p dep K ω e)
    (hy : ∀ i, y i ∈ A i * IsSubmoduleAbsLePred p dep K ω a ⊔ M * IsSubmoduleAbsLePred p dep K ω b) (hc : ∀ i, y i ∈ IsSubmoduleAbsLePred p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ IsSubmoduleAbsLePred p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * IsSubmoduleAbsLePred p dep K ω (S.card * a) ⊔ M * IsSubmoduleAbsLePred p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact witt_subspace_mem_lem_580
    · have h1 : (1 : CoreArithmeticNs16 K dep) ∈ (1 : Submodule K (CoreArithmeticNs16 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (witt_subspace_mem_lem_580 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨h_step_hyp_39254, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (hA j hx) (h_step_hyp_39254 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, core_arithmetic_le_lem_5742, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, h_step_hyp_19990⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_hyp_1960 : x1 ∈ IsSubmoduleAbsLePred p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v core_arithmetic_eq_lem_15176 => witt_subspace_mem_lem_190 (h_step_hyp_39254 hu) core_arithmetic_eq_lem_15176) hx1
    have e1 : y j * (x1 + core_arithmetic_le_lem_5742) = core_arithmetic_le_lem_1694 * x1 + y2 * x1 + y j * core_arithmetic_le_lem_5742 := by rw [← h_step_hyp_19990]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_28 _ _ hy1 hx1) (by push_cast; linarith)
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_30 M hy2 h_mem_hyp_1960)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2972 hn])
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_4 M (hc j) hx2) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

theorem witt_subspace_eq_lem_2384 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) (z : ArtinGaloisNs1088 p ι S) :
    ev K h_step_hyp_6540 (fun k => z (φ k)) = (ev K dep z).comp (rename (IsPrimeEqPred54 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ideal_eq_lem_354, ideal_eq_lem_354]
  rfl

theorem witt_subspace_mem_lem_290 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K h_step_hyp_6540}
    (hQ : Q ∈ IsSubmoduleAbsLePred4 p h_step_hyp_6540 K (fun k => ω (φ k)) γ) : rename (IsPrimeEqPred54 φ h) Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ deg_ne_lem p ω _
  rw [matrix_linear_eq_lem_11036]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_lem_1212 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    rho (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (rho G m0 q) := by
  fin_cases q
  · simp only [rho, mvpolyPolyMvpolyDef_60, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [rho]

theorem witt_prop_lem_18 (i : Fin d) :
    (WittVector.map (p := p) (wittSubspaceDef_562 K i : CoreArithmeticNs16 K wittPrimeDef_4 →+* CoreArithmeticNs16 K (wittSubspaceDef_56 d))).comp
      (WittVector.map (p := p) (C : K →+* CoreArithmeticNs16 K wittPrimeDef_4)) = WittVector.map (p := p) (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_56 d)) := by
  ext x j
  simp [WittVector.map_coeff, wittSubspaceDef_562]

variable {R : Type} [CommRing R]

def wittMvpolyDef_38 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p wittPrimeDef_4 K) (rho (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

def wittMvpolyDef_34 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    ArtinGaloisNs1088 p (Fin 2 × Fin d) (CoreArithmeticNs16 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => threeSiteGhzOrWittVar p (wittSubspaceDef_56 d) K (l, q.2)) (rho G m0 q.1)

theorem witt_subspace_eq_of_witt_mvpoly_lem_8 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) :
    ArtinGaloisNs1088.map (wittSubspaceDef_562 K i : CoreArithmeticNs16 K wittPrimeDef_4 →+* CoreArithmeticNs16 K (wittSubspaceDef_56 d)) (wittMvpolyDef_38 σ G m0 i) = fun j => wittMvpolyDef_34 σ G m0 (j, i) := by
  funext j
  simp only [ArtinGaloisNs1088.map, wittMvpolyDef_38, wittMvpolyDef_34]
  rw [mvpoly_poly_eq_lem_1212, eval₂_comp_left, eval₂_map, witt_prop_lem_18]
  congr 1
  funext l
  exact witt_eq_lem_10 (φ := fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_4) (dep := wittSubspaceDef_56 d) (fun _ => rfl) l

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_2590 (w : ArtinGaloisNs1088 p (Fin 5 × Fin d) K) (i : Fin d) (P : CoreArithmeticNs16 K wittPrimeDef_4) :
    ev K (wittSubspaceDef_56 d) w (wittSubspaceDef_562 K i P) = ev K wittPrimeDef_4 (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (witt_subspace_eq_lem_2384 (h_step_hyp_6540 := wittPrimeDef_4) (dep := wittSubspaceDef_56 d) (fun l : Fin 5 => (l, i))
    (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_72 (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K wittPrimeDef_4}
    (hQ : Q ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K (fun l => ω (l, i)) γ) : wittSubspaceDef_562 K i Q ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) K ω γ :=
  witt_subspace_mem_lem_462 (φ := fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_4) (dep := wittSubspaceDef_56 d) (fun _ => rfl) hQ

theorem witt_subspace_eq_lem_2330 (i : Fin d) (l : Fin 5) :
    wittSubspaceDef_562 K i (IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X l)) = IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) K (X (l, i)) := by
  rw [IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← witt_eq_lem_10 (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_4) (dep := wittSubspaceDef_56 d)
    (fun _ => rfl) l, WittVector.map_coeff]
  rfl

theorem witt_subspace_le_of_witt_mvpoly_lem_2 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (submoduleAbsDef_20 p K 2 k (wittMvpolyDef_38 σ G m0 i)).map (wittSubspaceDef_562 K i).toLinearMap ≤ submoduleAbsDef_20 p K 2 k' (wittMvpolyDef_34 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (IsPrimeEqPred54 (fun j : Fin 2 => (j, i)) (h_step_hyp_6540 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_290 (ω := 1) _ _ hA'.1, witt_subspace_mem_lem_462 (ω := 1) _ (matrix_linear_mem_lem_974 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [witt_eq_lem_238, witt_subspace_eq_of_witt_mvpoly_lem_8]
  exact (DFunLike.congr_fun (witt_subspace_eq_lem_2384 (h_step_hyp_6540 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (wittMvpolyDef_34 σ G m0)) A).symm

theorem submodule_mem_of_witt_mvpoly_lem_8 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R)
    (n k polynomialRingsDef_192 : ℕ) (hk : polynomialRingsDef_192 ≤ k) (i : Fin d) {P : CoreArithmeticNs16 K wittPrimeDef_4}
    (hP : P ∈ (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 polynomialRingsDef_192 (wittMvpolyDef_38 σ G m0 i)) *
      IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 polynomialRingsDef_192) :
    wittSubspaceDef_562 K i P ∈ Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) K (X (0, i)) ^ (n + 1)} * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) K 1 polynomialRingsDef_192 ⊔
      submoduleAbsDef_20 p K 2 k (wittMvpolyDef_34 σ G m0) * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) K 1 polynomialRingsDef_192 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 polynomialRingsDef_192 (wittMvpolyDef_38 σ G m0 i) ≤
      (Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) K (X (0, i)) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 k (wittMvpolyDef_34 σ G m0)).comap
        (wittSubspaceDef_562 K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, witt_subspace_eq_lem_2330]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (witt_subspace_le_of_witt_mvpoly_lem_2 σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 polynomialRingsDef_192 (wittMvpolyDef_38 σ G m0 i)) *
      IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 polynomialRingsDef_192 ≤ ((Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) K (X (0, i)) ^ (n + 1)} ⊔
        submoduleAbsDef_20 p K 2 k (wittMvpolyDef_34 σ G m0)) * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) K 1 polynomialRingsDef_192).comap (wittSubspaceDef_562 K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (witt_subspace_mem_lem_72 (ω := 1) i core_arithmetic_eq_lem_15176)
  exact h2 hP

end conj

theorem witt_subspace_le_lem_786 : IsWittMvpolyPolyExistsPred28 := by
  intro a N d k p _ R _ σ G m0 z h_step_hyp_50668 hτ hk hP
  classical
  choose P hP1 hP2 h_eq_hyp_1636 h_step_hyp_23492 using hP
  have primeZmodDef_58 : polynomial_rings_ne_zero_lem_12 a N + 1 ≤ polynomialRingsDef_192 a N := by unfold polynomialRingsDef_192; omega
  have h_le_hyp_4828 : (d : ℝ) * polynomialRingsDef_192 a N ≤ k := by
    have : d * polynomialRingsDef_192 a N ≤ k := (Nat.mul_le_mul_right (polynomialRingsDef_192 a N) (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have h_le_hyp_12824 : (d : ℝ) * (2 * polynomialRingsDef_192 a N) ≤ k := by
    have : d * (2 * polynomialRingsDef_192 a N) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i), ?_, ?_⟩
  · have IsPolyCoeffNatDegLePred6 : ∏ i, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 k := by
      refine matrix_linear_mem_lem_974 (sum_prod_mem_lem_224 _ _ (fun _ => (polynomialRingsDef_192 a N : ℝ)) fun i _ => witt_subspace_mem_lem_72 (ω := 1) i (hP1 i)) ?_
      simpa using h_le_hyp_4828
    have hwt : ∏ i, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i) ∈
        IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) (fun q => h_step_hyp_50668 * wt a q.1) (d * polynomial_rings_ne_zero_lem_12 a N * h_step_hyp_50668) := by
      refine matrix_linear_mem_lem_974 (sum_prod_mem_lem_224 _ _ (fun _ => h_step_hyp_50668 * (polynomial_rings_ne_zero_lem_12 a N : ℝ)) fun i _ =>
        witt_subspace_mem_lem_72 (ω := fun q => h_step_hyp_50668 * wt a q.1) i (witt_subspace_mem_lem_522 hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have h_eq_hyp_1326 : ∏ i, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i) ∈
        (Submodule.span (AlgClosureLoc6 p) {(∏ i : Fin d, IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) (X (0, i))) ^ (polynomial_rings_ne_zero_lem_12 a N + 1)} ⊔
          submoduleAbsDef_20 p (AlgClosureLoc6 p) 2 k (wittMvpolyDef_34 σ G m0)) * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) (X (0, i)) ^ (polynomial_rings_ne_zero_lem_12 a N + 1)} ≤
          IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 ((polynomial_rings_ne_zero_lem_12 a N + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) (X (0, i)) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 ((1 : ℕ) : ℝ) :=
          WittSubspaceNs372.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using abs_mem_lem_232 hx (polynomial_rings_ne_zero_lem_12 a N + 1)
      have hy := fun i : Fin d => submodule_mem_of_witt_mvpoly_lem_8 σ G m0 (polynomial_rings_ne_zero_lem_12 a N) k (polynomialRingsDef_192 a N)
        ((Nat.le_mul_of_pos_left (polynomialRingsDef_192 a N) (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_eq_hyp_1636 i)
      have hc : ∀ i : Fin d, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 (polynomialRingsDef_192 a N : ℝ) :=
        fun i => witt_subspace_mem_lem_72 (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ polynomialRingsDef_192 a N := Nat.cast_nonneg _
      have h_le_hyp_2972 : ((polynomial_rings_ne_zero_lem_12 a N + 1 : ℕ) : ℝ) + polynomialRingsDef_192 a N ≤ 2 * polynomialRingsDef_192 a N := by
        have : ((polynomial_rings_ne_zero_lem_12 a N + 1 : ℕ) : ℝ) ≤ polynomialRingsDef_192 a N := by exact_mod_cast primeZmodDef_58
        linarith
      have key := (card_prod_le_of_submodule_lem _ _ _ h_le_hyp_2972 (by linarith : (polynomialRingsDef_192 a N : ℝ) ≤ 2 * polynomialRingsDef_192 a N)
        (by linarith : (polynomialRingsDef_192 a N : ℝ) ≤ 2 * polynomialRingsDef_192 a N) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (witt_subspace_mem_lem_394 h_le_hyp_4828 core_arithmetic_eq_lem_15176))
        (Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (witt_subspace_mem_lem_394 h_le_hyp_12824 core_arithmetic_eq_lem_15176))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨IsPolyCoeffNatDegLePred6, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => h_eq_hyp_1326⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [witt_subspace_eq_lem_2590]; exact h_step_hyp_23492 i

end Arithmetic2.D
