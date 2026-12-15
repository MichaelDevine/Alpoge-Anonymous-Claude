module
public import Proofs.PolynomialRings.WittSubspaceNs1056WittSubspaceRelations
public import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace WittSubspaceNs244

section core_arithmetic_eq_lem_6186
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem witt_subspace_mem_lem_182 {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) : Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_580 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

theorem submodule_le_lem_22 (x y : ℝ) : IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y ≤ IsSubmoduleAbsLePred p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => witt_subspace_mem_lem_190 ha hb

theorem witt_subspace_mem_of_submodule_lem_22 {M M' N N' : Submodule K (CoreArithmeticNs16 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem witt_subspace_mem_lem_394 {x y : ℝ} (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y := fun _ hQ => witt_subspace_mem_lem_182 hQ h

theorem witt_subspace_mem_of_submodule_lem_30 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω y) : P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact witt_subspace_mem_of_submodule_lem_22 le_rfl (submodule_le_lem_22 x y) h1

theorem witt_subspace_mem_of_submodule_lem_4 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ M * IsSubmoduleAbsLePred p dep K ω y) : P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact witt_subspace_mem_of_submodule_lem_30 M hQ hP

theorem witt_subspace_mem_of_submodule_lem_28 (A B : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ A * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ B * IsSubmoduleAbsLePred p dep K ω y) : P * Q ∈ (A * B) * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * IsSubmoduleAbsLePred p dep K ω x * (B * IsSubmoduleAbsLePred p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact witt_subspace_mem_of_submodule_lem_22 le_rfl (submodule_le_lem_22 x y) h1

theorem witt_subspace_mem_of_submodule_lem_8 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P : CoreArithmeticNs16 K dep} (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x)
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

theorem card_prod_le_of_submodule_lem_2 {α : Type} [DecidableEq α] (M : Submodule K (CoreArithmeticNs16 K dep)) (A : α → Submodule K (CoreArithmeticNs16 K dep))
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
    refine ⟨Submodule.mul_le.2 fun x hx z hz => witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (hA j hx) (h_step_hyp_39254 hz)) (by push_cast; linarith),
      ?_⟩
    obtain ⟨x1, hx1, core_arithmetic_le_lem_5742, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, h_step_hyp_19990⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_hyp_1960 : x1 ∈ IsSubmoduleAbsLePred p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v core_arithmetic_eq_lem_15176 => witt_subspace_mem_lem_190 (h_step_hyp_39254 hu) core_arithmetic_eq_lem_15176) hx1
    have e1 : y j * (x1 + core_arithmetic_le_lem_5742) = core_arithmetic_le_lem_1694 * x1 + y2 * x1 + y j * core_arithmetic_le_lem_5742 := by rw [← h_step_hyp_19990]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact witt_subspace_mem_of_submodule_lem_8 _ (witt_subspace_mem_of_submodule_lem_28 _ _ hy1 hx1) (by push_cast; linarith)
    · exact witt_subspace_mem_of_submodule_lem_8 _ (witt_subspace_mem_of_submodule_lem_30 M hy2 h_mem_hyp_1960)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2972 hn])
    · exact witt_subspace_mem_of_submodule_lem_8 _ (witt_subspace_mem_of_submodule_lem_4 M (hc j) hx2) (by push_cast; nlinarith)

theorem witt_subspace_eq_lem_2694 (U : Fin 2 → CoreArithmeticNs16 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem witt_subspace_le_of_mvpoly_poly_lem_20 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → CoreArithmeticNs16 K dep) (hU : ∀ i, U i ∈ IsSubmoduleAbsLePred p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ IsSubmoduleAbsLePred p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [witt_subspace_eq_lem_2694]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hU 0) _) (abs_mem_lem_232 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast witt_subspace_le_of_mvpoly_poly_lem_20 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

end core_arithmetic_eq_lem_6186

theorem witt_subspace_eq_of_mvpoly_poly_lem_162 {K σ τ B : Type} [Field K] [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem witt_subspace_mem_of_submodule_lem_20 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

section card_eq_lem_300
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_mem_lem_518 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X y) ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 1 := by
  simpa using WittSubspaceNs372.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

variable (p K) in
def wittMvpolyDef_22 (r m k G : ℕ) (c γ : ℝ) (τ : CoreArithmeticNs2806 r → ℝ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    Set (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  {Q | Q ∈ (Submodule.span K {mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead ^ G} ⊔ submoduleDef_232 p K r m k ρ) *
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 c ∧ Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 c ∧ Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ γ}

theorem submodule_mem_of_witt_mvpoly_lem {r m k G g : ℕ} {c γ κ : ℝ} {τ : CoreArithmeticNs2806 r → ℝ}
    {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)} {y β : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hβ : β ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 1) {n : ℕ} (ArtinGaloisNs1088 A : Fin n → CoreArithmeticNs16 K (matrixLinearDef_134 r m))
    (h1 : y - ∑ j, β ^ g * ArtinGaloisNs1088 j * A j ∈ submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 c)
    (h2 : ∀ j, A j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 κ ∧ ArtinGaloisNs1088 j ∈ wittMvpolyDef_22 p K r m k G c γ τ ρ) :
    y ∈ Submodule.span K (wittMvpolyDef_22 p K r m k G c γ τ ρ) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (g + κ) ⊔
      submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 c := by
  rw [← sub_add_cancel y (∑ j, β ^ g * ArtinGaloisNs1088 j * A j)]
  refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
  rw [show β ^ g * ArtinGaloisNs1088 j * A j = ArtinGaloisNs1088 j * (β ^ g * A j) by ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span (h2 j).2)
    (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hβ g) (h2 j).1) (by simp))

theorem witt_subspace_mem_of_mvpoly_poly_lem_54 {r m δ : ℕ} (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ δ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] f) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((δ : ℝ) * 1) := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem_162]
  refine witt_subspace_mem_of_mvpoly_poly_lem_32 zero_le_one _ (fun j => ?_) f δ hf
  fin_cases j
  · exact witt_subspace_mem_lem_518 m CoreArithmeticNs2806.coreArithmeticDef_472
  · exact witt_subspace_mem_lem_518 m CoreArithmeticNs2806.mvpolyPolyDerivDef

theorem witt_subspace_eq_of_mvpoly_poly_lem_42 (h_step_hyp_57370 : WittSubspaceNs1074) (d r m A : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    matrixLinearDef_244 p K d r m i (mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ A *
        IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (h i))) =
      IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (mvpolyPolyMvpolyDef_404 K d r A h i) := by
  have e1 : mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ A * IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (h i)) =
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ A * aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (h i)) := by
    rw [map_mul, map_pow]; rfl
  rw [e1, (h_step_hyp_57370 p K d r m 0 (fun _ _ => 0) i).2.1, mvpolyPolyMvpolyDef_404, mvpolyPolyMvpolyDef_162, map_mul, map_pow, rename_X,
    witt_subspace_eq_of_mvpoly_poly_lem_162]
  congr 3
  congr 1
  funext j
  fin_cases j <;> simp

end card_eq_lem_300

section matrix_eq_zero_lem_164
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_le_lem_666 (h_step_hyp_57370 : WittSubspaceNs1074) (d r m : ℕ) (i : Fin d) (x : ℝ) :
    (IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 x).map (matrixLinearDef_244 p K d r m i).toLinearMap ≤ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (h_step_hyp_57370 p K d r m 0 (fun _ _ => 0) i).2.2 1 x Q hQ

theorem submodule_mem_of_witt_mvpoly_lem_6 (h_step_hyp_57370 : WittSubspaceNs1074) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K))
    (i : Fin d) (S : Set (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (a b : ℝ) {x : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hx : x ∈ Submodule.span K S * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 a ⊔ submoduleDef_232 p K r m k (ρ i) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 b) :
    matrixLinearDef_244 p K d r m i x ∈ Submodule.span K ((matrixLinearDef_244 p K d r m i).toLinearMap '' S) * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 a ⊔
      submoduleDef_148 p K d r m k ρ * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 b := by
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := witt_subspace_mem_of_submodule_lem_20 (matrixLinearDef_244 p K d r m i) hu
    rw [Submodule.map_span] at this
    exact witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_le_lem_666 h_step_hyp_57370 d r m i a) this
  · exact witt_subspace_mem_of_submodule_lem_22 (h_step_hyp_57370 p K d r m k ρ i).1 (witt_subspace_le_lem_666 h_step_hyp_57370 d r m i b) (witt_subspace_mem_of_submodule_lem_20 _ core_arithmetic_eq_lem_15176)

theorem submodule_mem_of_witt_mvpoly_lem_2 (h_step_hyp_57370 : WittSubspaceNs1074) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K))
    (i : Fin d) (G : ℕ) (x : ℝ) {Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hQ : Q ∈ (Submodule.span K {mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead ^ G} ⊔ submoduleDef_232 p K r m k (ρ i)) *
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 x) :
    matrixLinearDef_244 p K d r m i Q ∈ (Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (X (CoreArithmeticNs2806.lead, i)) ^ G} ⊔
      submoduleDef_148 p K d r m k ρ) * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 x := by
  refine witt_subspace_mem_of_submodule_lem_22 ?_ (witt_subspace_le_lem_666 h_step_hyp_57370 d r m i x) (witt_subspace_mem_of_submodule_lem_20 (matrixLinearDef_244 p K d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (h_step_hyp_57370 p K d r m k ρ i).1
  rw [AlgHom.toLinearMap_apply, map_pow, mvpolyPolyDef_868, (h_step_hyp_57370 p K d r m k ρ i).2.1, rename_X]

omit [Fact p.Prime] in
theorem witt_subspace_mem_of_submodule_lem_24 {ι κ φ : Type} {n k : ℕ} {rr : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n} {j : ℕ} {x : CoreArithmeticNs16 K fun _ : ι => n}
    (h1 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) (h2 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U j) *
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic2.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem witt_subspace_prop_of_witt_mvpoly_lem_54 {d r m k : ℕ} (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K))
    (τ : CoreArithmeticNs2806 r → ℝ) (γ : ℕ → ℝ) (E : ℕ → ℕ) {c γ₀ : ℝ} (hk : d * (E 0 + c) ≤ (k : ℝ))
    (hγ : d * γ₀ ≤ γ 0) (g : Fin d → CoreArithmeticNs16 K (wittSubspaceDef_56 d r m))
    (hg : ∀ i, g i ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 c ∧ g i ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K (fun x => τ x.1) γ₀ ∧
      g i ∈ (Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (X (CoreArithmeticNs2806.lead, i)) ^ E 0} ⊔ submoduleDef_148 p K d r m k ρ) *
        IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 c) :
    ∏ i, g i ∈ submoduleWittMvpolyDef_10 p K d r m k ρ τ γ E 1 := by
  classical
  have hG : (0 : ℝ) ≤ E 0 := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (X (CoreArithmeticNs2806.lead, i)) ^ E 0} ≤
      IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 (E 0 : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (witt_subspace_mem_lem_182 (abs_mem_lem_232 (witt_subspace_mem_lem_518 m (CoreArithmeticNs2806.lead, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (X (CoreArithmeticNs2806.lead, i)) ^ E 0} *
        IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 c ⊔ submoduleDef_148 p K d r m k ρ * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 c := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_148 p K d r m k ρ) _ g (β := (E 0 : ℝ) + c)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (X (CoreArithmeticNs2806.lead, i)) ^ E 0 =
      (∏ i, IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (X (norm_iff_lem r 0, i))) ^ E 0 := by
    rw [Finset.prod_pow]; rfl
  refine witt_subspace_mem_of_submodule_lem_24 (j := 0) ?_ ?_ fun f => ?_
  · refine witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg core_arithmetic_exists_lem_828 hG]
  · refine witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ g _ fun i _ => (hg i).2.1) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hγ
  · obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (witt_subspace_mem_of_submodule_lem_22 ?_ (witt_subspace_mem_lem_394 (by nlinarith [mul_nonneg core_arithmetic_exists_lem_828 hG])) hu)
      (witt_subspace_mem_of_submodule_lem_22 (le_sup_right.trans le_sup_left) (witt_subspace_mem_lem_394 (by linarith)) core_arithmetic_eq_lem_15176)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end matrix_eq_zero_lem_164

theorem witt_subspace_le_lem_780 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * IsCardLePred44 1 q r s l m κ ≤ IsCardLePred44 d q r s l m κ ∧
    2 * wittMvpolyPolyDef_10 q r s l m κ + wittSubspaceDef_568 r s l m + κ + wittSubspaceDef_772 q s l m ≤ IsCardLePred44 1 q r s l m κ / 2 ∧
    wittSubspaceDef_852 s l m + 2 * wittMvpolyPolyDef_10 q r s l m κ ≤ IsCardLePred44 1 q r s l m κ := by
  have hB : absDef_218 1 q s l m κ (1 + 1) ≤ absDef_218 d q s l m κ (d + 1) := by
    simp only [absDef_218]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ absDef_218 1 q s l m κ (1 + 1) := by
    simp only [absDef_218, absDef_384]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : wittSubspaceDef_852 s l m ≤ wittSubspaceDef_772 q s l m := by
    unfold wittSubspaceDef_772 wittSubspaceDef_242; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_le_hyp_8330 : wittSubspaceDef_568 r s l m ≤ r * wittSubspaceDef_902 s l m := by
    have h1 : wittSubspaceDef_568 r s l m ≤ r * (MatrixLinearNs1090 m * l) := by
      unfold wittSubspaceDef_568
      calc MatrixLinearNs1090 m * ((r - 1) * l - (s + 1) * r) ≤ MatrixLinearNs1090 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (MatrixLinearNs1090 m * l) := by ring
    have h2 : MatrixLinearNs1090 m * l ≤ wittSubspaceDef_902 s l m := by
      unfold wittSubspaceDef_902 IsCoeffNatDegTotDegLePred
      have e : 2 * MatrixLinearNs1090 m * (l + s) = MatrixLinearNs1090 m * l + (MatrixLinearNs1090 m * l + 2 * MatrixLinearNs1090 m * s) := by ring
      calc MatrixLinearNs1090 m * l ≤ 2 * MatrixLinearNs1090 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * MatrixLinearNs1090 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1) with hX₁
  have h_step_hyp_51420 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_le_hyp_8214 : wittSubspaceDef_568 r s l m ≤ r ^ 4 * X₁ := h_le_hyp_8330.trans (Nat.mul_le_mul h_step_hyp_51420 (by omega))
  have h_le_hyp_14620 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have h_eq_hyp_1520 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : IsCardLePred44 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [IsCardLePred44, hX₁]; ring
  have hSd : IsCardLePred44 d q r s l m κ = 100 * d * q * r ^ 4 *
      (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold wittMvpolyPolyDef_10; rw [hS1]; omega
  · unfold wittMvpolyPolyDef_10; rw [hS1]; omega

end WittSubspaceNs244

open WittSubspaceNs244 in
theorem witt_subspace_eq_lem_1622 : WittSubspaceNs244 := by
  intro _ _ _ _ _ _ _ _ h_step_hyp_19804 h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 h_step_hyp_57370 q s l m κ d r k hd hq hr hl hk p _ _ L h δ hh τ hτ
  classical
  obtain ⟨hS, hS2, val_fld_3972⟩ := witt_subspace_le_lem_780 (s := s) (l := l) (m := m) (κ := κ) hd hq hr
  have schemes_curves_mem_lem_272 : IsCardLePred44 1 q r s l m κ ≤ k := (Nat.le_mul_of_pos_left _ hd).trans (hS.trans hk)
  set ρ := L.primePrimeDef r (wittSubspaceDef_242 q m)
  set c : ℝ := 2 * (wittMvpolyPolyDef_10 q r s l m κ : ℝ) with hc
  set γ₀ : ℝ := (wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta
  let y : Fin d → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m) := fun i => mvpolyPolyDef_868 p _ r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (h i))
  let S : Fin d → Set (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)) := fun i =>
    wittMvpolyDef_22 p (MatrixLinearNs370.AlgClosureLoc6 p) r m k (wittSubspaceDef_852 s l m) c γ₀ τ (ρ i)
  have matrix_linear_le_lem_796 : ∀ i, y i ∈ Submodule.span _ (S i) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (wittSubspaceDef_568 r s l m + (κ : ℝ)) ⊔
      submoduleDef_232 p _ r m k (ρ i) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 c := by
    intro i
    obtain ⟨n, ArtinGaloisNs1088, A, h1, h2⟩ := h_step_hyp_19804 h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 q s l m κ r k hq hr hl schemes_curves_mem_lem_272 p (MatrixLinearNs370.AlgClosureLoc6 p) (L.lead i)
      (L.root i) (L.witt_fld_2 i 0) (L.witt_fld_2 i 1) (L.witt_fld_2 i 2) (L.matrix_eq_lem_2896 i) (L.inj_coeff_eq_fld i)
      (L.poly_coeff_val_iff_lem i 0) (L.poly_coeff_val_iff_lem i 1) (L.poly_coeff_val_iff_lem i 2) (h i) (δ i) (hh i).1 (hh i).2.1 (hh i).2.2
    exact submodule_mem_of_witt_mvpoly_lem (witt_subspace_mem_lem_518 m CoreArithmeticNs2806.beta) ArtinGaloisNs1088 A h1
      fun j => ⟨(h2 j).1, (h2 j).2.2.2, (h2 j).2.1, (h2 j).2.2.1 τ hτ⟩
  have IsPolyCoeffNatDegLePred6 : ∀ i, y i ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (wittSubspaceDef_772 q s l m + (κ : ℝ)) := by
    intro i
    refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_518 m CoreArithmeticNs2806.coreArithmeticDef_472) _)
      (witt_subspace_mem_of_mvpoly_poly_lem_54 (h i) (hh i).1.totalDegree_le)) ?_
    · have : ((δ i : ℕ) : ℝ) ≤ κ := by exact_mod_cast (hh i).2.1
      linarith
  have h_step_hyp_19802 : ∀ i, matrixLinearDef_244 p _ d r m i (y i) ∈
      Submodule.span _ ((matrixLinearDef_244 p _ d r m i).toLinearMap '' S i) *
        IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) _ 1 (wittSubspaceDef_568 r s l m + (κ : ℝ)) ⊔
      submoduleDef_148 p _ d r m k ρ * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) _ 1 c := fun i =>
    submodule_mem_of_witt_mvpoly_lem_6 h_step_hyp_57370 d r m k ρ i (S i) _ _ (matrix_linear_le_lem_796 i)
  have hF : IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) _ (IsMvpolyPolyProdLePred (MatrixLinearNs370.AlgClosureLoc6 p) d r (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) h δ 0) =
      ∏ i, matrixLinearDef_244 p _ d r m i (y i) := by
    rw [Finset.prod_congr rfl fun i _ => witt_subspace_eq_of_mvpoly_poly_lem_42 h_step_hyp_57370 d r m (wittSubspaceDef_772 q s l m) h i, ← map_prod]
    congr 1
    simp [IsMvpolyPolyProdLePred]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : (0 : ℝ) ≤ wittSubspaceDef_568 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ wittSubspaceDef_772 q s l m := Nat.cast_nonneg _
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_submodule_hyp_62 : ∀ i, Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) ((matrixLinearDef_244 p _ d r m i).toLinearMap '' S i) ≤
      IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) _ 1 c := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (h_step_hyp_57370 p _ d r m k ρ i).2.2 1 c Q hQ.2.1)
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_148 p _ d r m k ρ)
    (fun i => Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) ((matrixLinearDef_244 p _ d r m i).toLinearMap '' S i))
    (fun i => matrixLinearDef_244 p _ d r m i (y i)) (β := c + wittSubspaceDef_568 r s l m + κ + wittSubspaceDef_772 q s l m)
    (by linarith) (by linarith) (by linarith) h_submodule_hyp_62 h_step_hyp_19802
    (fun i => (h_step_hyp_57370 p _ d r m k ρ i).2.2 1 _ _ (IsPolyCoeffNatDegLePred6 i)) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have zmodZmodDef_176 : ∏ i, Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) ((matrixLinearDef_244 p _ d r m i).toLinearMap '' S i) ≤
      submoduleWittMvpolyDef_10 p (MatrixLinearNs370.AlgClosureLoc6 p) d r m k ρ τ (absDef_528 d q r s l m κ τ) (absDef_218 d q s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    have hN : d * (wittSubspaceDef_852 s l m + 2 * wittMvpolyPolyDef_10 q r s l m κ) ≤ k := (Nat.mul_le_mul_left d val_fld_3972).trans (hS.trans hk)
    refine witt_subspace_prop_of_witt_mvpoly_lem_54 ρ τ _ _ (c := c) (γ₀ := γ₀) ?_ le_rfl g fun i => ?_
    · show (d : ℝ) * ((wittSubspaceDef_852 s l m : ℕ) + c) ≤ k
      rw [hc]; exact_mod_cast hN
    · obtain ⟨Q, hQ, h_eq_hyp_8364⟩ := hg (Finset.mem_univ i)
      rw [← h_eq_hyp_8364]
      exact ⟨(h_step_hyp_57370 p _ d r m k ρ i).2.2 1 c Q hQ.2.1, (h_step_hyp_57370 p _ d r m k ρ i).2.2 τ γ₀ Q hQ.2.2,
        submodule_mem_of_witt_mvpoly_lem_2 h_step_hyp_57370 d r m k ρ i _ _ hQ.1⟩
  have hN : d * (2 * wittMvpolyPolyDef_10 q r s l m κ + wittSubspaceDef_568 r s l m + κ + wittSubspaceDef_772 q s l m) ≤ IsCardLePred44 d q r s l m κ / 2 :=
    (Nat.mul_le_mul_left d hS2).trans ((Nat.mul_div_le_mul_div_assoc d _ 2).trans (Nat.div_le_div_right hS))
  have hR : (d : ℝ) * (c + wittSubspaceDef_568 r s l m + κ + wittSubspaceDef_772 q s l m) ≤ ((IsCardLePred44 d q r s l m κ / 2 : ℕ) : ℝ) := by
    rw [hc]; exact_mod_cast hN
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, huv⟩ := Submodule.mem_sup.1 hP
  rw [hF, ← huv]
  refine add_mem (witt_subspace_mem_of_submodule_lem_22 (zmodZmodDef_176.trans le_sup_left) (witt_subspace_mem_lem_394 ?_) hu)
    (witt_subspace_mem_of_submodule_lem_22 le_sup_right (witt_subspace_mem_lem_394 hR) core_arithmetic_eq_lem_15176)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828) hR

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
