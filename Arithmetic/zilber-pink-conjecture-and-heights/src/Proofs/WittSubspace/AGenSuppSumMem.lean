import Proofs.MatrixLinear.AMatrixLinearLePart2
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54Part2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

namespace WittSubspaceGenNs2

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem supp_sum_mem_lem_24 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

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

theorem witt_subspace_mem_of_submodule_lem_8 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P : CoreArithmeticNs16 K dep} (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) :
    P ∈ M * IsSubmoduleAbsLePred p dep K ω y :=
  witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_mem_lem_394 h) hP

theorem submodule_mem_lem_314 (M : Submodule K (CoreArithmeticNs16 K dep)) {P : CoreArithmeticNs16 K dep} (hP : P ∈ M) : P ∈ M * IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (witt_subspace_mem_lem_580 (p := p) (ω := ω))

theorem sum_prod_mem_lem_224 {α : Type} (S : Finset α) (f : α → CoreArithmeticNs16 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (c i)) : ∏ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact witt_subspace_mem_lem_190 (h j (Finset.mem_insert_self _ _)) (ih fun i mvpolyPolyMvpolyDef_162 => h i (Finset.mem_insert_of_mem mvpolyPolyMvpolyDef_162))

end gen

section IsAbsExistsPred358
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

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
    refine ⟨Submodule.mul_le.2 fun x hx z hz => witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (hA j hx) (h_step_hyp_39254 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, core_arithmetic_le_lem_5742, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, h_step_hyp_19990⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_hyp_1960 : x1 ∈ IsSubmoduleAbsLePred p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v core_arithmetic_eq_lem_15176 => witt_subspace_mem_lem_190 (h_step_hyp_39254 hu) core_arithmetic_eq_lem_15176) hx1
    have e1 : y j * (x1 + core_arithmetic_le_lem_5742) = core_arithmetic_le_lem_1694 * x1 + y2 * x1 + y j * core_arithmetic_le_lem_5742 := by rw [← h_step_hyp_19990]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact witt_subspace_mem_of_submodule_lem_8 _ (witt_subspace_mem_of_submodule_lem_28 _ _ hy1 hx1) (by push_cast; linarith)
    · exact witt_subspace_mem_of_submodule_lem_8 _ (witt_subspace_mem_of_submodule_lem_30 M hy2 h_mem_hyp_1960) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2972 hn])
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
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [witt_subspace_eq_lem_2694]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hU 0) _) (abs_mem_lem_232 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast witt_subspace_le_of_mvpoly_poly_lem_20 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem matrix_linear_mem_of_mvpoly_poly_lem_128 (M : Submodule K (CoreArithmeticNs16 K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : CoreArithmeticNs16 K dep}
    (hu : u ∈ IsSubmoduleAbsLePred p dep K ω e) (hu' : u' ∈ IsSubmoduleAbsLePred p dep K ω e) (hd : u - u' ∈ M * IsSubmoduleAbsLePred p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * IsSubmoduleAbsLePred p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ IsSubmoduleAbsLePred p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i mvpolyPolyMvpolyDef_162 => witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hu i) (abs_mem_lem_232 hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 mvpolyPolyMvpolyDef_162
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using witt_subspace_mem_of_submodule_lem_30 M hd hs

theorem matrix_linear_mem_of_ideal_lem_70 (M : Submodule K (CoreArithmeticNs16 K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → CoreArithmeticNs16 K dep)
    (hU : ∀ i, U i ∈ IsSubmoduleAbsLePred p dep K ω e) (hU' : ∀ i, U' i ∈ IsSubmoduleAbsLePred p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * IsSubmoduleAbsLePred p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * IsSubmoduleAbsLePred p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [witt_subspace_eq_lem_2694, witt_subspace_eq_lem_2694, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast witt_subspace_le_of_mvpoly_poly_lem_20 hh hs
  refine add_mem (witt_subspace_mem_of_submodule_lem_8 M (witt_subspace_mem_of_submodule_lem_30 M (matrix_linear_mem_of_mvpoly_poly_lem_128 M he (hU 0) (hU' 0) (hd 0) _) (abs_mem_lem_232 (hU 1) _)) ?_)
    (witt_subspace_mem_of_submodule_lem_8 M (witt_subspace_mem_of_submodule_lem_4 M (abs_mem_lem_232 (hU' 0) _) (matrix_linear_mem_of_mvpoly_poly_lem_128 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

end IsAbsExistsPred358

section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_mem_of_mvpoly_poly_lem_120 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : IsPolynomialRingsExistsPred102 p dep K f ∈ IsSubmoduleAbsLePred p dep K 1 δ :=
  WittSubspaceNs372.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 h0 hf)

theorem witt_subspace_eq_of_mvpoly_poly_lem_162 {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem witt_coeff_eq_lem_6 {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl

theorem coeff_eq_lem_96 {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : ArtinGaloisNs1088 p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  rw [IsPolynomialRingsExistsPred102, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ideal_eq_lem_354 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem mvpoly_poly_coeff_eq_lem_164 {r m : ℕ} (l : ArtinGaloisFramesNs r) : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X l) = (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l).coeff 0 ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  show (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]

variable (K) in
def mvpolyPolyDef_398 (r : ℕ) : Fin 2 → MvPolynomial (ArtinGaloisFramesNs r) K := ![X ArtinGaloisFramesNs.a, X ArtinGaloisFramesNs.c - X ArtinGaloisFramesNs.a]
variable (K) in
def mvpolyPolyDef_1030 (r : ℕ) : Fin 2 → MvPolynomial (ArtinGaloisFramesNs r) K := ![X ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * X ArtinGaloisFramesNs.absDef_20, X ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * X ArtinGaloisFramesNs.matrix_linear_eq_lem_4104]

theorem witt_subspace_eq_of_mvpoly_poly_lem_152 {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p K r m) (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) K h) = IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval (mvpolyPolyDef_1030 K r) h) := by
  have key : (ev K (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p K r m)).comp (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) K) =
      (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K).comp (aeval (mvpolyPolyDef_1030 K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, coeff_eq_lem_96]
    fin_cases i
    · simp only [matrixLinearDef_766, mvpolyPolyDef_1030, Fin.zero_eta, Matrix.cons_val_zero]
      rw [witt_coeff_eq_lem_6, map_mul, map_pow, ← witt_coeff_eq_lem_6, ← witt_coeff_eq_lem_6, map_mul, map_pow, mvpoly_poly_coeff_eq_lem_164, mvpoly_poly_coeff_eq_lem_164]
      ring
    · simp only [matrixLinearDef_766, mvpolyPolyDef_1030, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [witt_coeff_eq_lem_6, map_mul, map_pow, ← witt_coeff_eq_lem_6, ← witt_coeff_eq_lem_6, map_mul, map_pow, mvpoly_poly_coeff_eq_lem_164, mvpoly_poly_coeff_eq_lem_164]
      ring
  exact DFunLike.congr_fun key h

theorem mvpoly_poly_eq_lem_1538 (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (ArtinGaloisFramesNs r) K) = mvpolyPolyDef_398 K r 0 - mvpolyPolyDef_1030 K r 0 := by
  simp [rel, mvpolyPolyDef_398, mvpolyPolyDef_1030]

theorem mvpoly_poly_eq_lem_1240 (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (ArtinGaloisFramesNs r) K) = mvpolyPolyDef_398 K r 1 - mvpolyPolyDef_1030 K r 1 := by
  simp [rel, mvpolyPolyDef_398, mvpolyPolyDef_1030]
  ring

theorem witt_subspace_eq_of_mvpoly_poly_lem_304 {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    mvpolyPolyMvpolyDef_162 K d r h i = rename (fun y => (y, i)) (aeval (mvpolyPolyDef_398 K r) h) := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem_162, mvpolyPolyMvpolyDef_162]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [mvpolyPolyDef_398]

theorem witt_subspace_eq_lem_1952 {r : ℕ} (j : Fin 2) : (mvpolyPolyDef_398 K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

theorem witt_subspace_mem_lem_636 {r : ℕ} (j : Fin 2) : (mvpolyPolyDef_1030 K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)

theorem witt_subspace_mem_lem_496 {r m : ℕ} (j : Fin 2) : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyDef_398 K r j) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 1 := by
  simpa using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (dep := matrixLinearDef_134 r m) (fun _ => Nat.le_add_left 1 m) (witt_subspace_eq_lem_1952 (K := K) (r := r) j)

theorem witt_subspace_mem_lem_594 {r m : ℕ} (j : Fin 2) : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyDef_1030 K r j) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((r : ℝ) + 1) := by
  simpa using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (dep := matrixLinearDef_134 r m) (fun _ => Nat.le_add_left 1 m) (witt_subspace_mem_lem_636 (K := K) (r := r) j)

end copy

section coreArithmeticDef_352
variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_mem_of_mvpoly_poly_lem_30 (hR : ArtinGaloisNs2116) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_398 _ r) h) - IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_1030 _ r) h) ∈
      submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem_162, witt_subspace_eq_of_mvpoly_poly_lem_162]
  refine matrix_linear_mem_of_ideal_lem_70 _ (by positivity) _ _ (fun i => witt_subspace_mem_lem_182 (witt_subspace_mem_lem_496 i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => witt_subspace_mem_lem_594 i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show mvpolyPolyDef_398 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r ((fun i => i) ⟨0, by omega⟩) - mvpolyPolyDef_1030 _ r ((fun i => i) ⟨0, by omega⟩) =
      mvpolyPolyDef_398 _ r 0 - mvpolyPolyDef_1030 _ r 0 from rfl, ← mvpoly_poly_eq_lem_1538]
    exact submodule_mem_lem_314 _ (hR p r m k 2 hk)
  · rw [show mvpolyPolyDef_398 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r ((fun i => i) ⟨1, by omega⟩) - mvpolyPolyDef_1030 _ r ((fun i => i) ⟨1, by omega⟩) =
      mvpolyPolyDef_398 _ r 1 - mvpolyPolyDef_1030 _ r 1 from rfl, ← mvpoly_poly_eq_lem_1240, map_add]
    exact submodule_mem_lem_314 _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))

end coreArithmeticDef_352

section witt_subspace_mem_lem_504
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem witt_subspace_mem_lem_504 {Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)} (ω : ArtinGaloisFramesNs r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20}) A) (h2 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) A)
    (h3 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) B) (h4 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44}) B)
    (h5 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) 0) :
    Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω (ω ArtinGaloisFramesNs.absDef_20 * A + ω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * A + ω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * B + ω ArtinGaloisFramesNs.artinGaloisDef_44 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω ArtinGaloisFramesNs.absDef_20 * wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20} x + ω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} x + ω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} x +
      ω ArtinGaloisFramesNs.artinGaloisDef_44 * wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44} x + (∑ y, ω y) * wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω ArtinGaloisFramesNs.absDef_20) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 {ArtinGaloisFramesNs.absDef_20} x)
    have polynomial_rings_not_lem_24 := mul_nonneg (hω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} x)
    have convexMeasureDef_106 := mul_nonneg (hω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} x)
    have polynomial_rings_le_lem_1608 := mul_nonneg (hω ArtinGaloisFramesNs.artinGaloisDef_44) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 {ArtinGaloisFramesNs.artinGaloisDef_44} x)
    have polynomial_rings_le_lem_1756 := mul_nonneg hS (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) x)
    by_cases hx : x ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44} : Finset (ArtinGaloisFramesNs r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20} (ArtinGaloisFramesNs.absDef_20 : ArtinGaloisFramesNs r) = 1 := by simp [wittSubspaceDef_564]
        rw [this] at n1 ⊢; linarith
      · have : wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} (ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 : ArtinGaloisFramesNs r) = 1 := by simp [wittSubspaceDef_564]
        rw [this] at polynomial_rings_not_lem_24 ⊢; linarith
      · have : wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} (ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 : ArtinGaloisFramesNs r) = 1 := by simp [wittSubspaceDef_564]
        rw [this] at convexMeasureDef_106 ⊢; linarith
      · have : wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44} (ArtinGaloisFramesNs.artinGaloisDef_44 : ArtinGaloisFramesNs r) = 1 := by simp [wittSubspaceDef_564]
        rw [this] at polynomial_rings_le_lem_1608 ⊢; linarith
    · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) x = 1 := by
        show (if x ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ : Finset (ArtinGaloisFramesNs r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at polynomial_rings_le_lem_1756 ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine supp_iff_lem_50.2 fun a ha => ?_
  have e : deg_ne_lem p (fun x => ω ArtinGaloisFramesNs.absDef_20 * wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20} x + ω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} x + ω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} x +
      ω ArtinGaloisFramesNs.artinGaloisDef_44 * wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44} x + (∑ y, ω y) * wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) x) a =
      ω ArtinGaloisFramesNs.absDef_20 * deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20}) a + ω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a + ω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) a +
      ω ArtinGaloisFramesNs.artinGaloisDef_44 * deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44}) a + (∑ y, ω y) * deg_ne_lem p (wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) a := by
    simp only [supp_sum_mem_lem_24, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h1 a ha) (hω ArtinGaloisFramesNs.absDef_20)
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h2 a ha) (hω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)
  have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h3 a ha) (hω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10)
  have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h4 a ha) (hω ArtinGaloisFramesNs.artinGaloisDef_44)
  have linear_recurrence_eq_lem_372 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h5 a ha) hS
  have := sum_le_lem_1482 (p := p) hle a
  rw [e] at this
  linarith

end witt_subspace_mem_lem_504

theorem witt_subspace_le_lem_432 {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (MatrixLinearNs1090 m * (l + s)) + 2 * (MatrixLinearNs1090 m * (l + 2 * s * r)) ≤ matrixLinearDef_1506 r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : MatrixLinearNs1090 m * (l + 2 * s * r) ≤ MatrixLinearNs1090 m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (MatrixLinearNs1090 m * (l + s)) + 2 * (MatrixLinearNs1090 m * (l + 2 * s * r))
      ≤ 2 * (MatrixLinearNs1090 m * (l + s)) + 2 * (MatrixLinearNs1090 m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (MatrixLinearNs1090 m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (MatrixLinearNs1090 m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = matrixLinearDef_1506 r s l m := by unfold matrixLinearDef_1506; ring

def primeDef_80 (r s l m : ℕ) (τ : ArtinGaloisFramesNs r → ℝ) : ℝ :=
  τ ArtinGaloisFramesNs.absDef_20 * ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) + τ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) +
    τ ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * ((MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) + τ ArtinGaloisFramesNs.artinGaloisDef_44 * ((MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ)

def wittMvpolyDef_22 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : ArtinGaloisFramesNs r → ℝ) : Set (CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)) :=
  {Q | Q ∈ (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.IsSuppAbsLePred ^ (MatrixLinearNs1090 m * (l - (2 * s + 1)))} ⊔
      submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (matrixLinearDef_1506 r s l m) ∧
    Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (matrixLinearDef_1506 r s l m) ∧ Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ τ (primeDef_80 r s l m τ)}

section h_step_hyp_35588
variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_lem_988 (r m : ℕ) (j : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (matrixLinearDef_766 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m j) := by
  have hu : ∀ y : ArtinGaloisFramesNs r, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ) 1 m
      (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) y) := fun y =>
    (witt_subspace_mem_lem_172 (n := m + 1) Finset.univ y m).core_arithmetic_eq_lem_216 (by simp)
  fin_cases j
  · exact (((hu ArtinGaloisFramesNs.polynomial_rings_exists_lem_10).pow r).mul (hu ArtinGaloisFramesNs.absDef_20)).core_arithmetic_eq_lem_216 (by push_cast; ring)
  · exact (((hu ArtinGaloisFramesNs.artinGaloisDef_44).pow r).mul (hu ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)).core_arithmetic_eq_lem_216 (by push_cast; ring)

theorem submodule_mem_lem_174 (h_finite_hyp_214 : IsPrimeExistsPred64) (h_step_hyp_8816 : IsPrimeLePred112) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : matrixLinearDef_1506 r s l m ≤ k) (τ : ArtinGaloisFramesNs r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1))}
    (hx : x ∈ IsSubmoduleAbsIffPred14 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p _ r m) x ∈
      Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (wittMvpolyDef_22 p r s l m k τ) *
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (2 * matrixLinearDef_364 r s l m + ((r : ℝ) + 1) * δ) := by
  have mvpoly_poly_submodule_exists_lem_6 : IsSubmoduleAbsIffPred14 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (wittMvpolyDef_22 p r s l m k τ) *
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (2 * matrixLinearDef_364 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨ArtinGaloisNs1088, hE, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := h_finite_hyp_214 p r s l m P hr hl hp hP
    have hK := h_step_hyp_8816 p r s l m k P ArtinGaloisNs1088 hr hl hp hk hP hE
    have h_le_hyp_7034 := witt_subspace_mem_lem_504 (p := p) 1 (fun _ => zero_le_one) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402
    have h_le_hyp_14978 := witt_subspace_le_lem_432 s l m hr
    have h_step_hyp_29500 : ArtinGaloisNs1088 ∈ wittMvpolyDef_22 p r s l m k τ := by
      refine ⟨hK, witt_subspace_mem_lem_182 h_le_hyp_7034 ?_, witt_subspace_mem_lem_504 τ hτ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (MatrixLinearNs1090 m * (l + s)) + 2 * (MatrixLinearNs1090 m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (matrixLinearDef_1506 r s l m : ℝ) := by
        exact_mod_cast h_le_hyp_14978
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : ArtinGaloisFramesNs r, mvpolyPolyDef_868 p _ r m y ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := fun y => by
      show IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (X y) ∈ _
      simpa using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (dep := matrixLinearDef_134 r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) y)
    have hab : mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.artinGaloisDef_44 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (1 + 1) :=
      witt_subspace_mem_lem_190 (hX ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) (hX ArtinGaloisFramesNs.artinGaloisDef_44)
    have h_eq_hyp_3958 := WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (p := p) (dep := matrixLinearDef_134 r m) (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := matrixLinearDef_766 p _ r m) (witt_subspace_prop_lem_988 r m) hA
    rw [show (mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.artinGaloisDef_44) ^ matrixLinearDef_364 r s l m * ArtinGaloisNs1088 *
        ev (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p _ r m) A =
        ArtinGaloisNs1088 * ((mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.artinGaloisDef_44) ^ matrixLinearDef_364 r s l m *
          ev (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span h_step_hyp_29500) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hab _) h_eq_hyp_3958) ?_)
    push_cast; linarith
  exact mvpoly_poly_submodule_exists_lem_6 hx

end h_step_hyp_35588

section card_eq_lem_300
variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_mem_of_submodule_lem_20 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

theorem witt_subspace_mem_of_submodule_lem_24 {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n} {j : ℕ} {x : CoreArithmeticNs16 K fun _ : ι => n}
    (h1 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) (h2 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U j) *
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic2.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem witt_subspace_le_lem_1264 (h_step_hyp_57370 : WittSubspaceNs1074) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 x).map (matrixLinearDef_244 p _ d r m i).toLinearMap ≤
      IsSubmoduleAbsLePred p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (h_step_hyp_57370 p d r m k i).2.2 1 x Q hQ

theorem submodule_mem_lem_78 (h_step_hyp_57370 : WittSubspaceNs1074) (d r m k : ℕ) (i : Fin d) (S : Set (CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)))
    (a b : ℝ) {x : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)}
    (hx : x ∈ Submodule.span _ S * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 a ⊔ submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 b) :
    matrixLinearDef_244 p _ d r m i x ∈ Submodule.span _ ((matrixLinearDef_244 p _ d r m i).toLinearMap '' S) * IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 a ⊔
      submoduleDef_148 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k * IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 b := by
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := witt_subspace_mem_of_submodule_lem_20 (matrixLinearDef_244 p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_le_lem_1264 h_step_hyp_57370 d r m k i a) this
  · exact witt_subspace_mem_of_submodule_lem_22 (h_step_hyp_57370 p d r m k i).1 (witt_subspace_le_lem_1264 h_step_hyp_57370 d r m k i b) (witt_subspace_mem_of_submodule_lem_20 _ core_arithmetic_eq_lem_15176)

theorem submodule_mem_lem_18 (h_step_hyp_57370 : WittSubspaceNs1074) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)}
    (hQ : Q ∈ (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.IsSuppAbsLePred ^ G} ⊔ submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k) *
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 x) :
    matrixLinearDef_244 p _ d r m i Q ∈ (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (X (ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ G} ⊔
      submoduleDef_148 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k) * IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 x := by
  refine witt_subspace_mem_of_submodule_lem_22 ?_ (witt_subspace_le_lem_1264 h_step_hyp_57370 d r m k i x) (witt_subspace_mem_of_submodule_lem_20 (matrixLinearDef_244 p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (h_step_hyp_57370 p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, mvpolyPolyDef_868, (h_step_hyp_57370 p d r m k i).2.1, rename_X]

theorem witt_subspace_mem_lem_518 (d r m : ℕ) (y : ArtinGaloisFramesNs r × Fin d) :
    IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (X y) ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
  simpa using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (dep := primeDef_68 d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) y)

theorem witt_subspace_prop_of_submodule_lem {d r s l m κ k : ℕ} (τ : ArtinGaloisFramesNs r → ℝ)
    (hk : d * (matrixLinearDef_1506 r s l m + MatrixLinearNs1090 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_68 d r m))
    (hg : ∀ i, g i ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (matrixLinearDef_1506 r s l m) ∧
      g i ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) _ (fun x => τ x.1) (primeDef_80 r s l m τ) ∧
      g i ∈ (Submodule.span _ {IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (X (ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ (MatrixLinearNs1090 m * (l - (2 * s + 1)))} ⊔
        submoduleDef_148 p _ d r m k) * IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (matrixLinearDef_1506 r s l m)) :
    ∏ i, g i ∈ submodulePrimeDef_8 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k τ (artinGaloisDef_1432 d r s l m κ τ) (absSumAbsDef d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((MatrixLinearNs1090 m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (matrixLinearDef_1506 r s l m : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_14672 : (d : ℝ) * ((matrixLinearDef_1506 r s l m : ℝ) + ((MatrixLinearNs1090 m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)
      {IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (X (ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ (MatrixLinearNs1090 m * (l - (2 * s + 1)))} ≤
      IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 ((MatrixLinearNs1090 m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (witt_subspace_mem_lem_182 (abs_mem_lem_232 (witt_subspace_mem_lem_518 d r m (ArtinGaloisFramesNs.IsSuppAbsLePred, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)
      {IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (X (ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ (MatrixLinearNs1090 m * (l - (2 * s + 1)))} *
        IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (matrixLinearDef_1506 r s l m) ⊔ submoduleDef_148 p _ d r m k * IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (matrixLinearDef_1506 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_148 p _ d r m k) _ g (β := ((MatrixLinearNs1090 m * (l - (2 * s + 1)) : ℕ) : ℝ) + matrixLinearDef_1506 r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (X (ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ (MatrixLinearNs1090 m * (l - (2 * s + 1))) =
      (∏ i, IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (X (norm_lt_of_prime_lem r 0, i))) ^ absSumAbsDef d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine witt_subspace_mem_of_submodule_lem_24 (rr := submoduleDef_308 p _ d r m) (τ := fun x => τ x.1) (γ := artinGaloisDef_1432 d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (X (norm_lt_of_prime_lem r j, i))) ^ absSumAbsDef d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg core_arithmetic_exists_lem_828 hG]
  · refine witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, artinGaloisDef_1432, primeDef_80]
    push_cast; ring
  · obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (witt_subspace_mem_of_submodule_lem_22 ?_ (witt_subspace_mem_lem_394 (by nlinarith [mul_nonneg core_arithmetic_exists_lem_828 hG])) hu)
      (witt_subspace_mem_of_submodule_lem_22 (le_sup_right.trans le_sup_left) (witt_subspace_mem_lem_394 (by linarith)) core_arithmetic_eq_lem_15176)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end card_eq_lem_300

theorem witt_subspace_le_lem_408 {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (matrixLinearDef_1506 r s l m + 2 * matrixLinearDef_364 r s l m + (r + 1) * δ) ≤ polynomial_rings_eq_lem_3802 d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : matrixLinearDef_1506 r s l m = 36 * (r ^ 4 * (MatrixLinearNs1090 m * (l + s))) := by unfold matrixLinearDef_1506; ring
  have hg : matrixLinearDef_364 r s l m ≤ r ^ 4 * (MatrixLinearNs1090 m * l) := by
    unfold matrixLinearDef_364
    calc MatrixLinearNs1090 m * ((r - 1) * l - s * r) ≤ MatrixLinearNs1090 m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (MatrixLinearNs1090 m * l) := by ring
      _ ≤ r ^ 4 * (MatrixLinearNs1090 m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (MatrixLinearNs1090 m * l) ≤ r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (MatrixLinearNs1090 m * (l + s)) ≤ r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h_step_hyp_40434 : κ + 1 ≤ SchemesCurvesNs400 d κ (d + 1) := by
    unfold SchemesCurvesNs400
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * SchemesCurvesNs400 d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) h_step_hyp_40434)
  have e2 : polynomial_rings_eq_lem_3802 d r s l m κ / 2 = d * (50 * (r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1))) + 50 * r ^ 4 * SchemesCurvesNs400 d κ (d + 1)) := by
    unfold polynomial_rings_eq_lem_3802
    rw [show 100 * d * r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1))) + 50 * r ^ 4 * SchemesCurvesNs400 d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem witt_subspace_le_lem_1118 {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (matrixLinearDef_1506 r s l m + MatrixLinearNs1090 m * (l - (2 * s + 1))) ≤ polynomial_rings_eq_lem_3802 d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : matrixLinearDef_1506 r s l m = 36 * (r ^ 4 * (MatrixLinearNs1090 m * (l + s))) := by unfold matrixLinearDef_1506; ring
  have h0 : MatrixLinearNs1090 m * (l - (2 * s + 1)) ≤ r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (MatrixLinearNs1090 m * (l + s)) ≤ r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : polynomial_rings_eq_lem_3802 d r s l m κ = d * (100 * (r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1))) + 100 * (r ^ 4 * SchemesCurvesNs400 d κ (d + 1))) := by
    unfold polynomial_rings_eq_lem_3802; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

end WittSubspaceGenNs2

open WittSubspaceGenNs2 in
theorem matrix_linear_eq_lem_1334 : IsMvpolyPolyPrimeLePred58 := by
  intro h_step_hyp_46810 hR h_step_hyp_57370 h_finite_hyp_214 h_step_hyp_8816 s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ h_eq_hyp_6184 τ hτ
  obtain ⟨norm_le_lem_480, -, h_step_hyp_59476⟩ := h_step_hyp_46810 s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have h_le_hyp_14978 : matrixLinearDef_1506 r s l m ≤ k := by omega
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have matrix_linear_le_lem_796 : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_398 _ r) h) ∈
      Submodule.span _ (wittMvpolyDef_22 p r s l m k τ) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (2 * matrixLinearDef_364 r s l m + ((r : ℝ) + 1) * δ) ⊔
        submoduleDef_232 p _ r m k * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := submodule_mem_lem_174 h_finite_hyp_214 h_step_hyp_8816 hr hl hrp h_le_hyp_14978 τ hτ δ h_eq_hyp_6184
    rw [witt_subspace_eq_of_mvpoly_poly_lem_152] at hE
    rw [← sub_add_cancel (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_398 _ r) h)) (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_1030 _ r) h))]
    exact add_mem (Submodule.mem_sup_right (witt_subspace_mem_of_mvpoly_poly_lem_30 hR r m k schemes_curves_mem_lem_272 h δ htd)) (Submodule.mem_sup_left hE)
  have h_nat_deg_hyp_56 : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_398 _ r) h) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (δ * 1) := by
    rw [witt_subspace_eq_of_mvpoly_poly_lem_162]; exact witt_subspace_mem_of_mvpoly_poly_lem_32 zero_le_one _ (fun j => witt_subspace_mem_lem_496 j) h δ htd
  have hyi : ∀ i, IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (mvpolyPolyMvpolyDef_162 _ d r h i) =
      matrixLinearDef_244 p _ d r m i (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_398 _ r) h)) := fun i => by
    rw [witt_subspace_eq_of_mvpoly_poly_lem_304]; exact ((h_step_hyp_57370 p d r m k i).2.1 _).symm
  have h_mem_hyp_2840 : IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ 0) =
      ∏ i, matrixLinearDef_244 p _ d r m i (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_398 _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [IsMvpolyPolyProdLePred]
  rw [h_mem_hyp_2840]
  have hg0 : (0 : ℝ) ≤ matrixLinearDef_364 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ matrixLinearDef_1506 r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have prop_fld_1244 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_eq_hyp_1956 := mul_nonneg hr0 prop_fld_1244
  have h_submodule_hyp_62 : ∀ i, Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ((matrixLinearDef_244 p _ d r m i).toLinearMap '' wittMvpolyDef_22 p r s l m k τ) ≤
      IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (matrixLinearDef_1506 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (h_step_hyp_57370 p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_148 p _ d r m k) (fun i => Submodule.span _ ((matrixLinearDef_244 p _ d r m i).toLinearMap '' wittMvpolyDef_22 p r s l m k τ))
    (fun i => matrixLinearDef_244 p _ d r m i (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ (aeval (mvpolyPolyDef_398 _ r) h)))
    (β := (matrixLinearDef_1506 r s l m : ℝ) + (2 * matrixLinearDef_364 r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) h_submodule_hyp_62
    (fun i => submodule_mem_lem_78 h_step_hyp_57370 d r m k i _ _ _ matrix_linear_le_lem_796) (fun i => (h_step_hyp_57370 p d r m k i).2.2 1 _ _ h_nat_deg_hyp_56) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (witt_subspace_le_lem_408 s l m κ δ hd hr hδ)
  push_cast at hb
  have zmodZmodDef_176 : ∏ i, Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ((matrixLinearDef_244 p _ d r m i).toLinearMap '' wittMvpolyDef_22 p r s l m k τ) ≤
      submodulePrimeDef_8 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k τ (artinGaloisDef_1432 d r s l m κ τ) (absSumAbsDef d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finset_prod] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine witt_subspace_prop_of_submodule_lem τ ((witt_subspace_le_lem_1118 s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h_eq_hyp_8364⟩ := hg (Finset.mem_univ i)
    rw [← h_eq_hyp_8364]
    exact ⟨(h_step_hyp_57370 p d r m k i).2.2 1 _ Q hQ.2.1, (h_step_hyp_57370 p d r m k i).2.2 τ _ Q hQ.2.2, submodule_mem_lem_18 h_step_hyp_57370 d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (witt_subspace_mem_of_submodule_lem_22 (zmodZmodDef_176.trans le_sup_left) (witt_subspace_mem_lem_394 ?_) hu) (witt_subspace_mem_of_submodule_lem_22 le_sup_right (witt_subspace_mem_lem_394 ?_) core_arithmetic_eq_lem_15176)
  · nlinarith [mul_nonneg core_arithmetic_exists_lem_828 hK0]
  · nlinarith

end Arithmetic2.A
