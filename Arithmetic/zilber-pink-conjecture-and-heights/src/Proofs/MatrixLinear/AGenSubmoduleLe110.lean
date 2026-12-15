import Proofs.MatrixLinear.AMatrixLinearLePart2
import Proofs.CoreArithmetic.WittSubspaceNs70CoreArithmeticLe
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submodule_le_lem_110 (ω : ι → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

theorem matrix_linear_mem_lem_1824 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem sum_prod_mem_lem_188 {σ : Type} (s : Finset σ) (f : σ → CoreArithmeticNs16 K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using submodule_le_lem_110 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_mem_lem_190 (h a (Finset.mem_insert_self a s)) (ih fun i mvpolyPolyMvpolyDef_162 => h i (Finset.mem_insert_of_mem mvpolyPolyMvpolyDef_162))

theorem matrix_linear_mem_of_mvpoly_poly_lem_188 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] CoreArithmeticNs16 K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ IsSubmoduleAbsLePred p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ IsSubmoduleAbsLePred p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← IsPolyCoeffNatDegLePred6, Finset.sum_mul]
  exact sum_prod_mem_lem_188 _ _ _ fun i _ => by rw [map_pow]; exact abs_mem_lem_232 (hX i) (e i)

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_5694 (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) (k : ℕ) :
    deg_ne_lem p ω (Finsupp.single v k) = k * (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem matrix_linear_mem_lem_304 (ω : ι → ℝ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K ω (ω l) := by
  have core_arithmetic_eq_lem_15176 : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), core_arithmetic_eq_lem_15176⟩ : ConvexMeasureNs106 (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [IsPolynomialRingsExistsPred102, aeval_X, WittSubspaceNs882.witt_coeff_eq_lem_34 (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) core_arithmetic_eq_lem_15176]
    rfl
  rw [e]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (matrix_linear_eq_lem_5694 (p := p) ω _ _).trans ?_
  simp only [val_iff_lem_160, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end gen

section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem matrix_linear_mem_of_mvpoly_poly_lem_62 (ω : ArtinGaloisFramesNs r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (ArtinGaloisFramesNs.a, i) ≤ M) (hc : ω (ArtinGaloisFramesNs.c, i) ≤ M) :
    IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K (mvpolyPolyMvpolyDef_162 K d r h i) ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) K ω (δ * M) := by
  refine matrix_linear_mem_of_mvpoly_poly_lem_188 ((IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K).comp (aeval ![X (ArtinGaloisFramesNs.a, i), X (ArtinGaloisFramesNs.c, i) - X (ArtinGaloisFramesNs.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using matrix_linear_mem_lem_1824 ha (matrix_linear_mem_lem_304 (p := p) (K := K) (m := m) ω (ArtinGaloisFramesNs.a, i))
  · simpa using Submodule.sub_mem _ (matrix_linear_mem_lem_1824 hc (matrix_linear_mem_lem_304 (p := p) (K := K) (m := m) ω (ArtinGaloisFramesNs.c, i)))
      (matrix_linear_mem_lem_1824 ha (matrix_linear_mem_lem_304 (p := p) (K := K) (m := m) ω (ArtinGaloisFramesNs.a, i)))

theorem sum_mem_lem_296 (ω : ArtinGaloisFramesNs r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K (matrixLinearDef_94 K d r κ δ i) ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) K ω
      (δ * ω (ArtinGaloisFramesNs.c, i) + (mvpolyPolyDef_1000 d κ i : ℝ) * (ω (ArtinGaloisFramesNs.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (ArtinGaloisFramesNs.c, i'))) := by
  simp only [matrixLinearDef_94, map_mul, map_pow, map_prod]
  have hP := sum_prod_mem_lem_188 (p := p) (Finset.univ.erase i) (fun i' => IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K (X (ArtinGaloisFramesNs.c, i')))
    (fun i' => ω (ArtinGaloisFramesNs.c, i')) fun i' _ => matrix_linear_mem_lem_304 (p := p) (K := K) (m := m) ω (ArtinGaloisFramesNs.c, i')
  have := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (matrix_linear_mem_lem_304 (p := p) (K := K) (m := m) ω (ArtinGaloisFramesNs.c, i)) δ)
    (abs_mem_lem_232 (matrix_linear_mem_lem_304 (p := p) (K := K) (m := m) ω (ArtinGaloisFramesNs.m, i)) (mvpolyPolyDef_1000 d κ i))) (abs_mem_lem_232 hP (mvpolyPolyDef_1000 d κ i))
  convert this using 2
  ring

theorem sum_lt_lem_28 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_mem_lem_124 {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem sum_le_lem_328 {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp

theorem sum_lt_of_mvpoly_poly_lem_2 (ω : ArtinGaloisFramesNs r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (ArtinGaloisFramesNs.a, i) ≤ M) (hc : ∀ i, ω (ArtinGaloisFramesNs.c, i) ≤ M)
    (hE : ∀ i, ω (ArtinGaloisFramesNs.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (ArtinGaloisFramesNs.c, i') ≤ E) (j : ℕ) :
    IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K (IsMvpolyPolyProdLePred K d r h κ δ j) ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (mvpolyPolyDef_1000 d κ i : ℝ)) := by
  rw [IsMvpolyPolyProdLePred, map_mul, map_prod, map_prod]
  have h1 := sum_prod_mem_lem_188 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K (mvpolyPolyMvpolyDef_162 K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => matrix_linear_mem_of_mvpoly_poly_lem_62 ω h hh i (ha i) (hc i)
  have h2 := sum_prod_mem_lem_188 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K (matrixLinearDef_94 K d r κ δ i)) (fun i => (δ : ℝ) * M + (mvpolyPolyDef_1000 d κ i : ℝ) * E)
    fun i _ => matrix_linear_mem_lem_1824 (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (sum_mem_lem_296 ω κ δ i)
  refine matrix_linear_mem_lem_1824 (le_of_eq ?_) (witt_subspace_mem_lem_190 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, sum_le_lem_328, ← Finset.sum_mul]
  ring

end F

theorem matrix_linear_exists_lem_922 : IsMvpolyPolyPrimeLePred50 := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 h_lt_hyp_170
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (mvpolyPolyDef_1000 d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (SchemesCurvesNs400 d κ (k + 1) : ℝ) :=
    sum_lt_lem_28 h_lt_hyp_170 (fun k => (SchemesCurvesNs400 d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := sum_lt_of_mvpoly_poly_lem_2 (p := p) (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (r := r) (m := m) (1 : ArtinGaloisFramesNs r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [sum_mem_lem_124 hd]; linarith) (j + 1)
    refine matrix_linear_mem_lem_1824 ?_ H
    rw [hsum]
    have h1 := abs_sum_le_lem_26 hd κ (j + 1)
    have h2 := core_arithmetic_le_lem_1054 hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := core_arithmetic_le_lem_6502 hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * SchemesCurvesNs400 d κ (d + 1) ≤ polynomial_rings_eq_lem_3802 d r s l m κ := by
      have core_arithmetic_eq_lem_23628 : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1)) core_arithmetic_eq_lem_23628
      unfold polynomial_rings_eq_lem_3802
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), SchemesCurvesNs400 d κ (k + 1) ≤ polynomial_rings_eq_lem_3802 d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), SchemesCurvesNs400 d κ (k + 1) : ℕ) : ℝ) ≤ (polynomial_rings_eq_lem_3802 d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ ArtinGaloisFramesNs.a) (max (τ ArtinGaloisFramesNs.b) (τ ArtinGaloisFramesNs.c)) := (hτ _).trans (le_max_left _ _)
    have H := sum_lt_of_mvpoly_poly_lem_2 (p := p) (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ ArtinGaloisFramesNs.a) (max (τ ArtinGaloisFramesNs.b) (τ ArtinGaloisFramesNs.c))) (E := ((d : ℝ) - 1) * τ ArtinGaloisFramesNs.c + τ ArtinGaloisFramesNs.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [sum_mem_lem_124 hd i]; linarith) (j + 1)
    refine matrix_linear_mem_lem_1824 ?_ H
    simp only [artinGaloisDef_1432]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ ArtinGaloisFramesNs.a) (max (τ ArtinGaloisFramesNs.b) (τ ArtinGaloisFramesNs.c)) ≤ d * κ * max (τ ArtinGaloisFramesNs.a) (max (τ ArtinGaloisFramesNs.b) (τ ArtinGaloisFramesNs.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith

end Arithmetic2.A
