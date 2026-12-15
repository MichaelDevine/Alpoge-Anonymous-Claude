module
public import Proofs.PolynomialRings.PolynomialRingsNs74MvpolyPolyStruct164
public import Proofs.PolynomialRings.PolynomialRingsNs74DerivSumEqPart2
public import Proofs.PolynomialRings.CoreArithmeticNs1128PolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open MvPolynomial AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Fintype (card)
open scoped Matrix

namespace MatrixLinearNs1430

theorem matrix_det_prod_eq_lem_72 {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

def mvpolyPolyMvpolyDef_62 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)

omit [Fintype γ] in
theorem deriv_coeff_eq_of_mvpoly_poly_lem_8 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (mvpolyPolyMvpolyDef_62 k f).coeff n = pderiv k (f.coeff n) := by
  simp only [mvpolyPolyMvpolyDef_62, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : PolynomialRingsNs1488 g f) : PolynomialRingsNs1488 g' f :=
  ⟨hf.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 hg (hf.2 k)⟩

omit [Fintype γ] in
theorem matrix_linear_prop_of_mvpoly_poly_lem_416 {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : PolynomialRingsNs1488 g f)
    (k : γ ⊕ Fin s) : PolynomialRingsNs1488 (2 * g) (mvpolyPolyMvpolyDef_62 k f) := by
  refine ⟨?_, fun n => by rw [deriv_coeff_eq_of_mvpoly_poly_lem_8]; exact deriv_prop_of_mvpoly_poly_lem_30 (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [deriv_coeff_eq_of_mvpoly_poly_lem_8, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_916 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 hP (mvpoly_poly_tot_deg_eq_lem_20 hQ)

def coreArithmeticDef_472 (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (mvpolyPolyMvpolyDef_62 k (𝒮.A l) * 𝒮.B - mvpolyPolyMvpolyDef_62 k 𝒮.B * 𝒮.A l) -
    mvpolyPolyMvpolyDef_62 k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)

def mvpolyPolyDerivDef {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  mvpolyPolyDef_1352 c t ϑ (𝒮.A l) * mvpolyPolyDef_1352 c t ϑ 𝒮.B * mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem convex_measure_ne_zero_of_norm_lem {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular2 c t ϑ)
    (l : σ ⊕ Fin r) : mvpolyPolyDerivDef 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, matrix_linear_eq_lem_10524⟩ := hreg
  have h := div_ne_zero_iff.1 (matrix_linear_eq_lem_10524 l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_988 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular2 c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ w l = (∑ k, w k * mvpolyPolyDef_1352 c t ϑ (coreArithmeticDef_472 𝒮 k l)) / mvpolyPolyDerivDef 𝒮 c t ϑ l := by
  obtain ⟨-, hW, matrix_linear_eq_lem_10524⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (matrix_linear_eq_lem_10524 l)
  rw [PolynomialRingsNs282.sum_eq_lem_216, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PolynomialRingsNs282.mvpolyPolyDerivDef_40, coreArithmeticDef_472, mvpolyPolyDerivDef, mvpolyPolyDef_1352, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    mvpolyPolyMvpolyDef_62] at hA hB hW ⊢
  field_simp
  ring

def matrixDef_808 {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * mvpolyPolyDef_1352 c t ϑ (coreArithmeticDef_472 𝒮 (.inl k) (.inl i)))
    fun j => mvpolyPolyDef_1352 c t ϑ (coreArithmeticDef_472 𝒮 (.inr j) (.inl i))

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_662 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.Regular2 c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (matrixDef_808 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / mvpolyPolyDerivDef 𝒮 c t ϑ (.inl i) := by
  rw [sum_eq_lem_988 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, matrixDef_808, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_exists_lem_172 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular2 c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.IsMvpolyPolySumExistsPred c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((matrixDef_808 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := convex_measure_ne_zero_of_norm_lem 𝒮 hreg
  constructor
  · intro h_mem_hyp_2074
    choose y y' hy using fun i' => h_mem_hyp_2074 (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have h_lt_hyp_276 : matrixDef_808 𝒮 c t ϑ z * R = Matrix.diagonal fun i => mvpolyPolyDerivDef 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [sum_eq_lem_662 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (matrixDef_808 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have diff_det_eq_of_matrix_lem_6 : (matrixDef_808 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [h_lt_hyp_276, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    apply diff_det_eq_of_matrix_lem_6
    rw [← Matrix.det_transpose, Matrix.transpose_mul, matrix_det_prod_eq_lem_72]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, core_arithmetic_eq_lem_7230 J, mul_zero]
  · rintro ⟨J, matrix_eq_zero_lem_168⟩ v
    set P := (matrixDef_808 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * mvpolyPolyDerivDef 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : matrixDef_808 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * mvpolyPolyDerivDef 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 matrix_eq_zero_lem_168), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [sum_eq_lem_662 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]

def wittSubspaceDef_20 (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (coreArithmeticDef_472 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (coreArithmeticDef_472 𝒮 (.inr j) (.inl i)))

def mvpolyPolyDef_1414 {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => wittSubspaceDef_20 𝒮 n i (J j)).det

theorem det_eq_lem_76 {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    mvpolyPolyDef_1352 (Sum.elim c fun p => z p.1 p.2) t ϑ (mvpolyPolyDef_1414 𝒮 J) = ((matrixDef_808 𝒮 c t ϑ z).submatrix id J).det := by
  rw [mvpolyPolyDef_1414, CoreArithmeticNs1128.PolynomialRingsNs726.polynomial_rings_eq_of_mvpoly_poly_lem_1328, AlgHom.map_det]
  congr 1
  ext i j
  have core_arithmetic_eq_lem_15176 : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [wittSubspaceDef_20, matrixDef_808, aeval_rename, core_arithmetic_eq_lem_15176, CoreArithmeticNs1128.PolynomialRingsNs726.polynomial_rings_eq_of_mvpoly_poly_lem_356]

theorem artin_galois_prop_of_mvpoly_poly_lem_376 {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : PolynomialRingsNs1488 g f) : PolynomialRingsNs1488 g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hf.2 k) e⟩

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_linear_prop_of_mvpoly_poly_lem_226 {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.PolynomialRingsNs10 ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : Bounded2 (12 * g + 5) ((optionEquivLeft ℤ _).symm (coreArithmeticDef_472 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have h_step_hyp_22144 : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), PolynomialRingsNs1488 (2 * g) f →
      Bounded2 (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (CoreArithmeticNs1128.PolynomialRingsNs726.polynomial_rings_prop_of_mvpoly_poly_lem_1116 hf)
  have h_tot_deg_le_hyp_12 := h_step_hyp_22144 _ (CoreArithmeticNs1128.PolynomialRingsNs726.poly_deriv_prop_of_mvpoly_lem hW)
  have h_sum_le_hyp_20 := h_step_hyp_22144 _ (CoreArithmeticNs1128.PolynomialRingsNs726.poly_deriv_prop_of_mvpoly_lem (hA l))
  have h_step_hyp_38314 := h_step_hyp_22144 _ (CoreArithmeticNs1128.PolynomialRingsNs726.poly_deriv_prop_of_mvpoly_lem hB)
  have h_eq_hyp_678 := h_step_hyp_22144 _ (matrix_linear_prop_of_mvpoly_poly_lem_416 hW k)
  have h_step_hyp_62032 := h_step_hyp_22144 _ (matrix_linear_prop_of_mvpoly_poly_lem_416 (hA l) k)
  have h_zmod_hyp_30 := h_step_hyp_22144 _ (matrix_linear_prop_of_mvpoly_poly_lem_416 hB k)
  have hA' := h_step_hyp_22144 _ (witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (hA l))
  have hB' := h_step_hyp_22144 _ (witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) hB)
  rw [coreArithmeticDef_472]
  simp only [map_sub, map_mul]
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_tot_deg_le_hyp_12 (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_62032 hB') (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_zmod_hyp_30 hA')))
    (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_eq_hyp_678 (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_sum_le_hyp_20 hB') (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_38314 hA'))))

theorem matrix_linear_prop_of_mvpoly_poly_lem_52 {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.PolynomialRingsNs10 ρ g)
    (J : σ → Fin n ⊕ Fin s) : PolynomialRingsNs1488 (card σ * (13 * g + 6 + card σ)) (mvpolyPolyDef_1414 𝒮 J) := by
  refine combinatorics_graph_prop_of_mvpoly_poly_lem_118 (det_card_prop_of_mvpoly_poly_lem_8 _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun k _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (matrix_linear_prop_of_mvpoly_poly_lem_226 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (matrix_linear_prop_of_mvpoly_poly_lem_226 𝒮 hsize _ _) _)

def specialise {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))

omit [Fintype γ] in
theorem matrix_linear_eq_lem_13146 {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (abelianHeightsDef_36 c t).comp (specialise z) = abelianHeightsDef_36 (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [specialise, abelianHeightsDef_36]) fun i => ?_
  rcases i with (k | p) | j <;> simp [specialise, abelianHeightsDef_36]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _

omit [Fintype γ] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_420 {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = mvpolyPolyDef_1352 c t Θ W := by
  unfold mvpolyPolyDef_1352
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [abelianHeightsDef_36]) fun i => ?_
  rcases i with k | j <;> simp [abelianHeightsDef_36]

omit [Fintype γ] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_330 {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs3096.IsMvpolyPolyPropPred4 c t Θ W) :
    ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf witt_subspace_prop_of_mvpoly_poly_lem_138 k
  have hcomp := matrix_linear_eq_lem_13146 z c t
  have h1 := artin_galois_exists_of_submodule_matrix_lem (f.map (specialise z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [mvpolyPolyDef_1352, Polynomial.eval₂_map, hcomp]; exact witt_subspace_prop_of_mvpoly_poly_lem_138) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1

theorem matrix_linear_prop_of_mvpoly_poly_lem_146 {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (witt_subspace_prop_of_mvpoly_poly_lem_138 : mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ W = 0)
    (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {h_step_hyp_47282 : E}
    (h_step_hyp_49882 : mvpolyPolyDef_1352 (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 W = 0) (hf₀ : mvpolyPolyDef_1352 (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 f ≠ 0) :
    mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have log_height_le_lem_26 := Polynomial.modByMonic_add_div f W
  have hR : mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ (f %ₘ W) = 0 := by
    have h1 := congrArg (mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ) log_height_le_lem_26
    simp only [mvpolyPolyDef_1352, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 witt_subspace_prop_of_mvpoly_poly_lem_138 hf ⊢
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, hf, zero_mul, add_zero] at h1
    exact h1
  have h_exists_hyp_278 : MatrixLinearNs402 (ArtinGaloisNs3096.primePrimeDef c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have h_step_hyp_40776 : ∀ k, abelianHeightsDef_36 (algebraMap ℚ E ∘ c) t₀ ((f %ₘ W).coeff k) = 0 := fun k =>
    CoreArithmeticNs1128.PolynomialRingsNs726.polynomial_rings_eq_zero_of_mvpoly_poly_lem_100 c T hT _ t₀ h_exists_hyp_278
      (artin_galois_exists_of_submodule_matrix_lem _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : mvpolyPolyDef_1352 (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 (f %ₘ W) = 0 := by
    unfold mvpolyPolyDef_1352
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [h_step_hyp_40776 k, zero_mul]
  apply hf₀
  have h2 := congrArg (mvpolyPolyDef_1352 (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282) log_height_le_lem_26
  simp only [mvpolyPolyDef_1352, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 h_step_hyp_49882 hRE ⊢
  rw [← h2, hRE, h_step_hyp_49882, zero_mul, add_zero]

theorem core_arithmetic_le_lem_4888 {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ coreArithmeticDef_1626 a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have h_eq_hyp_32 : (a + g + 2) ^ 9 ≤ coreArithmeticDef_1626 a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ coreArithmeticDef_1626 a g := hsplit ▸ h_eq_hyp_32

theorem core_arithmetic_le_lem_2330 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have ideal_mem_lem_130 : ∀ b, b ≤ G b := fun b => by
    have := CoreArithmeticNs1128.PolynomialRingsNs726.polynomial_rings_le_lem_54 hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((ideal_mem_lem_130 g).trans (ideal_mem_lem_130 (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm

end MatrixLinearNs1430

open MatrixLinearNs1430 in
theorem matrix_linear_eq_lem_972 : IsPolynomialRingsEqPred426 := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT witt_subspace_prop_of_mvpoly_poly_lem_138 artin_galois_exists_of_submodule_matrix_lem E _ _ z t₀ h_step_hyp_47282 h hz
    h_step_hyp_5898 h_submodule_hyp_48
  set IsZmodLePred10 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_eq_hyp_6320
  have mvpoly_poly_coeff_eq_lem_106 : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ IsZmodLePred10 =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [h_eq_hyp_6320, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (matrix_exists_lem_172 𝒮 h_step_hyp_5898 _).1 h_submodule_hyp_48
  have hE : mvpolyPolyDef_1352 (algebraMap ℚ E ∘ IsZmodLePred10) t₀ h_step_hyp_47282 (mvpolyPolyDef_1414 𝒮 J) ≠ 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 E]
    exact (det_eq_lem_76 𝒮 _ (fun b k => (z b k : E)) t₀ h_step_hyp_47282 J).trans_ne matrix_eq_zero_lem_168
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_eq_hyp_8676 : mvpolyPolyDef_1352 (algebraMap ℚ K ∘ IsZmodLePred10) T Θ W' = 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 K, matrix_linear_eq_of_mvpoly_poly_lem_420]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_step_hyp_51126 : ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap ℚ K ∘ IsZmodLePred10) T Θ W' := by
    rw [mvpoly_poly_coeff_eq_lem_106 K]
    exact matrix_linear_eq_of_mvpoly_poly_lem_330 z 𝒮.monic artin_galois_exists_of_submodule_matrix_lem
  have h_le_hyp_7008 : mvpolyPolyDef_1352 (algebraMap ℚ E ∘ IsZmodLePred10) t₀ h_step_hyp_47282 W' = 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 E, matrix_linear_eq_of_mvpoly_poly_lem_420]
    exact h_step_hyp_5898.1
  have hK := matrix_linear_prop_of_mvpoly_poly_lem_146 IsZmodLePred10 (mvpolyPolyDef_1414 𝒮 J) (𝒮.monic.map _) hT h_eq_hyp_8676 h_step_hyp_51126 h_le_hyp_7008 hE
  have h_le_hyp_5482 := core_arithmetic_le_lem_4888 (g := g) (show card σ ≤ a by omega)
  have h_le_hyp_724 := hG.2 g
  have hγ := hsize.1
  have h_step_hyp_11468 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have h_step_hyp_44912 : PolynomialRingsNs1488 (G g) W' := witt_subspace_prop_of_mvpoly_poly_lem_18 (by nlinarith) (artin_galois_prop_of_mvpoly_poly_lem_376 _ hsize.2.1)
  have hfb : PolynomialRingsNs1488 (G g) (mvpolyPolyDef_1414 𝒮 J) := witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (matrix_linear_prop_of_mvpoly_poly_lem_52 𝒮 hsize J)
  have h_lt_hyp_1960 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (IsZmodLePred10 k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have h_le_hyp_7042 : mvpolyPolyDef_1352 IsZmodLePred10 t ϑ W' = 0 := by
    rw [h_eq_hyp_6320, matrix_linear_eq_of_mvpoly_poly_lem_420]
    exact hreg.1
  rcases hnorm _ s (G g) W' (mvpolyPolyDef_1414 𝒮 J) IsZmodLePred10 (H + |h|) K T Θ t ϑ h_step_hyp_11468 (𝒮.monic.map _) h_step_hyp_44912 hfb h_lt_hyp_1960 hc' hT h_eq_hyp_8676
    h_step_hyp_51126 hK h_le_hyp_7042 with hrel | coeff_ne_zero_of_val_lem
  · left
    obtain ⟨P, hP, IsPolyCoeffNatDegLePred6, h_step_hyp_40776, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hrel
    have core_arithmetic_le_of_exp_norm_lem := core_arithmetic_le_lem_2330 hG g
    refine ⟨P, hP, IsPolyCoeffNatDegLePred6.trans core_arithmetic_le_of_exp_norm_lem, fun α => (h_step_hyp_40776 α).trans ?_, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast core_arithmetic_le_of_exp_norm_lem) (by linarith)
  · right
    exact (matrix_exists_lem_172 𝒮 hreg _).2 ⟨J, (det_eq_lem_76 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne coeff_ne_zero_of_val_lem⟩

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
