module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNs2320
public import Proofs.ArtinGalois.FieldMvpolyPolyIdeal
public import Proofs.PolynomialRings.FieldMatrixDetDeriv
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CoreArithmetic.MatrixLinearNs2526CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Matrix Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs2044

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def matrixDetDerivDef (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma matrix_deriv_iff_of_mvpoly_poly_lem {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (matrixDetDerivDef T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, matrixDetDerivDef, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma det_ne_zero_of_mvpoly_poly_lem {F : Type} [Field F] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {x : ι → F} (hx : IsMvpolyPolyPropPred238 T ρ x) : aeval x (matrixDetDerivDef T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, core_arithmetic_eq_lem_15176, hM⟩
  have key := (matrix_deriv_iff_of_mvpoly_poly_lem T ρ x v).1 hM
  exact core_arithmetic_eq_lem_15176 (hx.2 v key.1 key.2)

private theorem deriv_eq_of_mvpoly_poly_lem_214 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (x : ι → K) (q : MvPolynomial ι ℤ) : D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm, mul_assoc]

private theorem polynomial_rings_eq_zero_lem_476 {K : Type} [Field K] [CharZero K] {w : ι → K}
    (hw : gen w = ⊤) (D : Derivation ℚ K K) (hD : ∀ l, D (w l) = 0) : D = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have ha : a ∈ gen w := hw ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb => obtain ⟨l, rfl⟩ := hb; exact hD l
  | algebraMap q => exact D.map_algebraMap q
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | inv b _ hb => rw [Derivation.leibniz_inv, hb, smul_zero]
  | mul b c _ _ hb hc => rw [Derivation.leibniz, hb, hc, smul_zero, smul_zero, add_zero]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 {K : Type} [Field K] [CharZero K] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (hgen : gen w = ⊤) (hw : IsMvpolyPolyPropPred238 T ρ w)
    (D : Derivation ℚ K K) (hD : ∀ l ∈ T, D (w l) = 0) : D = 0 := by
  have core_arithmetic_eq_lem_15176 : (fun l => D (w l)) = 0 := hw.2 _ hD fun i hi => by
    have h := congrArg D (hw.1 i hi)
    rw [map_zero, deriv_eq_of_mvpoly_poly_lem_214] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  exact polynomial_rings_eq_zero_lem_476 hgen D fun l => congrFun core_arithmetic_eq_lem_15176 l

private theorem polynomial_rings_eq_lem_2502 {K : Type} [Field K] [CharZero K] {κ : Type} [Finite κ] [DecidableEq κ]
    {y : κ → K} (hy : IsTranscendenceBasis ℚ y) :
    ∃ D : κ → Derivation ℚ K K, ∀ i j, D i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  have hy' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (y ∘ e.symm) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ _).1 ((isTranscendenceBasis_equiv e.symm).2 hy)
  obtain ⟨D, -, hD⟩ := Arithmetic2.V.MatrixLinearNs2526.core_arithmetic_eq_lem_3742 K ⊥ _ (y ∘ e.symm) hy'
  refine ⟨fun i => D (e i), fun i j => ?_⟩
  simpa [e.injective.eq_iff] using hD (e i) (e j)

private theorem artin_galois_prop_lem_30 {K : Type} [Field K] [CharZero K] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (hgen : gen w = ⊤) (hw : IsMvpolyPolyPropPred238 T ρ w)
    (hind : AlgebraicIndependent ℚ fun t : T => w t) : IsTranscendenceBasis ℚ fun t : T => w t := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,
      show IntermediateField.adjoin ℚ _ = ⊤ from hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨u, artin_galois_eq_lem_9628, h_step_hyp_61118, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ)
    (Set.range fun t : T => w t) (Set.range w) (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩)
    hind.to_subtype_range
  have : Finite u := (Set.finite_range w).subset h_step_hyp_61118
  obtain ⟨D, hD⟩ := polynomial_rings_eq_lem_2502 hu
  have h_step_hyp_13926 : u = Set.range fun t : T => w t := by
    refine Set.Subset.antisymm (fun a ha => ?_) artin_galois_eq_lem_9628
    by_contra hna
    have h0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 hgen hw (D ⟨a, ha⟩) fun l hl => ?_
    · simpa [h0] using hD ⟨a, ha⟩ ⟨a, ha⟩
    · refine (hD ⟨a, ha⟩ ⟨w l, artin_galois_eq_lem_9628 ⟨⟨l, hl⟩, rfl⟩⟩).trans (ite_eq_right_iff.2 fun h => ?_)
      exact absurd ⟨⟨l, hl⟩, (congrArg Subtype.val h).symm⟩ hna
  subst h_step_hyp_13926
  exact (isTranscendenceBasis_subtype_range hind.injective).1 hu

private theorem matrix_eq_of_mvpoly_poly_lem_4 {K : Type} [Field K] [CharZero K] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (w : ι → K) (hw : ∀ i ∉ T, aeval w (ρ i) = 0)
    (D : Derivation ℚ K K) {t : ι} (ht : t ∈ T) (hD : ∀ l ∈ T, D (w l) = if l = t then 1 else 0) :
    (aeval w).mapMatrix (matrixDetDerivDef T ρ) *ᵥ (fun l => D (w l)) = Pi.single t 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, matrixDetDerivDef, AlgHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, Pi.single_apply]
  by_cases hi : i ∈ T
  · simp [hi, hD i hi]
  · have h := congrArg D (hw i hi)
    rw [map_zero, deriv_eq_of_mvpoly_poly_lem_214] at h
    simpa [hi, show i ≠ t from fun h => hi (h ▸ ht)] using h

private theorem det_eq_of_mvpoly_poly_lem_4 {K : Type} [Field K] [CharZero K] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (w : ι → K) (hw : ∀ i ∉ T, aeval w (ρ i) = 0)
    (D : Derivation ℚ K K) {t : ι} (ht : t ∈ T) (hD : ∀ l ∈ T, D (w l) = if l = t then 1 else 0)
    (l : ι) : aeval w (matrixDetDerivDef T ρ).det * D (w l) = aeval w ((matrixDetDerivDef T ρ).adjugate l t) := by
  have h := congrArg (fun u => ((aeval w).mapMatrix (matrixDetDerivDef T ρ)).adjugate *ᵥ u)
    (matrix_eq_of_mvpoly_poly_lem_4 T ρ w hw D ht hD)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have hl := congrFun h l
  rw [← AlgHom.map_adjugate] at hl
  rw [AlgHom.map_det]
  simpa [Matrix.col_apply] using hl

private theorem witt_subspace_exists_lem_80 {J : Type} (d : MvPolynomial ι ℤ) (a : J → MvPolynomial ι ℤ)
    (f : MvPolynomial (ι ⊕ J) ℤ) :
    ∃ (N : ℕ) (g : MvPolynomial ι ℤ), ∀ (L : Type) [CommRing L] (z : ι → L) (u : J → L),
      (∀ j, aeval z d * u j = aeval z (a j)) → aeval z d ^ N * aeval (Sum.elim z u) f = aeval z g := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ z u _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, g, hg⟩ := hp
    obtain ⟨N', g', hg'⟩ := hq
    refine ⟨N + N', d ^ N' * g + d ^ N * g', fun L _ z u hu => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hg L z u hu, ← hg' L z u hu]
    ring
  | mul_X p i hp =>
    obtain ⟨N, g, hg⟩ := hp
    rcases i with l | j
    · refine ⟨N, g * X l, fun L _ z u hu => ?_⟩
      rw [map_mul, aeval_X, map_mul, aeval_X, ← hg L z u hu, Sum.elim_inl]
      ring
    · refine ⟨N + 1, g * a j, fun L _ z u hu => ?_⟩
      rw [map_mul, aeval_X, map_mul, ← hg L z u hu, ← hu j, Sum.elim_inr]
      ring

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_216 {K F J : Type} [Field K] [Field F] {w : ι → K} {x : ι → F}
    (hwx : Specialises w x) (d : MvPolynomial ι ℤ) (a : J → MvPolynomial ι ℤ) (hd : aeval x d ≠ 0)
    (u : J → K) (u' : J → F) (hu : ∀ j, aeval w d * u j = aeval w (a j))
    (hu' : ∀ j, aeval x d * u' j = aeval x (a j)) : Specialises (Sum.elim w u) (Sum.elim x u') := by
  intro f hf
  obtain ⟨N, g, hg⟩ := witt_subspace_exists_lem_80 d a f
  have h1 : aeval w g = 0 := by rw [← hg K w u hu, hf, mul_zero]
  have h2 := hg F x u' hu'
  rw [hwx g h1] at h2
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hd)

private theorem abelian_heights_prop_lem_178 {σ L : Type} [CommRing L] {e e' : ℕ} {z : σ → L} (h : e ≤ e')
    (he : Exceptional e z) : Exceptional e' z :=
  let ⟨H, h0, hb, hz⟩ := he
  ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

end PolynomialRingsNs2044

open PolynomialRingsNs2044 in
public theorem polynomial_rings_eq_lem_4772 : PolynomialRingsNs2044 := by
  intro G G' hGG' hT s ι F _ _ _ _ T ρ x a₀ hcard hρ hx hx₀
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, hnorm, h_step_hyp_29918, -, -⟩, -⟩, -⟩ := hT
  obtain ⟨K, _, _, w, hgen, hwx, h_norm_lt_hyp_30, hind⟩ := Arithmetic2.V.EffectiveForm.Field.mvpoly_poly_prime_eq_lem ι F T ρ x hx
  have h_step_hyp_43612 : IsMvpolyPolyPropPred238 T ρ w := Arithmetic2.V.EffectiveForm.Field.polynomial_rings_eq_lem_4634 ι K F T ρ w x hwx h_norm_lt_hyp_30 hx
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk K T (fun t : T => w t) hind
  have hsize : ∀ l, AlgOfSize (G s) E.y (w l) := h_step_hyp_29918 s ι K T ρ w hcard (fun i _ => hρ i) h_step_hyp_43612
  have h_le_hyp_6126 : G s ≤ G' s := hGG'.le (i := 1) le_rfl (by norm_num)
  have hs : s ≤ G' s := (hGG'.1.core_arithmetic_le_lem_36 s).le.trans h_le_hyp_6126
  by_cases h1 : w a₀ = 1
  · right
    obtain ⟨deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := polynomial_rings_eq_lem_2502 (artin_galois_prop_lem_30 hgen h_step_hyp_43612 hind)
    have hdx := det_ne_zero_of_mvpoly_poly_lem hx
    refine ⟨K, inferInstance, inferInstance, w, hind, deriv_sum_eq_of_coeff_lem,
      fun t l => aeval x ((matrixDetDerivDef T ρ).adjugate l t) * (aeval x (matrixDetDerivDef T ρ).det)⁻¹,
      ⟨⟨(Fintype.card_le_of_injective _ Subtype.val_injective).trans (hcard.trans hs),
        hcard.trans hs, fun l => abelian_heights_prop_lem_178 h_le_hyp_6126 (hsize l)⟩, h1, rfl, diff_deriv_eq_lem_12, ?_⟩⟩
    refine polynomial_rings_prop_of_mvpoly_poly_lem_216 hwx (matrixDetDerivDef T ρ).det
      (fun q : T × ι => (matrixDetDerivDef T ρ).adjugate q.2 q.1) hdx _ _ (fun q => ?_) (fun q => ?_)
    · refine det_eq_of_mvpoly_poly_lem_4 T ρ w h_norm_lt_hyp_30 (deriv_sum_eq_of_coeff_lem q.1) q.1.2 (fun l hl => ?_) q.2
      refine (diff_deriv_eq_lem_12 q.1 ⟨l, hl⟩).trans ?_
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (congrArg Subtype.val h₁).symm h₂
      · exact absurd (Subtype.ext h₂.symm) h₁
      · rfl
    · change aeval x (matrixDetDerivDef T ρ).det * (aeval x ((matrixDetDerivDef T ρ).adjugate q.2 q.1) *
        (aeval x (matrixDetDerivDef T ρ).det)⁻¹) = _
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hdx, mul_one]
  · left
    have hb : Bounded2 (G s) (X a₀ + C (-1) : MvPolynomial ι ℤ) := by
      have hL := combinatorics_graph_eq_lem_6106 ι ι 1 1 (X a₀) (C (-1))
      have h2 : Bounded2 2 (X a₀ + C (-1) : MvPolynomial ι ℤ) :=
        hL.2.2.2.2.2.1 (hL.2.2.1 a₀) (hL.2.2.2.1 (-1) (by norm_num))
      exact ⟨h2.1.trans (by have := hGG'.1.witt_subspace_le_lem_236 s; omega),
        h2.2.trans (Nat.pow_le_pow_right (by norm_num) (by have := hGG'.1.witt_subspace_le_lem_236 s; omega))⟩
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := hnorm E (G s) ι w Subtype.val _ rfl hsize hb (by
      simpa [sub_eq_zero, add_neg_eq_zero] using h1)
    exact abelian_heights_prop_lem_178 (hGG'.le (i := 2) le_rfl (by norm_num))
      ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH F x hwx (by simp [hx₀])⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
