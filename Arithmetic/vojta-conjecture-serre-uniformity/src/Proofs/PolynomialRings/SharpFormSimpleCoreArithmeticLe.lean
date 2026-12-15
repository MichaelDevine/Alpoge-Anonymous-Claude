module
public import Proofs.MatrixLinear.SharpFormSize
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Fintype (card)

namespace PolynomialRingsSimpleNs

private theorem core_arithmetic_le_lem_6308 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (hb : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b P) : WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_816 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {X b : ℕ}
    {P : MvPolynomial σ ℤ} (hP : WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b P) : WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
    unfold mvpolyPolySuppDef_48
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  rw [h]
  exact hP.2

private theorem mvpoly_poly_prop_lem_158 {σ : Type} {B b : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (i : σ) :
    WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs B b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  have h : mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) = 1 := by
    rw [X, Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]
    rfl
  rw [h]
  exact Nat.one_le_pow _ _ hB

private theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem polynomial_rings_le_lem_1286 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

private theorem polynomial_rings_prop_lem_1226 {σ K : Type} [CommRing K] {y : σ → K} {f : K} {X L L' : ℕ} (hX : 1 ≤ X) (h : L ≤ L')
    (hf : Sized2 X L y f) : Sized2 X L' y f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  exact ⟨P, hP, core_arithmetic_le_lem_6308 hX (polynomial_rings_le_lem_1326 h) hs, h0⟩

private theorem polynomial_rings_prop_of_inj_lem_62 {σ σ' K : Type} [CommRing K] {y : σ → K} {y' : σ' → K} {g : σ → σ'}
    (hg : Function.Injective g) (hy : ∀ i, y' (g i) = y i) {X L : ℕ} {f : K} (hf : Sized2 X L y f) :
    Sized2 X L y' f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  refine ⟨rename (Option.map g) P, fun h => hP (rename_injective _ (Option.map_injective hg)
    (h.trans (map_zero _).symm)), polynomial_rings_prop_of_mvpoly_poly_lem_816 (Option.map_injective hg) hs, ?_⟩
  have hc : (fun o : Option σ' => o.elim f y') ∘ Option.map g = fun o => o.elim f y := by
    funext o
    cases o <;> simp [hy]
  rw [aeval_rename, hc]
  exact h0


section Simple
variable {σ K : Type} [Field K] (y : σ → K)

private def mvpolyPolyProdDef (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_446 (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (mvpolyPolyProdDef y P).eval x = aeval (fun o : Option σ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyProdDef]
  | add p q hp hq => simp_all [mvpolyPolyProdDef]
  | mul_X p n hp => cases n <;> simp_all [mvpolyPolyProdDef]

private theorem deriv_eq_of_mvpoly_poly_lem_198 (P : MvPolynomial (Option σ) ℤ) :
    mvpolyPolyProdDef y (pderiv none P) = (mvpolyPolyProdDef y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyProdDef]
  | add p q hp hq => simp_all [mvpolyPolyProdDef]
  | mul_X p n hp => cases n <;> simp_all [mvpolyPolyProdDef, Derivation.leibniz] <;> ring

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_14 {τ : Type} (i : τ) {b : ℕ} {P : MvPolynomial τ ℤ} (hP : P.totalDegree ≤ b)
    (k : ℕ) : ((pderiv i)^[k] P).totalDegree ≤ b ∧ mvpolyPolySuppDef_48 ((pderiv i)^[k] P) ≤ b ^ k * mvpolyPolySuppDef_48 P := by
  induction k with
  | zero => exact ⟨hP, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ i).trans ih.1,
      (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.deriv_tot_deg_le_of_mvpoly_poly_lem_8 _ i).trans ?_⟩
    calc _ ≤ b * (b ^ k * mvpolyPolySuppDef_48 P) := Nat.mul_le_mul ih.1 ih.2
      _ = b ^ (k + 1) * mvpolyPolySuppDef_48 P := by ring

private theorem polynomial_rings_le_lem_1388 {X b k : ℕ} (hX : 2 ≤ X) (hk : k < b) : b ^ k * X ^ b ≤ X ^ (b * b) := by
  have hb : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  calc b ^ k * X ^ b ≤ (X ^ b) ^ (b - 1) * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hb k).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)))
    _ = X ^ (b * b) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring

private theorem mvpoly_poly_deriv_ne_zero_lem_2 [CharZero K] (hy : AlgebraicIndependent ℚ y) {X L : ℕ} (hX : 2 ≤ X) {f : K}
    (hf : Sized2 X L y f) : ∃ Q : MvPolynomial (Option σ) ℤ, WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim f y) Q = 0 ∧ aeval (fun o : Option σ => o.elim f y) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, h_ne_zero_hyp_280, hHs, h_step_hyp_45232⟩ := hf
  set q := mvpolyPolyProdDef y H with hq
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_ne_zero_hyp_280)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : q.IsRoot f := by rw [Polynomial.IsRoot, hq, polynomial_rings_eq_of_mvpoly_poly_lem_446]; exact h_step_hyp_45232
  set m := q.rootMultiplicity f with h_step_hyp_22828
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos polynomial_rings_eq_lem_1442).mpr witt_subspace_prop_of_mvpoly_poly_lem_138
  have coeff_ne_zero_of_val_lem : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [h_step_hyp_22828, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f polynomial_rings_eq_lem_1442)
  have hmb : m ≤ size L := by
    have IsPolyCoeffNatDegLePred6 : m ≤ q.natDegree := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine IsPolyCoeffNatDegLePred6.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hHs.1
  have h_step_hyp_28920 : ∀ k, mvpolyPolyProdDef y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', deriv_eq_of_mvpoly_poly_lem_198, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_14 none hHs.1 (m - 1)
    rw [polynomial_rings_le_lem_1286]
    refine ⟨h1.trans (Nat.le_mul_of_pos_right _ (by unfold size; positivity)), h2.trans ?_⟩
    exact (Nat.mul_le_mul_left _ hHs.2).trans (polynomial_rings_le_lem_1388 hX (by omega))
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_446, h_step_hyp_28920]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← polynomial_rings_eq_of_mvpoly_poly_lem_446, h_step_hyp_28920, Nat.succ_eq_add_one, hsucc]
    exact coeff_ne_zero_of_val_lem

end Simple

section Point

private theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {w : K} (hw : w ∈ z.A) :
    z.val w = z.φ ⟨w, hw⟩ := by
  simp [CoreArithmeticNs62.val, hw]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {K F ι : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : ι → K} (hy : ∀ i, y i ∈ z.A)
    (P : MvPolynomial ι ℤ) : aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  set mvpolyPolyDef_1426 : ι → z.A := fun i => ⟨y i, hy i⟩
  have h1 : ∀ P : MvPolynomial ι ℤ, aeval y P = ((aeval mvpolyPolyDef_1426 P : z.A) : K) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, mvpolyPolyDef_1426]
  have h2 : ∀ P : MvPolynomial ι ℤ, z.φ (aeval mvpolyPolyDef_1426 P) = aeval (z.val ∘ y) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, mvpolyPolyDef_1426, polynomial_rings_eq_lem_4206 z (hy n)]
  rw [h1]
  exact ⟨(aeval mvpolyPolyDef_1426 P).2, by rw [polynomial_rings_eq_lem_4206 z (aeval mvpolyPolyDef_1426 P).2]; exact h2 P⟩

private theorem polynomial_rings_prop_of_sum_lem_40 {τ R : Type} [Fintype τ] [DecidableEq τ] [CommRing R] (U : Finset τ) (v B : τ → R)
    (core_arithmetic_eq_lem_15176 : ∀ l ∈ U, v l = 0) : ∑ l, v l * B l = ∑ l : {l // l ∉ U}, B l * v l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  rw [Finset.sum_eq_zero (fun l _ => by simp [core_arithmetic_eq_lem_15176 l l.2]), zero_add]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem polynomial_rings_eq_zero_of_sum_lem {K F τ : Type} [Field K] [Field F] [Fintype τ] (z : CoreArithmeticNs62 K F) (U : Finset τ)
    (A : τ → τ → K) (hA : ∀ i l, A i l ∈ z.A)
    (hF : ∀ v : τ → F, (∀ l ∈ U, v l = 0) → (∀ i ∉ U, ∑ l, v l * z.val (A i l) = 0) → v = 0)
    (w : τ → K) (hw : ∀ l ∈ U, w l = 0) (hs : ∀ i ∉ U, ∑ l, w l * A i l = 0) : w = 0 := by
  classical
  let IsMatrixLinearSubsetPred4 : Matrix {l // l ∉ U} {l // l ∉ U} z.A := fun i l => ⟨A i l, hA i l⟩
  have diff_det_eq_of_matrix_lem_6 : IsMatrixLinearSubsetPred4.det ≠ 0 := by
    intro h0
    have hF0 : (z.φ.mapMatrix IsMatrixLinearSubsetPred4).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hF0
    set v : τ → F := fun l => if h : l ∈ U then 0 else u ⟨l, h⟩
    have abs_sum_le_lem_246 : ∀ l ∈ U, v l = 0 := fun l hl => by simp [v, hl]
    have core_arithmetic_eq_lem_15176 : v = 0 := by
      refine hF v abs_sum_le_lem_246 (fun i hi => ?_)
      rw [polynomial_rings_prop_of_sum_lem_40 U v _ abs_sum_le_lem_246]
      have artin_galois_le_lem_3434 := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at artin_galois_le_lem_3434
      rw [← artin_galois_le_lem_3434]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, polynomial_rings_eq_lem_4206 z (hA i l), IsMatrixLinearSubsetPred4]
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun core_arithmetic_eq_lem_15176 l)
  have hK : ((z.A.subtype).mapMatrix IsMatrixLinearSubsetPred4).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    exact diff_det_eq_of_matrix_lem_6 (Subtype.ext (by simpa using h))
  have hw' : (fun l : {l // l ∉ U} => w l) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hK (funext fun i => ?_)
    have h := hs i i.2
    rw [polynomial_rings_prop_of_sum_lem_40 U w _ hw] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact h
  funext l
  by_cases hl : l ∈ U
  · exact hw l hl
  · exact congrFun hw' ⟨l, hl⟩

end Point

private theorem deriv_sum_eq_of_mvpoly_poly_lem_134 {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem deriv_eq_of_mvpoly_poly_lem_6 {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem polynomial_rings_prop_lem_1908 {σ K : Type} [Field K] [CharZero K] {y : σ → K} {X L : ℕ} {f : K}
    (hy : AlgebraicIndependent ℚ y) (hf : Sized2 X L y f) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) f := by
  obtain ⟨H, hH, -, witt_subspace_eq_zero_lem_174⟩ := hf
  by_contra hna
  have matrix_linear_mem_lem_1702 : Transcendental (Algebra.adjoin ℚ (Set.range y)) f := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy f).2 matrix_linear_mem_lem_1702
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact witt_subspace_eq_zero_lem_174)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

private theorem polynomial_rings_prop_lem_1644 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {E : IntermediateField ℚ A} {E' : IntermediateField ℚ B} (h : ∀ y ∈ E, φ y ∈ E') {x : A}
    (hx : IsAlgebraic E x) : IsAlgebraic E' (φ x) := by
  obtain ⟨q, hq, h_ideal_hyp_46⟩ := hx
  let ψ : E →+* E' :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hq, ?_⟩
  have hcomp : (algebraMap E' B).comp ψ = φ.comp (algebraMap E A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, h_ideal_hyp_46,
    map_zero]

private def polynomialRingsDef_698 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end PolynomialRingsSimpleNs

open PolynomialRingsSimpleNs in
theorem polynomial_rings_eq_lem_4768 : PolynomialRingsSimpleNs := by
  intro h_step_hyp_21180 hDE hDX h_log_sum_mem_hyp_16 F₀ F _ _ _ _ 𝒢 a X L π τ _ _ p U ρ ω hsa h_lt_hyp_154 hX hcard hp hρ het
  classical
  let z₀ : CoreArithmeticNs62 𝒢.K F := ⟨𝒢.z.A, (algebraMap F₀ F).comp 𝒢.z.φ⟩
  have hz₀ : ∀ x, z₀.val x = algebraMap F₀ F (𝒢.z.val x) := by
    intro x
    by_cases hx : x ∈ 𝒢.z.A
    · rw [polynomial_rings_eq_lem_4206 z₀ hx, polynomial_rings_eq_lem_4206 𝒢.z hx]
      rfl
    · simp [CoreArithmeticNs62.val, hx, z₀]
  have h_step_hyp_53846 : IsMvpolyPolyPropPred238 U (fun i => subst (z₀.val ∘ p) (ρ i)) ω := by
    have hc : z₀.val ∘ p = fun k => algebraMap F₀ F (𝒢.z.val (p k)) := funext fun k => hz₀ (p k)
    rw [hc]
    exact het
  obtain ⟨K', hK', hA', x', z', hloc, zmodDef_48, hx', heq, hind, htop⟩ :=
    h_step_hyp_21180 𝒢.K F π τ z₀ p U ρ ω (fun k => (hp k).1) 𝒢.mvpoly_poly_exists_lem_126 h_step_hyp_53846
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap 𝒢.K K').injective
  have hxA : ∀ t, x' t ∈ z'.A := fun t => (hx' t).1
  have h_step_hyp_53576 : ∀ k, algebraMap 𝒢.K K' (p k) ∈ z'.A := fun k => (zmodDef_48 _ (hp k).1).1
  let eq : Fin 𝒢.s ⊕ U ≃ Fin (𝒢.s + U.card) := (Equiv.sumCongr (Equiv.refl _) U.equivFin).trans finSumFinEquiv
  let y₀ : Fin 𝒢.s ⊕ U → K' := Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) fun u => x' u
  let T' : Fin (𝒢.s + U.card) → K' := fun k => y₀ (eq.symm k)
  have h_step_hyp_45116 : ∀ w, T' (eq w) = y₀ w := fun w => by simp [T']
  have h_mem_hyp_672 : ∀ k, T' k ∈ z'.A := by
    intro k
    show y₀ (eq.symm k) ∈ z'.A
    generalize eq.symm k = w
    rcases w with i | u
    · exact (zmodDef_48 _ (𝒢.mem i)).1
    · exact hxA u
  let A : τ → τ → K' := fun i l => aeval (Sum.elim (algebraMap 𝒢.K K' ∘ p) x') (pderiv (Sum.inr l) (ρ i))
  have hyA : ∀ l, Sum.elim (algebraMap 𝒢.K K' ∘ p) x' l ∈ z'.A := by
    rintro (k | t)
    · exact h_step_hyp_53576 k
    · exact hxA t
  have hyV : z'.val ∘ Sum.elim (algebraMap 𝒢.K K' ∘ p) x' = Sum.elim (z₀.val ∘ p) ω := by
    funext l
    rcases l with k | t
    · exact (zmodDef_48 _ (hp k).1).2
    · exact (hx' t).2
  have det_exists_lem_30 : ∀ w : τ → K', (∀ l ∈ U, w l = 0) → (∀ i ∉ U, ∑ l, w l * A i l = 0) → w = 0 := by
    refine polynomial_rings_eq_zero_of_sum_lem z' U A (fun i l => (polynomial_rings_mem_of_mvpoly_poly_lem_264 z' hyA _).1) fun v core_arithmetic_eq_lem_15176 hs => h_step_hyp_53846.2 v core_arithmetic_eq_lem_15176 fun i hi => ?_
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (hs i hi)
    show v l * aeval ω (pderiv l (subst (z₀.val ∘ p) (ρ i))) = v l * z'.val (A i l)
    rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232, (polynomial_rings_mem_of_mvpoly_poly_lem_264 z' hyA _).2, hyV]
  have hQ : ∀ k, ∃ Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ, WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X (size (L + 1)) Q ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) Q = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) (pderiv none Q) ≠ 0 :=
    fun k => mvpoly_poly_deriv_ne_zero_lem_2 𝒢.T 𝒢.basis.1 hX (hp k).2
  choose Q hQs h_ne_zero_hyp_604 h_step_hyp_9322 using hQ
  let T₀ : Finset (Fin 𝒢.s ⊕ (π ⊕ τ)) := (Finset.univ : Finset (Fin 𝒢.s)).disjSum ((∅ : Finset π).disjSum U)
  let matrix_linear_le_lem_842 : π → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ (π ⊕ τ) := fun k o => o.elim (Sum.inr (Sum.inl k)) Sum.inl
  have h_inj_hyp_240 : ∀ k, Function.Injective (matrix_linear_le_lem_842 k) := by
    intro k o o' h
    cases o <;> cases o' <;> simp_all [matrix_linear_le_lem_842]
  let ρ' : Fin 𝒢.s ⊕ (π ⊕ τ) → MvPolynomial (Fin 𝒢.s ⊕ (π ⊕ τ)) ℤ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (matrix_linear_le_lem_842 k) (Q k)) fun t => rename Sum.inr (ρ t))
  let matrixDef_400 : Fin 𝒢.s ⊕ (π ⊕ τ) → K' :=
    Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) (Sum.elim (fun k => algebraMap 𝒢.K K' (p k)) x')
  have h_step_hyp_40312 : ∀ k, matrixDef_400 ∘ matrix_linear_le_lem_842 k = algebraMap 𝒢.K K' ∘ fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T := by
    intro k
    funext o
    cases o <;> rfl
  have h_step_hyp_24716 : matrixDef_400 ∘ Sum.inr = Sum.elim (algebraMap 𝒢.K K' ∘ p) x' := by
    funext l
    cases l <;> rfl
  have h_step_hyp_1386 : ∀ i, (Sum.inl i : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ := fun i => by simp [T₀]
  have h_step_hyp_35568 : ∀ k, (Sum.inr (Sum.inl k) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∉ T₀ := fun k => by simp [T₀]
  have h_step_hyp_56492 : ∀ t, (Sum.inr (Sum.inr t) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ ↔ t ∈ U := fun t => by simp [T₀]
  have h_step_hyp_29918 : IsMvpolyPolyPropPred238 T₀ ρ' matrixDef_400 := by
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 hs => ?_⟩
    · rintro (i | k | t) hi
      · exact absurd (h_step_hyp_1386 i) hi
      · show aeval matrixDef_400 (rename (matrix_linear_le_lem_842 k) (Q k)) = 0
        rw [aeval_rename, h_step_hyp_40312, MvPolynomial.aeval_algebraMap_apply, h_ne_zero_hyp_604, map_zero]
      · show aeval matrixDef_400 (rename Sum.inr (ρ t)) = 0
        rw [aeval_rename, h_step_hyp_24716]
        exact heq t fun h => hi ((h_step_hyp_56492 t).2 h)
    · have hk : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
        intro k
        have h := hs _ (h_step_hyp_35568 k)
        change ∑ l, v l * aeval matrixDef_400 (pderiv l (rename (matrix_linear_le_lem_842 k) (Q k))) = 0 at h
        rw [deriv_sum_eq_of_mvpoly_poly_lem_134 (h_inj_hyp_240 k), h_step_hyp_40312, Fintype.sum_option] at h
        simp only [MvPolynomial.aeval_algebraMap_apply] at h
        rw [Finset.sum_eq_zero (fun i _ => by simp [matrix_linear_le_lem_842, core_arithmetic_eq_lem_15176 _ (h_step_hyp_1386 i)]), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right ((map_ne_zero _).2 (h_step_hyp_9322 k))
      have ht : (fun t => v (Sum.inr (Sum.inr t))) = 0 := by
        refine det_exists_lem_30 _ (fun l hl => core_arithmetic_eq_lem_15176 _ ((h_step_hyp_56492 l).2 hl)) fun i hi => ?_
        have h := hs _ fun h => hi ((h_step_hyp_56492 i).1 h)
        change ∑ l, v l * aeval matrixDef_400 (pderiv l (rename Sum.inr (ρ i))) = 0 at h
        rw [deriv_sum_eq_of_mvpoly_poly_lem_134 Sum.inr_injective, h_step_hyp_24716, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun k _ => by simp [hk k]), zero_add] at h
        exact h
      funext l
      rcases l with i | k | t
      · exact core_arithmetic_eq_lem_15176 _ (h_step_hyp_1386 i)
      · exact hk k
      · exact congrFun ht t
  have h_card_le_hyp_198 : card (Fin 𝒢.s ⊕ (π ⊕ τ)) ≤ 2 ^ (a + 2) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h1 := a.lt_two_pow_self
    rw [show 2 ^ (a + 2) = 4 * 2 ^ a by ring]
    generalize 2 ^ a = N at h1 hcard ⊢
    omega
  have h_step_hyp_47216 : ∀ i, WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X (size (L + 1)) (ρ' i) := by
    rintro (i | k | t)
    · exact ⟨by simp [ρ'], by simp [ρ', mvpolyPolySuppDef_48]⟩
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_816 (h_inj_hyp_240 k) (hQs k)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_816 Sum.inr_injective (core_arithmetic_le_lem_6308 (by omega) (polynomial_rings_le_lem_1326 (by omega)) (hρ t))
  let φ : Fin 𝒢.s ⊕ U → T₀ :=
    Sum.elim (fun i => ⟨Sum.inl i, h_step_hyp_1386 i⟩) fun u => ⟨Sum.inr (Sum.inr u.1), (h_step_hyp_56492 u).2 u.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | u) (i' | u') h <;> simp [φ] at h ⊢
      · exact h
      · exact h
    · rintro ⟨i | k | t, hm⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact absurd hm (h_step_hyp_35568 k)
      · exact ⟨Sum.inr ⟨t, (h_step_hyp_56492 t).1 hm⟩, rfl⟩
  let e₀ := Equiv.ofBijective φ hφ
  have hsize : ∀ t, Sized2 X (L + sumDef_256 a 1) T' (x' t) := by
    intro t
    have h := h_log_sum_mem_hyp_16 a X (L + 1) K' (Fin 𝒢.s ⊕ (π ⊕ τ)) T₀ ρ' (MvPolynomial.X (Sum.inr (Sum.inr t))) matrixDef_400 h_card_le_hyp_198
      (by omega) hX h_step_hyp_47216 (mvpoly_poly_prop_lem_158 (by omega) (by unfold size; exact Nat.one_le_two_pow) _) h_step_hyp_29918
    rw [aeval_X] at h
    refine polynomial_rings_prop_lem_1226 (by omega) (by simp only [sumDef_256, pow_one]; omega)
      (polynomial_rings_prop_of_inj_lem_62 (g := fun t => eq (e₀.symm t)) (fun t t' h => e₀.symm.injective (eq.injective h))
        (fun t => ?_) h)
    rw [h_step_hyp_45116]
    conv_rhs => rw [← e₀.apply_symm_apply t]
    generalize e₀.symm t = w
    rcases w with i | u <;> rfl
  have h_step_hyp_33200 : AlgebraicIndependent ℚ T' := by
    have hs := AlgebraicIndependent.sumElim_comp 𝒢.basis.1 hind
    convert hs.comp (fun k => (eq.symm k).swap) (fun k k' h => eq.symm.injective (by simpa using congrArg Sum.swap h))
      using 1
    funext k
    simp only [T', Function.comp_apply]
    generalize eq.symm k = w
    rcases w with i | u <;> rfl
  have hbasis : IsTranscendenceBasis ℚ T' := by
    refine h_step_hyp_33200.isTranscendenceBasis_iff_isAlgebraic.2
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun f => ?_⟩)
    let M : Subfield K' := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T')) K').toSubfield
    have hK : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ M := by
      intro f
      have hf : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range 𝒢.T)) f :=
        (IntermediateField.isAlgebraic_adjoin_iff_top.mpr 𝒢.basis.isAlgebraic).isAlgebraic f
      refine mem_algebraicClosure_iff.2 (polynomial_rings_prop_lem_1644 (algebraMap 𝒢.K K') (fun y hy => ?_) hf)
      have hle : IntermediateField.adjoin ℚ (Set.range 𝒢.T) ≤
          polynomialRingsDef_698 (algebraMap 𝒢.K K') (IntermediateField.adjoin ℚ (Set.range T')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨eq (Sum.inl i), h_step_hyp_45116 _⟩
      exact hle hy
    have hN : IntermediateField.adjoin 𝒢.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact mem_algebraicClosure_iff.2 (polynomial_rings_prop_lem_1908 h_step_hyp_33200 (hsize t))
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : f ∈ _))
  obtain ⟨D', -, hD'⟩ := hDE K' ⊥ (𝒢.s + U.card) T'
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K')).mp hbasis)
  have h_eq_hyp_7502 : Subfield.closure (z'.A : Set K') = ⊤ := by
    have h_step_hyp_52528 : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ Subfield.closure (z'.A : Set K') := by
      have hle : Subfield.closure (𝒢.z.A : Set 𝒢.K) ≤
          (Subfield.closure (z'.A : Set K')).comap (algebraMap 𝒢.K K') := by
        rw [Subfield.closure_le]
        intro f hf
        exact Subfield.subset_closure (zmodDef_48 f hf).1
      intro f
      have hf : f ∈ Subfield.closure (𝒢.z.A : Set 𝒢.K) := by rw [𝒢.mvpoly_poly_exists_lem_126]; exact Subfield.mem_top f
      exact hle hf
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin 𝒢.K (Set.range x') := htop ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin 𝒢.K (Set.range x')).toSubfield ≤ Subfield.closure (z'.A : Set K') := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨g, rfl⟩ | ⟨t, rfl⟩)
      · exact h_step_hyp_52528 g
      · exact Subfield.subset_closure (hxA t)
    exact hle hf
  let 𝒢' : Germ F :=
    { K := K', s := 𝒢.s + U.card, T := T', basis := hbasis, D := D', dual := hD', z := z', isLocal := hloc,
      mvpoly_poly_exists_lem_126 := h_eq_hyp_7502, mem := h_mem_hyp_672 }
  have hderiv : ∀ (k : Fin (𝒢.s + U.card)) (δ : Derivation ℚ 𝒢.K 𝒢.K),
      (∀ l, D' k (T' (eq (Sum.inl l))) = algebraMap 𝒢.K K' (δ (𝒢.T l))) →
      ∀ x, D' k (algebraMap 𝒢.K K' x) = algebraMap 𝒢.K K' (δ x) := by
    intro k δ hT x
    let d : Derivation ℚ 𝒢.K K' := (D' k).compAlgebraMap 𝒢.K - (Algebra.linearMap 𝒢.K K').compDer δ
    have hd : d = 0 := hDX 𝒢.K ⊥ K' (Fin 𝒢.s) 𝒢.T
      ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis) d
      (fun y hy => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
        exact d.map_algebraMap q)
      (fun l => by
        have h := hT l
        simp only [h_step_hyp_45116, y₀, Sum.elim_inl] at h
        simp [d, h])
    have h := congrArg (fun d' : Derivation ℚ 𝒢.K K' => d' x) hd
    simp only [d, Derivation.zero_apply] at h
    simpa [sub_eq_zero] using h
  let ε : 𝒢.ArtinGaloisDefsNs 𝒢' :=
    { j := algebraMap 𝒢.K K'
      e := ⟨fun i => eq (Sum.inl i), fun i i' h => Sum.inl_injective (eq.injective h)⟩
      coord := fun i => h_step_hyp_45116 (Sum.inl i)
      val := fun x hx => ⟨(zmodDef_48 x hx).1, (zmodDef_48 x hx).2.trans (hz₀ x)⟩
      deriv := fun x => ⟨fun i => hderiv (eq (Sum.inl i)) (𝒢.D i) (fun l => by
          rw [hD', 𝒢.dual]
          by_cases h : i = l
          · subst h
            simp
          · have h' : eq (Sum.inl i) ≠ eq (Sum.inl l) := fun h' => h (Sum.inl_injective (eq.injective h'))
            simp [h, h']) x,
        fun k hk => by
          have h := hderiv k 0 (fun l => by
            have artin_galois_exists_lem_838 : k ≠ eq (Sum.inl l) := fun h' => hk ⟨l, h'.symm⟩
            simp [hD', artin_galois_exists_lem_838]) x
          simpa using h⟩ }
  exact ⟨𝒢', ε, x', eq, fun t => ⟨⟨hxA t, hsize t⟩, (hx' t).2⟩, fun i => rfl, fun u => h_step_hyp_45116 (Sum.inr u),
    fun t ht => heq t ht⟩

end Arithmetic2.V.SharpForm
