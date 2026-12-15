module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff
public import Proofs.CoreArithmetic.CoreArithmeticNs1778MatrixMatrix258
public import Proofs.PolynomialRings.PolynomialRingsLinearNsLinearMvpolyPolyDeriv
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsLinearNs (sum_eq_lem_2286 sum_eq_lem_1832 mvpolyPolyMvpolyDef_30 deriv_eq_of_mvpoly_poly_lem_224 card_prop_of_mvpoly_poly_lem_4
  polynomial_rings_eq_of_mvpoly_poly_lem_1118 polynomial_rings_prop_of_mvpoly_poly_lem_876)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806 (Sized2 deriv_prop_of_mvpoly_poly_lem_20)
open Fintype (card)
open scoped Matrix

namespace PolynomialRingsSubstNs

section Subst
variable {π : Type} {s : ℕ}

def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = mvpolyPolyDef_1352 q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, mvpolyPolyDef_1352]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [abelianHeightsDef_36]) fun i => ?_
    rcases i with k | j <;> simp [abelianHeightsDef_36]
  · simp

theorem polynomial_rings_prop_of_mvpoly_poly_lem_544 (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : Sized2 d b f) : Bounded2 (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      witt_subspace_prop_of_mvpoly_poly_lem_190 (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hf.2 k) _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 θ) k))
  rw [Finset.card_range] at this
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) this

end Subst

section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype γ] in
theorem polynomial_rings_iff_lem_222 : 𝒮.Regular2 c t ϑ ↔ mvpolyPolyDef_1352 c t ϑ 𝒮.W = 0 ∧
    mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (mvpolyPolyDef_1352 c t ϑ (𝒮.A l) * mvpolyPolyDef_1352 c t ϑ 𝒮.B) ≠ 0 := by
  simp only [MatrixLinearNs598.Regular2, MatrixLinearNs598.artinGaloisDef_50, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

def sumDef_74 (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) l

theorem sum_eq_lem_216 (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, sumDef_74 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [sum_eq_lem_2286, sum_eq_lem_1832, Fintype.sum_sum_type]
  simp only [sumDef_74, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem matrix_exists_lem_172 (z : Fin (card σ) → γ → S) : 𝒮.IsMvpolyPolySumExistsPred c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => sumDef_74 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, sum_eq_lem_216]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [sum_eq_lem_216, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]

omit [Fintype γ] [Fintype σ] in
theorem matrix_exists_lem_242 {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this

end Field

section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}

abbrev PolynomialRingsStruct356 (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)

abbrev PolynomialRingsStruct206 (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (PolynomialRingsStruct292 γ σ s r n ⊕ PolynomialRingsStruct356 σ s)

def polynomialRingsDef_560 : Fin s → PolynomialRingsStruct206 γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))

def mvpolyPolyDef_1296 : PolynomialRingsStruct206 γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))

def mvpolyPolyDef_472 : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (PolynomialRingsStruct206 γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)

def wittSubspaceDef_20 [Fintype γ] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (PolynomialRingsStruct206 γ σ s r n) ℤ :=
  subst polynomialRingsDef_560 mvpolyPolyDef_1296 (mvpolyPolyMvpolyDef_30 𝒮 Sum.inl (mvpolyPolyDef_472 p) (.inl i))

def mvpolyPolyDerivDef (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) : MvPolynomial (PolynomialRingsStruct206 γ σ s r n) ℤ :=
  subst polynomialRingsDef_560 mvpolyPolyDef_1296 (PolynomialRingsLinearNs.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (PolynomialRingsLinearNs.lift Sum.inl (𝒮.A l) * PolynomialRingsLinearNs.lift Sum.inl 𝒮.B))

def eqns [Fintype γ] [DecidableEq σ] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (PolynomialRingsStruct206 γ σ s r n) ℤ
  | .inl _ => subst polynomialRingsDef_560 mvpolyPolyDef_1296 (PolynomialRingsLinearNs.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * mvpolyPolyDerivDef 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, wittSubspaceDef_20 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0

variable {S : Type} [Field S] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (u : PolynomialRingsStruct292 γ σ s r n → S)
  (w : PolynomialRingsStruct356 σ s → S)

omit [Field S] in
theorem polynomial_rings_eq_lem_238 : Sum.elim c (Sum.elim u w) ∘ polynomialRingsDef_560 = wittCoeffDef_12 u := rfl

omit [Field S] in
theorem mvpoly_poly_eq_lem_514 : Sum.elim c (Sum.elim u w) mvpolyPolyDef_1296 = CoreArithmeticNs1824 u := rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_516 (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst polynomialRingsDef_560 mvpolyPolyDef_1296 (PolynomialRingsLinearNs.lift Sum.inl f)) =
      mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) f := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_232, polynomial_rings_eq_of_mvpoly_poly_lem_1118]
  rfl

theorem poly_deriv_prod_eq_lem : aeval (Sum.elim c (Sum.elim u w)) (mvpolyPolyDerivDef 𝒮) =
    mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (𝒮.A l) * mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) 𝒮.B) := by
  simp only [mvpolyPolyDerivDef, map_mul, map_prod, polynomial_rings_eq_of_mvpoly_poly_lem_516]

theorem poly_deriv_eq_lem_26 [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (𝒮.A (.inl i)) ≠ 0) (hB : mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (wittSubspaceDef_20 𝒮 i p) =
      mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (Polynomial.derivative 𝒮.W) *
        mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (𝒮.A (.inl i)) * mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) 𝒮.B *
          sumDef_74 𝒮 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (mvpolyPolyDef_590 u) p (.inl i) := by
  have h := deriv_eq_of_mvpoly_poly_lem_224 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (mvpolyPolyDef_472 p) (.inl i) hW hA hB
  rw [wittSubspaceDef_20, polynomial_rings_eq_of_mvpoly_poly_lem_232, polynomial_rings_eq_lem_238, mvpoly_poly_eq_lem_514, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [sumDef_74, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [mvpolyPolyDef_472, abelianHeightsDef_36, mvpolyPolyDef_590]
  · simp only [sumDef_74, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [mvpolyPolyDef_472, abelianHeightsDef_36, Pi.single_apply, apply_ite]

end Poly

section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (u : PolynomialRingsStruct292 γ σ s r n → S)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem poly_deriv_ne_zero_lem_4 {t : Fin s → S} {ϑ : S} (h : 𝒮.Regular2 c t ϑ) :
    mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, mvpolyPolyDef_1352 c t ϑ (𝒮.A l) ≠ 0 ∧ mvpolyPolyDef_1352 c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩

theorem polynomial_rings_eq_zero_lem_428 : (𝒮.Regular2 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) ∧ 𝒮.IsMvpolyPolySumExistsPred c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (mvpolyPolyDef_590 u)) ↔
    ∃ w : PolynomialRingsStruct356 σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, h_mem_hyp_2074⟩
    have h_step_hyp_34394 := (polynomial_rings_iff_lem_222 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := poly_deriv_ne_zero_lem_4 𝒮 c hreg
    rw [matrix_exists_lem_172, matrix_exists_lem_242 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, CoreArithmeticNs1778.matrix_eq_lem_2408] at h_mem_hyp_2074
    obtain ⟨R, hR⟩ := h_mem_hyp_2074
    refine ⟨Sum.elim (fun _ => (mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (𝒮.A l) * mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, polynomial_rings_eq_of_mvpoly_poly_lem_516]
      exact h_step_hyp_34394.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, poly_deriv_prod_eq_lem, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ h_step_hyp_34394.2, sub_self]
    · have e := fun p => poly_deriv_eq_lem_26 𝒮 c u (Sum.elim (fun _ => (mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (𝒮.A l) *
          mvpolyPolyDef_1352 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have h_integrable_hyp_56 := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at h_integrable_hyp_56
      simp only [Matrix.of_apply] at h_integrable_hyp_56
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, h_integrable_hyp_56]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, polynomial_rings_eq_of_mvpoly_poly_lem_516] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, poly_deriv_prod_eq_lem, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (polynomial_rings_iff_lem_222 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := poly_deriv_ne_zero_lem_4 𝒮 c hreg
    rw [matrix_exists_lem_172, matrix_exists_lem_242 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, CoreArithmeticNs1778.matrix_eq_lem_2408]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => poly_deriv_eq_lem_26 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp

end Equivalence

section ConvexMeasureNs2232
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

omit [Fintype γ] [Fintype σ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_916 {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q) :
    Bounded2 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 hP (mvpoly_poly_tot_deg_eq_lem_20 hQ)

omit [Fintype γ] [Fintype σ] in
theorem mvpoly_poly_eq_lem_34 {τ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial τ ℤ) := by
  simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)

omit [Fintype γ] in
theorem polynomial_rings_prop_lem_1830 (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    Bounded2 (g + 1) (mvpolyPolyDef_472 (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 _)
  · exact mvpoly_poly_le_lem_90 _
  · exact mvpoly_poly_le_lem_90 _
  · simp only [mvpolyPolyDef_472, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact mvpoly_poly_eq_lem_34 _
    · exact mvpoly_poly_le_lem_90 _

omit [Fintype γ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_846 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized2 g g f) :
    Bounded2 (4 * g + 1) (subst (polynomialRingsDef_560 (σ := σ) (r := r) (n := n)) mvpolyPolyDef_1296 (PolynomialRingsLinearNs.lift Sum.inl f)) :=
  witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_544 _ _ (polynomial_rings_prop_of_mvpoly_poly_lem_876 Sum.inl_injective hf))

omit [Fintype γ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_660 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized2 g g f) :
    Bounded2 (4 * g + 1)
      (subst (polynomialRingsDef_560 (σ := σ) (r := r) (n := n)) mvpolyPolyDef_1296 (PolynomialRingsLinearNs.lift Sum.inl (Polynomial.derivative f))) :=
  witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_544 _ _ (polynomial_rings_prop_of_mvpoly_poly_lem_876 Sum.inl_injective (deriv_prop_of_mvpoly_poly_lem_20 hf)))

omit [Fintype γ] in
theorem polynomial_rings_prop_lem_1980 (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l)) :
    Bounded2 ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (mvpolyPolyDerivDef (n := n) 𝒮) := by
  rw [mvpolyPolyDerivDef, map_mul, map_prod]
  simp_rw [map_mul]
  have := prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun l _ =>
    polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_846 (σ := σ) (r := r) (n := n) (hA l)) (polynomial_rings_prop_of_mvpoly_poly_lem_846 hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_660 hW) this

theorem polynomial_rings_prop_lem_312 (hγ : card γ ≤ g) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : Bounded2 (16 * g + s + 21) (wittSubspaceDef_20 (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, Sized2 g g f → Sized2 (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hf.2 k)⟩
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_544 (polynomialRingsDef_560 (σ := σ) (r := r) (n := n)) mvpolyPolyDef_1296
    (card_prop_of_mvpoly_poly_lem_4 𝒮 Sum.inl_injective (polynomial_rings_prop_lem_1830 p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h

variable [DecidableEq σ]

theorem polynomial_rings_prop_lem_90 (hγ : card γ ≤ g) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : Bounded2 (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_846 (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := polynomial_rings_prop_of_mvpoly_poly_lem_916
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (.inr (.inr (.inl ())) : PolynomialRingsStruct206 γ σ s r n)) (polynomial_rings_prop_lem_1980 𝒮 hW hB hA))
      (mvpoly_poly_eq_lem_34 _)
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun p _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_lem_312 𝒮 hγ hW hB hA i p) (mvpoly_poly_inj_le_lem_8 (.inr (.inr (.inr (p, i'))) : PolynomialRingsStruct206 γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : Bounded2 (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (PolynomialRingsStruct206 γ σ s r n) ℤ) := by
      split_ifs
      · exact mvpoly_poly_eq_lem_34 _
      · exact mvpoly_poly_le_lem_90 _
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_916 hs hc)
    nlinarith

end ConvexMeasureNs2232

end PolynomialRingsSubstNs

open PolynomialRingsSubstNs in
theorem polynomial_rings_eq_lem_5096 : IsMvpolyPolyLePred50 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨PolynomialRingsStruct356 σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (hN.trans hX) (polynomial_rings_prop_lem_90 𝒮 hγ hW hB hA j), fun S _ _ c u => polynomial_rings_eq_zero_lem_428 𝒮 c u⟩
  simp only [PolynomialRingsStruct356, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
