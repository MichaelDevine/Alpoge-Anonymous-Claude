module
public import Proofs.PolynomialRings.PolynomialRingsNs284CoreArithmeticNs1836

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open MvPolynomial Arithmetic2.AmpleCotangent
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_182 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private def mvpolyPolyDerivDef_24 {σ : Type} [Fintype σ] {L : Type} [Field L] [Algebra k L] (x y : σ → L)
    (P : MvPolynomial σ k) : L :=
  ∑ j, y j * aeval x (pderiv j P)

section mvpolyPolyDerivDef_24
variable {σ τ : Type} [Fintype σ] [Fintype τ] {L : Type} [Field L] [Algebra k L]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1148 (x y : σ → L) (P Q : MvPolynomial σ k) :
    mvpolyPolyDerivDef_24 x y (P + Q) = mvpolyPolyDerivDef_24 x y P + mvpolyPolyDerivDef_24 x y Q := by
  simp [mvpolyPolyDerivDef_24, mul_add, Finset.sum_add_distrib]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_518 (x y : σ → L) (P Q : MvPolynomial σ k) :
    mvpolyPolyDerivDef_24 x y (P - Q) = mvpolyPolyDerivDef_24 x y P - mvpolyPolyDerivDef_24 x y Q := by
  simp [mvpolyPolyDerivDef_24, mul_sub, Finset.sum_sub_distrib]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1374 (x y : σ → L) (P Q : MvPolynomial σ k) :
    mvpolyPolyDerivDef_24 x y (P * Q) = aeval x P * mvpolyPolyDerivDef_24 x y Q + aeval x Q * mvpolyPolyDerivDef_24 x y P := by
  simp only [mvpolyPolyDerivDef_24, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

private theorem mvpoly_poly_deriv_eq_lem_208 [DecidableEq σ] (x y : σ → L) (i : σ) :
    mvpolyPolyDerivDef_24 x y (X i : MvPolynomial σ k) = y i := by
  simp only [mvpolyPolyDerivDef_24, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj]
  · simp

private theorem polynomial_rings_eq_zero_lem_38 (x y : σ → L) (c : k) : mvpolyPolyDerivDef_24 x y (C c : MvPolynomial σ k) = 0 := by
  simp [mvpolyPolyDerivDef_24]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_582 [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (x y : τ → L)
    (P : MvPolynomial σ k) : mvpolyPolyDerivDef_24 x y (rename f P) = mvpolyPolyDerivDef_24 (x ∘ f) (y ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, polynomial_rings_eq_zero_lem_38, polynomial_rings_eq_zero_lem_38]
  | add p q hp hq => rw [map_add, polynomial_rings_eq_of_mvpoly_poly_lem_1148, polynomial_rings_eq_of_mvpoly_poly_lem_1148, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, polynomial_rings_eq_of_mvpoly_poly_lem_1374, polynomial_rings_eq_of_mvpoly_poly_lem_1374, mvpoly_poly_deriv_eq_lem_208, mvpoly_poly_deriv_eq_lem_208, hp, aeval_rename]
    simp

end mvpolyPolyDerivDef_24

section Point
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem sum_le_lem_734 {M : Type} [AddCommMonoid M] (F : Fin (dim S r + 1) → M) :
    ∑ j, F j = ∑ l, ∑ κ, F (abelianHeightsDef_4 S r (l, κ)) := by
  rw [← (abelianHeightsDef_4 S r).sum_comp, Fintype.sum_prod_type]

private theorem polynomial_rings_iff_lem_522 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {l b : Fin (r + 1)} {κ κ' : CoreArithmeticNs1836 S} :
    abelianHeightsDef_4 S r (l, κ') ∈ mvpolyPolyDef_1274 Λ (abelianHeightsDef_4 S r (b, κ)) ↔ (l ∈ Λ b ∧ κ' = κ) ∨ (κ ≠ none ∧ l = b) := by
  simp only [mvpolyPolyDef_1274, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private theorem polynomial_rings_exists_lem_774 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (h : Interior (mvpolyPolyDef_1274 (S := S) Λ) x) :
    ∃ o, Λ o = ∅ ∧ x (abelianHeightsDef_4 S r (o, none)) ≠ 0 := by
  obtain ⟨j, hj, hx⟩ := h
  obtain ⟨⟨o, κ⟩, rfl⟩ := (abelianHeightsDef_4 S r).surjective j
  have hκ : κ = none := by
    by_contra hκ
    have : abelianHeightsDef_4 S r (o, κ) ∈ mvpolyPolyDef_1274 (S := S) Λ (abelianHeightsDef_4 S r (o, κ)) := polynomial_rings_iff_lem_522.2 (Or.inr ⟨hκ, rfl⟩)
    simp [hj] at this
  subst hκ
  refine ⟨o, ?_, hx⟩
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 coeff_ne_zero_of_val_lem
  have : abelianHeightsDef_4 S r (l, none) ∈ mvpolyPolyDef_1274 (S := S) Λ (abelianHeightsDef_4 S r (o, none)) := polynomial_rings_iff_lem_522.2 (Or.inl ⟨hl, rfl⟩)
  simp [hj] at this

variable (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

private theorem mvpolyPolyMvpolyDef (l : Fin (r + 1)) (κ : CoreArithmeticNs1836 S) (l' : Fin (r + 1)) (κ' : CoreArithmeticNs1836 S) :
    x (abelianHeightsDef_4 S r (l, κ)) * x (abelianHeightsDef_4 S r (l', κ')) = x (abelianHeightsDef_4 S r (l, κ')) * x (abelianHeightsDef_4 S r (l', κ)) := by
  have := hx (.inl ((l, κ), (l', κ')))
  simp only [eqns, Y, map_sub, map_mul, aeval_X] at this
  exact sub_eq_zero.1 this

private theorem polynomial_rings_eq_zero_lem_194 (i : ι) (κ : CoreArithmeticNs1836 S) : aeval (fun m => x (abelianHeightsDef_4 S r (m, κ))) (ρ i) = 0 := by
  have := hx (.inr (.inl (i, κ)))
  simpa [eqns, aeval_rename, Function.comp_def] using this

private theorem polynomial_rings_eq_lem_216 (b : Fin (r + 1)) (s : S) (t : Fin 2) :
    x (abelianHeightsDef_4 S r (b, abelian_heights_le_lem_14 s t)) * x (abelianHeightsDef_4 S r (b, den s t)) = x (abelianHeightsDef_4 S r (b, none)) ^ 2 := by
  fin_cases t
  · simpa [eqns, mvpolyPolyAbsDef_2, Y, abelian_heights_le_lem_14, den, sub_eq_zero] using hx (.inr (.inr (b, s, 0)))
  · simpa [eqns, mvpolyPolyAbsDef_2, Y, abelian_heights_le_lem_14, den, sub_eq_zero] using hx (.inr (.inr (b, s, 2)))

private theorem matrix_det_sum_ne_zero_lem_4 {b : Fin (r + 1)} (hb : x (abelianHeightsDef_4 S r (b, none)) ≠ 0) (κ : CoreArithmeticNs1836 S) :
    x (abelianHeightsDef_4 S r (b, κ)) ≠ 0 := by
  rcases κ with _ | ⟨s, t⟩
  · exact hb
  · have h0 : x (abelianHeightsDef_4 S r (b, some (s, 0))) * x (abelianHeightsDef_4 S r (b, some (s, 1))) ≠ 0 := by
      have := polynomial_rings_eq_lem_216 hx b s 0
      simp only [abelian_heights_le_lem_14, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    have h2 : x (abelianHeightsDef_4 S r (b, some (s, 2))) * x (abelianHeightsDef_4 S r (b, some (s, 3))) ≠ 0 := by
      have := polynomial_rings_eq_lem_216 hx b s 1
      simp only [abelian_heights_le_lem_14, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    fin_cases t
    · exact left_ne_zero_of_mul h0
    · exact right_ne_zero_of_mul h0
    · exact left_ne_zero_of_mul h2
    · exact right_ne_zero_of_mul h2

private theorem abelian_heights_ne_zero_of_coprime_coeff_lem {o : Fin (r + 1)} (ho : x (abelianHeightsDef_4 S r (o, none)) ≠ 0) {b : Fin (r + 1)} {κ : CoreArithmeticNs1836 S}
    (hb : x (abelianHeightsDef_4 S r (b, κ)) ≠ 0) : x (abelianHeightsDef_4 S r (b, none)) ≠ 0 := by
  intro h
  have := mvpolyPolyMvpolyDef hx b κ o none
  rw [h, zero_mul] at this
  exact mul_ne_zero hb ho this

end Point

section Values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem polynomial_rings_eq_zero_lem_128 {y : Fin (dim S r + 1) → L} (hxy : Tangent2 (eqns (S := S) ρ) x y) (l : Fin (r + 1))
    (κ : CoreArithmeticNs1836 S) (l' : Fin (r + 1)) (κ' : CoreArithmeticNs1836 S) :
    y (abelianHeightsDef_4 S r (l, κ)) * x (abelianHeightsDef_4 S r (l', κ')) + x (abelianHeightsDef_4 S r (l, κ)) * y (abelianHeightsDef_4 S r (l', κ')) -
      y (abelianHeightsDef_4 S r (l, κ')) * x (abelianHeightsDef_4 S r (l', κ)) - x (abelianHeightsDef_4 S r (l, κ')) * y (abelianHeightsDef_4 S r (l', κ)) = 0 := by
  have := (hxy.2 (.inl ((l, κ), (l', κ')))).2
  change mvpolyPolyDerivDef_24 x y _ = 0 at this
  simp only [eqns, Y, polynomial_rings_eq_of_mvpoly_poly_lem_518, polynomial_rings_eq_of_mvpoly_poly_lem_1374, mvpoly_poly_deriv_eq_lem_208, aeval_X] at this
  linear_combination this

private theorem polynomial_rings_eq_lem_5186 {y : Fin (dim S r + 1) → L} (hxy : Tangent2 (eqns (S := S) ρ) x y) {o : Fin (r + 1)}
    (ho : x (abelianHeightsDef_4 S r (o, none)) ≠ 0) :
    Tangent2 ρ (fun m => x (abelianHeightsDef_4 S r (m, none))) (fun m => y (abelianHeightsDef_4 S r (m, none))) := by
  refine ⟨fun h => ho (congrFun h o), fun i => ⟨polynomial_rings_eq_zero_lem_194 (fun i => (hxy.2 i).1) i none, ?_⟩⟩
  have := (hxy.2 (.inr (.inl (i, none)))).2
  change mvpolyPolyDerivDef_24 x y _ = 0 at this
  simp only [eqns] at this
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_582] at this
  exact this

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_890 (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (X W : Fin (r + 1) → L) (t : L) :
    logValue M c Λ b X (fun m => W m + t * X m) = logValue M c Λ b X W + t * logValue M c Λ b X X := by
  simp only [logValue]
  rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem coeff_eq_lem_266 (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : PolynomialRingsNs1216 ρ) {o : Fin (r + 1)}
    (h_step_hyp_7720 : ω.Λ o = ∅) (ho : x (abelianHeightsDef_4 S r (o, none)) ≠ 0) (a : Fin ω.g) {b : Fin (r + 1)} {κ : CoreArithmeticNs1836 S}
    (hj : x (abelianHeightsDef_4 S r (b, κ)) ≠ 0) (y : Fin (dim S r + 1) → L) :
    logValue (ω.M + 1) (coeff ω (cardDef_118 S ω.g (.inl a)) (abelianHeightsDef_4 S r (b, κ))) (mvpolyPolyDef_1274 ω.Λ (abelianHeightsDef_4 S r (b, κ)))
      (abelianHeightsDef_4 S r (b, κ)) x y =
    logValue ω.M (ω.c a b) (ω.Λ b) b (fun m => x (abelianHeightsDef_4 S r (m, none)))
      (fun m => y (abelianHeightsDef_4 S r (m, κ)) * x (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (b, κ))) := by
  have h_le_hyp_11880 := abelian_heights_ne_zero_of_coprime_coeff_lem hx ho hj
  have hunit : ∀ l ∈ ω.Λ b, x (abelianHeightsDef_4 S r (l, none)) ≠ 0 :=
    ω.unit L _ (fun i => polynomial_rings_eq_zero_lem_194 hx i none) ⟨o, h_step_hyp_7720, ho⟩ b h_le_hyp_11880
  have hcol : (x ∘ fun m => abelianHeightsDef_4 S r (m, κ)) =
      (x (abelianHeightsDef_4 S r (b, κ)) / x (abelianHeightsDef_4 S r (b, none))) • fun m => x (abelianHeightsDef_4 S r (m, none)) := by
    funext m
    have := mvpolyPolyMvpolyDef hx m κ b none
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hf : ∀ l, (if abelianHeightsDef_4 S r (l, κ) ∈ mvpolyPolyDef_1274 ω.Λ (abelianHeightsDef_4 S r (b, κ)) then
      x (abelianHeightsDef_4 S r (b, κ)) / x (abelianHeightsDef_4 S r (l, κ)) else 1) =
      (if l ∈ ω.Λ b then x (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (l, none)) else 1) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos (polynomial_rings_iff_lem_522.2 (Or.inl ⟨hl, rfl⟩)), if_pos hl]
      have := mvpolyPolyMvpolyDef hx l κ b none
      have h_ne_zero_hyp_608 := hunit l hl
      have h_eq_hyp_546 := matrix_det_sum_ne_zero_lem_4 hx h_ne_zero_hyp_608 κ
      rw [div_eq_div_iff h_eq_hyp_546 h_ne_zero_hyp_608]
      linear_combination -this
    · rw [if_neg hl]
      split_ifs with h
      · rcases polynomial_rings_iff_lem_522.1 h with ⟨h', -⟩ | ⟨-, rfl⟩
        · exact absurd h' hl
        · exact div_self hj
      · rfl
  have key : ∀ l, ∑ κ', aeval x (coeff ω (cardDef_118 S ω.g (.inl a)) (abelianHeightsDef_4 S r (b, κ)) (abelianHeightsDef_4 S r (l, κ'))) *
      (if abelianHeightsDef_4 S r (l, κ') ∈ mvpolyPolyDef_1274 ω.Λ (abelianHeightsDef_4 S r (b, κ)) then x (abelianHeightsDef_4 S r (b, κ)) / x (abelianHeightsDef_4 S r (l, κ')) else 1) *
      y (abelianHeightsDef_4 S r (l, κ')) = x (abelianHeightsDef_4 S r (b, κ)) ^ (ω.M + 2) / x (abelianHeightsDef_4 S r (b, none)) ^ (ω.M + 1) *
      (aeval (fun m => x (abelianHeightsDef_4 S r (m, none))) (ω.c a b l) *
        (if l ∈ ω.Λ b then x (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (l, none)) else 1) *
        (y (abelianHeightsDef_4 S r (l, κ)) * x (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (b, κ)))) := by
    intro l
    rw [Finset.sum_eq_single κ (fun κ' _ h => by simp [coeff, mvpolyPolyMvpolyDef_312, h]) (by simp), hf l]
    simp only [coeff, Equiv.symm_apply_apply, mvpolyPolyMvpolyDef_312, if_true, map_mul, Y, aeval_X, aeval_rename, hcol,
      polynomial_rings_eq_of_mvpoly_poly_lem_182 (ω.homogeneous a b l), div_pow]
    field_simp
    ring
  simp only [logValue]
  rw [sum_le_lem_734, Finset.sum_congr rfl fun l _ => key l, ← Finset.mul_sum,
    div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ h_le_hyp_11880), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ h_le_hyp_11880)]
  ring

private theorem coeff_eq_lem_274 (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : PolynomialRingsNs1216 ρ) (s : S) (t : Fin 2)
    {b : Fin (r + 1)} (artin_galois_le_lem_3434 : ∀ κ, x (abelianHeightsDef_4 S r (b, κ)) ≠ 0) (κ : CoreArithmeticNs1836 S) (y : Fin (dim S r + 1) → L) :
    logValue (ω.M + 1) (coeff ω (cardDef_118 S ω.g (.inr (s, t))) (abelianHeightsDef_4 S r (b, κ))) (mvpolyPolyDef_1274 ω.Λ (abelianHeightsDef_4 S r (b, κ)))
      (abelianHeightsDef_4 S r (b, κ)) x y =
    y (abelianHeightsDef_4 S r (b, abelian_heights_le_lem_14 s t)) / x (abelianHeightsDef_4 S r (b, abelian_heights_le_lem_14 s t)) - y (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (b, none)) := by
  have coeff_ne_zero_of_val_lem : (b, (none : CoreArithmeticNs1836 S)) ≠ (b, abelian_heights_le_lem_14 s t) := by simp [abelian_heights_le_lem_14]
  simp only [logValue]
  rw [Fintype.sum_eq_add (abelianHeightsDef_4 S r (b, none)) (abelianHeightsDef_4 S r (b, abelian_heights_le_lem_14 s t)) ((abelianHeightsDef_4 S r).injective.ne coeff_ne_zero_of_val_lem) ?_]
  · have hnd := polynomial_rings_eq_lem_216 hx b s t
    have h0 := artin_galois_le_lem_3434 none
    have hn := artin_galois_le_lem_3434 (abelian_heights_le_lem_14 s t)
    have hj := artin_galois_le_lem_3434 κ
    rcases κ with _ | h_ne_zero_hyp_520
    · have e1 : (if abelianHeightsDef_4 S r (b, none) ∈ mvpolyPolyDef_1274 ω.Λ (abelianHeightsDef_4 S r (b, none)) then
          x (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (b, none)) else 1) = 1 := by
        split_ifs <;> simp [h0]
      have e2 : abelianHeightsDef_4 S r (b, abelian_heights_le_lem_14 s t) ∉ mvpolyPolyDef_1274 ω.Λ (abelianHeightsDef_4 S r (b, none)) := by
        rw [polynomial_rings_iff_lem_522]; simp [abelian_heights_le_lem_14]
      have hd : x (abelianHeightsDef_4 S r (b, den s t)) = x (abelianHeightsDef_4 S r (b, none)) ^ 2 / x (abelianHeightsDef_4 S r (b, abelian_heights_le_lem_14 s t)) := by
        rw [eq_div_iff hn, ← hnd, mul_comm]
      rw [e1, if_neg e2]
      simp only [coeff, Equiv.symm_apply_apply, mvpolyPolyDef_174, if_true, Ne.symm coeff_ne_zero_of_val_lem, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, hd]
      field_simp
      ring
    · have e1 : abelianHeightsDef_4 S r (b, none) ∈ mvpolyPolyDef_1274 ω.Λ (abelianHeightsDef_4 S r (b, some h_ne_zero_hyp_520)) := polynomial_rings_iff_lem_522.2 (Or.inr ⟨by simp, rfl⟩)
      have e2 : abelianHeightsDef_4 S r (b, abelian_heights_le_lem_14 s t) ∈ mvpolyPolyDef_1274 ω.Λ (abelianHeightsDef_4 S r (b, some h_ne_zero_hyp_520)) := polynomial_rings_iff_lem_522.2 (Or.inr ⟨by simp, rfl⟩)
      rw [if_pos e1, if_pos e2]
      simp only [coeff, Equiv.symm_apply_apply, mvpolyPolyDef_174, if_true, Ne.symm coeff_ne_zero_of_val_lem, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, reduceCtorEq]
      field_simp
      ring
  · intro j ⟨h1, h2⟩
    obtain ⟨q, rfl⟩ := (abelianHeightsDef_4 S r).surjective j
    have h_eq_hyp_8490 : q ≠ (b, none) := fun h => h1 (by rw [h])
    have h2' : q ≠ (b, abelian_heights_le_lem_14 s t) := fun h => h2 (by rw [h])
    simp [coeff, mvpolyPolyDef_174, h_eq_hyp_8490, h2']

private theorem polynomial_rings_eq_lem_5382 {y : Fin (dim S r + 1) → L} (hxy : Tangent2 (eqns (S := S) ρ) x y) {b : Fin (r + 1)}
    {κ : CoreArithmeticNs1836 S} (h_le_hyp_11880 : x (abelianHeightsDef_4 S r (b, none)) ≠ 0) (hj : x (abelianHeightsDef_4 S r (b, κ)) ≠ 0) :
    (fun m => y (abelianHeightsDef_4 S r (m, κ)) * x (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (b, κ))) =
      fun m => y (abelianHeightsDef_4 S r (m, none)) + (y (abelianHeightsDef_4 S r (b, κ)) / x (abelianHeightsDef_4 S r (b, κ)) -
        y (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (b, none))) * x (abelianHeightsDef_4 S r (m, none)) := by
  funext m
  have Mi := mvpolyPolyMvpolyDef (fun i => (hxy.2 i).1) m κ b none
  have D := polynomial_rings_eq_zero_lem_128 hxy m κ b none
  have key : y (abelianHeightsDef_4 S r (m, κ)) * x (abelianHeightsDef_4 S r (b, none)) * x (abelianHeightsDef_4 S r (b, none)) =
      y (abelianHeightsDef_4 S r (m, none)) * x (abelianHeightsDef_4 S r (b, none)) * x (abelianHeightsDef_4 S r (b, κ)) +
      (y (abelianHeightsDef_4 S r (b, κ)) * x (abelianHeightsDef_4 S r (b, none)) - x (abelianHeightsDef_4 S r (b, κ)) * y (abelianHeightsDef_4 S r (b, none))) *
        x (abelianHeightsDef_4 S r (m, none)) := by
    linear_combination x (abelianHeightsDef_4 S r (b, none)) * D - y (abelianHeightsDef_4 S r (b, none)) * Mi
  rw [← mul_div_mul_right _ _ h_le_hyp_11880, key]
  field_simp

end Values

theorem coeff_prop_of_card_lem (ω : PolynomialRingsNs1216 ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (j j' : Fin (dim S r + 1)) : (coeff ω a j j').IsHomogeneous (ω.M + 1) := by
  have hp : ∀ (i : Fin (dim S r + 1)) (n : ℕ), ((X i : MvPolynomial _ k) ^ n).IsHomogeneous n :=
    fun i n => by simpa using (isHomogeneous_X k i).pow n
  obtain ⟨a, rfl⟩ := (cardDef_118 S ω.g).surjective a
  rcases a with a | ⟨s, t⟩
  · simp only [coeff, Equiv.symm_apply_apply, mvpolyPolyMvpolyDef_312]
    split_ifs
    · have h := (isHomogeneous_X k (abelianHeightsDef_4 S r (((abelianHeightsDef_4 S r).symm j).1, ((abelianHeightsDef_4 S r).symm j).2))).mul
        ((ω.homogeneous a ((abelianHeightsDef_4 S r).symm j).1 ((abelianHeightsDef_4 S r).symm j').1).rename_isHomogeneous
          (f := fun m => abelianHeightsDef_4 S r (m, ((abelianHeightsDef_4 S r).symm j).2)))
      rw [show 1 + ω.M = ω.M + 1 from Nat.add_comm _ _] at h
      exact h
    · exact isHomogeneous_zero _ _ _
  · simp only [coeff, Equiv.symm_apply_apply, mvpolyPolyDef_174]
    split_ifs
    · exact (hp _ _).neg
    · exact (hp _ _).mul (isHomogeneous_X _ _)
    · exact hp _ _
    · exact isHomogeneous_zero _ _ _

theorem polynomial_rings_ne_zero_lem_166 (ω : PolynomialRingsNs1216 ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : Interior (mvpolyPolyDef_1274 ω.Λ) x) (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    ∀ l ∈ mvpolyPolyDef_1274 ω.Λ b, x l ≠ 0 := by
  obtain ⟨o, h_step_hyp_7720, ho⟩ := polynomial_rings_exists_lem_774 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (abelianHeightsDef_4 S r).surjective b
  have h_le_hyp_11880 := abelian_heights_ne_zero_of_coprime_coeff_lem hx ho hb
  intro l hl
  obtain ⟨⟨l, κ'⟩, rfl⟩ := (abelianHeightsDef_4 S r).surjective l
  rcases polynomial_rings_iff_lem_522.1 hl with ⟨hl, -⟩ | ⟨-, rfl⟩
  · exact matrix_det_sum_ne_zero_lem_4 hx (ω.unit L _ (fun i => polynomial_rings_eq_zero_lem_194 hx i none) ⟨o, h_step_hyp_7720, ho⟩ b h_le_hyp_11880 l hl) κ'
  · exact matrix_det_sum_ne_zero_lem_4 hx h_le_hyp_11880 κ'

theorem coeff_eq_zero_of_card_lem (ω : PolynomialRingsNs1216 ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : Interior (mvpolyPolyDef_1274 ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    logValue (ω.M + 1) (coeff ω a b) (mvpolyPolyDef_1274 ω.Λ b) b x x = 0 := by
  obtain ⟨o, h_step_hyp_7720, ho⟩ := polynomial_rings_exists_lem_774 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (abelianHeightsDef_4 S r).surjective b
  obtain ⟨a, rfl⟩ := (cardDef_118 S ω.g).surjective a
  have h_le_hyp_11880 := abelian_heights_ne_zero_of_coprime_coeff_lem hx ho hb
  rcases a with a | ⟨s, t⟩
  · rw [coeff_eq_lem_266 hx ω h_step_hyp_7720 ho a hb]
    have : (fun m => x (abelianHeightsDef_4 S r (m, κ)) * x (abelianHeightsDef_4 S r (b, none)) / x (abelianHeightsDef_4 S r (b, κ))) =
        fun m => x (abelianHeightsDef_4 S r (m, none)) := by
      funext m
      rw [div_eq_iff hb]
      exact mvpolyPolyMvpolyDef hx m κ b none
    rw [this]
    exact ω.polynomialRingsDef_106 L _ (fun i => polynomial_rings_eq_zero_lem_194 hx i none) ⟨o, h_step_hyp_7720, ho⟩ a b h_le_hyp_11880
  · rw [coeff_eq_lem_274 hx ω s t (matrix_det_sum_ne_zero_lem_4 hx h_le_hyp_11880), div_self (matrix_det_sum_ne_zero_lem_4 hx h_le_hyp_11880 _), div_self h_le_hyp_11880, sub_self]

theorem polynomial_rings_prop_lem_78 (ω : PolynomialRingsNs1216 ρ) (L : Type) [Field L] [Algebra k L] (x y : Fin (dim S r + 1) → L)
    (hxy : Tangent2 (eqns (S := S) ρ) x y) (hint : Interior (mvpolyPolyDef_1274 ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b b' : Fin (dim S r + 1)) (hb : x b ≠ 0) (hb' : x b' ≠ 0) :
    logValue (ω.M + 1) (coeff ω a b) (mvpolyPolyDef_1274 ω.Λ b) b x y = logValue (ω.M + 1) (coeff ω a b') (mvpolyPolyDef_1274 ω.Λ b') b' x y := by
  have hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0 := fun i => (hxy.2 i).1
  obtain ⟨o, h_step_hyp_7720, ho⟩ := polynomial_rings_exists_lem_774 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (abelianHeightsDef_4 S r).surjective b
  obtain ⟨⟨b', κ'⟩, rfl⟩ := (abelianHeightsDef_4 S r).surjective b'
  obtain ⟨a, rfl⟩ := (cardDef_118 S ω.g).surjective a
  have h_le_hyp_11880 := abelian_heights_ne_zero_of_coprime_coeff_lem hx ho hb
  have h_eq_hyp_1234 := abelian_heights_ne_zero_of_coprime_coeff_lem hx ho hb'
  have hX : ∀ i, aeval (fun m => x (abelianHeightsDef_4 S r (m, none))) (ρ i) = 0 := fun i => polynomial_rings_eq_zero_lem_194 hx i none
  rcases a with a | ⟨s, t⟩
  · rw [coeff_eq_lem_266 hx ω h_step_hyp_7720 ho a hb, coeff_eq_lem_266 hx ω h_step_hyp_7720 ho a hb', polynomial_rings_eq_lem_5382 hxy h_le_hyp_11880 hb, polynomial_rings_eq_lem_5382 hxy h_eq_hyp_1234 hb',
      polynomial_rings_eq_of_mvpoly_poly_lem_890, polynomial_rings_eq_of_mvpoly_poly_lem_890, ω.polynomialRingsDef_106 L _ hX ⟨o, h_step_hyp_7720, ho⟩ a b h_le_hyp_11880,
      ω.polynomialRingsDef_106 L _ hX ⟨o, h_step_hyp_7720, ho⟩ a b' h_eq_hyp_1234, mul_zero, mul_zero, add_zero, add_zero]
    exact ω.glue L _ _ (polynomial_rings_eq_lem_5186 hxy ho) ⟨o, h_step_hyp_7720, ho⟩ a b b' h_le_hyp_11880 h_eq_hyp_1234
  · rw [coeff_eq_lem_274 hx ω s t (matrix_det_sum_ne_zero_lem_4 hx h_le_hyp_11880), coeff_eq_lem_274 hx ω s t (matrix_det_sum_ne_zero_lem_4 hx h_eq_hyp_1234)]
    have Mi := mvpolyPolyMvpolyDef hx b (abelian_heights_le_lem_14 s t) b' none
    have D := polynomial_rings_eq_zero_lem_128 hxy b (abelian_heights_le_lem_14 s t) b' none
    rw [div_sub_div _ _ (matrix_det_sum_ne_zero_lem_4 hx h_le_hyp_11880 _) h_le_hyp_11880, div_sub_div _ _ (matrix_det_sum_ne_zero_lem_4 hx h_eq_hyp_1234 _) h_eq_hyp_1234,
      div_eq_div_iff (mul_ne_zero (matrix_det_sum_ne_zero_lem_4 hx h_le_hyp_11880 _) h_le_hyp_11880) (mul_ne_zero (matrix_det_sum_ne_zero_lem_4 hx h_eq_hyp_1234 _) h_eq_hyp_1234)]
    linear_combination x (abelianHeightsDef_4 S r (b, none)) * x (abelianHeightsDef_4 S r (b', abelian_heights_le_lem_14 s t)) * D -
      (y (abelianHeightsDef_4 S r (b, none)) * x (abelianHeightsDef_4 S r (b', abelian_heights_le_lem_14 s t)) + y (abelianHeightsDef_4 S r (b', abelian_heights_le_lem_14 s t)) * x (abelianHeightsDef_4 S r (b, none))) * Mi

end Corollaries.LogCotangent.PolynomialRingsNs284
