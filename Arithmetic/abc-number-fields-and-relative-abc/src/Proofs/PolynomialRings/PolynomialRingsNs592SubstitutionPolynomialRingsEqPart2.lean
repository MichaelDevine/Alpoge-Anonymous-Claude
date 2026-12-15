import Proofs.WittSubspace.RelativeFormDefsOrderPart2

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs592
open MvPolynomial Arithmetic2.V
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

variable {k : Type} [CommRing k]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x P = aeval (Sum.elim c x) P := by
  rw [abelianHeightsDef_36, aeval_def, algebraMap_int_eq]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1288 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem mvpoly_poly_eq_of_supp_lem {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m,
        aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section SchemesCurvesNs798
variable {γ ι : Type} [Fintype ι]

def mvpolyPolyDerivDef_6 (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, abelianHeightsDef_36 c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_334 (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDerivDef_6 c x w (P - Q) = mvpolyPolyDerivDef_6 c x w P - mvpolyPolyDerivDef_6 c x w Q := by
  simp [mvpolyPolyDerivDef_6, sub_mul, Finset.sum_sub_distrib]

theorem mvpoly_poly_eq_zero_lem_278 : mvpolyPolyDerivDef_6 c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [mvpolyPolyDerivDef_6]

theorem mvpoly_poly_deriv_eq_zero_lem_22 (g : γ) : mvpolyPolyDerivDef_6 c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [mvpolyPolyDerivDef_6, pderiv_X]

theorem mvpoly_poly_deriv_eq_lem_244 [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    mvpolyPolyDerivDef_6 c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l,
        aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, polynomial_rings_eq_of_mvpoly_poly_lem_400, aeval_rename]
  rfl

theorem deriv_sum_eq_of_mvpoly_poly_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    mvpolyPolyDerivDef_6 c x w (aeval Φ P) = ∑ m, aeval (fun n => abelianHeightsDef_36 c x (Φ n))
        (pderiv m P) * mvpolyPolyDerivDef_6 c x w (Φ m) := by
  simp only [mvpolyPolyDerivDef_6, mvpoly_poly_eq_of_supp_lem, map_sum, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_1288,
      Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end SchemesCurvesNs798

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) =
    abelianHeightsDef_36 c x P := by
  rw [subst, polynomial_rings_eq_of_mvpoly_poly_lem_400]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_6 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr,
          smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end Arithmetic2.RelativeForm.PolynomialRingsNs592

end

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs1732
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm.PolynomialRingsNs592
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : PolynomialRingsNs116 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev PolynomialRingsStruct146 : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev PolynomialRingsStruct324 : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (PolynomialRingsStruct324 a ξ) := Fintype.ofFinite _

abbrev Variants : Type := PolynomialRingsStruct146 𝓛 ⊕ (Unit ⊕ PolynomialRingsStruct324 a ξ)

abbrev inj_exists_of_matrix_lem : ℕ := Fintype.card (Variants 𝓛 a ξ)

def cardDef_6 : Fin (inj_exists_of_matrix_lem 𝓛 a ξ) ≃ Variants 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev ConvexMeasureNs240 : Type := Fin 𝓛.s ⊕ Fin (inj_exists_of_matrix_lem 𝓛 a ξ)

variable {𝓛} in
def polynomialRingsDef_548 {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem polynomial_rings_mem_lem_450 {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (polynomialRingsDef_548 h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem poly_mem_lem_46 (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e :=
  Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem polynomial_rings_ne_zero_lem_426 (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem mvpoly_poly_le_lem_290 (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def mvpolyPolyDef_260 (δ : Variants 𝓛 a ξ) : MvPolynomial (ConvexMeasureNs240 𝓛 a ξ) ℤ := X (.inr ((cardDef_6 𝓛 a ξ).symm δ))

def artinGaloisDef_50 (l : Fin d) : MvPolynomial (ConvexMeasureNs240 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (polynomialRingsDef_548 h)) else mvpolyPolyDef_260 𝓛 a ξ
      (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem polynomial_rings_eq_lem_6278 (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : polynomialRingsDef_548 h = j :=
  𝓛.e.injective (polynomial_rings_mem_lem_450 h)

theorem polynomial_rings_eq_lem_614 (j : Fin 𝓛.s) : artinGaloisDef_50 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [artinGaloisDef_50, poly_mem_lem_46, ↓reduceDIte, polynomial_rings_eq_lem_6278]

theorem mvpoly_poly_eq_lem_1262 (u : PolynomialRingsStruct146 𝓛) : artinGaloisDef_50 𝓛 a ξ u.1 =
    mvpolyPolyDef_260 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [artinGaloisDef_50, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ ConvexMeasureNs240 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (artinGaloisDef_50 𝓛 a ξ l)) P

def mvpolyPolyDef_368 : Variants 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ ConvexMeasureNs240 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (mvpolyPolyDef_260 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (mvpolyPolyDef_260 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ
                       (rename .inr (ξ z.1))

def abelianHeightsDef_224 : PolynomialRingsNs116 (Fin 𝓛.s) (inj_exists_of_matrix_lem 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => mvpolyPolyDef_368 𝓛 a ξ (cardDef_6 𝓛 a ξ j)

def absDef_338 : Variants 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def core_arithmetic_nonempty_lem : ConvexMeasureNs240 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => absDef_338 𝓛 a ξ (cardDef_6 𝓛 a ξ j)

def matrixMatrixDerivDef (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : Variants 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def tangent_2 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (ConvexMeasureNs240 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => matrixMatrixDerivDef 𝓛 a ξ v i (cardDef_6 𝓛 a ξ j)

theorem polynomial_rings_eq_lem_4824 (δ : Variants 𝓛 a ξ) : aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (mvpolyPolyDef_260 𝓛 a ξ δ) =
    absDef_338 𝓛 a ξ δ := by
  simp [mvpolyPolyDef_260, core_arithmetic_nonempty_lem]

theorem mvpoly_poly_mem_lem_88 (l : Fin d) : aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (artinGaloisDef_50 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [artinGaloisDef_50, h, ↓reduceDIte]
    simp [core_arithmetic_nonempty_lem, polynomial_rings_mem_lem_450 h]
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨l, h⟩, map_sub, polynomial_rings_eq_lem_4824]
    simp [absDef_338]

theorem mvpoly_poly_eq_lem_1674 (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (core_arithmetic_nonempty_lem 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (artinGaloisDef_50 𝓛 a ξ l)) m :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact mvpoly_poly_mem_lem_88 𝓛 a ξ l

theorem polynomial_rings_eq_of_mvpoly_poly_lem_294 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (lift 𝓛 a ξ P) = abelianHeightsDef_36 c a P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_400, lift, polynomial_rings_eq_of_mvpoly_poly_lem_1288, mvpoly_poly_eq_lem_1674]

variable {𝓛 a}

theorem polynomial_rings_eq_zero_lem_412 (c : 𝓛.γ → k) (hS : IsMvpolyPolyPropPred234 𝓛 c a) (δ : Variants 𝓛 a ξ) :
    abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (mvpolyPolyDef_368 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_294, ← polynomial_rings_eq_of_mvpoly_poly_lem_232]
    exact hS.1 u.1 u.2
  · simp [mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_400, aeval_rename, polynomial_rings_eq_lem_4824, absDef_338]
  · rw [mvpolyPolyDef_368, map_sub, polynomial_rings_eq_of_mvpoly_poly_lem_294, polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_400, aeval_rename, aeval_rename]
    simp [Function.comp_def, polynomial_rings_eq_lem_4824, absDef_338]

theorem abs_ne_zero_lem_314 (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : ConvexMeasureNs240 𝓛 a ξ) : core_arithmetic_nonempty_lem 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [core_arithmetic_nonempty_lem, Sum.elim_inr]
    rcases cardDef_6 𝓛 a ξ j with u | _ | z
    · exact polynomial_rings_ne_zero_lem_426 a u.1
    · exact one_ne_zero
    · exact z.2

end Arithmetic2.RelativeForm.PolynomialRingsNs1732

end
