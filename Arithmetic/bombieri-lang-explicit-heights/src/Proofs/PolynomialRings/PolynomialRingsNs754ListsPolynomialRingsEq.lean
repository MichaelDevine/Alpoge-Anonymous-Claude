import Proofs.PolynomialRings.PolynomialRingsNs754PolynomialRingsEq

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs754

open MvPolynomial V.SchemeSetting

section Lists

theorem polynomial_rings_eq_lem_6560 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    IsCoreArithmeticExistsPred22 T x l = x (T.get ⟨l, h⟩) := by
  simp [IsCoreArithmeticExistsPred22, List.getD_eq_getElem?_getD, h]

theorem polynomial_rings_eq_zero_lem_420 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    IsCoreArithmeticExistsPred22 T x l = 0 := by
  simp [IsCoreArithmeticExistsPred22, List.getD_eq_getElem?_getD, h]

theorem polynomial_rings_lt_lem_208 {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) (l : ℕ) :
    IsCoreArithmeticExistsPred22 (List.range N) x l = if l < N then x l else 0 := by
  split_ifs with h
  · rw [polynomial_rings_eq_lem_6560 _ _ (by simpa using h)]
    simp
  · exact polynomial_rings_eq_zero_lem_420 _ _ (by simpa using h)

theorem polynomial_rings_eq_lem_1262 {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0) (T : List ℕ) (x : ℕ → R) :
    f ∘ IsCoreArithmeticExistsPred22 T x = IsCoreArithmeticExistsPred22 T (f ∘ x) := by
  funext l
  by_cases h : l < T.length
  · simp only [Function.comp_apply, polynomial_rings_eq_lem_6560 _ _ h]
  · simp only [Function.comp_apply, polynomial_rings_eq_zero_lem_420 _ _ (not_lt.1 h), hf]

theorem polynomial_rings_eq_lem_3112 {R : Type} [Zero R] {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) (x : ℕ → R) :
    IsCoreArithmeticExistsPred22 T (IsCoreArithmeticExistsPred22 (List.range N) x) = IsCoreArithmeticExistsPred22 T x := by
  funext l
  by_cases h : l < T.length
  · rw [polynomial_rings_eq_lem_6560 _ _ h, polynomial_rings_eq_lem_6560 _ _ h, polynomial_rings_lt_lem_208]
    simp only [hT _ (List.get_mem _ _), ↓reduceIte]
  · rw [polynomial_rings_eq_zero_lem_420 _ _ (not_lt.1 h), polynomial_rings_eq_zero_lem_420 _ _ (not_lt.1 h)]

theorem polynomial_rings_eq_zero_lem_10 {R S : Type} (f : R → S) (a : R) (x : ℕ → R) : f ∘ computable_eq_lem_6 a x = computable_eq_lem_6 (f a) (f ∘ x) := by
  funext i
  cases i <;> rfl

@[simp] theorem polynomial_rings_eq_zero_lem_332 {R : Type} [CommRing R] (x : ℕ → R) : SearchProcedure.val x [] = 0 := rfl

@[simp] theorem polynomial_rings_mem_lem_266 (l : ℕ) : SearchProcedure.tendsto_exists_lem l [] = [] := rfl

theorem artin_galois_mem_lem_720 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (x : ℕ → A)
    (hx : ∀ i, x i ∈ S) (p : SearchProcedure) : p.val x ∈ S := by
  have h := artin_galois_eq_lem_8756 (S.val : S →+* A) (fun i => ⟨x i, hx i⟩) p
  have e : (S.val : S →+* A) ∘ (fun i => (⟨x i, hx i⟩ : S)) = x := rfl
  rw [e] at h
  rw [← h]
  exact SetLike.coe_mem _

end Lists

variable (c : ArtinGaloisNs2698) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

theorem polynomial_rings_eq_zero_lem_338 {j : ℕ} (h : c.2.1.length ≤ j) : c.artinGaloisDef_50 N T η j = 0 := by
  simp [ArtinGaloisNs2698.artinGaloisDef_50, List.getElem?_eq_none h]

def polynomialRingsDef_528 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (c.artinGaloisDef_50 N T η))

def IsCoreArithmeticEqPred10 : polynomialRingsDef_528 c N T η →+* ℂ := (polynomialRingsDef_528 c N T η).val

theorem inj_eq_lem_342 : Function.Injective (IsCoreArithmeticEqPred10 c N T η) := Subtype.val_injective

def mvpolyPolySuppDef_10 (j : ℕ) : polynomialRingsDef_528 c N T η := ⟨c.artinGaloisDef_50 N T η j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

@[simp] theorem polynomial_rings_eq_lem_4550 (j : ℕ) : IsCoreArithmeticEqPred10 c N T η (mvpolyPolySuppDef_10 c N T η j) = c.artinGaloisDef_50 N T η j := rfl

theorem polynomial_rings_eq_lem_1658 : IsCoreArithmeticEqPred10 c N T η ∘ mvpolyPolySuppDef_10 c N T η = c.artinGaloisDef_50 N T η := rfl

def polynomialRingsDef_1020 (i : ℕ) : polynomialRingsDef_528 c N T η :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (mvpolyPolySuppDef_10 c N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (mvpolyPolySuppDef_10 c N T η)

theorem polynomial_rings_eq_zero_lem_144 (i : ℕ) : IsCoreArithmeticEqPred10 c N T η (polynomialRingsDef_1020 c N T η i) = c.sum_eq_lem_32 N T η i := by
  rw [polynomialRingsDef_1020, map_div₀, artin_galois_eq_lem_8756, artin_galois_eq_lem_8756, polynomial_rings_eq_lem_1658]
  rfl

theorem polynomial_rings_eq_zero_lem_284 {j : ℕ} (h : c.2.1.length ≤ j) : mvpolyPolySuppDef_10 c N T η j = 0 :=
  Subtype.ext (polynomial_rings_eq_zero_lem_338 c N T η h)

theorem polynomial_rings_eq_lem_3348 : IntermediateField.adjoin ℚ (Set.range (mvpolyPolySuppDef_10 c N T η)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem polynomial_rings_eq_lem_4848 {M : ℕ} (hM : M + 1 = c.2.1.length) :
    IntermediateField.adjoin ℚ (Set.range fun j : Fin (M + 1) => mvpolyPolySuppDef_10 c N T η j) = ⊤ := by
  rw [eq_top_iff, ← polynomial_rings_eq_lem_3348 c N T η, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j < M + 1
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨j, h⟩, rfl⟩
  · rw [polynomial_rings_eq_zero_lem_284 c N T η (by omega)]
    exact zero_mem _

variable {c N T η} (core_arithmetic_eq_lem_15176 : c.CoreArithmeticModelNs N T η) (hT : ∀ i ∈ T, i < N)

include core_arithmetic_eq_lem_15176 in
theorem log_le_lem_1144 {i : ℕ} (hi : i < N) : η i ∈ polynomialRingsDef_528 c N T η := by
  rcases core_arithmetic_eq_lem_15176.2.2.2.2.1 i hi with h | ⟨j, -, h⟩
  · rw [h]
    exact zero_mem _
  · rw [h]
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

def schemesCurvesDef_850 (l : Fin T.length) : polynomialRingsDef_528 c N T η := ⟨η (T.get l), log_le_lem_1144 core_arithmetic_eq_lem_15176 (hT _ (List.get_mem _ _))⟩

def core_arithmetic_eq_lem_25240 (l : ℕ) : polynomialRingsDef_528 c N T η := if h : l < T.length then schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT ⟨l, h⟩ else 0

theorem polynomial_rings_lt_lem_154 : IsCoreArithmeticEqPred10 c N T η ∘ core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT = IsCoreArithmeticExistsPred22 T η := by
  funext l
  unfold core_arithmetic_eq_lem_25240
  by_cases h : l < T.length
  · simp only [Function.comp_apply, h, ↓reduceDIte, polynomial_rings_eq_lem_6560 _ _ h]
    rfl
  · simp only [Function.comp_apply, h, ↓reduceDIte, map_zero, polynomial_rings_eq_zero_lem_420 _ _ (not_lt.1 h)]

theorem polynomial_rings_eq_lem_6384 (p : SearchProcedure) (a : polynomialRingsDef_528 c N T η) :
    IsCoreArithmeticEqPred10 c N T η (p.val (computable_eq_lem_6 a (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT))) = p.val (computable_eq_lem_6 (IsCoreArithmeticEqPred10 c N T η a) (IsCoreArithmeticExistsPred22 T η)) := by
  rw [artin_galois_eq_lem_8756, polynomial_rings_eq_zero_lem_10, polynomial_rings_lt_lem_154]

theorem polynomial_rings_eq_lem_734 (hg : ArtinGaloisNs1996 T η) : AlgebraicIndependent ℚ (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT) :=
  AlgebraicIndependent.of_comp (polynomialRingsDef_528 c N T η).val hg

theorem polynomial_rings_prop_lem_1638 (hL : IsMvpolyPolyDerivIffPred) (j : ℕ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT))) (mvpolyPolySuppDef_10 c N T η j) := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := core_arithmetic_eq_lem_15176.2.2.2.1 j hj
    refine polynomial_rings_prop_lem_1346 hL _ (c.2.2.1.getD j []) _ (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT) (fun i => ?_) ?_ ?_
    · unfold core_arithmetic_eq_lem_25240
      split_ifs
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact zero_mem _
    · exact inj_eq_lem_342 c N T η ((polynomial_rings_eq_lem_6384 core_arithmetic_eq_lem_15176 hT _ _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← polynomial_rings_eq_lem_4550, ← polynomial_rings_eq_lem_6384 core_arithmetic_eq_lem_15176 hT, h, map_zero]
  · rw [polynomial_rings_eq_zero_lem_284 c N T η (not_lt.1 hj)]
    exact isAlgebraic_zero

theorem polynomial_rings_prop_lem_1044 (hL : IsMvpolyPolyDerivIffPred) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT))) (polynomialRingsDef_528 c N T η) := by
  let S := Algebra.adjoin ℚ (Set.range (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT))
  let C : IntermediateField ℚ (polynomialRingsDef_528 c N T η) :=
    { (Subalgebra.algebraicClosure S (polynomialRingsDef_528 c N T η)).restrictScalars ℚ with
      inv_mem' := fun x hx => (IsAlgebraic.inv_iff (R := S)).2 hx }
  have h : ⊤ ≤ C := by
    rw [← polynomial_rings_eq_lem_3348 c N T η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact polynomial_rings_prop_lem_1638 core_arithmetic_eq_lem_15176 hT hL j
  exact ⟨fun x => h trivial⟩

theorem polynomial_rings_eq_lem_6376 (hL : IsMvpolyPolyDerivIffPred) (hg : ArtinGaloisNs1996 T η) : IsTranscendenceBasis ℚ (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT) :=
  (polynomial_rings_eq_lem_734 core_arithmetic_eq_lem_15176 hT hg).isTranscendenceBasis_iff_isAlgebraic.2 (polynomial_rings_prop_lem_1044 core_arithmetic_eq_lem_15176 hT hL)

end Arithmetic2.SearchHeights.PolynomialRingsNs754
