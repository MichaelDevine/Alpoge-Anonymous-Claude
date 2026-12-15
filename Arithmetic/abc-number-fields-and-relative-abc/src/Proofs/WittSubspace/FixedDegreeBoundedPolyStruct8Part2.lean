import Proofs.WittSubspace.FixedDegreeFiltrationWittCoeffLtPart2
import Proofs.WittSubspace.FixedDegreeMainWittSubspaceMainPart2
import Proofs.WittSubspace.FixedDegreeHelpersWittEqCoeffPart2
import Proofs.WittSubspace.FixedDegreeInductionWittCoeffLtPart2
import Proofs.WittSubspace.FixedDegreeMvpolyPolyMvpolyPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

namespace WittSubspaceBoundedNs

section convexMeasureDef_66
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R]

private abbrev PolyStruct8 (R ι κ : Type) [CommRing R] (m : ℕ) : Type :=
  CoreArithmeticNs16 (CoreArithmeticNs16 (LaurentPolynomial R) fun _ : ι => m + 1) fun _ : κ => m + 1

variable (p m) in
private def polyDef_24 (R ι : Type) [CommRing R] :
    CoreArithmeticNs16 R (fun _ : ι => m + 1) →+* CoreArithmeticNs16 (LaurentPolynomial R) fun _ : ι => m + 1 :=
  (mvpolyPolyDef_1388 fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => LaurentPolynomial.T (-1) ^ p ^ v.1.2).comp
    (MvPolynomial.map LaurentPolynomial.C)

variable (p m) in
private def wittSubspaceDef_402 [DecidableEq κ] (k : κ) :
    CoreArithmeticNs16 (CoreArithmeticNs16 R fun _ : ι => m + 1) (fun _ : κ => m + 1) →+* PolyStruct8 R ι κ m :=
  (mvpolyPolyDef_1388 fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) =>
    C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)).comp
    (MvPolynomial.map (polyDef_24 p m R ι))

omit [Fact p.Prime] in
private theorem poly_eq_lem_234 (r : R) :
    polyDef_24 p m R ι (C r) = C (LaurentPolynomial.C r) := by
  rw [polyDef_24, RingHom.comp_apply, map_C, mvpolyPolyDef_1388, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem poly_eq_lem_312 (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    polyDef_24 p m R ι (X v) = C (LaurentPolynomial.T (-1) ^ p ^ v.1.2) * X v := by
  rw [polyDef_24, RingHom.comp_apply, map_X, mvpolyPolyDef_1388, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_868 [DecidableEq κ] (k : κ) (s : CoreArithmeticNs16 R fun _ : ι => m + 1) :
    wittSubspaceDef_402 p m k (C s : CoreArithmeticNs16 (CoreArithmeticNs16 R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (polyDef_24 p m R ι s) := by
  rw [wittSubspaceDef_402, RingHom.comp_apply, map_C, mvpolyPolyDef_1388, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem poly_eq_lem_56 [DecidableEq κ] (k : κ) (v : ConvexMeasureNs106 fun _ : κ => m + 1) :
    wittSubspaceDef_402 p m k (X v : CoreArithmeticNs16 (CoreArithmeticNs16 R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)) * X v := by
  rw [wittSubspaceDef_402, RingHom.comp_apply, map_X, mvpolyPolyDef_1388, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem poly_coeff_eq_lem_10 [DecidableEq κ] (k : κ)
    (g : CoreArithmeticNs16 (CoreArithmeticNs16 R fun _ : ι => m + 1) fun _ : κ => m + 1) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1)
    (c : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    ((wittSubspaceDef_402 p m k g).coeff I).coeff c = LaurentPolynomial.C ((g.coeff I).coeff c) *
      LaurentPolynomial.T ((absDef_436 p I k : ℤ) -
        (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ)) := by
  rw [wittSubspaceDef_402, RingHom.comp_apply, coeff_eq_of_mvpoly_poly_lem_342, coeff_map,
    witt_subspace_eq_lem_3560 I (fun v => if v.1.1 = k then p ^ v.1.2 else 0), ← map_pow, coeff_C_mul,
    polyDef_24, RingHom.comp_apply, coeff_eq_of_mvpoly_poly_lem_342, coeff_map,
    witt_subspace_eq_lem_3560 c (fun v => p ^ v.1.2), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  simp only [absDef_436, mul_one, mul_neg]
  ring

end convexMeasureDef_66

section Bounded
variable {R ι κ : Type} [CommRing R] {m : ℕ}

variable (R ι κ m) in
private def core_arithmetic_eq_lem_270 (D : ℤ) : AddSubgroup (PolyStruct8 R ι κ m) :=
  mvpolyPolyDef_36 (mvpolyPolyDef_36 (polyDef_34 R D))

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {D E : ℤ} {g h : PolyStruct8 R ι κ m} (hg : g ∈ core_arithmetic_eq_lem_270 R ι κ m D)
    (hh : h ∈ core_arithmetic_eq_lem_270 R ι κ m E) : g * h ∈ core_arithmetic_eq_lem_270 R ι κ m (D + E) :=
  witt_subspace_mem_of_mvpoly_poly_lem (fun _ hx _ hy => witt_subspace_mem_of_mvpoly_poly_lem (fun _ ha _ hb => witt_subspace_mem_of_poly_lem_4 ha hb) hx hy) hg hh

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {D E : ℤ} (h : D ≤ E) : core_arithmetic_eq_lem_270 R ι κ m D ≤ core_arithmetic_eq_lem_270 R ι κ m E :=
  mvpoly_poly_le_lem_148 (mvpoly_poly_le_lem_148 (poly_le_lem_8 h))

private theorem poly_mem_lem_16 : (1 : LaurentPolynomial R) ∈ polyDef_34 R 0 := by
  simpa using poly_coeff_mem_lem_16 (1 : R)

private theorem witt_subspace_mem_of_poly_lem_2 {b : LaurentPolynomial R} {D : ℤ} (hb : b ∈ polyDef_34 R D) :
    (C (C b) : PolyStruct8 R ι κ m) ∈ core_arithmetic_eq_lem_270 R ι κ m D :=
  mvpoly_poly_mem_lem (mvpoly_poly_mem_lem hb)

private theorem witt_subspace_mem_lem_298 (v : ConvexMeasureNs106 fun _ : κ => m + 1) :
    (X v : PolyStruct8 R ι κ m) ∈ core_arithmetic_eq_lem_270 R ι κ m 0 :=
  mvpoly_poly_mem_lem_58 (by simpa using mvpoly_poly_mem_lem (σ := ConvexMeasureNs106 fun _ : ι => m + 1) poly_mem_lem_16) v

private theorem witt_subspace_mem_lem_224 (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    (C (X v) : PolyStruct8 R ι κ m) ∈ core_arithmetic_eq_lem_270 R ι κ m 0 :=
  mvpoly_poly_mem_lem (mvpoly_poly_mem_lem_58 poly_mem_lem_16 v)

private theorem witt_subspace_mem_lem_128 {D : ℤ} {g : PolyStruct8 R ι κ m} (hg : g ∈ core_arithmetic_eq_lem_270 R ι κ m D)
    (e : ℕ) : g ^ e ∈ core_arithmetic_eq_lem_270 R ι κ m (e * D) := by
  induction e with
  | zero => simpa using witt_subspace_mem_of_poly_lem_2 (R := R) (ι := ι) (κ := κ) (m := m) poly_mem_lem_16
  | succ e ih =>
    rw [pow_succ]
    have := polynomial_rings_prop_of_mvpoly_poly_lem_300 ih hg
    rwa [show ((e : ℤ) * D + D) = ((e + 1 : ℕ) : ℤ) * D by push_cast; ring] at this

private theorem sum_prod_mem_lem_120 {α : Type} (s : Finset α) (f : α → PolyStruct8 R ι κ m)
    (d : α → ℤ) (h : ∀ i ∈ s, f i ∈ core_arithmetic_eq_lem_270 R ι κ m (d i)) :
    ∏ i ∈ s, f i ∈ core_arithmetic_eq_lem_270 R ι κ m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_of_poly_lem_2 (R := R) (ι := ι) (κ := κ) (m := m) poly_mem_lem_16
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable (R ι κ m) in
private def wittSubspaceDef_80 : Subring (PolyStruct8 R ι κ m) where
  carrier := core_arithmetic_eq_lem_270 R ι κ m 0
  mul_mem' hg hh := by simpa using polynomial_rings_prop_of_mvpoly_poly_lem_300 hg hh
  one_mem' := by simpa using witt_subspace_mem_of_poly_lem_2 (R := R) (ι := ι) (κ := κ) (m := m) poly_mem_lem_16
  add_mem' := (core_arithmetic_eq_lem_270 R ι κ m 0).add_mem
  zero_mem' := (core_arithmetic_eq_lem_270 R ι κ m 0).zero_mem
  neg_mem' := (core_arithmetic_eq_lem_270 R ι κ m 0).neg_mem

end Bounded

section Points
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ]

variable (m) in
private def IsValLePred (R ι κ : Type) [CommRing R] : R →+* PolyStruct8 R ι κ m :=
  C.comp (C.comp LaurentPolynomial.C)

variable (p m) in
private def polyDef_22 (R ι κ : Type) [CommRing R] : ArtinGaloisNs1088 p κ (PolyStruct8 R ι κ m) :=
  threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 (LaurentPolynomial R) fun _ : ι => m + 1)

variable (p m) in
private def wittPolyDef (R ι κ : Type) [CommRing R] : ArtinGaloisNs1088 p ι (PolyStruct8 R ι κ m) :=
  ArtinGaloisNs1088.map C (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (LaurentPolynomial R))

variable (p m) in
private def wittTeichmullerPolyDef_2 (R ι : Type) [CommRing R] (k : κ) : WittVector p (PolyStruct8 R ι κ m) :=
  WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : PolyStruct8 R ι κ m) *
    polyDef_22 p m R ι κ k

variable (p m) in
private def wittMatrixDef_8 (x : ArtinGaloisNs1088 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    ArtinGaloisNs1088 p ι (PolyStruct8 R ι κ m) := fun l =>
  WittVector.map (IsValLePred m R ι κ) (x l) + wittPolyDef p m R ι κ l * polyDef_22 p m R ι κ k +
    ∑ k' ∈ Finset.univ.erase k, WittVector.map (IsValLePred m R ι κ) (ν l k') *
      polyDef_22 p m R ι κ k'

omit [Fact p.Prime] [Fintype κ] in
private theorem witt_subspace_eq_lem_512 (k : κ) :
    (wittSubspaceDef_402 p m k).comp (C.comp C) = IsValLePred m R ι κ := by
  refine RingHom.ext fun r => ?_
  simp [witt_subspace_eq_lem_868, poly_eq_lem_234, IsValLePred]

omit [Fintype κ] in
private theorem witt_eq_lem_174 [CharP (PolyStruct8 R ι κ m) p] (k k' : κ) :
    WittVector.map (wittSubspaceDef_402 p m k) (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 R fun _ : ι => m + 1) k') =
      if k' = k then wittTeichmullerPolyDef_2 p m R ι k else polyDef_22 p m R ι κ k' := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, witt_coeff_le_lem_6]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, wittTeichmullerPolyDef_2, witt_teichmuller_coeff_eq_lem_42, polyDef_22, witt_coeff_le_lem_6]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [poly_eq_lem_56]
      simp [map_pow]
    · simp [hj]
  · simp only [hk, ↓reduceIte, polyDef_22, witt_coeff_le_lem_6]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [poly_eq_lem_56]
      simp [hk]
    · simp [hj]

omit [Fintype κ] in
private theorem witt_teichmuller_poly_eq_lem_10 [CharP (PolyStruct8 R ι κ m) p] (k : κ) (l : ι) :
    WittVector.map ((wittSubspaceDef_402 p m k).comp C) (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) R l) =
      WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : PolyStruct8 R ι κ m) *
        wittPolyDef p m R ι κ l := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, witt_teichmuller_coeff_eq_lem_42, wittPolyDef, ArtinGaloisNs1088.map, WittVector.map_coeff,
    witt_coeff_le_lem_6, witt_coeff_le_lem_6]
  split_ifs with hj
  · rw [RingHom.comp_apply, witt_subspace_eq_lem_868, poly_eq_lem_312, map_mul, map_pow, map_pow]
    rfl
  · simp

end Points

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

omit [Fact p.Prime] [Fintype κ] in
private theorem witt_subspace_eq_lem_1640 (k : κ) (r : K) :
    wittSubspaceDef_402 p m k (algebraMap K (CoreArithmeticNs16 (CoreArithmeticNs16 R fun _ : ι => m + 1) fun _ : κ => m + 1) r) =
      algebraMap K (PolyStruct8 R ι κ m) r := by
  simp [witt_subspace_eq_lem_868, poly_eq_lem_234,
    LaurentPolynomial.algebraMap_apply]

private theorem witt_eq_of_matrix_lem_6 [CharP (PolyStruct8 R ι κ m) p] (Q : MatrixLinearNs166 K (m + 1) ι)
    (x : ArtinGaloisNs1088 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    wittSubspaceDef_402 p m k (mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C x) (wittMatrixWittDef_4 p m a k ν) Q) =
      ev K _ (fun l => wittMatrixDef_8 p m x ν k l + (a l : WittVector p _) * wittTeichmullerPolyDef_2 p m R ι k)
        Q := by
  rw [mvpolyPolyDerivDef_50, witt_eq_lem_238 _ (witt_subspace_eq_lem_1640 k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have hBA : WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : PolyStruct8 R ι κ m) *
      WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : PolyStruct8 R ι κ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have h_prod_mem_hyp_4 : ∑ k' ∈ Finset.univ.erase k, WittVector.map (wittSubspaceDef_402 p m k)
      (WittVector.map C (wittMatrixWittDef_4 p m a k ν l k') *
        threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 R fun _ : ι => m + 1) k') =
      ∑ k' ∈ Finset.univ.erase k, WittVector.map (IsValLePred m R ι κ) (ν l k') *
        polyDef_22 p m R ι κ k' := by
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have coeff_ne_zero_of_val_lem := Finset.ne_of_mem_erase hk'
    simp only [wittMatrixWittDef_4, coeff_ne_zero_of_val_lem, ↓reduceIte, map_mul, witt_eq_lem_124, witt_subspace_eq_lem_512,
      witt_eq_lem_174]
  have hk : WittVector.map (wittSubspaceDef_402 p m k) (WittVector.map C (wittMatrixWittDef_4 p m a k ν l k) *
      threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 R fun _ : ι => m + 1) k) =
      ((a l : WittVector p _) + WittVector.teichmuller p
        (C (C (LaurentPolynomial.T (-1))) : PolyStruct8 R ι κ m) * wittPolyDef p m R ι κ l) *
        wittTeichmullerPolyDef_2 p m R ι k := by
    simp only [wittMatrixWittDef_4, ↓reduceIte, map_mul, map_add, map_natCast, witt_eq_lem_124,
      witt_teichmuller_poly_eq_lem_10, witt_eq_lem_174]
  simp only [ArtinGaloisNs1088.map]
  rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h_prod_mem_hyp_4, hk, witt_eq_lem_124,
    witt_eq_lem_124, RingHom.comp_assoc, witt_subspace_eq_lem_512, wittMatrixDef_8, wittTeichmullerPolyDef_2]
  linear_combination (wittPolyDef p m R ι κ l * polyDef_22 p m R ι κ k) * hBA

end Expansion

section Universal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

variable (p m K) in
private def wittMatrixDef_6 (x : ArtinGaloisNs1088 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : ι => m + 1) (fun _ : Unit => m + 1) →+* PolyStruct8 R ι κ m :=
  eval₂Hom (aeval fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (wittMatrixDef_8 p m x ν k v.1.1).coeff v.1.2 :
      CoreArithmeticNs16 K (fun _ : ι => m + 1) →ₐ[K] PolyStruct8 R ι κ m).toRingHom
    fun v => (wittTeichmullerPolyDef_2 p m R ι k).coeff v.1.2

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem poly_eq_lem_256 (r : K) :
    algebraMap K (PolyStruct8 R ι κ m) r = C (C (LaurentPolynomial.C (algebraMap K R r))) := by
  simp [LaurentPolynomial.algebraMap_apply]

private theorem witt_subspace_eq_of_witt_matrix_lem_14 (x : ArtinGaloisNs1088 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ)
    (r : K) : wittMatrixDef_6 p m K x ν k (algebraMap K _ r) = algebraMap K _ r := by
  simp [wittMatrixDef_6, MvPolynomial.algebraMap_eq]

private theorem witt_matrix_eq_lem [CharP (PolyStruct8 R ι κ m) p] (Q : MatrixLinearNs166 K (m + 1) ι)
    (x : ArtinGaloisNs1088 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    wittMatrixDef_6 p m K x ν k (mvpolyPolyDerivDef_50 p m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K)
        (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q) =
      ev K _ (fun l => WittVector.init (m + 1) (wittMatrixDef_8 p m x ν k l) +
        (a l : WittVector p _) * wittTeichmullerPolyDef_2 p m R ι k) Q := by
  rw [mvpolyPolyDerivDef_50, witt_eq_lem_238 _ (witt_subspace_eq_of_witt_matrix_lem_14 x ν k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have h1 : WittVector.map (wittMatrixDef_6 p m K x ν k)
      (WittVector.map C (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l)) =
      WittVector.init (m + 1) (wittMatrixDef_8 p m x ν k l) := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, witt_coeff_le_lem_6, witt_coeff_lt_lem_6]
    split_ifs with hj
    · simp [wittMatrixDef_6]
    · simp
  have h2 : ∀ u : Unit, WittVector.map (wittMatrixDef_6 p m K x ν k)
      (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) (CoreArithmeticNs16 K fun _ : ι => m + 1) u) = wittTeichmullerPolyDef_2 p m R ι k := by
    intro u
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, witt_coeff_le_lem_6]
    split_ifs with hj
    · simp [wittMatrixDef_6]
    · rw [wittTeichmullerPolyDef_2, witt_teichmuller_coeff_eq_lem_42, polyDef_22, witt_coeff_le_lem_6]
      simp [hj]
  simp only [ArtinGaloisNs1088.map, Fintype.sum_unique, Matrix.of_apply, map_add, map_mul, map_natCast, h1, h2]

private theorem witt_mem_of_matrix_lem (x : ArtinGaloisNs1088 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) (l : ι) :
    wittMatrixDef_8 p m x ν k l ∈ (WittVector.map (p := p) (wittSubspaceDef_80 R ι κ m).subtype).range := by
  have hc : ∀ w : WittVector p R, WittVector.map (IsValLePred m R ι κ) w ∈
      (WittVector.map (p := p) (wittSubspaceDef_80 R ι κ m).subtype).range := fun w =>
    witt_mem_lem.2 fun j => by
      rw [WittVector.map_coeff]
      exact witt_subspace_mem_of_poly_lem_2 (poly_coeff_mem_lem_16 _)
  have hz : wittPolyDef p m R ι κ l ∈
      (WittVector.map (p := p) (wittSubspaceDef_80 R ι κ m).subtype).range :=
    witt_mem_lem.2 fun j => by
      rw [wittPolyDef, ArtinGaloisNs1088.map, WittVector.map_coeff, witt_coeff_le_lem_6]
      split_ifs
      · exact witt_subspace_mem_lem_224 _
      · rw [map_zero]
        exact (wittSubspaceDef_80 R ι κ m).zero_mem
  have hu : ∀ k', polyDef_22 p m R ι κ k' ∈
      (WittVector.map (p := p) (wittSubspaceDef_80 R ι κ m).subtype).range := fun k' =>
    witt_mem_lem.2 fun j => by
      rw [polyDef_22, witt_coeff_le_lem_6]
      split_ifs
      · exact witt_subspace_mem_lem_298 _
      · exact (wittSubspaceDef_80 R ι κ m).zero_mem
  exact add_mem (add_mem (hc _) (mul_mem hz (hu k))) (sum_mem fun k' _ => mul_mem (hc _) (hu k'))

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem witt_subspace_mem_lem_510 (g : ConvexMeasureNs106 (fun _ : ι => m + 1) → PolyStruct8 R ι κ m)
    (hg : ∀ v, g v ∈ wittSubspaceDef_80 R ι κ m) (q : CoreArithmeticNs16 K fun _ : ι => m + 1) :
    aeval g q ∈ wittSubspaceDef_80 R ι κ m := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, poly_eq_lem_256]
    exact witt_subspace_mem_of_poly_lem_2 (poly_coeff_mem_lem_16 _)
  | add f h hf hh =>
    rw [map_add]
    exact add_mem hf hh
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    exact mul_mem hf (hg v)

omit [Fintype κ] [DecidableEq κ] in
private theorem coeff_mem_lem_172 [CharP (PolyStruct8 R ι κ m) p] (k : κ) (j : ℕ) :
    (wittTeichmullerPolyDef_2 p m R ι k).coeff j ∈ core_arithmetic_eq_lem_270 R ι κ m ((p ^ j : ℕ) : ℤ) := by
  rw [wittTeichmullerPolyDef_2, witt_teichmuller_coeff_eq_lem_42]
  have h1 := witt_subspace_mem_lem_128 (witt_subspace_mem_of_poly_lem_2 (ι := ι) (κ := κ) (m := m)
    (poly_mem_lem_4 (R := R) 1)) (p ^ j)
  have h2 : (polyDef_22 p m R ι κ k).coeff j ∈ core_arithmetic_eq_lem_270 R ι κ m 0 := by
    rw [polyDef_22, witt_coeff_le_lem_6]
    split_ifs
    · exact witt_subspace_mem_lem_298 _
    · exact (core_arithmetic_eq_lem_270 R ι κ m 0).zero_mem
  simpa using polynomial_rings_prop_of_mvpoly_poly_lem_300 h1 h2

omit [Fact p.Prime] in
private theorem supp_sum_mem_lem_8 (γ : CombinatoricsGraphNs4 fun _ : Unit => m + 1) :
    ((absDef_436 p γ () : ℕ) : ℤ) = ∑ v ∈ γ.support, (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ) := by
  simp [absDef_436, Finsupp.weight_apply, Finsupp.sum]

private theorem witt_subspace_mem_of_witt_matrix_lem [CharP (PolyStruct8 R ι κ m) p] (x : ArtinGaloisNs1088 p ι R)
    (ν : Matrix ι κ (WittVector p R)) (k : κ) (D : ℕ)
    (P : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : ι => m + 1) fun _ : Unit => m + 1)
    (hP : ∀ γ ∈ P.support, absDef_436 p γ () ≤ D) : wittMatrixDef_6 p m K x ν k P ∈ core_arithmetic_eq_lem_270 R ι κ m D := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun γ hγ => ?_
  rw [wittMatrixDef_6, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := witt_subspace_mem_lem_510 (K := K) _
    (fun v => witt_mem_lem.1 (witt_mem_of_matrix_lem x ν k v.1.1) v.1.2) (P.coeff γ)
  have h2 := sum_prod_mem_lem_120 γ.support
    (fun v => (wittTeichmullerPolyDef_2 p m R ι k).coeff v.1.2 ^ γ v)
    (fun v => (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ))
    (fun v _ => witt_subspace_mem_lem_128 (coeff_mem_lem_172 k v.1.2) (γ v))
  rw [← supp_sum_mem_lem_8] at h2
  have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_300 h1 h2
  rw [zero_add] at h3
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by exact_mod_cast hP γ hγ) h3

end Universal

end WittSubspaceBoundedNs

open WittSubspaceBoundedNs in
theorem supp_abs_eq_lem_2 : WittSubspaceBoundedNs := by
  intro p _ m B T K R ι κ _ _ _ _ _ _ _ Q x ν a k I ha hdir hI c hc
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact absurd (Subsingleton.elim _ _) (mem_support_iff.1 hc)
  have : CharP (PolyStruct8 R ι κ m) p := charP_of_injective_algebraMap' K p
  have hmem : wittSubspaceDef_402 p m k (mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C x) (wittMatrixWittDef_4 p m a k ν) Q) ∈
      core_arithmetic_eq_lem_270 R ι κ m ((T * p ^ m : ℕ) : ℤ) := by
    have e := combinatorics_graph_eq_of_supp_zmod_lem_2 (K := K) (n := m)
      (z := fun l => wittMatrixDef_8 p m x ν k l + (a l : WittVector p _) * wittTeichmullerPolyDef_2 p m R ι k)
      (z' := fun l => WittVector.init (m + 1) (wittMatrixDef_8 p m x ν k l) +
        (a l : WittVector p _) * wittTeichmullerPolyDef_2 p m R ι k)
      (fun _ _ hj => (witt_coeff_eq_lem_58 hj).symm) Q
    rw [witt_eq_of_matrix_lem_6, e, ← witt_matrix_eq_lem]
    exact witt_subspace_mem_of_witt_matrix_lem x ν k _ _ fun γ hγ => hdir a ha γ hγ
  have h_step_hyp_40776 : ∀ n, ((T * p ^ m : ℕ) : ℤ) < n → (((wittSubspaceDef_402 p m k
      (mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C x) (wittMatrixWittDef_4 p m a k ν) Q)).coeff I).coeff c).coeff n = 0 :=
    hmem I c
  rw [poly_coeff_eq_lem_10] at h_step_hyp_40776
  by_contra hle
  have hlt := not_le.1 hle
  have h1 : (((T + 1) * p ^ m : ℕ) : ℤ) ≤ (absDef_436 p I k : ℤ) := by exact_mod_cast hI
  have h2 : ((Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ) : ℤ) <
      ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have h0 := h_step_hyp_40776 ((absDef_436 p I k : ℤ) -
    (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ))
    (by push_cast at h1 h2 ⊢; linarith)
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact mem_support_iff.1 hc h0

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_eq_lem_14542 : IsWittSubspaceEqPred1000 :=
  polynomial_rings_prop_lem_402 witt_subspace_eq_lem_1040 supp_abs_eq_lem_2 witt_subspace_eq_lem_2292 witt_subspace_eq_lem_2336 witt_subspace_eq_lem_1946

end Arithmetic2.FixedDegree
