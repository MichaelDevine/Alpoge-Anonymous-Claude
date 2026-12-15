module
public import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186
public import Proofs.PolynomialRings.SchemesCurvesFieldNsFunctionFieldPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084.SchemesCurvesFieldNs
open MvPolynomial Module AbcStatement

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable (K) in
def mvpoly_poly_tot_deg_exists_lem : ℕ → K
  | 0 => 1
  | k + 1 => if h : k < finrank ℚ K then finBasis ℚ K ⟨k, h⟩ else 1

theorem abs_ne_zero_lem_12 (k : ℕ) : mvpoly_poly_tot_deg_exists_lem K k ≠ 0 := by
  cases k with
  | zero => exact one_ne_zero
  | succ k =>
    simp only [mvpoly_poly_tot_deg_exists_lem]
    split_ifs
    · exact (finBasis ℚ K).ne_zero _
    · exact one_ne_zero

variable (K n) in
def top : ℕ := finrank ℚ K * (n + 2) + (n + 1)

def suppSumDef (n b : ℕ) : Fin (n + 2) := ⟨b % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem schemes_curves_eq_lem_3582 (j : Fin (n + 2)) (k : ℕ) : suppSumDef n (k * (n + 2) + j) = j :=
  Fin.ext (show (k * (n + 2) + (j : ℕ)) % (n + 2) = j by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])

theorem finrank_le_lem_86 (j : Fin (n + 2)) (k : ℕ) : (k * (n + 2) + j) / (n + 2) = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem matrix_linear_iff_lem_1080 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : k * (n + 2) + j < top K n + 1 :=
  calc k * (n + 2) + j < k * (n + 2) + (n + 2) := Nat.add_lt_add_left j.isLt _
    _ ≤ finrank ℚ K * (n + 2) + (n + 2) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
    _ = top K n + 1 := by unfold top; ring

section Field

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def gen (b : ℕ) : polynomialRingsDef_1152 F := IsValLePred F (mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))) * mvpolyPolyIdealDef_66 F (suppSumDef n b)

theorem schemes_curves_eq_lem_1978 (j : Fin (n + 2)) (k : ℕ) : gen F (k * (n + 2) + j) = IsValLePred F (mvpoly_poly_tot_deg_exists_lem K k) * mvpolyPolyIdealDef_66 F j := by
  rw [gen, finrank_le_lem_86, schemes_curves_eq_lem_3582]

def polynomialRingsDef_528 : Subfield (polynomialRingsDef_1152 F) := Subfield.closure (Set.range fun b : Fin (top K n + 1) => gen F b)

instance : CharZero (polynomialRingsDef_528 F) := (polynomialRingsDef_528 F).subtype.charZero

theorem matrix_linear_eventually_of_ideal_lem {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : IsValLePred F (mvpoly_poly_tot_deg_exists_lem K k) * mvpolyPolyIdealDef_66 F j ∈ polynomialRingsDef_528 F := by
  rw [← schemes_curves_eq_lem_1978]
  exact Subfield.subset_closure ⟨⟨_, matrix_linear_iff_lem_1080 hk j⟩, rfl⟩

theorem schemes_curves_ne_zero_lem_24 (i : Fin (n + 2)) : mvpolyPolyIdealDef_66 F i ∈ polynomialRingsDef_528 F := by
  simpa [mvpoly_poly_tot_deg_exists_lem] using matrix_linear_eventually_of_ideal_lem F (Nat.zero_le _) i

theorem finrank_mem_lem_6 (hc : ∀ i, IsSubmoduleIffPred F i ≠ 0) (c : K) : IsValLePred F c ∈ polynomialRingsDef_528 F := by
  have hb : ∀ k : Fin (finrank ℚ K), IsValLePred F (finBasis ℚ K k) ∈ polynomialRingsDef_528 F := fun k => by
    have h := matrix_linear_eventually_of_ideal_lem F (Nat.succ_le_of_lt k.isLt) 0
    simpa [mvpoly_poly_tot_deg_exists_lem, k.isLt, mvpolyPolyIdealDef_66, div_self (hc 0)] using h
  rw [← (finBasis ℚ K).sum_repr c, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (hb k)

def IsSchemesCurvesNeZeroPred10 (i : Fin (n + 2)) : polynomialRingsDef_528 F := ⟨mvpolyPolyIdealDef_66 F i, schemes_curves_ne_zero_lem_24 F i⟩

def schemesCurvesDef_504 (hc : ∀ i, IsSubmoduleIffPred F i ≠ 0) : K →+* polynomialRingsDef_528 F := (IsValLePred F).codRestrict (polynomialRingsDef_528 F) (finrank_mem_lem_6 F hc)

def IsSchemesCurvesNeZeroPred (b : Fin (top K n + 1)) : polynomialRingsDef_528 F := ⟨gen F b, Subfield.subset_closure ⟨b, rfl⟩⟩

variable (hc : ∀ i, IsSubmoduleIffPred F i ≠ 0)
include hc

theorem finrank_le_lem_160 (b : Fin (top K n + 1)) : IsSchemesCurvesNeZeroPred F b = schemesCurvesDef_504 F hc (mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))) * IsSchemesCurvesNeZeroPred10 F (suppSumDef n b) := rfl

theorem schemes_curves_eq_of_finrank_lem {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) :
    IsSchemesCurvesNeZeroPred F ⟨k * (n + 2) + j, matrix_linear_iff_lem_1080 hk j⟩ = schemesCurvesDef_504 F hc (mvpoly_poly_tot_deg_exists_lem K k) * IsSchemesCurvesNeZeroPred10 F j :=
  Subtype.ext (schemes_curves_eq_lem_1978 F j k)

theorem schemes_curves_ne_zero_lem_126 : IsSchemesCurvesNeZeroPred10 F 0 = 1 := Subtype.ext (div_self (hc 0))

theorem schemes_curves_ne_zero_lem_132 (i : Fin (n + 2)) : IsSchemesCurvesNeZeroPred10 F i ≠ 0 := fun h =>
  div_ne_zero (hc i) (hc 0) (congrArg Subtype.val h)

theorem schemes_curves_eq_lem_988 : IsSchemesCurvesNeZeroPred F 0 = 1 := by
  have h := schemes_curves_eq_of_finrank_lem F hc (Nat.zero_le (finrank ℚ K)) 0
  simp only [zero_mul, Fin.val_zero, add_zero, schemes_curves_ne_zero_lem_126 F hc, mul_one] at h
  rw [show (0 : Fin (top K n + 1)) = ⟨0, _⟩ from rfl, h]
  simp [mvpoly_poly_tot_deg_exists_lem]

theorem schemes_curves_ne_zero_lem_80 (b : Fin (top K n + 1)) : IsSchemesCurvesNeZeroPred F b ≠ 0 := by
  rw [finrank_le_lem_160 F hc]
  exact mul_ne_zero ((map_ne_zero _).2 (abs_ne_zero_lem_12 _)) (schemes_curves_ne_zero_lem_132 F hc _)

omit hc in
theorem schemes_curves_mem_lem_330 : Subfield.closure (Set.range (IsSchemesCurvesNeZeroPred F)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have hy : (y : polynomialRingsDef_1152 F) ∈ (Subfield.closure (Set.range (IsSchemesCurvesNeZeroPred F))).map (polynomialRingsDef_528 F).subtype := by
    rw [RingHom.map_field_closure, ← Set.range_comp]
    exact y.2
  obtain ⟨y', hy', h⟩ := Subfield.mem_map.1 hy
  rwa [show y' = y from Subtype.ext h] at hy'

theorem schemes_curves_mem_lem_218 (b : Fin (top K n + 1)) (c : K) :
    schemesCurvesDef_504 F hc c ∈ Algebra.adjoin ℚ (Set.range fun i => IsSchemesCurvesNeZeroPred F i / IsSchemesCurvesNeZeroPred F b) := by
  have hγ : mvpoly_poly_tot_deg_exists_lem K (b / (n + 2)) ≠ 0 := abs_ne_zero_lem_12 _
  have hmem : ∀ k : Fin (finrank ℚ K), schemesCurvesDef_504 F hc (finBasis ℚ K k) / schemesCurvesDef_504 F hc (mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))) ∈
      Algebra.adjoin ℚ (Set.range fun i => IsSchemesCurvesNeZeroPred F i / IsSchemesCurvesNeZeroPred F b) := fun k => by
    refine Algebra.subset_adjoin ⟨⟨_, matrix_linear_iff_lem_1080 (k := (k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt) (suppSumDef n b)⟩, ?_⟩
    simp only
    rw [schemes_curves_eq_of_finrank_lem F hc (Nat.succ_le_of_lt k.isLt), finrank_le_lem_160 F hc b, mul_div_mul_right _ _ (schemes_curves_ne_zero_lem_132 F hc _)]
    simp [mvpoly_poly_tot_deg_exists_lem, k.isLt]
  have key : schemesCurvesDef_504 F hc c = ∑ k, (finBasis ℚ K).repr (c * mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))) k •
      (schemesCurvesDef_504 F hc (finBasis ℚ K k) / schemesCurvesDef_504 F hc (mvpoly_poly_tot_deg_exists_lem K (b / (n + 2)))) := by
    rw [show ∑ k, (finBasis ℚ K).repr (c * mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))) k •
        (schemesCurvesDef_504 F hc (finBasis ℚ K k) / schemesCurvesDef_504 F hc (mvpoly_poly_tot_deg_exists_lem K (b / (n + 2)))) =
        schemesCurvesDef_504 F hc (∑ k, (finBasis ℚ K).repr (c * mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))) k • finBasis ℚ K k) /
          schemesCurvesDef_504 F hc (mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))) by
      rw [map_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [map_rat_smul, smul_div_assoc],
      (finBasis ℚ K).sum_repr, map_mul, mul_div_assoc, div_self ((map_ne_zero _).2 hγ), mul_one]
  rw [key]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem k) _

theorem schemes_curves_eq_of_mvpoly_poly_lem_4 (p : MvPolynomial (Fin (n + 2)) K) :
    ((eval₂ (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F) p : polynomialRingsDef_528 F) : polynomialRingsDef_1152 F) = eval₂ (IsValLePred F) (mvpolyPolyIdealDef_66 F) p := by
  rw [show ((eval₂ (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F) p : polynomialRingsDef_528 F) : polynomialRingsDef_1152 F) = (polynomialRingsDef_528 F).subtype (eval₂ (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F) p) from rfl,
    eval₂_comp_left]
  congr 1

theorem schemes_curves_iff_of_mvpoly_poly_lem_6 {d : ℕ} {p : MvPolynomial (Fin (n + 2)) K} (hp : p.IsHomogeneous d) :
    eval₂ (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F) p = 0 ↔ F ∣ p := by
  rw [← polynomial_rings_iff_of_mvpoly_poly_lem_58 F (hc 0) hp, ← schemes_curves_eq_of_mvpoly_poly_lem_4 F hc, ZeroMemClass.coe_eq_zero]

theorem inj_prop_of_deriv_lem (hl : pderiv (Fin.last _) F ≠ 0) :
    Function.Injective (eval₂Hom (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F ∘ mid)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : eval₂ (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F) (IsMvpolyPolySuppLePred16 p) = 0 := by
    rw [mvpoly_poly_eq_lem_2108 _ _ (schemes_curves_ne_zero_lem_126 F hc)]
    exact hp
  have h2 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_68 hl (polynomial_rings_eq_of_mvpoly_poly_lem_448 p)
    ((schemes_curves_iff_of_mvpoly_poly_lem_6 F hc (deg_tot_deg_le_of_mvpoly_poly_lem_6 p)).1 h1)
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_304 p, h2, map_zero]

theorem poly_eq_zero_lem {N : ℕ} (hF : F.IsHomogeneous N) :
    Polynomial.eval₂ (eval₂Hom (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F ∘ mid)) (IsSchemesCurvesNeZeroPred10 F (Fin.last _)) (aeval (mvpolyPolyDef_1288 K n) F) = 0 := by
  rw [poly_eq_of_mvpoly_lem_152]
  have h1 : (eval₂Hom (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F ∘ mid)).comp C = schemesCurvesDef_504 F hc := RingHom.ext fun c => by simp
  have h2 : (Fin.cons 1 (Fin.snoc (fun j => eval₂Hom (schemesCurvesDef_504 F hc) (IsSchemesCurvesNeZeroPred10 F ∘ mid) (X j)) (IsSchemesCurvesNeZeroPred10 F (Fin.last _))) :
      Fin (n + 2) → polynomialRingsDef_528 F) = IsSchemesCurvesNeZeroPred10 F := by
    conv_rhs => rw [← polynomial_rings_eq_lem_676 (IsSchemesCurvesNeZeroPred10 F)]
    simp [schemes_curves_ne_zero_lem_126 F hc, mid]
  rw [h1, h2]
  exact (schemes_curves_iff_of_mvpoly_poly_lem_6 F hc hF).2 dvd_rfl

end Field

theorem schemes_curves_eq_lem_2956 {E : Type} [Field E] {_ : Algebra ℚ E} {s : Set E}
    (h : Subfield.closure s = ⊤) : IntermediateField.adjoin ℚ s = ⊤ :=
  eq_top_iff.2 fun y _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ s).toSubfield)).2
    (IntermediateField.subset_adjoin ℚ s) (h ▸ Subfield.mem_top y)

section PolynomialRingsNs1502

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def SchemesCurvesStruct28 : Type := polynomialRingsDef_528 F

instance : Field (SchemesCurvesStruct28 F) := inferInstanceAs (Field (polynomialRingsDef_528 F))

instance : CharZero (SchemesCurvesStruct28 F) := inferInstanceAs (CharZero (polynomialRingsDef_528 F))

def schemesCurvesDef_654 (i : Fin (n + 2)) : SchemesCurvesStruct28 F := IsSchemesCurvesNeZeroPred10 F i

def IsSchemesCurvesNeZeroPred6 (b : Fin (top K n + 1)) : SchemesCurvesStruct28 F := IsSchemesCurvesNeZeroPred F b

def schemesCurvesDef_506 (hc : ∀ i, IsSubmoduleIffPred F i ≠ 0) : K →+* SchemesCurvesStruct28 F := schemesCurvesDef_504 F hc

theorem sum_eq_lem_2050 : Subfield.closure (Set.range (IsSchemesCurvesNeZeroPred6 F)) = ⊤ := schemes_curves_mem_lem_330 F

theorem sum_mem_lem_590 {ι : Type} [Fintype ι] (g : ι → SchemesCurvesStruct28 F) (D : ι → Derivation ℚ (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F))
    (y : SchemesCurvesStruct28 F) : (∑ j, g j • D j) y = ∑ j, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, g j • D j), map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

variable (hc : ∀ i, IsSubmoduleIffPred F i ≠ 0)
include hc

theorem schemes_curves_eq_lem_1182 : schemesCurvesDef_654 F 0 = 1 := schemes_curves_ne_zero_lem_126 F hc

theorem schemes_curves_eq_zero_lem_106 (b : Fin (top K n + 1)) : IsSchemesCurvesNeZeroPred6 F b = schemesCurvesDef_506 F hc (mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))) * schemesCurvesDef_654 F (suppSumDef n b) := rfl

theorem schemes_curves_eq_zero_lem_180 (d : Derivation ℚ (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F)) (c : K) : d (schemesCurvesDef_506 F hc c) = 0 := by
  have hy : IsIntegral ℚ (schemesCurvesDef_506 F hc c) := (Algebra.IsIntegral.isIntegral c).map (schemesCurvesDef_506 F hc).toRatAlgHom
  have hsep : (minpoly ℚ (schemesCurvesDef_506 F hc c)).Separable := (minpoly.irreducible hy).separable
  have h0 := d.map_aeval (minpoly ℚ (schemesCurvesDef_506 F hc c)) (schemesCurvesDef_506 F hc c)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ _))

theorem schemes_curves_eq_of_deriv_lem_2 {N : ℕ} (hF : F.IsHomogeneous N) (hF0 : F ≠ 0) (hl : pderiv (Fin.last _) F ≠ 0) :
    ∃ deriv_sum_eq_of_coeff_lem : Basis (Fin n) (SchemesCurvesStruct28 F) (Derivation ℚ (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F)),
      ∀ i j : Fin n, deriv_sum_eq_of_coeff_lem j (schemesCurvesDef_654 F (mid i)) = if i = j then 1 else 0 := by
  letI : Algebra K (SchemesCurvesStruct28 F) := (schemesCurvesDef_506 F hc).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) (SchemesCurvesStruct28 F) := (eval₂Hom (schemesCurvesDef_506 F hc) (schemesCurvesDef_654 F ∘ mid)).toAlgebra
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p, algebraMap (MvPolynomial (Fin n) K) (SchemesCurvesStruct28 F) p = eval₂ (schemesCurvesDef_506 F hc) (schemesCurvesDef_654 F ∘ mid) p :=
    fun _ => rfl
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) (SchemesCurvesStruct28 F) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [mvpoly_poly_coeff_eq_lem_106, MvPolynomial.algebraMap_eq, eval₂_C]
    rfl
  haveI : IsScalarTower ℚ K (SchemesCurvesStruct28 F) := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (SchemesCurvesStruct28 F)), eq_ratCast (algebraMap ℚ K), RingHom.algebraMap_toAlgebra,
      map_ratCast]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (SchemesCurvesStruct28 F)) := inj_prop_of_deriv_lem F hc hl
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) (SchemesCurvesStruct28 F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  letI : Algebra (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F) := FractionRing.liftAlgebra _ _
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  haveI : CharZero (FractionRing (MvPolynomial (Fin n) K)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F)).charZero
  have hQ : ∀ p, algebraMap (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p) = eval₂ (schemesCurvesDef_506 F hc) (schemesCurvesDef_654 F ∘ mid) p := fun p =>
    (IsScalarTower.algebraMap_apply _ (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F) p).symm
  have hι : ∀ c, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (schemesCurvesDef_506 F hc c) := fun c => by
    rw [show schemesCurvesDef_506 F hc c = algebraMap (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (C c)) by rw [hQ, eval₂_C]]
    exact isIntegral_algebraMap
  have hz : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (schemesCurvesDef_654 F i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [schemes_curves_eq_lem_1182 F hc]
      exact isIntegral_one
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last]
        have halg : IsAlgebraic (MvPolynomial (Fin n) K) (schemesCurvesDef_654 F (Fin.last _)) :=
          ⟨_, polynomial_rings_ne_zero_of_mvpoly_poly_lem_106 hF hF0, by rw [Polynomial.aeval_def]; exact poly_eq_zero_lem F hc hF⟩
        exact (halg.extendScalars (IsFractionRing.injective _ _)).isIntegral
      · rw [Fin.succ_castSucc, show schemesCurvesDef_654 F j.succ.castSucc = algebraMap (FractionRing (MvPolynomial (Fin n) K))
          (SchemesCurvesStruct28 F) (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (X j)) by rw [hQ, eval₂_X]; rfl]
        exact isIntegral_algebraMap
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F) := ⟨fun y => by
    have hS : ∀ x ∈ Set.range (IsSchemesCurvesNeZeroPred6 F), IsIntegral (FractionRing (MvPolynomial (Fin n) K)) x := by
      rintro _ ⟨b, rfl⟩
      rw [schemes_curves_eq_zero_lem_106 F hc]
      exact (hι _).mul (hz _)
    have hy : y ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K)) (Set.range (IsSchemesCurvesNeZeroPred6 F)) :=
      (Subfield.closure_le (t := (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K))
        (Set.range (IsSchemesCurvesNeZeroPred6 F))).toSubfield)).2 (IntermediateField.subset_adjoin _ _)
        (sum_eq_lem_2050 F ▸ Subfield.mem_top y)
    exact ((IntermediateField.isAlgebraic_adjoin hS).isAlgebraic ⟨y, hy⟩).algHom (IntermediateField.val _)⟩
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  haveI : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (SchemesCurvesStruct28 F) :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (SchemesCurvesStruct28 F)
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (MvPolynomial (Fin n) K) (SchemesCurvesStruct28 F)
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis K (Fin n))
  have h_step_hyp_6868 : ∀ j, b j = KaehlerDifferential.D K (SchemesCurvesStruct28 F) (schemesCurvesDef_654 F (mid j)) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, mvpoly_poly_coeff_eq_lem_106,
      eval₂_X]
    rfl
  let D : Fin n → Derivation ℚ (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F) := fun i =>
    Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D K (SchemesCurvesStruct28 F)))
  have hD : ∀ i j, D j (schemesCurvesDef_654 F (mid i)) = if i = j then 1 else 0 := fun i j => by
    change b.coord j (KaehlerDifferential.D K (SchemesCurvesStruct28 F) (schemesCurvesDef_654 F (mid i))) = _
    rw [← h_step_hyp_6868, b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent (SchemesCurvesStruct28 F) D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F) => d (schemesCurvesDef_654 F (mid i))) hg
    simpa [sum_mem_lem_590, hD] using h
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span (SchemesCurvesStruct28 F) (Set.range D) := by
    intro d _
    have hd' : ∀ i, (d - ∑ j, d (schemesCurvesDef_654 F (mid j)) • D j) (schemesCurvesDef_654 F (mid i)) = 0 := fun i => by
      simp [sum_mem_lem_590, hD]
    let d' : Derivation ℚ (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F) := d - ∑ j, d (schemesCurvesDef_654 F (mid j)) • D j
    let abelianHeightsDef_568 : Derivation K (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F) := Derivation.mk'
      { toFun := d'
        map_add' := fun a a' => map_add d' a a'
        map_smul' := fun c y => by
          change d' (algebraMap K (SchemesCurvesStruct28 F) c * y) = algebraMap K (SchemesCurvesStruct28 F) c * d' y
          rw [Derivation.leibniz, RingHom.algebraMap_toAlgebra, schemes_curves_eq_zero_lem_180 F hc, smul_zero, add_zero,
            smul_eq_mul] }
      (fun a a' => d'.leibniz a a')
    have hK : abelianHeightsDef_568.liftKaehlerDifferential = 0 := b.ext fun j => by
      rw [h_step_hyp_6868, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
      exact hd' j
    have h0 : d - ∑ j, d (schemesCurvesDef_654 F (mid j)) • D j = 0 := Derivation.ext fun y => by
      have h := LinearMap.congr_fun hK (KaehlerDifferential.D K (SchemesCurvesStruct28 F) y)
      rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
      exact h
    rw [sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Basis.mk hli mvpoly_poly_submodule_exists_lem_6, fun i j => by rw [Basis.mk_apply]; exact hD i j⟩

def mvpoly_poly_eq_lem_28 (deriv_sum_eq_of_coeff_lem : Basis (Fin n) (SchemesCurvesStruct28 F) (Derivation ℚ (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F))) : Pair where
  K := SchemesCurvesStruct28 F
  M := top K n
  x := IsSchemesCurvesNeZeroPred6 F
  x_zero := schemes_curves_eq_lem_988 F hc
  x_ne := schemes_curves_ne_zero_lem_80 F hc
  adjoin_x := schemes_curves_eq_lem_2956 (sum_eq_lem_2050 F)
  n := n
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def convexMeasureDef_26 (deriv_sum_eq_of_coeff_lem : Basis (Fin n) (SchemesCurvesStruct28 F) (Derivation ℚ (SchemesCurvesStruct28 F) (SchemesCurvesStruct28 F)))
    (diff_deriv_eq_lem_12 : ∀ i j : Fin n, deriv_sum_eq_of_coeff_lem j (schemesCurvesDef_654 F (mid i)) = if i = j then 1 else 0) : ArtinGaloisNs80 (mvpoly_poly_eq_lem_28 F hc deriv_sum_eq_of_coeff_lem) F where
  ι := schemesCurvesDef_506 F hc
  z := schemesCurvesDef_654 F
  z_zero := schemes_curves_eq_lem_1182 F hc
  e := fun b => suppSumDef n b
  γ := fun b => mvpoly_poly_tot_deg_exists_lem K (b / (n + 2))
  supp_coeff_eq_zero_of_mvpoly_poly_lem := Fin.ext (by simp [suppSumDef])
  polynomial_rings_eq_lem_5546 := schemes_curves_eq_zero_lem_106 F hc
  combinatorics_graph_eq_lem_462 := fun i => ⟨⟨i, (by simpa using matrix_linear_iff_lem_1080 (K := K) (n := n) (Nat.zero_le _) i : (i : ℕ) < top K n + 1)⟩,
    Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  artin_galois_mem_lem_718 := fun b c => schemes_curves_mem_lem_218 F hc b c
  empty := fun _ => rfl
  generic := fun _ _ hp => schemes_curves_iff_of_mvpoly_poly_lem_6 F hc hp
  dual := diff_deriv_eq_lem_12

end PolynomialRingsNs1502

end Arithmetic2.V.WittSubspaceNs1084.SchemesCurvesFieldNs

namespace Arithmetic2.V.WittSubspaceNs1084
open SchemesCurvesFieldNs MvPolynomial

theorem ideal_prime_eq_lem_20 : MvpolyPolyDerivStruct26 := by
  intro K _ _ n N F hN hF hP hl
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hc : ∀ i, IsSubmoduleIffPred F i ≠ 0 := polynomial_rings_ne_zero_lem_24 F hN hF hP.ne_zero
  obtain ⟨deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := schemes_curves_eq_of_deriv_lem_2 F hc hF hP.ne_zero hl
  refine ⟨mvpoly_poly_eq_lem_28 F hc deriv_sum_eq_of_coeff_lem, rfl, ?_⟩
  have hcast : ∀ h : n + 2 = n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [show (Fin.cast h : Fin (n + 2) → Fin (n + 2)) = id from funext fun i => Fin.ext rfl, rename_id]
    rfl
  show Nonempty (ArtinGaloisNs80 (mvpoly_poly_eq_lem_28 F hc deriv_sum_eq_of_coeff_lem) (rename (Fin.cast (rfl : n + 2 = n + 2)) F))
  rw [hcast]
  exact ⟨convexMeasureDef_26 F hc deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12⟩

end Arithmetic2.V.WittSubspaceNs1084
