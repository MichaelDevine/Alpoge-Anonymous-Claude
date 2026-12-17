module
public import Proofs.NumberField.NumberFieldPlaceMvpoly32
public import Proofs.MvPolynomial.MvpolyPolyIdealEq11

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103.AuxNs2518
open MvPolynomial Module aux_sym_4157

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable (K) in
def aux_decl_4 : ℕ → K
  | 0 => 1
  | k + 1 => if h : k < finrank ℚ K then finBasis ℚ K ⟨k, h⟩ else 1

theorem aux_ne_zero_lem_64 (k : ℕ) : aux_decl_4 K k ≠ 0 := by
  cases k with
  | zero => exact one_ne_zero
  | succ k =>
    simp only [aux_decl_4]
    split_ifs
    · exact (finBasis ℚ K).ne_zero _
    · exact one_ne_zero

variable (K n) in
def top : ℕ := finrank ℚ K * (n + 2) + (n + 1)

def aux_sym_139 (n b : ℕ) : Fin (n + 2) := ⟨b % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem aux_eq_lem_14600 (j : Fin (n + 2)) (k : ℕ) : aux_sym_139 n (k * (n + 2) + j) = j :=
  Fin.ext (show (k * (n + 2) + (j : ℕ)) % (n + 2) = j by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])

theorem aux_eq_lem_4029 (j : Fin (n + 2)) (k : ℕ) : (k * (n + 2) + j) / (n + 2) = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem aux_lt_lem_1115 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : k * (n + 2) + j < top K n + 1 :=
  calc k * (n + 2) + j < k * (n + 2) + (n + 2) := Nat.add_lt_add_left j.isLt _
    _ ≤ finrank ℚ K * (n + 2) + (n + 2) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
    _ = top K n + 1 := by unfold top; ring

section Field

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def gen (b : ℕ) : localizationDef_12 F := auxDef_734 F (aux_decl_4 K (b / (n + 2))) * aux_sym_3151 F (aux_sym_139 n b)

theorem aux_eq_lem_7980 (j : Fin (n + 2)) (k : ℕ) : gen F (k * (n + 2) + j) = auxDef_734 F (aux_decl_4 K k) * aux_sym_3151 F j := by
  rw [gen, aux_eq_lem_4029, aux_eq_lem_14600]

def aux_sym_4696 : Subfield (localizationDef_12 F) := Subfield.closure (Set.range fun b : Fin (top K n + 1) => gen F b)

instance : CharZero (aux_sym_4696 F) := (aux_sym_4696 F).subtype.charZero

theorem aux_lem_27281 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : auxDef_734 F (aux_decl_4 K k) * aux_sym_3151 F j ∈ aux_sym_4696 F := by
  rw [← aux_eq_lem_7980]
  exact Subfield.subset_closure ⟨⟨_, aux_lt_lem_1115 hk j⟩, rfl⟩

theorem aux_mem_lem_330 (i : Fin (n + 2)) : aux_sym_3151 F i ∈ aux_sym_4696 F := by
  simpa [aux_decl_4] using aux_lem_27281 F (Nat.zero_le _) i

theorem aux_mem_lem_2146 (hc : ∀ i, aux_sym_205 F i ≠ 0) (c : K) : auxDef_734 F c ∈ aux_sym_4696 F := by
  have hb : ∀ k : Fin (finrank ℚ K), auxDef_734 F (finBasis ℚ K k) ∈ aux_sym_4696 F := fun k => by
    have h := aux_lem_27281 F (Nat.succ_le_of_lt k.isLt) 0
    simpa [aux_decl_4, k.isLt, aux_sym_3151, div_self (hc 0)] using h
  rw [← (finBasis ℚ K).sum_repr c, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (hb k)

def aux_sym_9445 (i : Fin (n + 2)) : aux_sym_4696 F := ⟨aux_sym_3151 F i, aux_mem_lem_330 F i⟩

def aux_sym_6112 (hc : ∀ i, aux_sym_205 F i ≠ 0) : K →+* aux_sym_4696 F := (auxDef_734 F).codRestrict (aux_sym_4696 F) (aux_mem_lem_2146 F hc)

def aux_decl_342 (b : Fin (top K n + 1)) : aux_sym_4696 F := ⟨gen F b, Subfield.subset_closure ⟨b, rfl⟩⟩

variable (hc : ∀ i, aux_sym_205 F i ≠ 0)
include hc

theorem aux_eq_lem_7908 (b : Fin (top K n + 1)) : aux_decl_342 F b = aux_sym_6112 F hc (aux_decl_4 K (b / (n + 2))) * aux_sym_9445 F (aux_sym_139 n b) := rfl

theorem eq_of_finrank_lem_3 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) :
    aux_decl_342 F ⟨k * (n + 2) + j, aux_lt_lem_1115 hk j⟩ = aux_sym_6112 F hc (aux_decl_4 K k) * aux_sym_9445 F j :=
  Subtype.ext (aux_eq_lem_7980 F j k)

theorem aux_lem_21476 : aux_sym_9445 F 0 = 1 := Subtype.ext (div_self (hc 0))

theorem aux_ne_zero_lem_809 (i : Fin (n + 2)) : aux_sym_9445 F i ≠ 0 := fun h =>
  div_ne_zero (hc i) (hc 0) (congrArg Subtype.val h)

theorem aux_eq_lem_4161 : aux_decl_342 F 0 = 1 := by
  have h := eq_of_finrank_lem_3 F hc (Nat.zero_le (finrank ℚ K)) 0
  simp only [zero_mul, Fin.val_zero, add_zero, aux_lem_21476 F hc, mul_one] at h
  rw [show (0 : Fin (top K n + 1)) = ⟨0, _⟩ from rfl, h]
  simp [aux_decl_4]

theorem aux_ne_zero_lem_453 (b : Fin (top K n + 1)) : aux_decl_342 F b ≠ 0 := by
  rw [aux_eq_lem_7908 F hc]
  exact mul_ne_zero ((map_ne_zero _).2 (aux_ne_zero_lem_64 _)) (aux_ne_zero_lem_809 F hc _)

omit hc in
theorem subfield_eq_lem_3 : Subfield.closure (Set.range (aux_decl_342 F)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have hy : (y : localizationDef_12 F) ∈ (Subfield.closure (Set.range (aux_decl_342 F))).map (aux_sym_4696 F).subtype := by
    rw [RingHom.map_field_closure, ← Set.range_comp]
    exact y.2
  obtain ⟨y', hy', h⟩ := Subfield.mem_map.1 hy
  rwa [show y' = y from Subtype.ext h] at hy'

theorem aux_mem_lem_1319 (b : Fin (top K n + 1)) (c : K) :
    aux_sym_6112 F hc c ∈ Algebra.adjoin ℚ (Set.range fun i => aux_decl_342 F i / aux_decl_342 F b) := by
  have hγ : aux_decl_4 K (b / (n + 2)) ≠ 0 := aux_ne_zero_lem_64 _
  have hmem : ∀ k : Fin (finrank ℚ K), aux_sym_6112 F hc (finBasis ℚ K k) / aux_sym_6112 F hc (aux_decl_4 K (b / (n + 2))) ∈
      Algebra.adjoin ℚ (Set.range fun i => aux_decl_342 F i / aux_decl_342 F b) := fun k => by
    refine Algebra.subset_adjoin ⟨⟨_, aux_lt_lem_1115 (k := (k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt) (aux_sym_139 n b)⟩, ?_⟩
    simp only
    rw [eq_of_finrank_lem_3 F hc (Nat.succ_le_of_lt k.isLt), aux_eq_lem_7908 F hc b, mul_div_mul_right _ _ (aux_ne_zero_lem_809 F hc _)]
    simp [aux_decl_4, k.isLt]
  have key : aux_sym_6112 F hc c = ∑ k, (finBasis ℚ K).repr (c * aux_decl_4 K (b / (n + 2))) k •
      (aux_sym_6112 F hc (finBasis ℚ K k) / aux_sym_6112 F hc (aux_decl_4 K (b / (n + 2)))) := by
    rw [show ∑ k, (finBasis ℚ K).repr (c * aux_decl_4 K (b / (n + 2))) k •
        (aux_sym_6112 F hc (finBasis ℚ K k) / aux_sym_6112 F hc (aux_decl_4 K (b / (n + 2)))) =
        aux_sym_6112 F hc (∑ k, (finBasis ℚ K).repr (c * aux_decl_4 K (b / (n + 2))) k • finBasis ℚ K k) /
          aux_sym_6112 F hc (aux_decl_4 K (b / (n + 2))) by
      rw [map_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [map_rat_smul, smul_div_assoc],
      (finBasis ℚ K).sum_repr, map_mul, mul_div_assoc, div_self ((map_ne_zero _).2 hγ), mul_one]
  rw [key]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem k) _

theorem eval_eq_of_mvpoly_lem_4 (p : MvPolynomial (Fin (n + 2)) K) :
    ((eval₂ (aux_sym_6112 F hc) (aux_sym_9445 F) p : aux_sym_4696 F) : localizationDef_12 F) = eval₂ (auxDef_734 F) (aux_sym_3151 F) p := by
  rw [show ((eval₂ (aux_sym_6112 F hc) (aux_sym_9445 F) p : aux_sym_4696 F) : localizationDef_12 F) = (aux_sym_4696 F).subtype (eval₂ (aux_sym_6112 F hc) (aux_sym_9445 F) p) from rfl,
    eval₂_comp_left]
  congr 1

theorem eval_iff_of_mvpoly_lem_3 {d : ℕ} {p : MvPolynomial (Fin (n + 2)) K} (hp : p.IsHomogeneous d) :
    eval₂ (aux_sym_6112 F hc) (aux_sym_9445 F) p = 0 ↔ F ∣ p := by
  rw [← eval_iff_of_mvpoly_lem_5 F (hc 0) hp, ← eval_eq_of_mvpoly_lem_4 F hc, ZeroMemClass.coe_eq_zero]

theorem eval_injective_of_mvpoly_lem (hl : pderiv (Fin.last _) F ≠ 0) :
    Function.Injective (eval₂Hom (aux_sym_6112 F hc) (aux_sym_9445 F ∘ mid)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : eval₂ (aux_sym_6112 F hc) (aux_sym_9445 F) (aux_sym_5556 p) = 0 := by
    rw [eval_eq_of_mvpoly_ring_hom_lem_27 _ _ (aux_lem_21476 F hc)]
    exact hp
  have h2 := eq_zero_of_mvpoly_lem_12 hl (of_mvpoly_lem_139 p)
    ((eval_iff_of_mvpoly_lem_3 F hc (aux_sym_7265 p)).1 h1)
  rw [← aeval_eq_lem_34 p, h2, map_zero]

theorem poly_aeval_eq_zero_lem {N : ℕ} (hF : F.IsHomogeneous N) :
    Polynomial.eval₂ (eval₂Hom (aux_sym_6112 F hc) (aux_sym_9445 F ∘ mid)) (aux_sym_9445 F (Fin.last _)) (aeval (mvpolyPolyDef_35 K n) F) = 0 := by
  rw [poly_aeval_of_mvpoly_lem_14]
  have h1 : (eval₂Hom (aux_sym_6112 F hc) (aux_sym_9445 F ∘ mid)).comp C = aux_sym_6112 F hc := RingHom.ext fun c => by simp
  have h2 : (Fin.cons 1 (Fin.snoc (fun j => eval₂Hom (aux_sym_6112 F hc) (aux_sym_9445 F ∘ mid) (X j)) (aux_sym_9445 F (Fin.last _))) :
      Fin (n + 2) → aux_sym_4696 F) = aux_sym_9445 F := by
    conv_rhs => rw [← aux_eq_lem_1608 (aux_sym_9445 F)]
    simp [aux_lem_21476 F hc, mid]
  rw [h1, h2]
  exact (eval_iff_of_mvpoly_lem_3 F hc hF).2 dvd_rfl

end Field

theorem intermediate_field_eq_of_subfield_lem {E : Type} [Field E] {_ : Algebra ℚ E} {s : Set E}
    (h : Subfield.closure s = ⊤) : IntermediateField.adjoin ℚ s = ⊤ :=
  eq_top_iff.2 fun y _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ s).toSubfield)).2
    (IntermediateField.subset_adjoin ℚ s) (h ▸ Subfield.mem_top y)

section AuxNs4363

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def auxDef_1570 : Type := aux_sym_4696 F

instance : Field (auxDef_1570 F) := inferInstanceAs (Field (aux_sym_4696 F))

instance : CharZero (auxDef_1570 F) := inferInstanceAs (CharZero (aux_sym_4696 F))

def aux_sym_8275 (i : Fin (n + 2)) : auxDef_1570 F := aux_sym_9445 F i

def aux_sym_2789 (b : Fin (top K n + 1)) : auxDef_1570 F := aux_decl_342 F b

def ringHomDef_91 (hc : ∀ i, aux_sym_205 F i ≠ 0) : K →+* auxDef_1570 F := aux_sym_6112 F hc

theorem subfield_eq_lem_5 : Subfield.closure (Set.range (aux_sym_2789 F)) = ⊤ := subfield_eq_lem_3 F

theorem sum_eq_lem_245 {ι : Type} [Fintype ι] (g : ι → auxDef_1570 F) (D : ι → Derivation ℚ (auxDef_1570 F) (auxDef_1570 F))
    (y : auxDef_1570 F) : (∑ j, g j • D j) y = ∑ j, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, g j • D j), map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

variable (hc : ∀ i, aux_sym_205 F i ≠ 0)
include hc

theorem aux_eq_lem_4907 : aux_sym_8275 F 0 = 1 := aux_lem_21476 F hc

theorem aux_eq_lem_9568 (b : Fin (top K n + 1)) : aux_sym_2789 F b = ringHomDef_91 F hc (aux_decl_4 K (b / (n + 2))) * aux_sym_8275 F (aux_sym_139 n b) := rfl

theorem eq_zero_of_derivation_lem_122 (d : Derivation ℚ (auxDef_1570 F) (auxDef_1570 F)) (c : K) : d (ringHomDef_91 F hc c) = 0 := by
  have hy : IsIntegral ℚ (ringHomDef_91 F hc c) := (Algebra.IsIntegral.isIntegral c).map (ringHomDef_91 F hc).toRatAlgHom
  have hsep : (minpoly ℚ (ringHomDef_91 F hc c)).Separable := (minpoly.irreducible hy).separable
  have h0 := d.map_aeval (minpoly ℚ (ringHomDef_91 F hc c)) (ringHomDef_91 F hc c)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ _))

theorem aux_lem_33423 {N : ℕ} (hF : F.IsHomogeneous N) (hF0 : F ≠ 0) (hl : pderiv (Fin.last _) F ≠ 0) :
    ∃ aux_sym_1508 : Basis (Fin n) (auxDef_1570 F) (Derivation ℚ (auxDef_1570 F) (auxDef_1570 F)),
      ∀ i j : Fin n, aux_sym_1508 j (aux_sym_8275 F (mid i)) = if i = j then 1 else 0 := by
  letI : Algebra K (auxDef_1570 F) := (ringHomDef_91 F hc).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) (auxDef_1570 F) := (eval₂Hom (ringHomDef_91 F hc) (aux_sym_8275 F ∘ mid)).toAlgebra
  have aux_sym_5060 : ∀ p, algebraMap (MvPolynomial (Fin n) K) (auxDef_1570 F) p = eval₂ (ringHomDef_91 F hc) (aux_sym_8275 F ∘ mid) p :=
    fun _ => rfl
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) (auxDef_1570 F) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [aux_sym_5060, MvPolynomial.algebraMap_eq, eval₂_C]
    rfl
  haveI : IsScalarTower ℚ K (auxDef_1570 F) := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (auxDef_1570 F)), eq_ratCast (algebraMap ℚ K), RingHom.algebraMap_toAlgebra,
      map_ratCast]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (auxDef_1570 F)) := eval_injective_of_mvpoly_lem F hc hl
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) (auxDef_1570 F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  letI : Algebra (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F) := FractionRing.liftAlgebra _ _
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  haveI : CharZero (FractionRing (MvPolynomial (Fin n) K)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F)).charZero
  have hQ : ∀ p, algebraMap (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p) = eval₂ (ringHomDef_91 F hc) (aux_sym_8275 F ∘ mid) p := fun p =>
    (IsScalarTower.algebraMap_apply _ (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F) p).symm
  have hι : ∀ c, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (ringHomDef_91 F hc c) := fun c => by
    rw [show ringHomDef_91 F hc c = algebraMap (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (C c)) by rw [hQ, eval₂_C]]
    exact isIntegral_algebraMap
  have hz : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (aux_sym_8275 F i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [aux_eq_lem_4907 F hc]
      exact isIntegral_one
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last]
        have halg : IsAlgebraic (MvPolynomial (Fin n) K) (aux_sym_8275 F (Fin.last _)) :=
          ⟨_, aeval_ne_zero_of_mvpoly_lem_23 hF hF0, by rw [Polynomial.aeval_def]; exact poly_aeval_eq_zero_lem F hc hF⟩
        exact (halg.extendScalars (IsFractionRing.injective _ _)).isIntegral
      · rw [Fin.succ_castSucc, show aux_sym_8275 F j.succ.castSucc = algebraMap (FractionRing (MvPolynomial (Fin n) K))
          (auxDef_1570 F) (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (X j)) by rw [hQ, eval₂_X]; rfl]
        exact isIntegral_algebraMap
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F) := ⟨fun y => by
    have hS : ∀ x ∈ Set.range (aux_sym_2789 F), IsIntegral (FractionRing (MvPolynomial (Fin n) K)) x := by
      rintro _ ⟨b, rfl⟩
      rw [aux_eq_lem_9568 F hc]
      exact (hι _).mul (hz _)
    have hy : y ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K)) (Set.range (aux_sym_2789 F)) :=
      (Subfield.closure_le (t := (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K))
        (Set.range (aux_sym_2789 F))).toSubfield)).2 (IntermediateField.subset_adjoin _ _)
        (subfield_eq_lem_5 F ▸ Subfield.mem_top y)
    exact ((IntermediateField.isAlgebraic_adjoin hS).isAlgebraic ⟨y, hy⟩).algHom (IntermediateField.val _)⟩
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  haveI : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (auxDef_1570 F) :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (auxDef_1570 F)
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (MvPolynomial (Fin n) K) (auxDef_1570 F)
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis K (Fin n))
  have h_step_6004 : ∀ j, b j = KaehlerDifferential.D K (auxDef_1570 F) (aux_sym_8275 F (mid j)) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, aux_sym_5060,
      eval₂_X]
    rfl
  let D : Fin n → Derivation ℚ (auxDef_1570 F) (auxDef_1570 F) := fun i =>
    Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D K (auxDef_1570 F)))
  have hD : ∀ i j, D j (aux_sym_8275 F (mid i)) = if i = j then 1 else 0 := fun i j => by
    change b.coord j (KaehlerDifferential.D K (auxDef_1570 F) (aux_sym_8275 F (mid i))) = _
    rw [← h_step_6004, b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent (auxDef_1570 F) D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ (auxDef_1570 F) (auxDef_1570 F) => d (aux_sym_8275 F (mid i))) hg
    simpa [sum_eq_lem_245, hD] using h
  have aux_sym_2720 : ⊤ ≤ Submodule.span (auxDef_1570 F) (Set.range D) := by
    intro d _
    have hd' : ∀ i, (d - ∑ j, d (aux_sym_8275 F (mid j)) • D j) (aux_sym_8275 F (mid i)) = 0 := fun i => by
      simp [sum_eq_lem_245, hD]
    let d' : Derivation ℚ (auxDef_1570 F) (auxDef_1570 F) := d - ∑ j, d (aux_sym_8275 F (mid j)) • D j
    let aux_sym_7216 : Derivation K (auxDef_1570 F) (auxDef_1570 F) := Derivation.mk'
      { toFun := d'
        map_add' := fun a a' => map_add d' a a'
        map_smul' := fun c y => by
          change d' (algebraMap K (auxDef_1570 F) c * y) = algebraMap K (auxDef_1570 F) c * d' y
          rw [Derivation.leibniz, RingHom.algebraMap_toAlgebra, eq_zero_of_derivation_lem_122 F hc, smul_zero, add_zero,
            smul_eq_mul] }
      (fun a a' => d'.leibniz a a')
    have hK : aux_sym_7216.liftKaehlerDifferential = 0 := b.ext fun j => by
      rw [h_step_6004, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
      exact hd' j
    have h0 : d - ∑ j, d (aux_sym_8275 F (mid j)) • D j = 0 := Derivation.ext fun y => by
      have h := LinearMap.congr_fun hK (KaehlerDifferential.D K (auxDef_1570 F) y)
      rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
      exact h
    rw [sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Basis.mk hli aux_sym_2720, fun i j => by rw [Basis.mk_apply]; exact hD i j⟩

def aux_sym_352 (aux_sym_1508 : Basis (Fin n) (auxDef_1570 F) (Derivation ℚ (auxDef_1570 F) (auxDef_1570 F))) : Pair where
  K := auxDef_1570 F
  M := top K n
  x := aux_sym_2789 F
  x_zero := aux_eq_lem_4161 F hc
  x_ne := aux_ne_zero_lem_453 F hc
  intermediate_field_fld_3 := intermediate_field_eq_of_subfield_lem (subfield_eq_lem_5 F)
  n := n
  aux_sym_1508 := aux_sym_1508
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def aux_decl_200 (aux_sym_1508 : Basis (Fin n) (auxDef_1570 F) (Derivation ℚ (auxDef_1570 F) (auxDef_1570 F)))
    (aux_sym_2511 : ∀ i j : Fin n, aux_sym_1508 j (aux_sym_8275 F (mid i)) = if i = j then 1 else 0) : AuxNs400 (aux_sym_352 F hc aux_sym_1508) F where
  ι := ringHomDef_91 F hc
  z := aux_sym_8275 F
  z_zero := aux_eq_lem_4907 F hc
  e := fun b => aux_sym_139 n b
  γ := fun b => aux_decl_4 K (b / (n + 2))
  aux_sym_3256 := Fin.ext (by simp [aux_sym_139])
  aux_sym_8284 := aux_eq_lem_9568 F hc
  aux_sym_1139 := fun i => ⟨⟨i, (by simpa using aux_lt_lem_1115 (K := K) (n := n) (Nat.zero_le _) i : (i : ℕ) < top K n + 1)⟩,
    Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  aux_sym_5914 := fun b c => aux_mem_lem_1319 F hc b c
  empty := fun _ => rfl
  aux_sym_7162 := fun _ _ hp => eval_iff_of_mvpoly_lem_3 F hc hp
  dual := aux_sym_2511

end AuxNs4363

end aux_sym_5167.V.AuxNs6103.AuxNs2518

namespace aux_sym_5167.V.AuxNs6103
open AuxNs2518 MvPolynomial

theorem aux_lem_13526 : numberFieldMvpolyPrimeDef_3 := by
  intro K _ _ n N F hN hF hP hl
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hc : ∀ i, aux_sym_205 F i ≠ 0 := aux_ne_zero_lem_60 F hN hF hP.ne_zero
  obtain ⟨aux_sym_1508, aux_sym_2511⟩ := aux_lem_33423 F hc hF hP.ne_zero hl
  refine ⟨aux_sym_352 F hc aux_sym_1508, rfl, ?_⟩
  have hcast : ∀ h : n + 2 = n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [show (Fin.cast h : Fin (n + 2) → Fin (n + 2)) = id from funext fun i => Fin.ext rfl, rename_id]
    rfl
  show Nonempty (AuxNs400 (aux_sym_352 F hc aux_sym_1508) (rename (Fin.cast (rfl : n + 2 = n + 2)) F))
  rw [hcast]
  exact ⟨aux_decl_200 F hc aux_sym_1508 aux_sym_2511⟩

end aux_sym_5167.V.AuxNs6103
