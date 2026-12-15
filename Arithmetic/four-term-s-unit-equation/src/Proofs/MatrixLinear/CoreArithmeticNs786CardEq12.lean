module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart22
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def card_eq_lem_12 (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev IsMatrixEqPred : Type u := ∀ q, M.W ⧸ card_eq_lem_12 P q

def ideal_prime_eq_zero_lem (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → IsMatrixEqPred P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem submodule_surj_eq_lem : Function.Surjective (ideal_prime_eq_zero_lem P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (card_eq_lem_12 P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩

def IsSubmoduleMemPred4 (A : ℕ → M.Sub ι) : Submodule R (ι → IsMatrixEqPred P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (ideal_prime_eq_zero_lem P ι)

theorem matrix_mem_lem_80 {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : ideal_prime_eq_zero_lem P ι y ∈ IsSubmoduleMemPred4 P A :=
  ⟨y, fun q _ => h q, rfl⟩

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem matrix_linear_eq_of_matrix_lem_1140 (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    arithmeticAction (IsMatrixEqPred P) t (ideal_prime_eq_zero_lem P ι y) = ideal_prime_eq_zero_lem P κ fun q => arithmeticAction M.W t (y q) := by
  funext k q
  simp only [matrix_sum_iff_lem_12, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (card_eq_lem_12 P q).mkQ (fun i => t k i • y q i) Finset.univ).symm

theorem submodule_iff_lem_106 {y z : ℕ → ι → M.W} : ideal_prime_eq_zero_lem P ι y = ideal_prime_eq_zero_lem P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, submodule_iff_lem_6]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)

theorem matrix_linear_iff_lem_700 {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    ideal_prime_eq_zero_lem P ι y ∈ IsSubmoduleMemPred4 P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact submodule_matrix_iff_lem.2 ⟨z q, hz q trivial, _, (submodule_iff_lem_106 P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => submodule_matrix_iff_lem.1 (h q)
    refine ⟨a, fun q _ => ha q, ((submodule_iff_lem_106 P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q

theorem matrix_linear_iff_lem_846 {A B : ℕ → M.Sub ι} : IsSubmoduleMemPred4 P A ≤ IsSubmoduleMemPred4 P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA : ∀ q', (Pi.single q y : ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e : q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (matrix_linear_iff_lem_700 P).1 (h (matrix_mem_lem_80 P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (matrix_linear_iff_lem_700 P).2 fun q => h q (hy q trivial)

theorem matrix_linear_eq_lem_8552 (A : ℕ → M.Sub ι) : IsSubmoduleMemPred4 P (fun q => A q ⊔ (P q).pow ι) = IsSubmoduleMemPred4 P A :=
  le_antisymm ((matrix_linear_iff_lem_846 P).2 fun _ => le_rfl) ((matrix_linear_iff_lem_846 P).2 fun _ => le_sup_left.trans le_sup_left)

theorem submodule_eq_zero_lem_12 : IsSubmoduleMemPred4 P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.submodule_iff_lem_2.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _

theorem submodule_matrix_eq_lem_18 (A B : ℕ → M.Sub ι) : IsSubmoduleMemPred4 P (fun q => A q ⊔ B q) = IsSubmoduleMemPred4 P A ⊔ IsSubmoduleMemPred4 P B := by
  refine le_antisymm ?_ (sup_le ((matrix_linear_iff_lem_846 P).2 fun _ => le_sup_left.trans le_sup_left)
    ((matrix_linear_iff_lem_846 P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => submodule_matrix_iff_lem.1 (hy q trivial)
  rw [show y = a + b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (matrix_mem_lem_80 P ha) (matrix_mem_lem_80 P hb)

theorem matrix_linear_eq_of_matrix_lem_302 (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    IsSubmoduleMemPred4 P (fun q => (A q).map t) = (IsSubmoduleMemPred4 P A).map (arithmeticAction (IsMatrixEqPred P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => polynomial_rings_iff_lem_6.1 (hy q trivial)
    exact ⟨_, matrix_mem_lem_80 P ha, by rw [matrix_linear_eq_of_matrix_lem_1140, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [matrix_linear_eq_of_matrix_lem_1140]
    exact matrix_mem_lem_80 P fun q => ⟨_, hy q trivial, rfl⟩

structure MatrixLinearNs1514 (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem MatrixLinearNs1514.core_arithmetic_eq_lem_23708 (hA : MatrixLinearNs1514 P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)

theorem MatrixLinearNs1514.convex_measure_prop_lem_8 (hA : MatrixLinearNs1514 P A) (hB : MatrixLinearNs1514 P B) : MatrixLinearNs1514 P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩

theorem MatrixLinearNs1514.tensorLiouvilleDef_10 (t : Matrix κ ι R) (hC : MatrixLinearNs1514 P C) : MatrixLinearNs1514 P fun q => (C q).tensorLiouvilleDef_10 t :=
  ⟨fun _ _ h => matrix_le_lem_8 t (hC.anti h), fun q => matrix_iff_lem_18.1 ((sum_le_of_matrix_lem_28 t _).trans (hC.ge q))⟩

theorem matrix_linear_eq_lem_7570 (hP : Antitone P) (hA : Antitone A) : MatrixLinearNs1514 P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (matrix_linear_le_lem_1692 (hP h)), fun _ => le_sup_right⟩

theorem matrix_linear_eq_lem_2606 (hA : MatrixLinearNs1514 P A) (hB : MatrixLinearNs1514 P B) :
    IsSubmoduleMemPred4 P (fun q => A q ⊓ B q) = IsSubmoduleMemPred4 P A ⊓ IsSubmoduleMemPred4 P B := by
  ext x
  obtain ⟨y, rfl⟩ := submodule_surj_eq_lem P x
  simp only [Submodule.mem_inf, matrix_linear_iff_lem_700, (hA.convex_measure_prop_lem_8 hB).core_arithmetic_eq_lem_23708, hA.core_arithmetic_eq_lem_23708, hB.core_arithmetic_eq_lem_23708, matrix_linear_iff_lem_16, forall_and]

theorem matrix_linear_eq_of_matrix_lem_30 (t : Matrix κ ι R) (hC : MatrixLinearNs1514 P C) :
    IsSubmoduleMemPred4 P (fun q => (C q).tensorLiouvilleDef_10 t) = (IsSubmoduleMemPred4 P C).comap (arithmeticAction (IsMatrixEqPred P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := submodule_surj_eq_lem P x
  simp only [Submodule.mem_comap, matrix_linear_eq_of_matrix_lem_1140, matrix_linear_iff_lem_700, (hC.tensorLiouvilleDef_10 t).core_arithmetic_eq_lem_23708, hC.core_arithmetic_eq_lem_23708, matrix_linear_iff_of_matrix_lem]

variable (P) in
def PolynomialRingsNs30 (ι : Type) : Set (Submodule R (ι → IsMatrixEqPred P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ IsSubmoduleMemPred4 P A = S}

theorem matrix_linear_exists_of_submodule_lem_14 (hP : Antitone P) {S : Submodule R (ι → IsMatrixEqPred P)} (h : S ∈ PolynomialRingsNs30 P ι) :
    ∃ A, MatrixLinearNs1514 P A ∧ IsSubmoduleMemPred4 P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, matrix_linear_eq_lem_7570 hP hA, matrix_linear_eq_lem_8552 P A⟩

theorem matrix_linear_eq_lem_9056 (hP : Antitone P) : SubmoduleStruct54 R (IsMatrixEqPred P) (PolynomialRingsNs30 P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, submodule_eq_zero_lem_12 P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := matrix_linear_exists_of_submodule_lem_14 hP hS
    obtain ⟨B, hB, rfl⟩ := matrix_linear_exists_of_submodule_lem_14 hP hT
    exact ⟨_, (hA.convex_measure_prop_lem_8 hB).anti, matrix_linear_eq_lem_2606 hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, submodule_matrix_eq_lem_18 P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => matrix_le_lem_6 t (hA h), matrix_linear_eq_of_matrix_lem_302 P t A⟩
  polynomial_rings_mem_lem_380 t _ hT := by
    obtain ⟨B, hB, rfl⟩ := matrix_linear_exists_of_submodule_lem_14 hP hT
    exact ⟨_, (hB.tensorLiouvilleDef_10 t).anti, matrix_linear_eq_of_matrix_lem_30 t hB⟩

abbrev matrix_linear_ne_zero_lem_22 (hP : Antitone P) : CoreArithmeticNs170.{u} R := CoreArithmeticNs170.convexMeasureDef_16 (IsMatrixEqPred P) (PolynomialRingsNs30 P) (matrix_linear_eq_lem_9056 hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (matrix_linear_ne_zero_lem_22 hP).Sub ι := ⟨IsSubmoduleMemPred4 P A, A, hA, rfl⟩

def tow (S : (matrix_linear_ne_zero_lem_22 hP).Sub ι) : ℕ → M.Sub ι := (matrix_linear_exists_of_submodule_lem_14 hP S.2).choose

theorem matrix_linear_eq_lem_10684 (S : (matrix_linear_ne_zero_lem_22 hP).Sub ι) : MatrixLinearNs1514 P (tow hP S) := (matrix_linear_exists_of_submodule_lem_14 hP S.2).choose_spec.1

theorem matrix_linear_eq_lem_12630 (S : (matrix_linear_ne_zero_lem_22 hP).Sub ι) : IsSubmoduleMemPred4 P (tow hP S) = S.1 := (matrix_linear_exists_of_submodule_lem_14 hP S.2).choose_spec.2

theorem matrix_linear_le_lem_634 {S : (matrix_linear_ne_zero_lem_22 hP).Sub ι} (h : IsSubmoduleMemPred4 P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← matrix_linear_eq_lem_12630] at h
  refine le_antisymm ((matrix_linear_iff_lem_846 P).1 h.ge q) (sup_le ?_ ((matrix_linear_eq_lem_10684 hP S).ge q))
  exact ((matrix_linear_iff_lem_846 P).1 h.le q).trans ((matrix_linear_eq_lem_10684 hP S).core_arithmetic_eq_lem_23708 q).le

theorem matrix_linear_le_lem_1106 {S T : (matrix_linear_ne_zero_lem_22 hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  have h' : IsSubmoduleMemPred4 P (tow hP S) ≤ IsSubmoduleMemPred4 P (tow hP T) := by rwa [matrix_linear_eq_lem_12630, matrix_linear_eq_lem_12630]
  exact ((matrix_linear_iff_lem_846 P).1 h' q).trans ((matrix_linear_eq_lem_10684 hP T).core_arithmetic_eq_lem_23708 q).le

theorem matrix_linear_eq_lem_5462 (S T : (matrix_linear_ne_zero_lem_22 hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := matrix_linear_eq_lem_10684 hP S
  have hT := matrix_linear_eq_lem_10684 hP T
  rw [matrix_linear_le_lem_634 hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [matrix_linear_eq_lem_2606 hS hT, matrix_linear_eq_lem_12630, matrix_linear_eq_lem_12630]; rfl),
    (hS.convex_measure_prop_lem_8 hT).core_arithmetic_eq_lem_23708]

theorem matrix_linear_eq_of_matrix_lem_406 (t : Matrix κ ι R) (T : (matrix_linear_ne_zero_lem_22 hP).Sub κ) (q : ℕ) :
    tow hP (T.tensorLiouvilleDef_10 t) q = (tow hP T q).tensorLiouvilleDef_10 t := by
  have hT := matrix_linear_eq_lem_10684 hP T
  rw [matrix_linear_le_lem_634 hP (A := fun q => (tow hP T q).tensorLiouvilleDef_10 t) (by rw [matrix_linear_eq_of_matrix_lem_30 t hT, matrix_linear_eq_lem_12630]; rfl),
    (hT.tensorLiouvilleDef_10 t).core_arithmetic_eq_lem_23708]

theorem matrix_linear_eq_of_matrix_lem_1178 (t : Matrix κ ι R) (S : (matrix_linear_ne_zero_lem_22 hP).Sub ι) (T : (matrix_linear_ne_zero_lem_22 hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [matrix_linear_le_lem_634 hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [submodule_matrix_eq_lem_18, matrix_linear_eq_of_matrix_lem_302, matrix_linear_eq_lem_12630, matrix_linear_eq_lem_12630]; rfl), sup_assoc, (matrix_linear_eq_lem_10684 hP T).core_arithmetic_eq_lem_23708]

end PlacedTensorLiouville.CoreArithmeticNs786
