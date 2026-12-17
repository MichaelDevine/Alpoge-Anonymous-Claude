import Proofs.Derivation.DerivationMvpolyPolyEq33

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs2384

open MvPolynomial V.aux_sym_956

section Lists

theorem eq_of_list_lem_132 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    aux_sym_357 T x l = x (T.get ⟨l, h⟩) := by
  simp [aux_sym_357, List.getD_eq_getElem?_getD, h]

theorem eq_zero_of_list_lem_23 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    aux_sym_357 T x l = 0 := by
  simp [aux_sym_357, List.getD_eq_getElem?_getD, h]

theorem list_lem_14 {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) (l : ℕ) :
    aux_sym_357 (List.range N) x l = if l < N then x l else 0 := by
  split_ifs with h
  · rw [eq_of_list_lem_132 _ _ (by simpa using h)]
    simp
  · exact eq_zero_of_list_lem_23 _ _ (by simpa using h)

theorem eq_of_list_lem_32 {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0) (T : List ℕ) (x : ℕ → R) :
    f ∘ aux_sym_357 T x = aux_sym_357 T (f ∘ x) := by
  funext l
  by_cases h : l < T.length
  · simp only [Function.comp_apply, eq_of_list_lem_132 _ _ h]
  · simp only [Function.comp_apply, eq_zero_of_list_lem_23 _ _ (not_lt.1 h), hf]

theorem list_eq_lem_15 {R : Type} [Zero R] {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) (x : ℕ → R) :
    aux_sym_357 T (aux_sym_357 (List.range N) x) = aux_sym_357 T x := by
  funext l
  by_cases h : l < T.length
  · rw [eq_of_list_lem_132 _ _ h, eq_of_list_lem_132 _ _ h, list_lem_14]
    simp only [hT _ (List.get_mem _ _), ↓reduceIte]
  · rw [eq_zero_of_list_lem_23 _ _ (not_lt.1 h), eq_zero_of_list_lem_23 _ _ (not_lt.1 h)]

theorem aux_eq_lem_199 {R S : Type} (f : R → S) (a : R) (x : ℕ → R) : f ∘ aux_decl_83 a x = aux_decl_83 (f a) (f ∘ x) := by
  funext i
  cases i <;> rfl

@[simp] theorem aux_eq_zero_lem_1364 {R : Type} [CommRing R] (x : ℕ → R) : AuxNs44.val x [] = 0 := rfl

@[simp] theorem aux_eq_lem_6600 (l : ℕ) : AuxNs44.aux_decl_81 l [] = [] := rfl

theorem aux_mem_lem_1421 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (x : ℕ → A)
    (hx : ∀ i, x i ∈ S) (p : AuxNs44) : p.val x ∈ S := by
  have h := aux_eq_lem_13763 (S.val : S →+* A) (fun i => ⟨x i, hx i⟩) p
  have e : (S.val : S →+* A) ∘ (fun i => (⟨x i, hx i⟩ : S)) = x := rfl
  rw [e] at h
  rw [← h]
  exact SetLike.coe_mem _

end Lists

variable (c : AuxNs5881) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

theorem aux_eq_zero_lem_1409 {j : ℕ} (h : c.2.1.length ≤ j) : c.aux_sym_271 N T η j = 0 := by
  simp [AuxNs5881.aux_sym_271, List.getElem?_eq_none h]

def aux_sym_4696 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (c.aux_sym_271 N T η))

def aux_sym_240 : aux_sym_4696 c N T η →+* ℂ := (aux_sym_4696 c N T η).val

theorem aux_injective_lem_249 : Function.Injective (aux_sym_240 c N T η) := Subtype.val_injective

def aux_sym_1184 (j : ℕ) : aux_sym_4696 c N T η := ⟨c.aux_sym_271 N T η j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

@[simp] theorem aux_eq_lem_10306 (j : ℕ) : aux_sym_240 c N T η (aux_sym_1184 c N T η j) = c.aux_sym_271 N T η j := rfl

theorem aux_eq_lem_3931 : aux_sym_240 c N T η ∘ aux_sym_1184 c N T η = c.aux_sym_271 N T η := rfl

def auxDef_11454 (i : ℕ) : aux_sym_4696 c N T η :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (aux_sym_1184 c N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (aux_sym_1184 c N T η)

theorem aux_eq_lem_4106 (i : ℕ) : aux_sym_240 c N T η (auxDef_11454 c N T η i) = c.aux_sym_198 N T η i := by
  rw [auxDef_11454, map_div₀, aux_eq_lem_13763, aux_eq_lem_13763, aux_eq_lem_3931]
  rfl

theorem aux_eq_zero_lem_1085 {j : ℕ} (h : c.2.1.length ≤ j) : aux_sym_1184 c N T η j = 0 :=
  Subtype.ext (aux_eq_zero_lem_1409 c N T η h)

theorem intermediate_field_eq_lem_21 : IntermediateField.adjoin ℚ (Set.range (aux_sym_1184 c N T η)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem intermediate_field_eq_lem_26 {M : ℕ} (hM : M + 1 = c.2.1.length) :
    IntermediateField.adjoin ℚ (Set.range fun j : Fin (M + 1) => aux_sym_1184 c N T η j) = ⊤ := by
  rw [eq_top_iff, ← intermediate_field_eq_lem_21 c N T η, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j < M + 1
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨j, h⟩, rfl⟩
  · rw [aux_eq_zero_lem_1085 c N T η (by omega)]
    exact zero_mem _

variable {c N T η} (aux_sym_6589 : c.AuxNs91 N T η) (hT : ∀ i ∈ T, i < N)

include aux_sym_6589 in
theorem aux_lem_23256 {i : ℕ} (hi : i < N) : η i ∈ aux_sym_4696 c N T η := by
  rcases aux_sym_6589.2.2.2.2.1 i hi with h | ⟨j, -, h⟩
  · rw [h]
    exact zero_mem _
  · rw [h]
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

def aux_sym_10772 (l : Fin T.length) : aux_sym_4696 c N T η := ⟨η (T.get l), aux_lem_23256 aux_sym_6589 (hT _ (List.get_mem _ _))⟩

def aux_sym_10779 (l : ℕ) : aux_sym_4696 c N T η := if h : l < T.length then aux_sym_10772 aux_sym_6589 hT ⟨l, h⟩ else 0

theorem aux_eq_lem_9760 : aux_sym_240 c N T η ∘ aux_sym_10779 aux_sym_6589 hT = aux_sym_357 T η := by
  funext l
  unfold aux_sym_10779
  by_cases h : l < T.length
  · simp only [Function.comp_apply, h, ↓reduceDIte, eq_of_list_lem_132 _ _ h]
    rfl
  · simp only [Function.comp_apply, h, ↓reduceDIte, map_zero, eq_zero_of_list_lem_23 _ _ (not_lt.1 h)]

theorem aux_eq_lem_14234 (p : AuxNs44) (a : aux_sym_4696 c N T η) :
    aux_sym_240 c N T η (p.val (aux_decl_83 a (aux_sym_10779 aux_sym_6589 hT))) = p.val (aux_decl_83 (aux_sym_240 c N T η a) (aux_sym_357 T η)) := by
  rw [aux_eq_lem_13763, aux_eq_lem_199, aux_eq_lem_9760]

theorem aux_lem_3507 (hg : AuxNs4317 T η) : AlgebraicIndependent ℚ (aux_sym_10772 aux_sym_6589 hT) :=
  AlgebraicIndependent.of_comp (aux_sym_4696 c N T η).val hg

theorem aux_lem_27009 (hL : mvpolyCoeffMultisetDef) (j : ℕ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (aux_sym_10772 aux_sym_6589 hT))) (aux_sym_1184 c N T η j) := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := aux_sym_6589.2.2.2.1 j hj
    refine of_subalgebra_lem_43 hL _ (c.2.2.1.getD j []) _ (aux_sym_10779 aux_sym_6589 hT) (fun i => ?_) ?_ ?_
    · unfold aux_sym_10779
      split_ifs
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact zero_mem _
    · exact aux_injective_lem_249 c N T η ((aux_eq_lem_14234 aux_sym_6589 hT _ _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← aux_eq_lem_10306, ← aux_eq_lem_14234 aux_sym_6589 hT, h, map_zero]
  · rw [aux_eq_zero_lem_1085 c N T η (not_lt.1 hj)]
    exact isAlgebraic_zero

theorem aux_lem_16878 (hL : mvpolyCoeffMultisetDef) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (aux_sym_10772 aux_sym_6589 hT))) (aux_sym_4696 c N T η) := by
  let S := Algebra.adjoin ℚ (Set.range (aux_sym_10772 aux_sym_6589 hT))
  let C : IntermediateField ℚ (aux_sym_4696 c N T η) :=
    { (Subalgebra.algebraicClosure S (aux_sym_4696 c N T η)).restrictScalars ℚ with
      inv_mem' := fun x hx => (IsAlgebraic.inv_iff (R := S)).2 hx }
  have h : ⊤ ≤ C := by
    rw [← intermediate_field_eq_lem_21 c N T η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact aux_lem_27009 aux_sym_6589 hT hL j
  exact ⟨fun x => h trivial⟩

theorem aux_lem_28458 (hL : mvpolyCoeffMultisetDef) (hg : AuxNs4317 T η) : IsTranscendenceBasis ℚ (aux_sym_10772 aux_sym_6589 hT) :=
  (aux_lem_3507 aux_sym_6589 hT hg).isTranscendenceBasis_iff_isAlgebraic.2 (aux_lem_16878 aux_sym_6589 hT hL)

end aux_sym_5167.AuxNs5782.AuxNs2384
