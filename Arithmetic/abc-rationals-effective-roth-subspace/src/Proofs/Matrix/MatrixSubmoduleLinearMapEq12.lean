module

public import Proofs.Measure.MeasureMatrixTendsto2
public import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sum_eq_lem_467 {J : Type} [Fintype J] (X : J → M.Sub ι) :
    aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_151 X) = ∑ j, aux_sym_6360 (X j) := by
  classical
  have key : ∀ s : Finset J, aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_151 fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, aux_sym_6360 (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [aux_eq_zero_lem_1398]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, eq_of_matrix_lem_354 (aux_sym_10991 R fun i => (i, j))]
      congr 2
      · refine aux_eq_lem_16641 fun y => ?_
        simp only [aux_iff_lem_1537, aux_sym_46]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine aux_eq_lem_16641 fun x => ?_
        simp only [aux_iff_lem_49, aux_sym_46, aux_iff_lem_777, aux_sym_334]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, aux_sym_334] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem aux_eq_lem_11948 (e : κ ≃ ι) (X : M.Sub κ) : aux_sym_6360 (M := M) (X.aux_sym_254 (aux_sym_10991 R e)) = aux_sym_6360 X := by
  rw [eq_of_matrix_lem_354 (aux_sym_10991 R e)]
  have h₁ : (X.aux_sym_254 (aux_sym_10991 R e)).map (aux_sym_10991 R e) = X := aux_eq_lem_16641 fun y => by
    simp only [aux_iff_lem_1537, aux_iff_lem_777]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.aux_sym_254 (aux_sym_10991 R e) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_10991 R e) ⊥ = ⊥ := bot_unique fun x hx => aux_sym_334.2 <| by
    have : x ∘ e = 0 := aux_sym_334.1 (aux_iff_lem_777.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, aux_eq_zero_lem_1398, add_zero]

namespace AuxNs3039
variable (C : M.AuxNs3039)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := AuxStruct26.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := AuxStruct26.Sub.pow ι (C.c j.succ)
theorem aux_le_lem_3921 (j : Fin C.n) : C.low ι j ≤ C.up ι j := aux_lem_22845 (C.anti j.castSucc_lt_succ.le)

def aux_decl_164 (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem aux_le_lem_6253 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.aux_decl_164 j S := le_sup_right
theorem aux_le_lem_1368 (j : Fin C.n) (S : M.Sub ι) : C.aux_decl_164 j S ≤ C.up ι j := sup_le inf_le_right (C.aux_le_lem_3921 j)
theorem aux_le_lem_9417 (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.aux_decl_164 j S ≤ C.aux_decl_164 j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem aux_eq_lem_4612 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.aux_decl_164 j S = S := by
  rw [aux_decl_164, inf_eq_left.2 h', sup_eq_left.2 h]
theorem aux_eq_lem_1976 (j : Fin C.n) (S : M.Sub ι) : C.aux_decl_164 j (C.aux_decl_164 j S) = C.aux_decl_164 j S :=
  C.aux_eq_lem_4612 (C.aux_le_lem_6253 j S) (C.aux_le_lem_1368 j S)
theorem aux_eq_lem_15817 {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.aux_decl_164 j S = C.up ι j := by
  rw [aux_decl_164, inf_eq_right.2 h, sup_eq_left.2 (C.aux_le_lem_3921 j)]
theorem aux_eq_lem_5681 {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.aux_decl_164 j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
theorem aux_eq_lem_9703 (j : Fin C.n) (S : M.Sub ι) :
    aux_sym_6360 (C.aux_decl_164 j S) - aux_sym_6360 (C.low ι j) = aux_sym_6360 (S ⊓ C.up ι j) - aux_sym_6360 (S ⊓ C.low ι j) := by
  have := aux_eq_lem_14465 (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.aux_le_lem_3921 j)] at this
  rw [aux_decl_164]; linarith

abbrev aux_decl_350 : Type u := (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.castSucc).1
def aux_sym_205 (ι : Type) : (ι → C.aux_decl_350) →ₗ[R] (ι → C.aux_sym_8744.W) :=
  LinearMap.compLeft ((AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def aux_sym_7739 (ι : Type) (j : Fin C.n) : (ι → C.aux_decl_350) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem aux_surjective_lem_46 : Function.Surjective (C.aux_sym_205 ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem aux_mem_lem_776 (x : ι → C.aux_decl_350) (j : Fin C.n) : C.aux_sym_7739 ι j x ∈ (C.up ι j).1 :=
  aux_lem_614.2 fun i => aux_sym_46.1 (x i).2 j
theorem aux_lem_17258 (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.aux_sym_7739 ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, aux_sym_46.2 fun j => aux_lem_614.1 (hy j) i⟩, fun _ => rfl⟩
theorem aux_iff_lem_71 (x x' : ι → C.aux_decl_350) :
    C.aux_sym_205 ι x = C.aux_sym_205 ι x' ↔ ∀ j, C.aux_sym_7739 ι j x - C.aux_sym_7739 ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, aux_lem_614]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact aux_sym_46
omit [Fintype κ] in
theorem eq_of_matrix_lem_373 (t : Matrix κ ι R) (x : ι → C.aux_decl_350) : C.aux_sym_205 κ (aux_sym_47 C.aux_decl_350 t x) = aux_sym_47 C.aux_sym_8744.W t (C.aux_sym_205 ι x) := by
  funext k
  simp only [aux_sym_9294]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem eq_of_matrix_lem_121 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.aux_decl_350) :
    C.aux_sym_7739 κ j (aux_sym_47 C.aux_decl_350 t x) = aux_sym_47 M.W t (C.aux_sym_7739 ι j x) := by
  funext k
  simp [aux_sym_7739, aux_sym_9294]

def submoduleComapIInfDef (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.aux_sym_8744.W) :=
  (⨅ j, (C.aux_decl_164 j (S j)).1.comap (C.aux_sym_7739 ι j)).map (C.aux_sym_205 ι)
theorem aux_iff_lem_384 (S : Fin C.n → M.Sub ι) (x : ι → C.aux_decl_350) :
    C.aux_sym_205 ι x ∈ C.submoduleComapIInfDef S ↔ ∀ j, C.aux_sym_7739 ι j x ∈ (C.aux_decl_164 j (S j)).1 := by
  simp only [submoduleComapIInfDef, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.aux_le_lem_6253 j (S j) ((C.aux_iff_lem_71 x' x).1 e j))
def aux_sym_204 (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem aux_lem_24841 (S : Fin C.n → M.Sub ι) : AuxStruct26.submoduleComapDef_6 _ _ (C.submoduleComapIInfDef S) =
    ((AuxStruct26.Sub.aux_decl_151 fun j => C.aux_decl_164 j (S j)).aux_sym_254 (aux_sym_10991 R (C.aux_sym_204 ι))).1 := by
  ext x
  rw [aux_iff_lem_777, aux_sym_46]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.aux_iff_lem_384 S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      aux_sym_46.2 fun j => aux_lem_614.1 (C.aux_le_lem_1368 j _ (hx j)) i
    exact ⟨h, (C.aux_iff_lem_384 S fun i => ⟨_, h i⟩).2 hx⟩
theorem aux_mem_lem_159 (S : Fin C.n → M.Sub ι) : C.submoduleComapIInfDef S ∈ C.aux_sym_8744.D ι := by
  change AuxStruct26.submoduleComapDef_6 _ _ (C.submoduleComapIInfDef S) ∈ M.D _
  rw [aux_lem_24841]
  exact Subtype.property _
def aux_decl_89 (S : Fin C.n → M.Sub ι) : C.aux_sym_8744.Sub ι := ⟨C.submoduleComapIInfDef S, C.aux_mem_lem_159 S⟩
theorem aux_iff_lem_15 {S : Fin C.n → M.Sub ι} {x : ι → C.aux_decl_350} :
    C.aux_sym_205 ι x ∈ (C.aux_decl_89 S).1 ↔ ∀ j, C.aux_sym_7739 ι j x ∈ (C.aux_decl_164 j (S j)).1 := C.aux_iff_lem_384 S x
theorem aux_le_lem_3542 {A B : C.aux_sym_8744.Sub ι} (h : ∀ x, C.aux_sym_205 ι x ∈ A.1 → C.aux_sym_205 ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.aux_surjective_lem_46 z
  exact h x hz
theorem aux_eq_lem_6442 {A B : C.aux_sym_8744.Sub ι} (h : ∀ x, C.aux_sym_205 ι x ∈ A.1 ↔ C.aux_sym_205 ι x ∈ B.1) : A = B :=
  le_antisymm (C.aux_le_lem_3542 fun x => (h x).1) (C.aux_le_lem_3542 fun x => (h x).2)

theorem aux_le_lem_4370 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.aux_decl_164 j (S j) ≤ C.aux_decl_164 j (S' j)) :
    C.aux_decl_89 S ≤ C.aux_decl_89 S' := C.aux_le_lem_3542 fun _ hx => C.aux_iff_lem_15.2 fun j => h j (C.aux_iff_lem_15.1 hx j)
theorem aux_eq_lem_14095 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.aux_decl_164 j (S j) = C.aux_decl_164 j (S' j)) :
    C.aux_decl_89 S = C.aux_decl_89 S' := le_antisymm (C.aux_le_lem_4370 fun j => (h j).le) (C.aux_le_lem_4370 fun j => (h j).ge)
theorem aux_eq_lem_8813 (S : Fin C.n → M.Sub ι) : C.aux_decl_89 (fun j => C.aux_decl_164 j (S j)) = C.aux_decl_89 S :=
  C.aux_eq_lem_14095 fun j => C.aux_eq_lem_1976 j _
theorem aux_eq_lem_11358 {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.aux_decl_89 S = ⊤ :=
  top_unique (C.aux_le_lem_3542 fun x _ => C.aux_iff_lem_15.2 fun j => C.aux_eq_lem_15817 (h j) ▸ C.aux_mem_lem_776 x j)
theorem aux_eq_lem_1344 {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.aux_decl_89 S = ⊥ :=
  bot_unique (C.aux_le_lem_3542 fun x hx => aux_sym_334.2 <| by
    rw [← (C.aux_sym_205 ι).map_zero, aux_iff_lem_71]
    intro j
    simpa [C.aux_eq_lem_5681 (h j)] using C.aux_iff_lem_15.1 hx j)

theorem aux_eq_lem_15185 (S : M.Sub ι) : C.auxDef_13070 ι S = C.aux_decl_89 fun _ => S := C.aux_eq_lem_6442 fun x => by
  have h := (C.aux_iff_lem_1051 ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [aux_iff_lem_15]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem sum_eq_lem_644 (S : Fin C.n → M.Sub ι) :
    aux_sym_6360 (M := C.aux_sym_8744) (C.aux_decl_89 S) = ∑ j, (aux_sym_6360 (C.aux_decl_164 j (S j)) - aux_sym_6360 (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨AuxStruct26.submoduleComapDef_6 _ _ (C.aux_decl_89 T).1, (C.aux_decl_89 T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (AuxStruct26.Sub.aux_decl_151 fun j => C.aux_decl_164 j (T j)).aux_sym_254 (aux_sym_10991 R (C.aux_sym_204 ι)) := fun T => Subtype.ext (C.aux_lem_24841 T)
  rw [aux_sym_6360, ← C.aux_eq_lem_1344 (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨AuxStruct26.submoduleComapDef_6 _ _ (C.aux_decl_89 S).1, (C.aux_decl_89 S).2⟩
    ⟨AuxStruct26.submoduleComapDef_6 _ _ (C.aux_decl_89 (C.low ι)).1, (C.aux_decl_89 (C.low ι)).2⟩).toReal = _
  simp only [e, C.aux_eq_lem_5681 le_rfl]
  rw [aux_eq_lem_7888 (aux_lem_427 _ (aux_le_lem_84 fun j => C.aux_le_lem_6253 j _)), aux_eq_lem_11948, aux_eq_lem_11948,
    sum_eq_lem_467, sum_eq_lem_467, Finset.sum_sub_distrib]

theorem aux_eq_lem_147 (S S' : Fin C.n → M.Sub ι) :
    C.aux_decl_89 S ⊓ C.aux_decl_89 S' = C.aux_decl_89 fun j => C.aux_decl_164 j (S j) ⊓ C.aux_decl_164 j (S' j) := C.aux_eq_lem_6442 fun x => by
  have e : ∀ j, C.aux_decl_164 j (C.aux_decl_164 j (S j) ⊓ C.aux_decl_164 j (S' j)) = C.aux_decl_164 j (S j) ⊓ C.aux_decl_164 j (S' j) := fun j =>
    C.aux_eq_lem_4612 (le_inf (C.aux_le_lem_6253 _ _) (C.aux_le_lem_6253 _ _)) (inf_le_left.trans (C.aux_le_lem_1368 _ _))
  simp only [aux_iff_lem_49, aux_iff_lem_15, e, forall_and]

theorem aux_eq_lem_99 (S S' : Fin C.n → M.Sub ι) :
    C.aux_decl_89 S ⊔ C.aux_decl_89 S' = C.aux_decl_89 fun j => C.aux_decl_164 j (S j) ⊔ C.aux_decl_164 j (S' j) := by
  have e : ∀ j, C.aux_decl_164 j (C.aux_decl_164 j (S j) ⊔ C.aux_decl_164 j (S' j)) = C.aux_decl_164 j (S j) ⊔ C.aux_decl_164 j (S' j) := fun j =>
    C.aux_eq_lem_4612 ((C.aux_le_lem_6253 _ _).trans le_sup_left) (sup_le (C.aux_le_lem_1368 _ _) (C.aux_le_lem_1368 _ _))
  refine le_antisymm (sup_le (C.aux_le_lem_4370 fun j => (e j).symm ▸ le_sup_left)
    (C.aux_le_lem_4370 fun j => (e j).symm ▸ le_sup_right)) (C.aux_le_lem_3542 fun x hx => ?_)
  simp only [aux_iff_lem_15, e, aux_iff_lem_4] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.aux_lem_17258 y fun j => C.aux_le_lem_1368 j _ (hy j)
  refine aux_iff_lem_4.2 ⟨C.aux_sym_205 ι y', C.aux_iff_lem_15.2 fun j => hy' j ▸ hy j, C.aux_sym_205 ι (x - y'), C.aux_iff_lem_15.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem eq_of_matrix_lem_272 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.aux_decl_89 S).map t = C.aux_decl_89 fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.aux_decl_164 j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [aux_decl_164, inf_eq_left.2 ((aux_lem_91 t inf_le_right).trans (le_of_matrix_lem_94 t _))]
  refine le_antisymm (iff_of_matrix_lem_7.2 (C.aux_le_lem_3542 fun x hx => ?_)) (C.aux_le_lem_3542 fun x hx => ?_)
  · rw [iff_of_matrix_lem, ← eq_of_matrix_lem_373, aux_iff_lem_15]
    intro j
    have : (C.aux_decl_164 j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [aux_decl_164, AuxStruct26.Sub.of_matrix_lem_4]
      exact sup_le_sup_left (le_of_matrix_lem_94 t _) _
    rw [eq_of_matrix_lem_121, e]
    exact this ⟨_, C.aux_iff_lem_15.1 hx j, rfl⟩
  · simp only [aux_iff_lem_15, e, aux_iff_lem_4, aux_sym_206] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.aux_lem_17258 w fun j => (hw j).2
    refine ⟨C.aux_sym_205 ι w', C.aux_iff_lem_15.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.aux_decl_164 j (S j)) (hw j), ?_⟩
    rw [← eq_of_matrix_lem_373, eq_comm, aux_iff_lem_71]
    intro j
    rw [eq_of_matrix_lem_121, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem eq_of_matrix_lem_584 (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.aux_decl_89 S).aux_sym_254 t = C.aux_decl_89 fun j => (C.aux_decl_164 j (S j)).aux_sym_254 t := C.aux_eq_lem_6442 fun x => by
  rw [iff_of_matrix_lem, ← eq_of_matrix_lem_373, aux_iff_lem_15, aux_iff_lem_15]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.aux_decl_164 j (S j)).aux_sym_254 t := iff_of_matrix_lem_7.1 ((le_of_matrix_lem_94 t _).trans (C.aux_le_lem_6253 j _))
  have e : C.aux_decl_164 j ((C.aux_decl_164 j (S j)).aux_sym_254 t) = (C.aux_decl_164 j (S j)).aux_sym_254 t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.aux_le_lem_3921 j))
  rw [eq_of_matrix_lem_121, e]
  exact ⟨fun h => ⟨h, C.aux_mem_lem_776 x j⟩, fun h => h.1⟩

theorem aux_eq_lem_16573 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.aux_decl_164 j (S.aux_sym_6126 T) = (C.aux_decl_164 j S).aux_sym_6126 (C.aux_decl_164 j T) := by
  simp only [aux_decl_164, up, low, aux_eq_lem_568, aux_eq_lem_6102, aux_eq_lem_4716]

def auxDef_2984 : AuxStruct334 M C.aux_sym_8744 where
  aux_sym_8744 ι _ := C.auxDef_13070 ι
  aux_sym_6370 ι _ := (C.aux_iff_lem_1051 ι).choose_spec.1
  aux_sym_6579 ι _ := (C.aux_iff_lem_1051 ι).choose_spec.2.1
  map_le t A := by
    rw [aux_eq_lem_15185, aux_eq_lem_15185, eq_of_matrix_lem_272]
    exact C.aux_le_lem_4370 fun j => C.aux_le_lem_9417 j (aux_lem_91 t inf_le_left)
  le_comap t B := by
    rw [aux_eq_lem_15185, aux_eq_lem_15185, eq_of_matrix_lem_584]
    refine C.aux_le_lem_4370 fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (iff_of_matrix_lem_7.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((aux_lem_91 t inf_le_left).trans (le_of_matrix_lem_3 t B))
      ((aux_lem_91 t inf_le_right).trans (le_of_matrix_lem_94 t _)))
  aux_sym_8088 A B := C.aux_eq_lem_6442 fun x => by
    rw [aux_eq_lem_15185, aux_eq_lem_15185, aux_eq_lem_15185, aux_iff_lem_1132, aux_iff_lem_15]
    simp only [aux_eq_lem_16573, aux_iff_lem_1132, forall_and]
    exact and_congr (C.aux_iff_lem_15 (x := fun i => x (.inl i))).symm (C.aux_iff_lem_15 (x := fun i => x (.inr i))).symm

theorem aux_eq_lem_10404 (S : M.Sub ι) : aux_sym_6360 (M := C.aux_sym_8744) (C.auxDef_13070 ι S) = aux_sym_6360 S := (C.aux_iff_lem_1051 ι).choose_spec.1 S
theorem aux_eq_lem_10525 : C.auxDef_13070 ι ⊤ = ⊤ := (C.aux_iff_lem_1051 ι).choose_spec.2.1
theorem aux_eq_lem_14544 : C.auxDef_13070 ι ⊥ = ⊥ := by rw [aux_eq_lem_15185]; exact C.aux_eq_lem_1344 fun _ => bot_le
theorem aux_eq_lem_7380 : C.aux_sym_8744.aux_sym_127 = M.aux_sym_127 := by rw [aux_sym_127, ← aux_eq_lem_10525, aux_eq_lem_10404, aux_sym_127]

end AuxNs3039
end aux_sym_3844
end aux_sym_4249
