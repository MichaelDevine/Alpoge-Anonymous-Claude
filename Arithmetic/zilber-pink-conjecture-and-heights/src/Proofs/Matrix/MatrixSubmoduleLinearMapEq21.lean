module
public import Proofs.Measure.MeasureMatrixTendsto10
public import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sum_eq_lem_467 {J : Type} [Fintype J] (X : J → M.Sub ι) :
    aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_151 X) = ∑ j, aux_sym_6360 (X j) := sum_eq_lem_443 X

theorem aux_eq_lem_11948 (e : κ ≃ ι) (X : M.Sub κ) : aux_sym_6360 (M := M) (X.aux_sym_254 (aux_sym_10991 R e)) = aux_sym_6360 X := by
  have hm : (X.aux_sym_254 (aux_sym_10991 R e)).map (aux_sym_10991 R e) = X := AuxStruct26.Sub.ext fun y => by
    rw [aux_iff_lem_1537]
    have he : (y ∘ e.symm) ∘ e = y := funext fun k => congrArg y (e.symm_apply_apply k)
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ aux_iff_lem_777.1 hx, fun hy => ⟨_, aux_iff_lem_777.2
        (by rw [he]; exact hy), he⟩⟩
  have hk : (⊥ : M.Sub κ).aux_sym_254 (aux_sym_10991 R e) = ⊥ := AuxStruct26.Sub.ext fun x => by
    rw [aux_iff_lem_777, aux_eq_lem_65, aux_eq_lem_65, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by subst h; rfl⟩
  rw [eq_of_matrix_lem_354 (aux_sym_10991 R e) (X.aux_sym_254 (aux_sym_10991 R e)), hm, hk, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

namespace AuxNs3039
variable (C : M.AuxNs3039)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := AuxStruct26.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := AuxStruct26.Sub.pow ι (C.c j.succ)
theorem aux_le_lem_3921 (j : Fin C.n) : C.low ι j ≤ C.up ι j := aux_lem_22845 (C.anti j.castSucc_le_succ)

def aux_decl_164 (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem aux_le_lem_6253 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.aux_decl_164 j S := le_sup_right
theorem aux_le_lem_1368 (j : Fin C.n) (S : M.Sub ι) : C.aux_decl_164 j S ≤ C.up ι j := sup_le inf_le_right (C.aux_le_lem_3921 j)
theorem aux_le_lem_9417 (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.aux_decl_164 j S ≤ C.aux_decl_164 j S' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem aux_eq_lem_4612 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.aux_decl_164 j S = S := by rw [aux_decl_164, inf_eq_left.2 h', sup_eq_left.2 h]
theorem aux_eq_lem_1976 (j : Fin C.n) (S : M.Sub ι) : C.aux_decl_164 j (C.aux_decl_164 j S) = C.aux_decl_164 j S := C.aux_eq_lem_4612 (C.aux_le_lem_6253 j S) (C.aux_le_lem_1368 j S)
theorem aux_eq_lem_15817 {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.aux_decl_164 j S = C.up ι j := by rw [aux_decl_164, inf_eq_right.2 h, sup_eq_left.2 (C.aux_le_lem_3921 j)]
theorem aux_eq_lem_5681 {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.aux_decl_164 j S = C.low ι j := by rw [aux_decl_164, sup_eq_right.2 (inf_le_left.trans h)]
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
theorem aux_surjective_lem_46 : Function.Surjective (C.aux_sym_205 ι) := fun y => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
  exact ⟨x, funext hx⟩
theorem aux_mem_lem_776 (x : ι → C.aux_decl_350) (j : Fin C.n) : C.aux_sym_7739 ι j x ∈ (C.up ι j).1 := aux_lem_614.2 fun i => aux_sym_46.1 (x i).2 j
theorem aux_lem_17258 (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.aux_sym_7739 ι j x = y j := ⟨fun i => ⟨fun p => y p.2 i, aux_sym_46.2 fun j => aux_lem_614.1 (hy j) i⟩, fun _ => rfl⟩
theorem aux_iff_lem_71 (x x' : ι → C.aux_decl_350) :
    C.aux_sym_205 ι x = C.aux_sym_205 ι x' ↔ ∀ j, C.aux_sym_7739 ι j x - C.aux_sym_7739 ι j x' ∈ (C.low ι j).1 := by
  constructor
  · intro h j
    refine aux_lem_614.2 fun i => ?_
    have e : Submodule.Quotient.mk (p := (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.succ).1.comap
        (Submodule.subtype _))
      (x i) = Submodule.Quotient.mk (x' i) := congrFun h i
    have e' := (Submodule.Quotient.eq _).1 e
    exact aux_sym_46.1 e' j
  · intro h
    funext i
    exact (Submodule.Quotient.eq _).2 (aux_sym_46.2 fun j => aux_lem_614.1 (h j) i)
omit [Fintype κ] in
theorem eq_of_matrix_lem_373 (t : Matrix κ ι R) (x : ι → C.aux_decl_350) : C.aux_sym_205 κ (aux_sym_47 C.aux_decl_350 t x) = aux_sym_47 C.aux_sym_8744.W t (C.aux_sym_205 ι x) := by
  funext k
  change Submodule.Quotient.mk (aux_sym_47 C.aux_decl_350 t x k) = ∑ i, t k i • Submodule.Quotient.mk (x i)
  rw [aux_sym_9294, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]
omit [Fintype κ] in
theorem eq_of_matrix_lem_121 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.aux_decl_350) :
    C.aux_sym_7739 κ j (aux_sym_47 C.aux_decl_350 t x) = aux_sym_47 M.W t (C.aux_sym_7739 ι j x) := by
  funext k; simp [aux_sym_7739, aux_sym_9294, Finset.sum_apply]

def submoduleComapIInfDef (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.aux_sym_8744.W) :=
  (⨅ j, (C.aux_decl_164 j (S j)).1.comap (C.aux_sym_7739 ι j)).map (C.aux_sym_205 ι)
theorem aux_iff_lem_384 (S : Fin C.n → M.Sub ι) (x : ι → C.aux_decl_350) :
    C.aux_sym_205 ι x ∈ C.submoduleComapIInfDef S ↔ ∀ j, C.aux_sym_7739 ι j x ∈ (C.aux_decl_164 j (S j)).1 := by
  refine ⟨fun ⟨y, hy, e⟩ j => ?_, fun h => ⟨x, (Submodule.mem_iInf _).2 fun j =>
      Submodule.mem_comap.2 (h j), rfl⟩⟩
  have hy := Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hy j)
  have := (C.aux_decl_164 j (S j)).1.sub_mem hy (C.aux_le_lem_6253 j (S j) ((C.aux_iff_lem_71 y x).1 e j))
  simpa only [sub_sub_cancel] using this
def aux_sym_204 (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem aux_lem_24841 (S : Fin C.n → M.Sub ι) : AuxStruct26.submoduleComapDef_6 _ _ (C.submoduleComapIInfDef S) =
    ((AuxStruct26.Sub.aux_decl_151 fun j => C.aux_decl_164 j (S j)).aux_sym_254 (aux_sym_10991 R (C.aux_sym_204 ι))).1 := by
  ext x
  rw [aux_iff_lem_777, aux_sym_46]
  constructor
  · rintro ⟨h, hx⟩ j
    exact (C.aux_iff_lem_384 S fun i => ⟨_, h i⟩).1 hx j
  · intro h
    have hu : ∀ i, (fun k => x (i, k)) ∈ (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      aux_sym_46.2 fun j => aux_lem_614.1 (C.aux_le_lem_1368 j (S j) (h j)) i
    exact ⟨hu, (C.aux_iff_lem_384 S fun i => ⟨_, hu i⟩).2 h⟩
theorem aux_mem_lem_159 (S : Fin C.n → M.Sub ι) : C.submoduleComapIInfDef S ∈ C.aux_sym_8744.D ι := by
  have := ((AuxStruct26.Sub.aux_decl_151 fun j => C.aux_decl_164 j (S j)).aux_sym_254 (aux_sym_10991 R (C.aux_sym_204 ι))).2
  rw [← C.aux_lem_24841] at this
  exact this
def aux_decl_89 (S : Fin C.n → M.Sub ι) : C.aux_sym_8744.Sub ι := ⟨C.submoduleComapIInfDef S, C.aux_mem_lem_159 S⟩
theorem aux_iff_lem_15 {S : Fin C.n → M.Sub ι} {x : ι → C.aux_decl_350} :
    C.aux_sym_205 ι x ∈ (C.aux_decl_89 S).1 ↔ ∀ j, C.aux_sym_7739 ι j x ∈ (C.aux_decl_164 j (S j)).1 := C.aux_iff_lem_384 S x
theorem aux_le_lem_3542 {A B : C.aux_sym_8744.Sub ι} (h : ∀ x, C.aux_sym_205 ι x ∈ A.1 → C.aux_sym_205 ι x ∈ B.1) : A ≤ B := fun y hy => by
  obtain ⟨x, rfl⟩ := C.aux_surjective_lem_46 y
  exact h x hy
theorem aux_eq_lem_6442 {A B : C.aux_sym_8744.Sub ι} (h : ∀ x, C.aux_sym_205 ι x ∈ A.1 ↔ C.aux_sym_205 ι x ∈ B.1) : A = B := le_antisymm (C.aux_le_lem_3542 fun x => (h x).1) (C.aux_le_lem_3542 fun x => (h x).2)

theorem aux_le_lem_4370 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.aux_decl_164 j (S j) ≤ C.aux_decl_164 j (S' j)) :
    C.aux_decl_89 S ≤ C.aux_decl_89 S' := C.aux_le_lem_3542 fun _ hx => C.aux_iff_lem_15.2 fun j => h j (C.aux_iff_lem_15.1 hx j)
theorem aux_eq_lem_14095 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.aux_decl_164 j (S j) = C.aux_decl_164 j (S' j)) :
    C.aux_decl_89 S = C.aux_decl_89 S' := le_antisymm (C.aux_le_lem_4370 fun j => (h j).le) (C.aux_le_lem_4370 fun j => (h j).ge)
theorem aux_eq_lem_8813 (S : Fin C.n → M.Sub ι) : C.aux_decl_89 (fun j => C.aux_decl_164 j (S j)) = C.aux_decl_89 S := C.aux_eq_lem_14095 fun j => C.aux_eq_lem_1976 j (S j)
theorem aux_eq_lem_11358 {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.aux_decl_89 S = ⊤ := top_le_iff.1 <| C.aux_le_lem_3542 fun x _ => C.aux_iff_lem_15.2 fun j => by
  rw [C.aux_eq_lem_15817 (h j)]; exact C.aux_mem_lem_776 x j
theorem aux_eq_lem_1344 {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.aux_decl_89 S = ⊥ := le_bot_iff.1 <| C.aux_le_lem_3542 fun x hx => by
  have e := (C.aux_iff_lem_71 x 0).2 fun j => by
    rw [map_zero, sub_zero, ← C.aux_eq_lem_5681 (h j)]; exact C.aux_iff_lem_15.1 hx j
  show C.aux_sym_205 ι x ∈ (⊥ : Submodule R _)
  rw [e, map_zero]; exact zero_mem _

private theorem aux_eq_lem_5875 (S : Fin C.n → M.Sub ι) :
    AuxStruct328.lift (C.aux_decl_89 S) = (AuxStruct26.Sub.aux_decl_151 fun j => C.aux_decl_164 j (S j)).aux_sym_254 (aux_sym_10991 R (C.aux_sym_204 ι)) :=
  Subtype.ext (C.aux_lem_24841 S)
private theorem sum_eq_lem_798 (S : Fin C.n → M.Sub ι) :
    aux_sym_6360 (M := M) (AuxStruct328.lift (C.aux_decl_89 S)) = ∑ j, aux_sym_6360 (C.aux_decl_164 j (S j)) := by
  rw [C.aux_eq_lem_5875, aux_eq_lem_11948, sum_eq_lem_467]

theorem aux_eq_lem_15185 (S : M.Sub ι) : C.auxDef_13070 ι S = C.aux_decl_89 fun _ => S := by
  refine AuxStruct328.aux_injective_lem_7 ((AuxStruct26.Sub.ext fun x => ?_).trans (C.aux_eq_lem_5875 _).symm)
  rw [C.aux_iff_lem_1035, aux_iff_lem_777, aux_sym_46]
  exact Iff.rfl

theorem sum_eq_lem_644 (S : Fin C.n → M.Sub ι) :
    aux_sym_6360 (M := C.aux_sym_8744) (C.aux_decl_89 S) = ∑ j, (aux_sym_6360 (C.aux_decl_164 j (S j)) - aux_sym_6360 (C.low ι j)) := by
  have hl : ∀ j, C.aux_decl_164 j ⊥ = C.low ι j := fun j => C.aux_eq_lem_5681 bot_le
  have h0 : aux_sym_6360 (M := M) (AuxStruct328.lift (⊥ : C.aux_sym_8744.Sub ι)) = ∑ j, aux_sym_6360 (C.low ι j) := by
    rw [← C.aux_eq_lem_1344 (S := fun _ => ⊥) fun _ => bot_le, C.sum_eq_lem_798]; simp only [hl]
  have h1 : aux_sym_6360 (M := C.aux_sym_8744) (C.aux_decl_89 S) = (M.rel (AuxStruct328.lift (C.aux_decl_89 S)) (AuxStruct328.lift (⊥ : C.aux_sym_8744.Sub
      ι))).toReal := by
    exact (AuxStruct328.aux_eq_lem_4686 (C.aux_decl_89 S)).trans
      (congrArg (fun X => (M.rel (AuxStruct328.lift (C.aux_decl_89 S)) X).toReal) AuxStruct328.aux_eq_lem_192.symm)
  have e : aux_sym_6360 (M := M) (AuxStruct328.lift (C.aux_decl_89 S)) =
      (M.rel (AuxStruct328.lift (C.aux_decl_89 S)) (AuxStruct328.lift (⊥ : C.aux_sym_8744.Sub ι))).toReal + aux_sym_6360 (M := M) (AuxStruct328.lift (⊥
          : C.aux_sym_8744.Sub ι)) := by
    rw [aux_sym_6360, aux_sym_6360, M.rel_add bot_le (AuxStruct328.aux_lem_239.2 (bot_le : ⊥ ≤ C.aux_decl_89 S)),
      ENNReal.toReal_add (aux_ne_lem_71 _ _) (aux_ne_lem_71 _ _)]
  rw [Finset.sum_sub_distrib, ← C.sum_eq_lem_798]; linarith

theorem aux_eq_lem_147 (S S' : Fin C.n → M.Sub ι) :
    C.aux_decl_89 S ⊓ C.aux_decl_89 S' = C.aux_decl_89 fun j => C.aux_decl_164 j (S j) ⊓ C.aux_decl_164 j (S' j) := C.aux_eq_lem_6442 fun x => by
  rw [aux_eq_lem_33, Submodule.mem_inf, C.aux_iff_lem_15, C.aux_iff_lem_15, C.aux_iff_lem_15, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [C.aux_eq_lem_4612 (le_inf (C.aux_le_lem_6253 j _) (C.aux_le_lem_6253 j _)) (inf_le_left.trans
      (C.aux_le_lem_1368 j _)),
    aux_eq_lem_33, Submodule.mem_inf]

theorem aux_eq_lem_99 (S S' : Fin C.n → M.Sub ι) :
    C.aux_decl_89 S ⊔ C.aux_decl_89 S' = C.aux_decl_89 fun j => C.aux_decl_164 j (S j) ⊔ C.aux_decl_164 j (S' j) := by
  have hc : ∀ j, C.aux_decl_164 j (C.aux_decl_164 j (S j) ⊔ C.aux_decl_164 j (S' j)) = C.aux_decl_164 j (S j) ⊔ C.aux_decl_164 j (S'
      j) := fun j =>
    C.aux_eq_lem_4612 (le_sup_of_le_left (C.aux_le_lem_6253 j _)) (sup_le (C.aux_le_lem_1368 j _)
        (C.aux_le_lem_1368 j _))
  refine le_antisymm (sup_le (C.aux_le_lem_4370 fun j => ?_) (C.aux_le_lem_4370 fun j => ?_)) (C.aux_le_lem_3542
      fun x hx => ?_)
  · rw [hc]; exact le_sup_left
  · rw [hc]; exact le_sup_right
  have hx' : ∀ j, C.aux_sym_7739 ι j x ∈ (C.aux_decl_164 j (S j)).1 ⊔ (C.aux_decl_164 j (S' j)).1 := fun j => by
    rw [← aux_eq_lem_241, ← hc]; exact C.aux_iff_lem_15.1 hx j
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (hx' j)
  obtain ⟨y, hy⟩ := C.aux_lem_17258 a fun j => C.aux_le_lem_1368 j _ (ha j)
  obtain ⟨z, hz⟩ := C.aux_lem_17258 b fun j => C.aux_le_lem_1368 j _ (hb j)
  have : C.aux_sym_205 ι x = C.aux_sym_205 ι (y + z) := (C.aux_iff_lem_71 _ _).2 fun j => by
    rw [map_add, hy, hz, e, sub_self]; exact zero_mem _
  rw [this, map_add, aux_eq_lem_241]
  exact Submodule.add_mem_sup (C.aux_iff_lem_15.2 fun j => by rw [hy]; exact ha j)
    (C.aux_iff_lem_15.2 fun j => by rw [hz]; exact hb j)

theorem eq_of_matrix_lem_272 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.aux_decl_89 S).map t = C.aux_decl_89 fun j => (S j ⊓ C.up ι j).map t := by
  have hc : ∀ j, C.aux_decl_164 j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι
      j).map t ⊔ C.low κ j := fun j => by
    rw [aux_decl_164, inf_eq_left.2 ((aux_lem_91 t inf_le_right).trans (le_of_matrix_lem_94 t _))]
  refine C.aux_eq_lem_6442 fun y => ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨x, rfl⟩ := C.aux_surjective_lem_46 z
    rw [← C.eq_of_matrix_lem_373, C.aux_iff_lem_71] at e
    refine C.aux_iff_lem_15.2 fun j => ?_
    rw [hc]
    have le : (C.aux_decl_164 j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [aux_decl_164, AuxStruct26.Sub.of_matrix_lem_4]; exact sup_le_sup_left (le_of_matrix_lem_94 t _) _
    have h1 : C.aux_sym_7739 κ j (aux_sym_47 C.aux_decl_350 t x) ∈ ((S j ⊓ C.up ι j).map t ⊔ C.low κ j).1 := by
      rw [C.eq_of_matrix_lem_121]; exact le ⟨_, C.aux_iff_lem_15.1 hz j, rfl⟩
    have := Submodule.sub_mem _ h1 ((le_sup_right : C.low κ j ≤ _) (e j))
    simpa only [sub_sub_cancel] using this
  · have hy' : ∀ j, C.aux_sym_7739 κ j y ∈ ((S j ⊓ C.up ι j).map t).1 ⊔ (C.low κ j).1 := fun j => by
      rw [← aux_eq_lem_241, ← hc]; exact C.aux_iff_lem_15.1 hy j
    choose a ha b hb e using fun j => Submodule.mem_sup.1 (hy' j)
    choose w hw aux_sym_8790 using fun j => Submodule.mem_map.1 (ha j)
    obtain ⟨x, hx⟩ := C.aux_lem_17258 w fun j => (inf_le_right : S j ⊓ C.up ι j ≤ _) (hw j)
    refine ⟨C.aux_sym_205 ι x, C.aux_iff_lem_15.2 fun j => ?_, ?_⟩
    · rw [hx]; exact (le_sup_left : S j ⊓ C.up ι j ≤ C.aux_decl_164 j (S j)) (hw j)
    · rw [← C.eq_of_matrix_lem_373, C.aux_iff_lem_71]; intro j
      rw [C.eq_of_matrix_lem_121, hx, aux_sym_8790, ← e, sub_add_cancel_left]; exact neg_mem (hb j)

theorem eq_of_matrix_lem_584 (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.aux_decl_89 S).aux_sym_254 t = C.aux_decl_89 fun j => (C.aux_decl_164 j (S j)).aux_sym_254 t := by
  have hc : ∀ j, C.aux_decl_164 j ((C.aux_decl_164 j (S j)).aux_sym_254 t) = (C.aux_decl_164 j (S
      j)).aux_sym_254 t ⊓ C.up ι j := fun j =>
    sup_eq_left.2 (le_inf (iff_of_matrix_lem_7.1 ((le_of_matrix_lem_94 t _).trans (C.aux_le_lem_6253 j _))) (C.aux_le_lem_3921
        j))
  refine C.aux_eq_lem_6442 fun x => ?_
  rw [iff_of_matrix_lem, ← C.eq_of_matrix_lem_373, C.aux_iff_lem_15, C.aux_iff_lem_15]
  refine forall_congr' fun j => ?_
  rw [hc, aux_eq_lem_33, Submodule.mem_inf, C.eq_of_matrix_lem_121]
  exact ⟨fun h => ⟨h, C.aux_mem_lem_776 x j⟩, fun h => h.1⟩

theorem aux_eq_lem_16573 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.aux_decl_164 j (S.aux_sym_6126 T) = (C.aux_decl_164 j S).aux_sym_6126 (C.aux_decl_164 j T) := by
  simp only [aux_decl_164, up, low, AuxStruct26.Sub.aux_eq_lem_568, AuxStruct26.Sub.aux_eq_lem_6102, AuxStruct26.Sub.aux_eq_lem_4716]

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
    exact and_congr (C.aux_iff_lem_15 (x := fun i => x (.inl i))).symm (C.aux_iff_lem_15 (x := fun i => x
        (.inr i))).symm

theorem aux_eq_lem_10404 (S : M.Sub ι) : aux_sym_6360 (M := C.aux_sym_8744) (C.auxDef_13070 ι S) = aux_sym_6360 S := (C.aux_iff_lem_1051 ι).choose_spec.1 S
theorem aux_eq_lem_10525 : C.auxDef_13070 ι ⊤ = ⊤ := (C.aux_iff_lem_1051 ι).choose_spec.2.1
theorem aux_eq_lem_14544 : C.auxDef_13070 ι ⊥ = ⊥ := by rw [aux_eq_lem_15185]; exact C.aux_eq_lem_1344 fun _ => bot_le
theorem aux_eq_lem_7380 : C.aux_sym_8744.aux_sym_127 = M.aux_sym_127 := by
  show aux_sym_6360 (⊤ : C.aux_sym_8744.Sub Unit) = aux_sym_6360 (⊤ : M.Sub Unit)
  rw [← C.aux_eq_lem_10525, C.aux_eq_lem_10404]

end AuxNs3039
end aux_sym_3844
end aux_sym_4249
