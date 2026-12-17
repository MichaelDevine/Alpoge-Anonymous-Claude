module

public import Proofs.Measure.MeasurePolyMatrixDefs4
public import Proofs.Matrix.MatrixLinearMapRingHom11
public import Proofs.General.AuxModule21
public import Proofs.Measure.MeasureMatrixSubmoduleLe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033
variable {K : Type} [Field K] {M N P : aux_sym_3844.{0} K}

theorem aux_eq_lem_13057 (A : M.Sub Unit) : (aux_sym_3244 fun _ : Unit => A) = A :=
  AuxStruct26.Sub.ext fun x => (aux_iff_lem_857 _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem eq_of_matrix_linear_map_lem_20 {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    aux_sym_47 W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ aux_sym_47 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [aux_sym_9294, map_sum]

def AuxNs368.submoduleLinearMapEnnrealDef (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    AuxNs368 M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  aux_sym_1511 A B := Subtype.ext (Submodule.map_sup _ _ _)
  aux_sym_2216 t A := Subtype.ext <| by
    change (A.1.map _).map _ = (A.1.map _).map _
    rw [← Submodule.map_comp, ← Submodule.map_comp, eq_of_matrix_linear_map_lem_20]
  aux_sym_10973 {ι} _ A B h := by
    rw [← aux_sym_3844.aux_eq_lem_7888 h, ← aux_sym_3844.aux_eq_lem_7888 (M := N) (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (rel ι A B h)
  aux_sym_7875 ι _ := Subtype.ext (Submodule.map_bot _)

section AuxNs4330
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem aux_sym_3130 {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    AuxStruct26.submoduleComapDef_6 A B S ≤ AuxStruct26.submoduleComapDef_6 A B T ↔ S ≤ T := by
  refine ⟨fun h q hq => ?_, fun h x ⟨hx, hS⟩ => ⟨hx, h hS⟩⟩
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
  obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
  exact (h (show (fun p : ι × κ => (y p.1).1 p.2) ∈ AuxStruct26.submoduleComapDef_6 A B S from ⟨fun i => (y i).2, hq⟩)).2

theorem aux_iff_lem_656 {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ AuxStruct26.submoduleComapDef_6 A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  constructor
  · rintro ⟨hx, h0⟩ i
    exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun (show _ = 0 from h0) i)
  · exact fun hx => ⟨fun i => h (hx i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (hx i)⟩

open Classical in
def matrixDef_116 (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem eq_of_matrix_lem_612 {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => aux_sym_47 M.W (matrixDef_116 ι t) x (i, k)) = aux_sym_47 M.W t fun k => x (i, k) := by
  funext k
  rw [aux_sym_9294, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [matrixDef_116, hj]) (by simp)]
  simp [aux_sym_9294, matrixDef_116]

theorem iff_of_matrix_lem_13 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : AuxNs368 (M.toAuxStruct328.aux_sym_273 A B hBA (aux_sym_3844.aux_ne_lem_71 _ _)) (M.toAuxStruct328.aux_sym_273 P Q hQP (aux_sym_3844.aux_ne_lem_71 _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ AuxStruct26.submoduleComapDef_6 P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ AuxStruct26.submoduleComapDef_6 A B T.1, ((fun k => x ((), k)) - aux_sym_47 M.W t fun k => y ((), k)) ∈ Q.1 := by
  let g : A.1 →ₗ[K] P.1 := ((aux_sym_47 M.W t).domRestrict A.1).codRestrict P.1 fun a => hA ⟨a.1, a.2, rfl⟩
  let f : (A.1 ⧸ B.1.comap A.1.subtype) →ₗ[K] (P.1 ⧸ Q.1.comap P.1.subtype) :=
    Submodule.mapQ _ _ g fun a ha => hB ⟨a.1, ha, rfl⟩
  have key : ∀ (ι : Type) [Fintype ι] (T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)),
      AuxStruct26.submoduleComapDef_6 P Q (T.map (f.compLeft ι)) = (AuxStruct26.submoduleComapDef_6 A B T).map (aux_sym_47 M.W (matrixDef_116 ι t)) ⊔ AuxStruct26.submoduleComapDef_6 P Q ⊥ := by
    intro ι _ T
    refine le_antisymm ?_ (sup_le ?_ (aux_sym_3130.2 bot_le))
    · rintro x ⟨hx, q, hq, e⟩
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
      obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
      refine Submodule.mem_sup.2 ⟨_, ⟨fun p => (y p.1).1 p.2, ⟨fun i => (y i).2, hq⟩, rfl⟩,
        x - aux_sym_47 M.W (matrixDef_116 ι t) fun p => (y p.1).1 p.2, (aux_iff_lem_656 hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      have := (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = Submodule.Quotient.mk (g (y i)) from
        (congrFun e i).symm)
      have e' := eq_of_matrix_lem_612 t (fun p => (y p.1).1 p.2) i
      change ((fun k => x (i, k)) - fun k => aux_sym_47 M.W (matrixDef_116 ι t) (fun p => (y p.1).1 p.2) (i, k)) ∈ Q.1
      rw [e']
      exact this
    · rintro _ ⟨y, ⟨hy, hT⟩, rfl⟩
      refine ⟨fun i => eq_of_matrix_lem_612 t y i ▸ hA ⟨_, hy i, rfl⟩, _, hT, funext fun i => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (eq_of_matrix_lem_612 t y i).symm)
  have mem : ∀ (ι : Type) [Fintype ι] (T : (M.toAuxStruct328.aux_sym_273 A B hBA (aux_sym_3844.aux_ne_lem_71 _ _)).Sub ι),
      T.1.map (f.compLeft ι) ∈ (M.toAuxStruct328.aux_sym_273 P Q hQP (aux_sym_3844.aux_ne_lem_71 _ _)).D ι := fun ι _ T => by
    have := M.sup_mem (M.map_mem (matrixDef_116 ι t) T.2) ((AuxStruct26.aux_sym_273 P Q hQP).bot_mem ι)
    exact (congrArg (· ∈ M.D (ι × κ')) (key ι T.1)).mpr this
  refine ⟨AuxNs368.submoduleLinearMapEnnrealDef f mem fun ι _ T T' _ => ?_, fun T x => ?_⟩
  · let O : M.Sub (ι × κ') := ⟨AuxStruct26.submoduleComapDef_6 P Q ⊥, (AuxStruct26.aux_sym_273 P Q hQP).bot_mem ι⟩
    have := (M.aux_le_lem_7067 _ _ O).trans (M.aux_le_lem_1306 (matrixDef_116 ι t) ⟨AuxStruct26.submoduleComapDef_6 A B T.1, T.2⟩ ⟨AuxStruct26.submoduleComapDef_6 A B T'.1, T'.2⟩)
    refine le_of_eq_of_le ?_ this
    exact congrArg₂ M.rel (Subtype.ext (key ι T.1)) (Subtype.ext (key ι T'.1))
  · refine (iff_of_eq (congrArg (x ∈ ·) (key Unit T.1))).trans ⟨fun hx => ?_, fun ⟨y, hy, hx⟩ => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨y, hy, ?_⟩
      rw [← eq_of_matrix_lem_612]
      convert (aux_iff_lem_656 hQP).1 hc () using 1
      funext k
      simp
    · refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, x - aux_sym_47 M.W (matrixDef_116 Unit t) y,
        (aux_iff_lem_656 hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      rw [← eq_of_matrix_lem_612] at hx
      exact hx
end AuxNs4330

end aux_sym_4249.aux_sym_10033
