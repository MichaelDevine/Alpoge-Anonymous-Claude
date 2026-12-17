module
public import Proofs.Measure.MeasurePolyMatrixDefs9
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.General.AuxModule21
public import Proofs.Measure.MeasureMatrixSubmoduleLe3

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033
variable {K : Type} [Field K] {M N P : aux_sym_3844.{0} K}

theorem aux_eq_lem_13057 (A : M.Sub Unit) : (aux_sym_3244 fun _ : Unit => A) = A := by
  refine (iInf_unique _).trans (AuxStruct26.Sub.ext fun x => AuxStruct26.Sub.iff_of_matrix_lem.trans (Iff.of_eq ?_))
  exact congrArg (· ∈ A.1) (funext fun _ => (aux_sym_9294 _ _ _).trans (by simp))

theorem eq_of_matrix_linear_map_lem_20 {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    aux_sym_47 W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ aux_sym_47 W t :=
  LinearMap.ext fun x => funext fun k => by simp [aux_sym_9294, map_sum]

def AuxNs368.submoduleLinearMapEnnrealDef (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    AuxNs368 M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  aux_sym_1511 A B := Subtype.ext <| by
    change Submodule.map _ (A ⊔ B).1 = (_ ⊔ _ : N.Sub _).1
    rw [AuxStruct26.Sub.aux_eq_lem_241, AuxStruct26.Sub.aux_eq_lem_241, Submodule.map_sup]
    rfl
  aux_sym_2216 t A := Subtype.ext <| by
    refine (Submodule.map_comp _ _ _).symm.trans ?_
    rw [← eq_of_matrix_linear_map_lem_20, Submodule.map_comp]
    rfl
  aux_sym_10973 {ι} _ A B h := by
    rw [← aux_sym_3844.aux_eq_lem_7888 h, ← aux_sym_3844.aux_eq_lem_7888 (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (rel ι A B h)
  aux_sym_7875 ι _ := Subtype.ext <| by
    change Submodule.map _ (⊥ : M.Sub ι).1 = (⊥ : N.Sub ι).1
    rw [AuxStruct26.Sub.aux_eq_lem_65, AuxStruct26.Sub.aux_eq_lem_65, Submodule.map_bot]

section AuxNs4330
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem aux_sym_3130 {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    AuxStruct26.submoduleComapDef_6 A B S ≤ AuxStruct26.submoduleComapDef_6 A B T ↔ S ≤ T := by
  refine ⟨fun h s hs => ?_, fun h _ ⟨hA, hS⟩ => ⟨hA, h hS⟩⟩
  choose v aux_sym_6589 using fun i => Submodule.Quotient.mk_surjective _ (s i)
  obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext aux_sym_6589
  exact (h (x := fun p => (v p.1).1 p.2) ⟨fun i => (v i).2, hs⟩).2

theorem aux_iff_lem_656 {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ AuxStruct26.submoduleComapDef_6 A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  refine ⟨fun ⟨_, h0⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun ((Submodule.mem_bot K).1 h0) i),
    fun hB => ⟨fun i => AuxStruct26.Sub.aux_iff_lem_16.1 h (hB i), (Submodule.mem_bot K).2 (funext fun i => ?_)⟩⟩
  exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).2 (hB i)

open Classical in
def matrixDef_116 (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem eq_of_matrix_lem_612 {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => aux_sym_47 M.W (matrixDef_116 ι t) x (i, k)) = aux_sym_47 M.W t fun k => x (i, k) := by
  funext k
  simp only [aux_sym_9294, matrixDef_116, Fintype.sum_prod_type, ite_smul, zero_smul]
  exact (Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans (by simp)

private def matrixSubmoduleLinearMapDef_2 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    (M.toAuxStruct328.aux_sym_273 A B hBA (aux_sym_3844.aux_ne_lem_71 _ _)).W →ₗ[K] (M.toAuxStruct328.aux_sym_273 P Q hQP (aux_sym_3844.aux_ne_lem_71 _ _)).W :=
  Submodule.mapQ _ _ ((aux_sym_47 M.W t).restrict fun _ hx => AuxStruct26.Sub.aux_iff_lem_16.1 hA (AuxStruct26.Sub.aux_sym_206.2 ⟨_, hx, rfl⟩))
    fun _ hx => AuxStruct26.Sub.aux_iff_lem_16.1 hB (AuxStruct26.Sub.aux_sym_206.2 ⟨_, hx, rfl⟩)

theorem iff_of_matrix_lem_13 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : AuxNs368 (M.toAuxStruct328.aux_sym_273 A B hBA (aux_sym_3844.aux_ne_lem_71 _ _)) (M.toAuxStruct328.aux_sym_273 P Q hQP (aux_sym_3844.aux_ne_lem_71 _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ AuxStruct26.submoduleComapDef_6 P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ AuxStruct26.submoduleComapDef_6 A B T.1, ((fun k => x ((), k)) - aux_sym_47 M.W t fun k => y ((), k)) ∈ Q.1 := by
  set F := matrixSubmoduleLinearMapDef_2 hBA hQP t hA hB
  have key : ∀ (ι : Type) (S : Submodule K (ι → _)) (x : ι × κ' → M.W), x ∈ AuxStruct26.submoduleComapDef_6 P Q (S.map (F.compLeft ι)) ↔
      ∃ y ∈ AuxStruct26.submoduleComapDef_6 A B S, ∀ i, ((fun k => x (i, k)) - aux_sym_47 M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ?_⟩
    · choose v aux_sym_6589 using fun i => Submodule.Quotient.mk_surjective _ (s i)
      obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext aux_sym_6589
      exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩,
        fun i => (Submodule.Quotient.eq (Q.1.comap P.1.subtype)).1 (congrFun he i).symm⟩
    · have hx : ∀ i, (fun k => x (i, k)) ∈ P.1 := fun i => by
        simpa using P.1.add_mem (AuxStruct26.Sub.aux_iff_lem_16.1 hQP (hxy i)) (AuxStruct26.Sub.aux_iff_lem_16.1 hA (AuxStruct26.Sub.aux_sym_206.2 ⟨_, hy i, rfl⟩))
      exact ⟨hx, _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap P.1.subtype)).2 (hxy i)).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (M.toAuxStruct328.aux_sym_273 A B hBA (aux_sym_3844.aux_ne_lem_71 _ _)).Sub ι),
      AuxStruct26.submoduleComapDef_6 P Q (S.1.map (F.compLeft ι)) = ((AuxStruct328.lift S).map (matrixDef_116 ι t) ⊔ Q.aux_sym_6674 ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - aux_sym_47 M.W (matrixDef_116 ι t) y) (i, k)) = (fun k => x (i, k)) - aux_sym_47 M.W t fun k => y (i, k) :=
      fun y i => by rw [← eq_of_matrix_lem_612]; rfl
    rw [key, AuxStruct26.Sub.aux_eq_lem_241, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, AuxStruct26.Sub.aux_sym_206.2 ⟨y, hy, rfl⟩, _, AuxStruct26.Sub.aux_iff_lem_1206.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, hz, q, hq, hx⟩ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hz
    exact ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' hx ▸ AuxStruct26.Sub.aux_iff_lem_1206.1 hq i)⟩
  refine ⟨AuxNs368.submoduleLinearMapEnnrealDef F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ => ?_,
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
  rw [AuxStruct328.aux_eq_lem_7250]
  calc _ = M.rel ((AuxStruct328.lift S).map (matrixDef_116 ι t) ⊔ Q.aux_sym_6674 ι) ((AuxStruct328.lift T).map (matrixDef_116 ι t) ⊔ Q.aux_sym_6674 ι) :=
        congrArg₂ _ (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))
    _ ≤ _ := (M.aux_le_lem_7067 _ _ _).trans (M.aux_le_lem_1306 _ _ _)
end AuxNs4330

end aux_sym_4249.aux_sym_10033
