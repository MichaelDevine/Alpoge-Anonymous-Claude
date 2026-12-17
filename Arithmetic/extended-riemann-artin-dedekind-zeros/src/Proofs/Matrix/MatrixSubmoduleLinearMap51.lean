module
public import Proofs.Measure.MeasureMatrixTendstoLe8
public import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs1472
open AuxStruct26 AuxStruct26.Sub
universe u
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def aux_decl_255 (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev auxDef_235 : Type u := ∀ q, M.W ⧸ aux_decl_255 P q

def aux_decl_44 (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → auxDef_235 P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem aux_surjective_lem_19 : Function.Surjective (aux_decl_44 P ι) := fun x => by
  choose y hy using fun k q => Submodule.Quotient.mk_surjective (aux_decl_255 P q) (x k q)
  exact ⟨fun q k => y k q, funext₂ hy⟩

def auxDef_2034 (A : ℕ → M.Sub ι) : Submodule R (ι → auxDef_235 P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (aux_decl_44 P ι)

theorem aux_mem_lem_847 {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : aux_decl_44 P ι y ∈ auxDef_2034 P A :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun q _ => h q)

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem eq_of_matrix_lem_743 (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    aux_sym_47 (auxDef_235 P) t (aux_decl_44 P ι y) = aux_decl_44 P κ fun q => aux_sym_47 M.W t (y q) := by
  funext k q
  simp [aux_decl_44, aux_sym_9294, ← Submodule.mkQ_apply, map_sum]

theorem aux_iff_lem_1074 {y z : ℕ → ι → M.W} : aux_decl_44 P ι y = aux_decl_44 P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  refine ⟨fun h q => aux_lem_614.2 fun k => (Submodule.Quotient.eq (aux_decl_255 P q)).1 (congrFun (congrFun h k) q),
    fun h => funext₂ fun k q => (Submodule.Quotient.eq (aux_decl_255 P q)).2 (aux_lem_614.1 (h q) k)⟩

theorem aux_iff_lem_1157 {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    aux_decl_44 P ι y ∈ auxDef_2034 P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  refine ⟨fun ⟨x, hx, e⟩ q => ?_, fun h => ?_⟩
  · exact Submodule.mem_sup.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, y q - x q,
       (aux_iff_lem_1074 P).1 e.symm q, add_sub_cancel _ _⟩
  · choose a ha b hb e using fun q => Submodule.mem_sup.1 (h q)
    refine ⟨a, Submodule.mem_pi.2 fun q _ => ha q, ((aux_iff_lem_1074 P).2 fun q => ?_).symm⟩
    simpa only [← e q, add_sub_cancel_left] using hb q

theorem aux_iff_lem_1352 {A B : ℕ → M.Sub ι} : auxDef_2034 P A ≤ auxDef_2034 P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q a ha
    simpa using (aux_iff_lem_1157 P).1 (h (aux_mem_lem_847 P (y := Pi.single q a) fun q' => by
      by_cases e : q' = q <;> simp [e, ha])) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (aux_iff_lem_1157 P).2 fun q => h q (Submodule.mem_pi.1 hy q trivial)

theorem aux_eq_lem_10058 (A : ℕ → M.Sub ι) : auxDef_2034 P (fun q => A q ⊔ (P q).pow ι) = auxDef_2034 P A :=
  le_antisymm ((aux_iff_lem_1352 P).2 fun _ => le_rfl) ((aux_iff_lem_1352 P).2 fun _ => le_sup_left.trans le_sup_left)

theorem aux_eq_lem_2440 : auxDef_2034 P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by simp [auxDef_2034]

theorem aux_eq_lem_8505 (A B : ℕ → M.Sub ι) : auxDef_2034 P (fun q => A q ⊔ B q) = auxDef_2034 P A ⊔ auxDef_2034 P B := by
  refine le_antisymm ?_ (sup_le ((aux_iff_lem_1352 P).2 fun _ => le_sup_left.trans le_sup_left)
    ((aux_iff_lem_1352 P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => Submodule.mem_sup.1 (Submodule.mem_pi.1 hy q trivial)
  obtain rfl : a + b = y := funext e
  rw [map_add]
  exact Submodule.add_mem_sup (aux_mem_lem_847 P ha) (aux_mem_lem_847 P hb)

theorem eq_of_matrix_lem_192 (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    auxDef_2034 P (fun q => (A q).map t) = (auxDef_2034 P A).map (aux_sym_47 (auxDef_235 P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose x hx e using fun q => Sub.aux_sym_206.1 (Submodule.mem_pi.1 hy q trivial)
    rw [← funext e, ← eq_of_matrix_lem_743]
    exact Submodule.mem_map_of_mem (aux_mem_lem_847 P hx)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [eq_of_matrix_lem_743]
    exact aux_mem_lem_847 P fun q => Sub.aux_sym_206.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, rfl⟩

structure AuxNs3756 (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem AuxNs3756.aux_eq_lem_15290 (hA : AuxNs3756 P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
theorem AuxNs3756.aux_decl_208 (hA : AuxNs3756 P A) (hB : AuxNs3756 P B) : AuxNs3756 P fun q => A q ⊓ B q :=
  ⟨fun _ _ h => inf_le_inf (hA.anti h) (hB.anti h), fun q => le_inf (hA.ge q) (hB.ge q)⟩
theorem AuxNs3756.aux_sym_254 (t : Matrix κ ι R) (hC : AuxNs3756 P C) : AuxNs3756 P fun q => (C q).aux_sym_254 t :=
  ⟨fun _ _ h => Sub.aux_lem_427 t (hC.anti h), fun q => iff_of_matrix_lem_7.1 ((le_of_matrix_lem_94 t _).trans (hC.ge q))⟩
theorem aux_lem_17731 (hP : Antitone P) (hA : Antitone A) : AuxNs3756 P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (Sub.aux_lem_22845 (hP h)), fun _ => le_sup_right⟩

private theorem aux_iff_lem_1108 (hB : AuxNs3756 P B) : auxDef_2034 P A ≤ auxDef_2034 P B ↔ ∀ q, A q ≤ B q := by
  simp only [aux_iff_lem_1352, hB.aux_eq_lem_15290]

private theorem aux_iff_lem_1868 (hA : AuxNs3756 P A) {y : ℕ → ι → M.W} : aux_decl_44 P ι y ∈ auxDef_2034 P A ↔ ∀ q, y q ∈ (A q).1 := by
  simp only [aux_iff_lem_1157, hA.aux_eq_lem_15290]

theorem aux_eq_lem_3263 (hA : AuxNs3756 P A) (hB : AuxNs3756 P B) :
    auxDef_2034 P (fun q => A q ⊓ B q) = auxDef_2034 P A ⊓ auxDef_2034 P B := by
  refine le_antisymm (le_inf ((aux_iff_lem_1108 hA).2 fun _ => inf_le_left)
    ((aux_iff_lem_1108 hB).2 fun _ => inf_le_right)) ?_
  rintro x ⟨h₁, h₂⟩
  obtain ⟨y, rfl⟩ := aux_surjective_lem_19 P x
  exact aux_mem_lem_847 P fun q => Submodule.mem_inf.2 ⟨(aux_iff_lem_1868 hA).1 h₁ q, (aux_iff_lem_1868 hB).1 h₂ q⟩

theorem comap_eq_of_matrix_lem (t : Matrix κ ι R) (hC : AuxNs3756 P C) :
    auxDef_2034 P (fun q => (C q).aux_sym_254 t) = (auxDef_2034 P C).comap (aux_sym_47 (auxDef_235 P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_comap, eq_of_matrix_lem_743]
    exact aux_mem_lem_847 P fun q => Submodule.mem_pi.1 hy q trivial
  · intro x hx
    obtain ⟨y, rfl⟩ := aux_surjective_lem_19 P x
    rw [Submodule.mem_comap, eq_of_matrix_lem_743, aux_iff_lem_1868 hC] at hx
    exact aux_mem_lem_847 P hx

variable (P) in
def AuxNs111 (ι : Type) : Set (Submodule R (ι → auxDef_235 P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ auxDef_2034 P A = S}

theorem eq_of_submodule_lem_21 (hP : Antitone P) {S : Submodule R (ι → auxDef_235 P)} (h : S ∈ AuxNs111 P ι) :
    ∃ A, AuxNs3756 P A ∧ auxDef_2034 P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, aux_lem_17731 hP fun _ _ h => hA h, aux_eq_lem_10058 P A⟩

theorem aux_lem_21384 (hP : Antitone P) : MatrixSubmoduleComapStruct R (auxDef_235 P) (AuxNs111 P) where
  bot_mem ι _ := ⟨fun _ => ⊥, antitone_const, aux_eq_lem_2440 P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := eq_of_submodule_lem_21 hP hS
    obtain ⟨B, hB, rfl⟩ := eq_of_submodule_lem_21 hP hT
    exact ⟨_, fun _ _ h => (hA.aux_decl_208 hB).anti h, aux_eq_lem_3263 hA hB⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun _ _ h => sup_le_sup (hA h) (hB h), aux_eq_lem_8505 P A B⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => Sub.aux_lem_91 t (hA h), eq_of_matrix_lem_192 P t A⟩
  aux_sym_6550 t _ hS := by
    obtain ⟨C, hC, rfl⟩ := eq_of_submodule_lem_21 hP hS
    exact ⟨_, fun _ _ h => (hC.aux_sym_254 t).anti h, comap_eq_of_matrix_lem t hC⟩

abbrev aux_sym_376 (hP : Antitone P) : AuxStruct26.{u} R := AuxStruct26.aux_decl_157 (auxDef_235 P) (AuxNs111 P) (aux_lem_21384 hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (aux_sym_376 hP).Sub ι := ⟨auxDef_2034 P A, A, hA, rfl⟩

def tow (S : (aux_sym_376 hP).Sub ι) : ℕ → M.Sub ι := (eq_of_submodule_lem_21 hP S.2).choose

theorem aux_lem_25238 (S : (aux_sym_376 hP).Sub ι) : AuxNs3756 P (tow hP S) := (eq_of_submodule_lem_21 hP S.2).choose_spec.1
theorem aux_eq_lem_14913 (S : (aux_sym_376 hP).Sub ι) : auxDef_2034 P (tow hP S) = S.1 := (eq_of_submodule_lem_21 hP S.2).choose_spec.2
theorem aux_eq_lem_4306 {S : (aux_sym_376 hP).Sub ι} (h : auxDef_2034 P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  have hT := aux_lem_25238 hP S
  exact le_antisymm ((aux_iff_lem_1352 P).1 ((aux_eq_lem_14913 hP S).trans h.symm).le q)
    (sup_le ((aux_iff_lem_1108 hT).1 (h.trans (aux_eq_lem_14913 hP S).symm).le q) (hT.ge q))
theorem aux_le_lem_4771 {S T : (aux_sym_376 hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  exact (aux_iff_lem_1108 (aux_lem_25238 hP T)).1 (by rwa [aux_eq_lem_14913, aux_eq_lem_14913]) q
private theorem aux_eq_lem_10872 (hA : AuxNs3756 P A) {S : (aux_sym_376 hP).Sub ι} (h : auxDef_2034 P A = S.1) (q : ℕ) : tow hP S q = A q :=
  (aux_eq_lem_4306 hP h q).trans (hA.aux_eq_lem_15290 q)
theorem aux_eq_lem_6467 (S T : (aux_sym_376 hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q :=
  aux_eq_lem_10872 hP ((aux_lem_25238 hP S).aux_decl_208 (aux_lem_25238 hP T))
    (by rw [aux_eq_lem_3263 (aux_lem_25238 hP S) (aux_lem_25238 hP T), aux_eq_lem_14913, aux_eq_lem_14913]; rfl) q
theorem eq_of_matrix_lem_253 (t : Matrix κ ι R) (T : (aux_sym_376 hP).Sub κ) (q : ℕ) :
    tow hP (T.aux_sym_254 t) q = (tow hP T q).aux_sym_254 t :=
  aux_eq_lem_10872 hP ((aux_lem_25238 hP T).aux_sym_254 t) (by rw [comap_eq_of_matrix_lem t (aux_lem_25238 hP T), aux_eq_lem_14913]; rfl) q
theorem eq_of_matrix_lem_778 (t : Matrix κ ι R) (S : (aux_sym_376 hP).Sub ι) (T : (aux_sym_376 hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [aux_eq_lem_4306 hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [aux_eq_lem_8505, eq_of_matrix_lem_192, aux_eq_lem_14913, aux_eq_lem_14913]; rfl) q,
    sup_assoc, (aux_lem_25238 hP T).aux_eq_lem_15290]

end aux_sym_4249.AuxNs1472
