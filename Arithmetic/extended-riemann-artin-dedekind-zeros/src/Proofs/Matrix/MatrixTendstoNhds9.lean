module
public import Proofs.Matrix.MatrixTendstoNhdsEq6
public import Proofs.Matrix.MatrixTendstoNhdsEq8

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs1472
open AuxStruct26 AuxStruct26.Sub
universe u
variable {R : Type} [CommRing R] {N : AuxStruct262.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def aux_sym_363 (q : ℕ) : N.toAuxStruct26.Sub Unit := N.auxDef_3261 q Unit

theorem aux_lem_1233 : Antitone (aux_sym_363 N) := fun _ _ hpq => aux_lem_5018 (Nat.cast_le.2 hpq)

@[simp] theorem aux_eq_lem_15647 (q : ℕ) : (aux_sym_363 N q).pow ι = N.auxDef_3261 q ι := aux_eq_lem_1585 _

def AuxNs17 (B : N.toAuxStruct26.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.auxDef_3261 q ι) B) atTop (𝓝 0)

theorem aux_lem_13594 (h : N.AuxNs5212) {B : N.toAuxStruct26.Sub ι} (hB : B ∈ N.L ι) : AuxNs17 B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (fun _ => zero_le) fun _ => le_add_self

theorem AuxNs17.aux_sym_254 {B : N.toAuxStruct26.Sub κ} (hB : AuxNs17 B) (t : Matrix κ ι R) : AuxNs17 (B.aux_sym_254 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le) fun q => ?_
  dsimp only
  rw [← N.rel_map, N.toAuxStruct318.aux_eq_lem_15046]
  exact N.toAuxStruct318.aux_le_lem_5168 (le_of_matrix_lem_124 t _) B

theorem AuxNs17.aux_sym_3679 {B : N.toAuxStruct26.Sub ι} (hB : AuxNs17 B) : N.aux_sym_7087 atTop (fun q : ℕ => B ⊔ N.auxDef_3261 q ι) fun _ => B :=
  (AuxStruct318.aux_sym_7087.aux_sym_224 (.of_forall fun _ => le_rfl)).aux_lem_171 (show N.aux_sym_7087 atTop (fun q : ℕ => N.auxDef_3261 q ι) _ from hB)

variable (r : aux_sym_96 N.toAuxStruct318 (aux_sym_363 N)) {A B : N.toAuxStruct26.Sub ι} {C : N.toAuxStruct26.Sub κ}

def aux_sym_240 (A : N.toAuxStruct26.Sub ι) : r.N.toAuxStruct26.Sub ι := r.lim fun _ => A

theorem aux_eq_lem_10183 : aux_sym_240 r (⊥ : N.toAuxStruct26.Sub ι) = ⊥ := r.bot ι

theorem aux_eq_lem_15826 (A B : N.toAuxStruct26.Sub ι) : aux_sym_240 r (A ⊔ B) = aux_sym_240 r A ⊔ aux_sym_240 r B :=
    r.sup antitone_const antitone_const

theorem eq_of_matrix_lem_699 (t : Matrix κ ι R) (A : N.toAuxStruct26.Sub ι) : aux_sym_240 r (A.map t) = (aux_sym_240 r A).map t :=
    r.map t antitone_const

theorem aux_lem_16158 (h : A ≤ B) : aux_sym_240 r A ≤ aux_sym_240 r B := r.mono antitone_const antitone_const fun _ => h

private theorem eq_of_finset_lem_421 {J : Type} (s : Finset J) (f : J → N.toAuxStruct26.Sub ι) :
    aux_sym_240 r (s.sup f) = s.sup fun j => aux_sym_240 r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact aux_eq_lem_10183 r
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, aux_eq_lem_15826, ih]

theorem aux_eq_lem_3195 (U : N.toAuxStruct26.Sub Unit) : aux_sym_240 r (U.pow ι) = (aux_sym_240 r U).pow ι := by
  rw [matrix_finset_eq_lem_2, matrix_finset_eq_lem_2, eq_of_finset_lem_421]
  simp only [eq_of_matrix_lem_699]

theorem aux_lem_11563 (A : N.toAuxStruct26.Sub ι) (C : N.toAuxStruct26.Sub κ) : aux_sym_240 r (A.aux_sym_6126 C) =
    (aux_sym_240 r A).aux_sym_6126 (aux_sym_240 r C) := by
  classical
  rw [matrix_eq_lem_157, matrix_eq_lem_157, aux_eq_lem_15826, eq_of_matrix_lem_699, eq_of_matrix_lem_699]

theorem aux_lem_2516 (A : N.toAuxStruct26.Sub ι) : AuxNs3756 (aux_sym_363 N) fun q => A ⊔ (aux_sym_363 N q).pow ι :=
  aux_lem_17731 aux_lem_1233 antitone_const

theorem aux_eq_lem_13663 (A : N.toAuxStruct26.Sub ι) : aux_sym_240 r A = r.lim fun q => A ⊔ (aux_sym_363 N q).pow ι :=
  (r.aux_eq_lem_15290 aux_lem_1233 antitone_const).symm

theorem aux_eq_lem_16262 (A : N.toAuxStruct26.Sub ι) (hB : AuxNs17 B) : r.N.rel (aux_sym_240 r A) (aux_sym_240 r B) = N.rel A B := by
  simp only [aux_sym_240]
  rw [r.rel antitone_const antitone_const, aux_sym_272]
  simp only [iInf_const, aux_eq_lem_15647]
  set S := ⨆ q : ℕ, N.rel A (B ⊔ N.auxDef_3261 q ι)
  refine le_antisymm (iSup_le fun _ => N.toAuxStruct318.aux_le_lem_9646 A le_sup_left) ?_
  have lim : Tendsto (fun q : ℕ => S + N.rel (B ⊔ N.auxDef_3261 q ι) B) atTop (𝓝 S) := by
    simpa only [add_zero] using (show Tendsto (fun q : ℕ => N.rel (B ⊔ N.auxDef_3261 q ι) B) atTop (𝓝 0) from hB.aux_sym_3679).const_add S
  exact ge_of_tendsto' lim fun q => (N.aux_le_lem_7259 A (B ⊔ N.auxDef_3261 q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.auxDef_3261 q ι)) q) le_rfl)

theorem aux_iff_lem_1470 (hB : AuxNs17 B) : aux_sym_240 r A ≤ aux_sym_240 r B ↔ A ≤ B :=
  ⟨fun hle => N.strict (by rw [← aux_eq_lem_16262 r A hB]; exact r.N.aux_sym_7315 hle), aux_lem_16158 r⟩

theorem aux_eq_lem_16175 (hA : AuxNs17 A) (hB : AuxNs17 B) : aux_sym_240 r (A ⊓ B) = aux_sym_240 r A ⊓ aux_sym_240 r B := by
  refine le_antisymm (le_inf (aux_lem_16158 r inf_le_left) (aux_lem_16158 r inf_le_right)) ?_
  have hT := (aux_lem_2516 A).aux_decl_208 (aux_lem_2516 B)
  rw [aux_eq_lem_13663 r A, aux_eq_lem_13663 r B, ← r.inf (aux_lem_2516 A) (aux_lem_2516 B)]
  refine r.of_tendsto_nhds_lem hT.anti antitone_const fun q => ?_
  simp only [aux_eq_lem_15647]
  exact (hA.aux_sym_3679.aux_decl_208 hB.aux_sym_3679).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem eq_of_matrix_lem_810 (t : Matrix κ ι R) (hC : AuxNs17 C) : aux_sym_240 r (C.aux_sym_254 t) = (aux_sym_240 r C).aux_sym_254 t := by
  have hT := (aux_lem_2516 C).aux_sym_254 t
  rw [aux_eq_lem_13663 r C, ← r.comap t (aux_lem_2516 C)]
  refine le_antisymm (r.mono antitone_const hT.anti fun _ => aux_lem_427 t le_sup_left) ?_
  refine r.of_tendsto_nhds_lem hT.anti antitone_const fun q => ?_
  simp only [aux_eq_lem_15647]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC.aux_sym_3679 (fun _ => zero_le) fun q' => ?_
  dsimp only
  refine (N.toAuxStruct318.aux_le_lem_9646 _ le_sup_left).trans ?_
  rw [← N.rel_map]
  exact N.toAuxStruct318.aux_le_lem_5168 (sup_le (le_of_matrix_lem_3 t _) le_sup_left) _

variable (h : N.AuxNs5212)
include h

theorem eq_of_matrix_lem_513 (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    aux_sym_240 r (A ⊓ C.aux_sym_254 t) = aux_sym_240 r A ⊓ (aux_sym_240 r C).aux_sym_254 t := by
  rw [aux_eq_lem_16175 r (aux_lem_13594 h hA) ((aux_lem_13594 h hC).aux_sym_254 t), eq_of_matrix_lem_810 r t (aux_lem_13594 h hC)]

omit h in
theorem aux_lem_27555 : SupClosed (aux_sym_240 r '' (N.L ι : Set (N.toAuxStruct26.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨A ⊔ B, (N.L ι).sup_mem hA hB, aux_eq_lem_15826 r A B⟩

theorem aux_lem_26872 : InfClosed (aux_sym_240 r '' (N.L ι : Set (N.toAuxStruct26.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨A ⊓ B, (N.L ι).inf_mem hA hB, aux_eq_lem_16175 r (aux_lem_13594 h hA) (aux_lem_13594 h hB)⟩

def auxDef_13428 (ι : Type) [Fintype ι] : Sublattice (r.N.toAuxStruct26.Sub ι) :=
  ⟨aux_sym_240 r '' (N.L ι : Set (N.toAuxStruct26.Sub ι)), aux_lem_27555 r, aux_lem_26872 r h⟩

theorem aux_lem_24871 (hA : A ∈ N.L ι) : aux_sym_240 r A ∈ auxDef_13428 r h ι := ⟨A, hA, rfl⟩

theorem aux_surjective_lem_24 : Function.Surjective
    fun A : N.L ι => (⟨_, aux_lem_24871 r h A.2⟩ : auxDef_13428 r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def auxDef_3347 (ι : Type) [Fintype ι] : N.L ι ≃o auxDef_13428 r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun A : N.L ι => (⟨_, aux_lem_24871 r h A.2⟩ : auxDef_13428 r h ι))
    fun _ B => aux_iff_lem_1470 r (aux_lem_13594 h B.2)) (aux_surjective_lem_24 r h)

@[simp] theorem aux_eq_lem_6156 (A : N.L ι) : (auxDef_3347 r h ι A).1 = aux_sym_240 r A.1 := rfl

def auxDef_3332 (s : ℝ) (ι : Type) [Fintype ι] : auxDef_13428 r h ι ≃o auxDef_13428 r h ι :=
  ((auxDef_3347 r h ι).symm.trans (N.shift s ι)).trans (auxDef_3347 r h ι)

theorem aux_lem_13061 (s : ℝ) (A : N.L ι) : auxDef_3332 r h s ι (auxDef_3347 r h ι A) =
    auxDef_3347 r h ι (N.shift s ι A) := by
  rw [auxDef_3332, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem aux_eq_lem_4974 (s : ℝ) {S : auxDef_13428 r h ι} (A : N.L ι) (e : S.1 = aux_sym_240 r A.1) :
    (auxDef_3332 r h s ι S).1 = aux_sym_240 r (N.shift s ι A).1 := by
  obtain rfl : S = auxDef_3347 r h ι A := Subtype.ext e
  rw [aux_lem_13061, aux_eq_lem_6156]

theorem mem_of_tendsto_nhds_lem_7 (S : ℕ → r.N.toAuxStruct26.Sub ι) (T : r.N.toAuxStruct26.Sub ι) (hS : ∀ n, S n ∈ auxDef_13428 r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ auxDef_13428 r h ι := by
  have hS' : ∀ n, ∃ A ∈ N.L ι, aux_sym_240 r A = S n := hS
  choose a ha e using hS'
  have hrel : ∀ m n, N.rel (a m) (a n) ≤ r.N.rel (S m) T + r.N.rel T (S n) := fun m n => by
    rw [← aux_eq_lem_16262 r (a m) (aux_lem_13594 h (ha n)), e, e]
    exact r.N.aux_le_lem_7259 _ _ _
  obtain ⟨b, hb⟩ := aux_lem_21994 (N := N) (fun n => ⟨a n, ha n⟩) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    show N.rel (a m) (a n) + N.rel (a n) (a m) < ε
    calc _ ≤ (r.N.rel (S m) T + r.N.rel T (S n)) + (r.N.rel (S n) T + r.N.rel T (S m)) :=
          add_le_add (hrel m n) (hrel n m)
      _ = (r.N.rel (S m) T + r.N.rel T (S m)) + (r.N.rel (S n) T + r.N.rel T (S n)) := by ring
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hk m hm) (hk n hn)
      _ = ε := ENNReal.add_halves ε
  have hb' : Tendsto (fun n => r.N.rel (S n) (aux_sym_240 r b.1) + r.N.rel (aux_sym_240 r b.1) (S n)) atTop (𝓝 0) :=
    hb.congr fun n => by rw [← e n, aux_eq_lem_16262 r _ (aux_lem_13594 h b.2),
        aux_eq_lem_16262 r _ (aux_lem_13594 h (ha n))]
  have hsum := lim.add hb'
  rw [add_zero] at hsum
  have aux_sym_7014 : r.N.rel T (aux_sym_240 r b.1) = 0 := le_antisymm (ge_of_tendsto' hsum fun n =>
    (r.N.aux_le_lem_7259 T (S n) _).trans (add_le_add le_add_self le_self_add)) zero_le
  have aux_sym_619 : r.N.rel (aux_sym_240 r b.1) T = 0 := le_antisymm (ge_of_tendsto' hsum fun n =>
    (r.N.aux_le_lem_7259 _ (S n) T).trans ((add_le_add le_add_self le_self_add).trans_eq (add_comm _ _))) zero_le
  exact ⟨b.1, b.2, le_antisymm (r.N.strict aux_sym_619) (r.N.strict aux_sym_7014)⟩

def norm : AuxStruct262.{u} R where
  toAuxStruct328 := r.N
  o := aux_sym_240 r N.o
  L ι _ := auxDef_13428 r h ι
  aux_sym_2712 ι _ := ⟨_, N.aux_sym_2712 ι, aux_eq_lem_3195 r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← aux_eq_lem_3195, aux_eq_lem_16262 r _ (aux_lem_13594 h hA), aux_eq_lem_16262 r _ (aux_lem_13594 h (N.aux_sym_2712 ι))]
    exact N.fin A hA
  aux_sym_10104 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.aux_sym_10104 t A hA B hB, eq_of_matrix_lem_513 r h t hA hB⟩
  matrix_fld_12 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.matrix_fld_12 t A hA B hB, by rw [aux_eq_lem_15826, eq_of_matrix_lem_699]⟩
  map_mem' t s aux_sym_1270 := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s aux_sym_1270).1 A hA, eq_of_matrix_lem_699 r t A⟩,
      ⟨_, (N.map_mem' t s aux_sym_1270).2 A hA, eq_of_matrix_lem_810 r s (aux_lem_13594 h hA)⟩]
  fld_1620 := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.fld_1620 A hA B hB, aux_lem_11563 r A B⟩
  closed := mem_of_tendsto_nhds_lem_7 r h
  shift s ι _ := auxDef_3332 r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (auxDef_3347 r h ι).surjective S
    rw [aux_lem_13061, aux_lem_13061, aux_lem_13061, N.shift_add]
  fld_217 s ι _ S T := by
    obtain ⟨A, rfl⟩ := (auxDef_3347 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (auxDef_3347 r h ι).surjective T
    simp only [aux_lem_13061, aux_eq_lem_6156]
    rw [aux_eq_lem_16262 r _ (aux_lem_13594 h B.2), aux_eq_lem_16262 r _ (aux_lem_13594 h (N.shift s ι B).2), N.fld_217]
  fld_1308 s ι _ hs := by
    rw [aux_eq_lem_4974 r h s ⟨_, N.aux_sym_2712 ι⟩ (aux_eq_lem_3195 r N.o).symm, ← aux_eq_lem_3195,
        aux_eq_lem_16262 r _ (aux_lem_13594 h (N.aux_sym_2712 ι))]
    exact ⟨aux_lem_16158 r (N.fld_1308 s ι hs).1, (N.fld_1308 s ι hs).2⟩
  aux_sym_10422 s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (auxDef_3347 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (auxDef_3347 r h κ).surjective T
    rw [aux_eq_lem_4974 r h s ⟨_, N.matrix_fld_12 t A.1 A.2 B.1 B.2⟩
        (by dsimp only; rw [aux_eq_lem_15826, eq_of_matrix_lem_699]; rfl), N.aux_sym_10422,
      aux_eq_lem_15826, eq_of_matrix_lem_699, aux_lem_13061, aux_lem_13061, aux_eq_lem_6156, aux_eq_lem_6156]
  matrix_fld_4 s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (auxDef_3347 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (auxDef_3347 r h κ).surjective T
    rw [aux_eq_lem_4974 r h s ⟨_, N.aux_sym_10104 t A.1 A.2 B.1 B.2⟩ (eq_of_matrix_lem_513 r h t A.2 B.2).symm,
        N.matrix_fld_4,
      eq_of_matrix_lem_513 r h t (N.shift s ι A).2 (N.shift s κ B).2, aux_lem_13061, aux_lem_13061, aux_eq_lem_6156, aux_eq_lem_6156]
  matrix_fld s ι κ _ _ _ t t' h_step_36891 S := by
    obtain ⟨A, rfl⟩ := (auxDef_3347 r h ι).surjective S
    rw [aux_eq_lem_4974 r h s ⟨_, (N.map_mem' t t' h_step_36891).1 A.1 A.2⟩ (eq_of_matrix_lem_699 r t A.1).symm,
      aux_eq_lem_4974 r h s ⟨_, (N.map_mem' t t' h_step_36891).2 A.1 A.2⟩ (eq_of_matrix_lem_810 r t' (aux_lem_13594 h A.2)).symm,
      (N.matrix_fld s t t' h_step_36891 A).1, (N.matrix_fld s t t' h_step_36891 A).2, eq_of_matrix_lem_699,
      eq_of_matrix_lem_810 r t' (aux_lem_13594 h (N.shift s ι A).2), aux_lem_13061, aux_eq_lem_6156]
    exact ⟨rfl, rfl⟩
  fld_413 s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (auxDef_3347 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (auxDef_3347 r h κ).surjective T
    rw [aux_eq_lem_4974 r h s ⟨_, N.fld_1620 A.1 A.2 B.1 B.2⟩ (aux_lem_11563 r A.1 B.1).symm,
        N.fld_413, aux_lem_11563,
      aux_lem_13061, aux_lem_13061, aux_eq_lem_6156, aux_eq_lem_6156]

def aux_sym_369 : N.AuxNs199 (norm r h) where
  e ι _ := auxDef_3347 r h ι
  rel _ _ _ B := aux_eq_lem_16262 r _ (aux_lem_13594 h B.2)
  o _ _ := Subtype.ext (aux_eq_lem_3195 r N.o)
  shift s _ _ A := (aux_lem_13061 r h s A).symm
  map t A _ _ := eq_of_matrix_lem_699 r t A.1
  aux_sym_1331 t A B := eq_of_matrix_lem_513 r h t A.2 B.2
  aux_sym_6126 A B := aux_lem_11563 r A.1 B.1

end aux_sym_4249.AuxNs1472
