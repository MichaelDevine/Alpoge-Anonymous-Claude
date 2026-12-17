module

public import Proofs.Measure.MeasureMatrixTendsto17

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M N : AuxStruct26.{u} R} {ι : Type} [hι : Fintype ι]

structure AuxNs1105 (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.aux_sym_254 t ∈ C ι

theorem aux_lem_30905 (𝒰 : Set (M.Sub Unit)) : AuxNs1105 fun ι _ => {A | AuxNs457 𝒰 ι A} where
  bot ι _ := AuxNs457.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace AuxNs1105
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem aux_iff_lem_47 (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  exact hA

variable (h : AuxNs1105 C)
include h

theorem aux_lem_21384 :
    MatrixSubmoduleComapStruct R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, h_step_4791⟩ ⟨hb, aux_sym_2880⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf h_step_4791 aux_sym_2880⟩
  sup_mem := fun ⟨ha, h_step_4791⟩ ⟨hb, aux_sym_2880⟩ =>
    ⟨M.sup_mem ha hb, fun {_} => by convert h.sup h_step_4791 aux_sym_2880⟩
  map_mem t := fun ⟨ha, h_step_4791⟩ => ⟨M.map_mem t ha, fun {_} => h.map t h_step_4791⟩
  aux_sym_6550 := by
    rintro ι κ i₁ _ t B ⟨hb, aux_sym_2880⟩
    refine ⟨M.aux_sym_6550 t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t aux_sym_2880

def aux_sym_376 : AuxStruct26.{u} R :=
  AuxStruct26.aux_decl_157 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.aux_lem_21384

def aux_sym_362 : h.aux_sym_376.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  aux_sym_2216 _ _ := rfl
  matrix_fld_24 _ _ := rfl

theorem aux_eq_lem_222 : Set.range (h.aux_sym_362.app ι) = C ι := by
  ext A
  exact ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (aux_iff_lem_47 A).2 hA⟩, rfl⟩⟩

theorem aux_lem_21610 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : AuxNs457 𝒰 ι A) :
    A ∈ C ι := by
  induction hA with
  | gen hV => exact hU hV
  | bot ι => exact h.bot ι
  | inf _ _ ha hb => exact h.inf ha hb
  | sup _ _ ha hb => exact h.sup ha hb
  | map t _ ha => exact h.map t ha
  | comap t _ hb => exact h.comap t hb

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.aux_sym_376 where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (aux_iff_lem_47 _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.aux_sym_1511 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.aux_eq_lem_2067 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.aux_eq_lem_15408 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.aux_sym_7875 (ι := ι)) :) }
  aux_sym_2216 t A := Subtype.ext (congrArg Subtype.val (φ.aux_sym_2216 t A) :)
  matrix_fld_24 t A := Subtype.ext (congrArg Subtype.val (φ.matrix_fld_24 t A) :)
end AuxNs1105

theorem Hom.aux_eq_lem_2217 (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    AuxNs1105 fun ι _ => {B | ∃ A, AuxNs457 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, AuxNs457.bot ι, φ.aux_sym_7875⟩
  inf := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊓ B, hA.inf hB, by rw [φ.aux_eq_lem_2067, e, e']⟩
  sup := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊔ B, hA.sup hB, by rw [φ.aux_sym_1511, e, e']⟩
  map t := fun ⟨A, hA, e⟩ => ⟨A.map t, hA.map t, by rw [φ.aux_sym_2216, e]⟩
  comap t := fun ⟨B, hB, e⟩ => ⟨B.aux_sym_254 t, hB.comap t, by rw [φ.matrix_fld_24, e]⟩

theorem Hom.aux_lem_5379 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : AuxNs457 𝒰 ι B) :
    ∃ A, AuxNs457 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.aux_eq_lem_2217 𝒱).aux_lem_21610 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end AuxStruct26

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem aux_lem_20279 (h : AuxStruct26.AuxNs1105 C) :
    AuxStruct26.AuxNs1105 fun ι _ => AuxStruct315.aux_decl_224 (L := M.Sub ι) (C ι) where
  bot ι _ := AuxStruct315.aux_subset_lem_206 _ (h.bot ι)
  inf {ι} _ {_ _} hA hB := AuxStruct315.aux_lem_11337 (L := M.Sub ι) (fun _ ha _ hb => h.inf ha hb) hA hB
  sup {ι} _ {_ _} hA hB := AuxStruct315.aux_lem_32012 (L := M.Sub ι) (fun _ ha _ hb => h.sup ha hb) hA hB
  map t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.map t, h.map t hB, (le_of_matrix_lem_186 t A B).trans_lt hAB⟩
  comap t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.aux_sym_254 t, h.comap t hB, (le_of_matrix_lem_78 t A B).trans_lt hAB⟩

theorem aux_lem_20702 (h : AuxStruct26.AuxNs1105 C) :
    MatrixEnnrealNnrealStruct h.aux_sym_376 fun A B => M.rel (h.aux_sym_362.app _ A) (h.aux_sym_362.app _ B) where
  aux_sym_7315 hAB := M.aux_sym_7315 (h.aux_sym_362.mono hAB)
  fld_2898 A B := (h.aux_sym_362.aux_eq_lem_2067 A B).symm ▸ M.fld_2898 _ _
  rel_add hCB hBA := M.rel_add (h.aux_sym_362.mono hCB) (h.aux_sym_362.mono hBA)
  rel_map t A B := by rw [AuxStruct26.Hom.aux_sym_1511, h.aux_sym_362.aux_sym_2216, h.aux_sym_362.matrix_fld_24]; exact M.rel_map t _ _

theorem mem_of_tendsto_nhds_lem_2 {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ AuxStruct315.aux_decl_224 s := by
  intro ε hε
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds (by simpa using hε))).exists
  refine ⟨A n, hA n, ?_⟩
  simpa [ENNReal.toReal_add, aux_ne_lem_71, aux_eq_lem_6490, AuxStruct315.aux_eq_lem_3486, add_comm] using hn

theorem aux_lem_4779 (h : AuxStruct26.AuxNs1105 C)
    (hc : ∀ ι [Fintype ι], AuxStruct315.aux_decl_224 (L := M.Sub ι) (C ι) ⊆ C ι) : AuxStruct279
    (AuxStruct318.aux_decl_157 h.aux_sym_376 (fun A B => M.rel (h.aux_sym_362.app _ A) (h.aux_sym_362.app _ B)) (aux_lem_20702 h)) where
  strict hAB := M.strict hAB
  fin := aux_ne_lem_71 _ _
  complete :=
    { up := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.up (fun n => h.aux_sym_362.app ι (A n)) (fun _ _ hmn => h.aux_sym_362.mono (hA hmn)) hb
        exact ⟨⟨B.1, (AuxStruct26.AuxNs1105.aux_iff_lem_47 B).2 <| hc ι <| mem_of_tendsto_nhds_lem_2
          (A := (h.aux_sym_362.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, zero_add] using hlim)⟩, h0, hlim⟩
      down := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.down (fun n => h.aux_sym_362.app ι (A n)) (fun _ _ hmn => h.aux_sym_362.mono (hA hmn)) hb
        exact ⟨⟨B.1, (AuxStruct26.AuxNs1105.aux_iff_lem_47 B).2 <| hc ι <| mem_of_tendsto_nhds_lem_2
          (A := (h.aux_sym_362.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, add_zero] using hlim)⟩, h0, hlim⟩ }
end aux_sym_3844

end aux_sym_4249
