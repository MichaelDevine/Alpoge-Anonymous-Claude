module

public import Proofs.Measure.MeasureMatrixTendsto9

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

theorem aux_lem_30905 (𝒰 : Set (M.Sub Unit)) : AuxNs1105 fun ι _ => {A | AuxNs457 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace AuxNs1105
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem aux_iff_lem_47 (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : AuxNs1105 C)
include h

theorem aux_lem_21384 : MatrixSubmoduleComapStruct R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (aux_iff_lem_47 ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (aux_iff_lem_47 (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (aux_iff_lem_47 (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (aux_iff_lem_47 (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  aux_sym_6550 := fun t A ⟨a, ha⟩ => (aux_iff_lem_47 (Sub.aux_sym_254 t ⟨A, a⟩)).2 (h.comap t ha)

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

theorem aux_eq_lem_222 : Set.range (h.aux_sym_362.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (aux_iff_lem_47 A).2 hA⟩, rfl⟩⟩

theorem aux_lem_21610 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : AuxNs457 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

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
  bot ι _ := ⟨⊥, .bot ι, φ.aux_sym_7875⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.aux_eq_lem_2067 A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.aux_sym_1511 A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.aux_sym_2216 t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.matrix_fld_24 t A⟩

theorem Hom.aux_lem_5379 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : AuxNs457 𝒰 ι B) :
    ∃ A, AuxNs457 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.aux_eq_lem_2217 𝒱).aux_lem_21610 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end AuxStruct26

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem aux_lem_20279 (h : AuxStruct26.AuxNs1105 C) : AuxStruct26.AuxNs1105 fun ι _ => AuxStruct315.aux_decl_224 (L := M.Sub ι) (C ι) where
  bot ι _ := AuxStruct315.aux_subset_lem_206 _ (h.bot ι)
  inf a b := AuxStruct315.aux_lem_11337 (fun _ a _ b => h.inf a b) a b
  sup a b := AuxStruct315.aux_lem_32012 (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (le_of_matrix_lem_186 t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.aux_sym_254 t, h.comap t hB, (le_of_matrix_lem_78 t A B).trans_lt d⟩

theorem aux_lem_20702 (h : AuxStruct26.AuxNs1105 C) :
    MatrixEnnrealNnrealStruct h.aux_sym_376 fun A B => M.rel (h.aux_sym_362.app _ A) (h.aux_sym_362.app _ B) where
  aux_sym_7315 l := M.aux_sym_7315 (h.aux_sym_362.mono l)
  fld_2898 A B := by rw [h.aux_sym_362.aux_eq_lem_2067, M.fld_2898]
  rel_add l l' := M.rel_add (h.aux_sym_362.mono l) (h.aux_sym_362.mono l')
  rel_map t A B := by rw [h.aux_sym_362.aux_sym_1511, h.aux_sym_362.aux_sym_2216, h.aux_sym_362.matrix_fld_24, M.rel_map]

theorem mem_of_tendsto_nhds_lem_2 {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ AuxStruct315.aux_decl_224 s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [ennreal_eq_lem_27, ennreal_eq_lem_27, ← ENNReal.ofReal_add (AuxStruct315.aux_le_lem_9282 ..) (AuxStruct315.aux_le_lem_9282 ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3486]

theorem aux_lem_4779 (h : AuxStruct26.AuxNs1105 C) (hc : ∀ ι [Fintype ι], AuxStruct315.aux_decl_224 (L := M.Sub ι) (C ι) ⊆ C ι) : AuxStruct279
    (AuxStruct318.aux_decl_157 h.aux_sym_376 (fun A B => M.rel (h.aux_sym_362.app _ A) (h.aux_sym_362.app _ B)) (aux_lem_20702 h)) where
  strict e := M.strict e
  complete := AuxStruct318.of_tendsto_nhds_lem_20 fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.aux_lem_21994 (fun n => h.aux_sym_362.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.aux_eq_lem_222.ge (hc ι (mem_of_tendsto_nhds_lem_2 (fun n => h.aux_eq_lem_222.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end aux_sym_3844

end aux_sym_4249
