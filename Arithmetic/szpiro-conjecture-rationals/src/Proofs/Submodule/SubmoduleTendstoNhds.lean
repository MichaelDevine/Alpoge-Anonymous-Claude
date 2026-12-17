module

public import Proofs.Topology.TendstoNhdsFilterLe12

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2399
universe u
open AuxStruct26

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def aux_sym_10758 (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_nhds_lem_109 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (aux_sym_10758 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem aux_eq_lem_10922 (c : ℝ≥0∞) : aux_sym_10758 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_nhds_lem_109 𝒰 _) tendsto_const_nhds

theorem eq_of_ennreal_nnreal_lem_3 (a b : I → ℝ≥0∞) : aux_sym_10758 𝒰 (fun i => a i + b i) = aux_sym_10758 𝒰 a + aux_sym_10758 𝒰 b :=
  tendsto_nhds_unique (tendsto_nhds_lem_109 𝒰 _) ((tendsto_nhds_lem_109 𝒰 a).add (tendsto_nhds_lem_109 𝒰 b))

variable (M : I → AuxStruct318.{u} R)

def ennrealNnrealDef_5 {ι : Type} [Fintype ι] (X Y : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub ι) : ℝ≥0∞ :=
  aux_sym_10758 𝒰 fun i => (M i).rel (auxDef_8670 X i) (auxDef_8670 Y i)

theorem aux_eq_lem_3209 (S T : ∀ i, (M i).toAuxStruct26.Sub ι) :
    ennrealNnrealDef_5 𝒰 M (submoduleLinearMapComapDef_3 S) (submoduleLinearMapComapDef_3 T) = aux_sym_10758 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [ennrealNnrealDef_5, aux_eq_lem_2973, aux_eq_lem_2973]

theorem aux_lem_13277 : MatrixEnnrealNnrealStruct (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26) (ennrealNnrealDef_5 𝒰 M) where
  aux_sym_7315 {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := aux_bijective_lem_43.2 X
    obtain ⟨T, rfl⟩ := aux_bijective_lem_43.2 Y
    simp only [aux_eq_lem_3209, fun i => (M i).aux_sym_7315 (aux_iff_lem_490.1 h i), aux_eq_lem_10922]
  fld_2898 X Y := by
    obtain ⟨S, rfl⟩ := aux_bijective_lem_43.2 X
    obtain ⟨T, rfl⟩ := aux_bijective_lem_43.2 Y
    simp only [← aux_eq_lem_10084, aux_eq_lem_3209, Pi.inf_apply, AuxStruct318.fld_2898]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := aux_bijective_lem_43.2 X
    obtain ⟨T, rfl⟩ := aux_bijective_lem_43.2 Y
    obtain ⟨U, rfl⟩ := aux_bijective_lem_43.2 Z
    simp only [aux_eq_lem_3209, fun i => (M i).rel_add (aux_iff_lem_490.1 h i) (aux_iff_lem_490.1 h' i), eq_of_ennreal_nnreal_lem_3]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := aux_bijective_lem_43.2 X
    obtain ⟨T, rfl⟩ := aux_bijective_lem_43.2 Y
    simp only [← eq_of_matrix_lem_442, ← eq_of_matrix_lem_751, ← aux_eq_lem_9237, aux_eq_lem_3209, Pi.sup_apply, AuxStruct318.rel_map]

def auxDef_4866 : AuxStruct318.{u} R := .aux_decl_157 _ (ennrealNnrealDef_5 𝒰 M) (aux_lem_13277 𝒰 M)
end Ultra

section Closure
variable {M : AuxStruct26.{u} R} {Q : AuxStruct318.{u} R} (φ : M.Hom Q.toAuxStruct26)

theorem aux_lem_28801 : MatrixEnnrealNnrealStruct M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  aux_sym_7315 h := Q.aux_sym_7315 (φ.mono h)
  fld_2898 A B := by rw [φ.aux_eq_lem_2067, Q.fld_2898]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.aux_sym_1511, φ.aux_sym_2216, φ.matrix_fld_24, Q.rel_map]

def AuxNs2594 (X : Q.toAuxStruct26.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def submoduleDef_70 (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], AuxNs2594 φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem aux_iff_lem_1513 [i : Fintype ι] {X : Q.toAuxStruct26.Sub ι} : X.1 ∈ submoduleDef_70 φ ι ↔ AuxNs2594 φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem aux_lem_3586 (A : M.Sub ι) : AuxNs2594 φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem aux_lem_17377 : MatrixSubmoduleComapStruct R Q.W (submoduleDef_70 φ) where
  bot_mem ι _ := (aux_iff_lem_1513 (X := ⊥)).2 (by simpa using aux_lem_3586 φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (aux_iff_lem_1513 (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_nhds_lem_5 hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (aux_iff_lem_1513 (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_nhds_lem_2 hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (aux_iff_lem_1513 (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.aux_sym_2216] using tendsto_nhds_of_matrix_lem t hA⟩
  aux_sym_6550 t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (aux_iff_lem_1513 (X := Sub.aux_sym_254 t ⟨_, hX⟩)).2
      ⟨fun n => (A n).aux_sym_254 t, by simpa only [φ.matrix_fld_24] using tendsto_nhds_of_matrix_lem_2 t hA⟩

def auxDef_5265 : AuxStruct26.{u} R := .aux_decl_157 Q.W (submoduleDef_70 φ) (aux_lem_17377 φ)

def auxDef_2387 : (auxDef_5265 φ).Hom Q.toAuxStruct26 where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  aux_sym_2216 _ _ := rfl
  matrix_fld_24 _ _ := rfl

def auxDef_3737 : M.Hom (auxDef_5265 φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, aux_iff_lem_1513.2 (aux_lem_3586 φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.aux_sym_1511 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.aux_eq_lem_2067 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.aux_eq_lem_15408 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.aux_sym_7875 (ι := ι)) :) }
  aux_sym_2216 t A := Subtype.ext (congrArg Subtype.val (φ.aux_sym_2216 t A) :)
  matrix_fld_24 t A := Subtype.ext (congrArg Subtype.val (φ.matrix_fld_24 t A) :)

def auxDef_6992 : AuxStruct318.{u} R := .aux_decl_157 (auxDef_5265 φ) _ (aux_lem_28801 (auxDef_2387 φ))

theorem aux_lem_14106 (X : (auxDef_6992 φ).toAuxStruct26.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((auxDef_2387 φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (aux_iff_lem_1513 (X := (auxDef_2387 φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem of_tendsto_filter_lem_5 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem of_tendsto_nhds_lem_18 (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (auxDef_6992 φ).AuxNs416 :=
  of_tendsto_nhds_lem_20 fun ι _ X hX => by
    choose A hA using fun n : ℕ => aux_lem_14106 φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have aux_sym_3679 : Tendsto (fun n => (φ.app ι (A n), (auxDef_2387 φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (auxDef_2387 φ).app ι (X n) := aux_iff_lem_24.2 (aux_iff_lem_24.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (of_tendsto_filter_lem_5 hX' aux_sym_3679)
    exact ⟨⟨Y.1, aux_iff_lem_1513.2 ⟨A, hY⟩⟩, tendsto_nhds_iff_of_filter_lem.2 (tendsto_nhds_iff_of_filter_lem.1 (hY.congr_uniformity aux_sym_3679) :)⟩
end Closure

def aux_decl_431 (𝒰 : Ultrafilter ℕ) (M : AuxStruct318.{u} R) : M.toAuxStruct26.Hom (auxDef_4866 𝒰 fun _ => M).toAuxStruct26 :=
  Hom.auxDef_12505 fun _ => Hom.aux_decl_6 M.toAuxStruct26

theorem aux_eq_lem_15089 (𝒰 : Ultrafilter ℕ) (M : AuxStruct318.{u} R) (A B : M.toAuxStruct26.Sub ι) :
    (auxDef_4866 𝒰 fun _ => M).rel ((aux_decl_431 𝒰 M).app ι A) ((aux_decl_431 𝒰 M).app ι B) = M.rel A B :=
  (aux_eq_lem_3209 𝒰 (fun _ => M) _ _).trans (aux_eq_lem_10922 𝒰 _)

theorem tendsto_nhds_lem_115 {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : AuxStruct318.{u} R}
    {A : ℕ → M.toAuxStruct26.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (auxDef_4866 𝒰 fun _ => M).toAuxStruct26.Sub ι) (fun n => (aux_decl_431 𝒰 M).app ι (A n)) atTop
      (𝓝 (submoduleLinearMapComapDef_3 A)) := by
  refine tendsto_nhds_iff_of_filter_lem.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (aux_eq_lem_3209 𝒰 (fun _ => M) _ _) (aux_eq_lem_3209 𝒰 (fun _ => M) _ _)).trans
    (eq_of_ennreal_nnreal_lem_3 𝒰 _ _).symm).trans_le (le_of_tendsto (tendsto_nhds_lem_109 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem aux_lem_5432 (M : AuxStruct318.{u} R) : ∃ (N : AuxStruct328.{u} R) (φ : M.toAuxStruct26.Hom N.toAuxStruct26),
    (∀ ι [Fintype ι] (B : N.toAuxStruct26.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toAuxStruct26.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := aux_decl_431 (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := aux_lem_6750 (auxDef_6992 δ) <| of_tendsto_nhds_lem_18 δ fun ι _ A hA =>
    ⟨_, tendsto_nhds_lem_115 Nat.hyperfilter_le_atTop (by simpa only [aux_iff_lem_24, δ, aux_eq_lem_15089] using hA)⟩
  refine ⟨N, φ.comp (auxDef_3737 δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (aux_eq_lem_15089 _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := aux_lem_14106 δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end aux_sym_4249.AuxNs2399
