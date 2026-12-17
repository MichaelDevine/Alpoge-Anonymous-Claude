module

public import Proofs.Topology.TendstoNhdsFilterLe26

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

theorem tendsto_nhds_lem_109 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (aux_sym_10758 𝒰 a)) :=
  Ultrafilter.le_nhds_lim (𝒰.map a)

theorem aux_eq_lem_10922 (c : ℝ≥0∞) : aux_sym_10758 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_nhds_lem_109 𝒰 _) tendsto_const_nhds

theorem eq_of_ennreal_nnreal_lem_3 (a b : I → ℝ≥0∞) : aux_sym_10758 𝒰 (fun i => a i + b i) = aux_sym_10758 𝒰 a + aux_sym_10758 𝒰 b :=
  tendsto_nhds_unique (tendsto_nhds_lem_109 𝒰 _) ((tendsto_nhds_lem_109 𝒰 a).add (tendsto_nhds_lem_109 𝒰 b))

variable (M : I → AuxStruct318.{u} R)

def ennrealNnrealDef_5 {ι : Type} [Fintype ι] (X Y : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub ι) : ℝ≥0∞ :=
  aux_sym_10758 𝒰 fun i => (M i).rel (auxDef_8670 X i) (auxDef_8670 Y i)

section Comp
variable {N : I → AuxStruct26.{u} R}

private theorem aux_sym_149 {A : (AuxStruct26.aux_decl_151 N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : submoduleLinearMapComapDef_3 S = A) :
    auxDef_8670 A = S := by
  subst h; exact aux_eq_lem_2973 S

private theorem aux_lem_23831 {A B : (AuxStruct26.aux_decl_151 N).Sub ι} (h : A ≤ B) : auxDef_8670 A ≤ auxDef_8670 B :=
  aux_iff_lem_490.1 (by rwa [aux_eq_lem_7597, aux_eq_lem_7597])

private theorem aux_eq_lem_3096 (A B : (AuxStruct26.aux_decl_151 N).Sub ι) : auxDef_8670 (A ⊓ B) = auxDef_8670 A ⊓ auxDef_8670 B :=
  aux_sym_149 (by rw [aux_eq_lem_10084, aux_eq_lem_7597, aux_eq_lem_7597])

private theorem eq_of_matrix_lem_76 (t : Matrix κ ι R) (A : (AuxStruct26.aux_decl_151 N).Sub ι) (B : (AuxStruct26.aux_decl_151 N).Sub κ) :
    auxDef_8670 (A.map t ⊔ B) = fun i => (auxDef_8670 A i).map t ⊔ auxDef_8670 B i := by
  refine aux_sym_149 ?_
  change submoduleLinearMapComapDef_3 ((fun i => (auxDef_8670 A i).map t) ⊔ auxDef_8670 B) = _
  rw [aux_eq_lem_9237, eq_of_matrix_lem_442, aux_eq_lem_7597, aux_eq_lem_7597]

private theorem eq_of_matrix_lem_159 (t : Matrix κ ι R) (B : (AuxStruct26.aux_decl_151 N).Sub κ) :
    auxDef_8670 (B.aux_sym_254 t) = fun i => (auxDef_8670 B i).aux_sym_254 t :=
  aux_sym_149 (by rw [eq_of_matrix_lem_751, aux_eq_lem_7597])
end Comp

theorem aux_eq_lem_3209 (S T : ∀ i, (M i).toAuxStruct26.Sub ι) :
    ennrealNnrealDef_5 𝒰 M (submoduleLinearMapComapDef_3 S) (submoduleLinearMapComapDef_3 T) = aux_sym_10758 𝒰 fun i => (M i).rel (S i) (T i) := by
  simp only [ennrealNnrealDef_5, aux_eq_lem_2973]

theorem aux_lem_13277 : MatrixEnnrealNnrealStruct (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26) (ennrealNnrealDef_5 𝒰 M) :=
  ⟨fun h => by simp only [ennrealNnrealDef_5, fun i => (M i).aux_sym_7315 (aux_lem_23831 h i), aux_eq_lem_10922],
    fun _ _ => by simp only [ennrealNnrealDef_5, aux_eq_lem_3096, Pi.inf_apply, AuxStruct318.fld_2898],
    fun h h' => by
      simp only [ennrealNnrealDef_5, ← eq_of_ennreal_nnreal_lem_3, fun i => (M i).rel_add (aux_lem_23831 h i) (aux_lem_23831 h' i)],
    fun _ _ _ => by simp only [ennrealNnrealDef_5, eq_of_matrix_lem_76, eq_of_matrix_lem_159, AuxStruct318.rel_map]⟩

def auxDef_4866 : AuxStruct318.{u} R := .aux_decl_157 _ (ennrealNnrealDef_5 𝒰 M) (aux_lem_13277 𝒰 M)
end Ultra

section Closure
variable {M : AuxStruct26.{u} R} {Q : AuxStruct318.{u} R} (φ : M.Hom Q.toAuxStruct26)

theorem aux_lem_28801 : MatrixEnnrealNnrealStruct M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.aux_sym_7315 (φ.mono h), fun _ _ => by simp only [Hom.aux_eq_lem_2067, AuxStruct318.fld_2898],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'),
    fun _ _ _ => by simp only [Hom.aux_sym_1511, Hom.aux_sym_2216, Hom.matrix_fld_24, AuxStruct318.rel_map]⟩

def AuxNs2594 (X : Q.toAuxStruct26.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def submoduleDef_70 (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], AuxNs2594 φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem aux_iff_lem_1513 [i : Fintype ι] {X : Q.toAuxStruct26.Sub ι} : X.1 ∈ submoduleDef_70 φ ι ↔ AuxNs2594 φ X := by
  exact ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

theorem aux_lem_3586 (A : M.Sub ι) : AuxNs2594 φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem aux_lem_17377 : MatrixSubmoduleComapStruct R Q.W (submoduleDef_70 φ) := by
  constructor
  · intro ι _
    exact (aux_iff_lem_1513 (X := ⊥)).2 (φ.aux_sym_7875 (ι := ι) ▸ aux_lem_3586 φ ⊥)
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (aux_iff_lem_1513 (X := ⟨A, hA.1⟩ ⊓ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊓ b n, (tendsto_nhds_lem_5 ha hb).congr fun n => (φ.aux_eq_lem_2067 _ _).symm⟩
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (aux_iff_lem_1513 (X := ⟨A, hA.1⟩ ⊔ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊔ b n, (tendsto_nhds_lem_2 ha hb).congr fun n => (φ.aux_sym_1511 _ _).symm⟩
  · intro ι κ _ _ t A hA
    obtain ⟨a, ha⟩ := hA.2
    exact (aux_iff_lem_1513 (X := Sub.map t ⟨A, hA.1⟩)).2
      ⟨fun n => (a n).map t, (tendsto_nhds_of_matrix_lem t ha).congr fun n => (φ.aux_sym_2216 t _).symm⟩
  · intro ι κ _ _ t B hB
    obtain ⟨b, hb⟩ := hB.2
    exact (aux_iff_lem_1513 (X := Sub.aux_sym_254 t ⟨B, hB.1⟩)).2
      ⟨fun n => (b n).aux_sym_254 t, (tendsto_nhds_of_matrix_lem_2 t hb).congr fun n => (φ.matrix_fld_24 t _).symm⟩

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
  obtain ⟨A, hA⟩ := (aux_iff_lem_1513 (φ := φ) (X := (auxDef_2387 φ).app ι X)).1 X.2
  obtain ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  exact ⟨A n, Metric.mem_eball.1 hn⟩

theorem of_tendsto_filter_lem_5 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans
    (h.comp tendsto_snd).uniformity_symm

theorem of_tendsto_nhds_lem_18 (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (auxDef_6992 φ).AuxNs416 := by
  refine of_tendsto_nhds_lem_20 fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => aux_lem_14106 φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have h_step_42453 : Tendsto (fun n => (φ.app ι (A n), (auxDef_2387 φ).app ι (X n))) atTop
      (uniformity _) := by
    refine uniformity_basis_edist.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)]
      with n hn using (hA n).trans hn
  have h_step_18364 : CauchySeq fun n => (auxDef_2387 φ).app ι (X n) :=
    (aux_iff_lem_24 (M := Q)).2 ((aux_iff_lem_24 (M := auxDef_6992 φ)).1 hX)
  obtain ⟨Y, hY⟩ := h ι A (of_tendsto_filter_lem_5 h_step_18364 h_step_42453)
  exact ⟨⟨Y.1, (aux_iff_lem_1513 (X := Y)).2 ⟨A, hY⟩⟩,
    (tendsto_nhds_iff_of_filter_lem (M := auxDef_6992 φ)).2 ((tendsto_nhds_iff_of_filter_lem (M := Q)).1 (hY.congr_uniformity h_step_42453))⟩
end Closure

def aux_decl_431 (𝒰 : Ultrafilter ℕ) (M : AuxStruct318.{u} R) : M.toAuxStruct26.Hom (auxDef_4866 𝒰 fun _ => M).toAuxStruct26 :=
  Hom.auxDef_12505 fun _ => Hom.aux_decl_6 M.toAuxStruct26

private theorem aux_eq_lem_15635 (𝒰 : Ultrafilter ℕ) (M : AuxStruct318.{u} R) (A : M.toAuxStruct26.Sub ι) :
    (aux_decl_431 𝒰 M).app ι A = submoduleLinearMapComapDef_3 fun _ => A :=
  Hom.aux_eq_lem_13350 _ A

theorem aux_eq_lem_15089 (𝒰 : Ultrafilter ℕ) (M : AuxStruct318.{u} R) (A B : M.toAuxStruct26.Sub ι) :
    (auxDef_4866 𝒰 fun _ => M).rel ((aux_decl_431 𝒰 M).app ι A) ((aux_decl_431 𝒰 M).app ι B) = M.rel A B := by
  change ennrealNnrealDef_5 𝒰 (fun _ => M) _ _ = _
  rw [aux_eq_lem_15635, aux_eq_lem_15635, aux_eq_lem_3209, aux_eq_lem_10922]

theorem tendsto_nhds_lem_115 {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : AuxStruct318.{u} R}
    {A : ℕ → M.toAuxStruct26.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (auxDef_4866 𝒰 fun _ => M).toAuxStruct26.Sub ι) (fun n => (aux_decl_431 𝒰 M).app ι (A n)) atTop
      (𝓝 (submoduleLinearMapComapDef_3 A)) := by
  refine (tendsto_nhds_iff_of_filter_lem (M := auxDef_4866 𝒰 fun _ => M)).2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := aux_iff_lem_24.1 hA (ε / 2) (ENNReal.half_pos hε.ne')
  have aux_sym_398 : ∀ᶠ i in (𝒰 : Filter ℕ), k ≤ i := h𝒰 (eventually_ge_atTop k)
  filter_upwards [eventually_ge_atTop k] with n hn
  change ennrealNnrealDef_5 𝒰 (fun _ => M) _ _ + ennrealNnrealDef_5 𝒰 (fun _ => M) _ _ ≤ ε
  rw [aux_eq_lem_15635, aux_eq_lem_3209, aux_eq_lem_3209, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_tendsto (tendsto_nhds_lem_109 𝒰 _) (aux_sym_398.mono fun i hi => hk n hn i hi))
    (le_of_tendsto (tendsto_nhds_lem_109 𝒰 _) (aux_sym_398.mono fun i hi => hk i hi n hn))

theorem aux_lem_5432 (M : AuxStruct318.{u} R) : ∃ (N : AuxStruct328.{u} R) (φ : M.toAuxStruct26.Hom N.toAuxStruct26),
    (∀ ι [Fintype ι] (B : N.toAuxStruct26.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toAuxStruct26.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc : (auxDef_6992 (aux_decl_431 𝒰 M)).AuxNs416 := by
    refine of_tendsto_nhds_lem_18 _ fun ι _ A hA => ⟨_, tendsto_nhds_lem_115 h𝒰 ?_⟩
    rw [aux_iff_lem_24] at hA ⊢
    simpa only [aux_eq_lem_15089] using hA
  obtain ⟨N, ψ, hs, hr⟩ := aux_lem_6750 _ hc
  refine ⟨N, ψ.comp (auxDef_3737 (aux_decl_431 𝒰 M)), fun ι _ B ε hε => ?_, fun ι _ A B => ?_⟩
  · obtain ⟨X, rfl⟩ := hs ι B
    obtain ⟨A, hA⟩ := aux_lem_14106 (aux_decl_431 𝒰 M) X hε
    refine ⟨A, ?_⟩
    rw [aux_eq_lem_3077] at hA ⊢
    exact (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA
  · exact (hr ι _ _).trans (aux_eq_lem_15089 𝒰 M A B)

end aux_sym_4249.AuxNs2399
