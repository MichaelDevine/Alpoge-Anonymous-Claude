module

public import Proofs.Measure.MeasureMatrixSubgroup2
public import Proofs.Measure.MeasureMatrixLinearMapDefs
public import Proofs.Measure.MeasureFilterEnnrealEq5
public import Proofs.Matrix.MatrixLinearMapRingHom11
public import Proofs.Topology.TendstoNhdsFilterLe6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section Sums
variable {K : Type} [Field K] {M N P : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev auxDef_2765 (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (A i)

omit [Fintype ι] in
theorem le_of_matrix_lem_66 (c : aux_sym_3844.AuxStruct334 M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (auxDef_2765 t fun i => c.aux_sym_8744 Unit (A i)) ≤ aux_sym_3844.aux_sym_6360 (auxDef_2765 t A) := by
  rw [← c.aux_sym_6370 κ]
  exact aux_sym_3844.aux_sym_4351.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.aux_sym_8744 κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem eq_of_matrix_lem_453 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : aux_sym_3844.aux_sym_6360 (auxDef_2765 (t.submatrix r s) (A ∘ s)) = aux_sym_3844.aux_sym_6360 (auxDef_2765 t A) := by
  classical
  have ker : AuxStruct26.Sub.aux_sym_254 (matrixDef_26 K r) (⊥ : M.Sub κ') = ⊥ :=
    AuxStruct26.Sub.eq_of_matrix_lem_11 (s := matrixDef_26 K r.symm) (by ext i j; simp [eq_of_matrix_lem_103, matrixDef_26, Matrix.one_apply, eq_comm])
  rw [aux_sym_3844.eq_of_matrix_lem_354 (matrixDef_26 K r) (auxDef_2765 t A), ker, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]
  congr 1
  rw [auxDef_2765, auxDef_2765, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (AuxStruct26.Sub.map (matrixDef_26 K r)) (AuxStruct26.Sub.of_matrix_lem_4 _) (AuxStruct26.Sub.eq_of_matrix_lem_14 _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, AuxStruct26.Sub.matrix_eq_lem_286]
  congr 1
  funext k
  simp [matrixDef_26, Matrix.mulVec, dotProduct]

theorem aux_eq_lem_1674 (c : aux_sym_3844.AuxStruct334 M N) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.aux_sym_8744 Unit U) {A : M.Sub κ} (hA : AuxStruct26.AuxNs457 𝒰 κ A) : φ.app κ A = c.aux_sym_8744 κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.aux_sym_8744 ι A → φ.app ι A = c.aux_sym_8744 ι A :=
    fun h => AuxStruct315.aux_eq_lem_1841 (L := N.Sub _) h ((c.aux_sym_6370 _ _).trans (hφ _ _).symm).le
  have aux_sym_4252 : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.aux_sym_8744 ι A ≤ φ.app ι A → φ.app ι A = c.aux_sym_8744 ι A :=
    fun h => (AuxStruct315.aux_eq_lem_1841 (L := N.Sub _) h ((hφ _ _).trans (c.aux_sym_6370 _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.aux_sym_7875]; exact bot_le)
  | inf _ _ x y => exact aux_sym_4252 (by rw [φ.aux_eq_lem_2067, x, y]; exact (c.aux_sym_8744 _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.aux_sym_1511, x, y]; exact (c.aux_sym_8744 _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.aux_sym_2216, x]; exact c.map_le t _)
  | comap t _ x => exact aux_sym_4252 (by rw [φ.matrix_fld_24, x]; exact c.le_comap t _)

theorem eq_of_matrix_lem_254 (c : aux_sym_3844.AuxStruct334 M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.aux_sym_995 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      aux_sym_3844.aux_sym_6360 (auxDef_2765 t fun i => c.aux_sym_8744 Unit (A i)) = aux_sym_3844.aux_sym_6360 (auxDef_2765 t A)) :
    ∃ φ : M.toAuxStruct26.Hom N.toAuxStruct26, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.aux_sym_8744 κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, aux_sym_6360⟩ := aux_sym_3844.aux_lem_83 M N U (fun x => c.aux_sym_8744 Unit (U x)) rfl (c.aux_sym_6579 Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← eq_of_matrix_lem_453 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← eq_of_matrix_lem_453 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => AuxStruct315.aux_eq_lem_7791 (L := M.Sub κ) (L' := N.Sub κ) (s := {A | AuxStruct26.AuxNs457 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (aux_sym_3844.aux_eq_lem_5989 φ (aux_sym_6360 κ) A B).le)
    (AuxStruct315.aux_le_lem_4863 (c.aux_sym_8744 κ).mono (c.aux_sym_6370 κ)) fun A hA => aux_eq_lem_1674 c φ aux_sym_6360 (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev matrixDef_346 (M : aux_sym_3844.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def auxDef_13204 (d : aux_sym_3844.AuxStruct334 M N) (q : matrixDef_346 M) : ℝ := aux_sym_3844.aux_sym_6360 (auxDef_2765 q.2.2.1 fun i => d.aux_sym_8744 Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → aux_sym_3844.{0} K} {Ω : aux_sym_3844.{0} K} (U : AuxStruct134 𝒰 N' Ω)
theorem AuxStruct134.eq_of_matrix_lem_475 (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => auxDef_2765 t fun k => A k i) = auxDef_2765 t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.aux_sym_2229 (0 : Matrix κ κ K) ⊥
    simp only [AuxStruct26.Sub.matrix_eq_lem_244] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => AuxStruct26.Sub.aux_sym_139 (fun l => t l k) (A k i))
    (U.cls κ) (U.aux_sym_7061 κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.aux_sym_2229 _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem tendsto_nhds_exists_lem_13 (O : AuxNs12 K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → AuxNs12 K G)
    (d : ∀ i, AuxNs1852 O.a (O' i).a) : ∃ (Ω : AuxNs12 K G) (D : AuxNs1852 O.a Ω.a),
      (∀ x x', (∀ i, aux_sym_6440.aux_sym_9799 ((d i).aux_sym_4638 x) ((d i).aux_sym_4638 x')) → aux_sym_6440.aux_sym_9799 (D.aux_sym_4638 x) (D.aux_sym_4638 x')) ∧
      ∀ q, Tendsto (fun i => auxDef_13204 (d i).toAuxStruct334 q) 𝒰 (𝓝 (auxDef_13204 D.toAuxStruct334 q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := aux_exists_lem_164 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.aux_lem_23046 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, aux_sym_8744, aux_sym_4638⟩ := U.aux_eq_lem_3795 one Set.univ univ_mem fun i _ => (d i).toAuxStruct334
  have h_step_44966 : ∀ κ [Fintype κ] S, D.aux_sym_8744 κ S = U.cls κ fun i => (d i).aux_sym_8744 κ S := fun κ _ S => aux_sym_8744 κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.aux_sym_127 one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' aux_sym_2786 => ?_, fun q => ?_⟩
  · rw [h_step_44966, h_step_44966]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).aux_sym_2144 g κ S⟩)
  · obtain ⟨aux_sym_4382, ex⟩ := aux_sym_4638 x (fun i => (d i).aux_sym_4638 x) fun _ _ => rfl
    obtain ⟨h_step_28338, ex'⟩ := aux_sym_4638 x' (fun i => (d i).aux_sym_4638 x') fun _ _ => rfl
    have zero := U.of_nnreal_lem_300 one 0 aux_sym_4382
    simp only [aux_sym_10020.nnreal_eq_zero_lem_2] at zero
    change D.aux_sym_4638 x ⊞₂ D.aux_sym_4638 x' = 0
    rw [ex, ex', ← U.aux_eq_lem_11431 one aux_sym_4382 h_step_28338, ← zero]
    exact congrArg _ (funext aux_sym_2786)
  · have e : auxDef_13204 D q = aux_sym_10758 𝒰 fun i => auxDef_13204 (d i).toAuxStruct334 q := by
      simp only [auxDef_13204, h_step_44966]
      rw [← U.eq_of_matrix_lem_475, U.aux_sym_3656]
    rw [e]
    refine tendsto_nhds_lem_109 𝒰 (C := aux_sym_3844.aux_sym_6360 (auxDef_2765 q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ auxDef_13204 (d i).toAuxStruct334 q from ENNReal.toReal_nonneg)]
    exact le_of_matrix_lem_66 _ _ _

theorem aux_le_lem_170 (O : AuxNs12 K G) {I : Type} [Nonempty I] (O' : I → AuxNs12 K G) (d : ∀ i, AuxNs1852 O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => auxDef_13204 (d i).toAuxStruct334) : ∃ (Ω : AuxNs12 K G) (D : AuxNs1852 O.a Ω.a),
      (∀ x x', (∀ i, aux_sym_6440.aux_sym_9799 ((d i).aux_sym_4638 x) ((d i).aux_sym_4638 x')) → aux_sym_6440.aux_sym_9799 (D.aux_sym_4638 x) (D.aux_sym_4638 x')) ∧
      ∀ i, auxDef_13204 D.toAuxStruct334 ≤ auxDef_13204 (d i).toAuxStruct334 := by
  let _ : Preorder I := .lift fun i => auxDef_13204 (d i).toAuxStruct334
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, aux_sym_2786, lim⟩ := tendsto_nhds_exists_lem_13 O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, aux_sym_2786, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem aux_lem_393 {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem aux_eq_lem_5256 (O : AuxNs12 K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, aux_sym_6440.aux_sym_9799 (x j) (x' j)) :
    ∃ (O₁ : AuxNs12 K G) (d : AuxNs1852 O.a O₁.a), (∀ j, aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (x j)) (d.aux_sym_4638 (x' j))) ∧
      ∀ (O₂ : AuxNs12 K G) (c : AuxNs1852 O₁.a O₂.a), (∀ j, aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 (d.aux_sym_4638 (x j))) (c.aux_sym_4638 (d.aux_sym_4638 (x' j)))) →
        auxDef_13204 (d.trans c).toAuxStruct334 = auxDef_13204 d.toAuxStruct334 := by
  let s : Set (matrixDef_346 O.M → ℝ) := {r | ∃ (O₁ : AuxNs12 K G) (d : AuxNs1852 O.a O₁.a),
    (∀ j, aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (x j)) (d.aux_sym_4638 (x' j))) ∧ auxDef_13204 d.toAuxStruct334 = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, aux_sym_2786, le⟩ := aux_le_lem_170 O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => aux_sym_2786 _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := aux_lem_393 s ⟨_, O, (AuxNs651.aux_sym_169 O.a).aux_sym_10573, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : auxDef_13204 (d.trans c).toAuxStruct334 ≤ auxDef_13204 d.toAuxStruct334 := fun q => le_of_matrix_lem_66 c.toAuxStruct334 _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end aux_sym_4249.aux_sym_1256
