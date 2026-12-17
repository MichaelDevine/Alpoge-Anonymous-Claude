module

public import Proofs.Measure.MeasureMatrixSubgroup8
public import Proofs.Measure.MeasureMatrixZmodDefs2
public import Proofs.Measure.MeasureFilterEnnrealEq10
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Topology.TendstoNhdsFilterEq6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section Sums
variable {K : Type} [Field K] {M N P : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev auxDef_2765 (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ :=
  ⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (A i)

private theorem aux_eq_lem_12957 {μ : Type} [Fintype μ] {A B : M.Sub μ} (h : A ≤ B)
    (h' : aux_sym_3844.aux_sym_6360 B = aux_sym_3844.aux_sym_6360 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (aux_sym_3844.aux_sym_4351 hlt).ne' h'

omit [Fintype ι] in
theorem le_of_matrix_lem_66 (c : aux_sym_3844.AuxStruct334 M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (auxDef_2765 t fun i => c.aux_sym_8744 Unit (A i)) ≤ aux_sym_3844.aux_sym_6360 (auxDef_2765 t A) := by
  rw [← c.aux_sym_6370 κ (auxDef_2765 t A)]
  refine aux_sym_3844.aux_sym_4351.monotone (iSup_le fun i => (c.map_le _ (A i)).trans ((c.aux_sym_8744 κ).mono ?_))
  exact le_iSup (fun j => AuxStruct26.Sub.aux_sym_139 (fun k => t k j) (A j)) i

omit [Fintype ι] in
theorem eq_of_matrix_lem_453 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι)
    (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (auxDef_2765 (t.submatrix r s) (A ∘ s)) = aux_sym_3844.aux_sym_6360 (auxDef_2765 t A) := by
  classical
  have hsum : auxDef_2765 (t.submatrix r s) (A ∘ s) = (auxDef_2765 t A).map (aux_sym_10991 K r) := by
    rw [auxDef_2765, auxDef_2765, aux_sym_3844.i_sup_eq_of_matrix_lem, ← s.surjective.iSup_comp]
    refine iSup_congr fun i => ?_
    rw [AuxStruct26.Sub.aux_sym_139, AuxStruct26.Sub.aux_sym_139, AuxStruct26.Sub.aux_eq_lem_195]
    congr 1
    ext k' u
    simp [aux_sym_10991, Matrix.mul_apply]
  have aux_sym_9291 : aux_sym_10991 K r.symm * aux_sym_10991 K r = 1 := by rw [aux_eq_lem_16193, r.self_comp_symm, aux_eq_lem_6557]
  rw [hsum, aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_10991 K r) (auxDef_2765 t A), AuxStruct26.Sub.eq_of_matrix_lem_11 aux_sym_9291, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398,
    add_zero]

theorem aux_eq_lem_1674 (c : aux_sym_3844.AuxStruct334 M N) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A)
    {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = c.aux_sym_8744 Unit U) {A : M.Sub κ}
    (hA : AuxStruct26.AuxNs457 𝒰 κ A) : φ.app κ A = c.aux_sym_8744 κ A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot ι => rw [AuxStruct26.Hom.aux_sym_7875, aux_sym_3844.AuxStruct334.aux_eq_lem_2362]
  | inf _ _ hA hB =>
    refine (aux_eq_lem_12957 ?_ (by rw [hφ, c.aux_sym_6370])).symm
    rw [φ.aux_eq_lem_2067, hA, hB]
    exact le_inf ((c.aux_sym_8744 _).mono inf_le_left) ((c.aux_sym_8744 _).mono inf_le_right)
  | sup _ _ hA hB =>
    refine aux_eq_lem_12957 ?_ (by rw [hφ, c.aux_sym_6370])
    rw [φ.aux_sym_1511, hA, hB]
    exact sup_le ((c.aux_sym_8744 _).mono le_sup_left) ((c.aux_sym_8744 _).mono le_sup_right)
  | map t _ hA =>
    exact aux_eq_lem_12957 (by rw [φ.aux_sym_2216, hA]; exact c.map_le t _) (by rw [hφ, c.aux_sym_6370])
  | comap t _ hB =>
    exact (aux_eq_lem_12957 (by rw [φ.matrix_fld_24, hB]; exact c.le_comap t _) (by rw [hφ, c.aux_sym_6370])).symm

theorem eq_of_matrix_lem_254 (c : aux_sym_3844.AuxStruct334 M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.aux_sym_995 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      aux_sym_3844.aux_sym_6360 (auxDef_2765 t fun i => c.aux_sym_8744 Unit (A i)) = aux_sym_3844.aux_sym_6360 (auxDef_2765 t A)) :
    ∃ φ : M.toAuxStruct26.Hom N.toAuxStruct26, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.aux_sym_8744 κ A := by
  classical
  let V : Option 𝒰 → M.Sub Unit := fun o => o.elim ⊤ Subtype.val
  obtain ⟨φ, h_step_19384, hφ⟩ := aux_sym_3844.aux_lem_83 M N V (fun o => c.aux_sym_8744 Unit (V o)) rfl (c.aux_sym_6579 Unit)
    (fun ι _ => Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (aux_sym_3844.aux_sym_995.mono fun u hu =>
      aux_sym_3844.aux_sym_7752 (.gen ⟨some ⟨u, hu⟩, rfl⟩))))
    fun {ι κ} _ _ a t => by
      let e := (Fintype.equivFin ι).symm
      let f := (Fintype.equivFin κ).symm
      have hl := h _ _ (t.submatrix f e) (fun i => V (a (e i))) fun i => by
        rcases a (e i) with _ | ⟨u, hu⟩; exacts [top, hu]
      exact (eq_of_matrix_lem_453 f e t fun i => V (a i)).symm.trans
        (hl.symm.trans (eq_of_matrix_lem_453 f e t fun i => c.aux_sym_8744 Unit (V (a i))))
  refine ⟨φ, fun κ _ A => AuxStruct315.aux_eq_lem_7791 (s := {B | AuxStruct26.AuxNs457 𝒰 κ B}) (f := φ.app κ)
    (g := c.aux_sym_8744 κ) (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (aux_sym_3844.aux_eq_lem_5989 φ (hφ κ) A B).le)
    (AuxStruct315.aux_le_lem_8386 (c.aux_sym_8744 κ).monotone fun A B _ => by
      simp only [aux_sym_3844.aux_eq_lem_4150, c.aux_sym_6370, le_refl])
    (fun B hB => aux_eq_lem_1674 c φ hφ (fun U hU => h_step_19384 (some ⟨U, hU⟩)) hB) A⟩

abbrev matrixDef_346 (M : aux_sym_3844.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def auxDef_13204 (d : aux_sym_3844.AuxStruct334 M N) (q : matrixDef_346 M) : ℝ :=
  aux_sym_3844.aux_sym_6360 (auxDef_2765 q.2.2.1 fun i => d.aux_sym_8744 Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → aux_sym_3844.{0} K} {Ω : aux_sym_3844.{0} K} (U : AuxStruct134 𝒰 N' Ω)
theorem AuxStruct134.eq_of_matrix_lem_475 (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => auxDef_2765 t fun k => A k i) = auxDef_2765 t fun k => U.cls Unit (A k) := by
  classical
  have key : ∀ (B : ι → ∀ i, (N' i).Sub κ) (s : Finset ι),
      U.cls κ (fun i => s.sup fun k => B k i) = s.sup fun k => U.cls κ (B k) := by
    intro B s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using U.aux_eq_lem_16212 κ
    | insert k s _ ih => simp only [Finset.sup_insert]; rw [U.aux_sym_7061, ih]
  simp only [auxDef_2765, ← Finset.sup_univ_eq_iSup]
  rw [key]
  exact congrArg _ (funext fun k => U.aux_sym_2229 _ _)

end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem tendsto_nhds_exists_lem_13 (O : AuxNs12 K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → AuxNs12 K G)
    (d : ∀ i, AuxNs1852 O.a (O' i).a) : ∃ (Ω : AuxNs12 K G) (D : AuxNs1852 O.a Ω.a),
      (∀ x x', (∀ i, aux_sym_6440.aux_sym_9799 ((d i).aux_sym_4638 x) ((d i).aux_sym_4638 x')) → aux_sym_6440.aux_sym_9799 (D.aux_sym_4638 x) (D.aux_sym_4638 x')) ∧
      ∀ q, Tendsto (fun i => auxDef_13204 (d i).toAuxStruct334 q) 𝒰 (𝓝 (auxDef_13204 D.toAuxStruct334 q)) := by
  have aux_sym_3753 : ∀ i, (O' i).M.aux_sym_127 = 1 := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := aux_exists_lem_164 𝒰 (fun i => (O' i).M) aux_sym_3753
  obtain ⟨a, ha⟩ := U.aux_lem_23046 aux_sym_3753 (fun _ => ⊤) (fun _ => .of_forall fun _ => Subgroup.mem_top _)
    fun i => (O' i).a.comp (⊤ : Subgroup G).subtype
  obtain ⟨D, hgr, h_step_5932⟩ := U.aux_eq_lem_3795 aux_sym_3753 Set.univ Filter.univ_mem fun i _ => (d i).toAuxStruct334
  have hD : ∀ ι [Fintype ι] (S : O.M.Sub ι), D.aux_sym_8744 ι S = U.cls ι fun i => (d i).aux_sym_8744 ι S :=
    fun ι _ S => hgr ι S (fun i => (d i).aux_sym_8744 ι S) fun _ _ => rfl
  refine ⟨⟨Ω, a, U.aux_sym_127 aux_sym_3753⟩, ⟨D, fun g ι _ S => ?_⟩, fun y y' hy => ?_, fun q => ?_⟩
  · rw [hD, hD]
    exact ha g ι _ _ (.of_forall fun i => ⟨Subgroup.mem_top g, (d i).aux_sym_2144 g ι S⟩)
  · obtain ⟨ht, e⟩ := h_step_5932 y _ fun _ _ => rfl
    obtain ⟨ht', e'⟩ := h_step_5932 y' _ fun _ _ => rfl
    have hz := U.of_nnreal_lem_300 aux_sym_3753 0 ht
    simp only [aux_sym_10020.nnreal_eq_zero_lem_2] at hz
    show D.aux_sym_4638 y ⊞₂ D.aux_sym_4638 y' = 0
    rw [e, e', ← U.aux_eq_lem_11431 aux_sym_3753 ht ht', ← hz]
    exact congrArg _ (funext hy)
  · obtain ⟨m, n, t, A⟩ := q
    simp only [auxDef_13204, hD Unit]
    rw [← U.eq_of_matrix_lem_475 t fun k i => (d i).aux_sym_8744 Unit (A k), U.aux_sym_3656]
    refine tendsto_nhds_lem_109 𝒰 (C := m) (.of_forall fun i => abs_le.2 ⟨(neg_nonpos.2 m.cast_nonneg).trans
      ENNReal.toReal_nonneg, (aux_sym_3844.aux_sym_4351.monotone le_top).trans_eq ?_⟩)
    rw [aux_sym_3844.aux_eq_lem_930, aux_sym_3753]
    simp

theorem aux_le_lem_170 (O : AuxNs12 K G) {I : Type} [Nonempty I] (O' : I → AuxNs12 K G)
    (d : ∀ i, AuxNs1852 O.a (O' i).a) (dir : Directed (· ≥ ·) fun i => auxDef_13204 (d i).toAuxStruct334) :
    ∃ (Ω : AuxNs12 K G) (D : AuxNs1852 O.a Ω.a),
      (∀ x x', (∀ i, aux_sym_6440.aux_sym_9799 ((d i).aux_sym_4638 x) ((d i).aux_sym_4638 x')) → aux_sym_6440.aux_sym_9799 (D.aux_sym_4638 x) (D.aux_sym_4638 x')) ∧
      ∀ i, auxDef_13204 D.toAuxStruct334 ≤ auxDef_13204 (d i).toAuxStruct334 := by
  let L := fun i => auxDef_13204 (d i).toAuxStruct334
  let F : Filter I := ⨅ i, 𝓟 {j | L j ≤ L i}
  have : F.NeBot := by
    refine iInf_neBot_of_directed' (fun i i' => ?_)
      fun i => principal_neBot_iff.2 ⟨i, le_refl (L i)⟩
    obtain ⟨k, hk, hk'⟩ := dir i i'
    exact ⟨k, principal_mono.2 fun j hj => le_trans hj hk,
      principal_mono.2 fun j hj => le_trans hj hk'⟩
  obtain ⟨Ω, D, h_step_19063, hlim⟩ := tendsto_nhds_exists_lem_13 O (Ultrafilter.of F) O' d
  refine ⟨Ω, D, h_step_19063, fun i q => le_of_tendsto (hlim q) ?_⟩
  exact mem_of_superset (Ultrafilter.of_le F (mem_iInf_of_mem i (mem_principal_self _)))
    fun j (hj : L j ≤ L i) => hj q

private theorem aux_lem_393 {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) :
    ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s (fun c hc hch y hy => h c hc hch y hy) x hx
  exact ⟨m, hm.1, fun y hy h_step_50446 => hm.2 hy h_step_50446⟩

theorem aux_eq_lem_5256 (O : AuxNs12 K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, aux_sym_6440.aux_sym_9799 (x j) (x' j)) :
    ∃ (O₁ : AuxNs12 K G) (d : AuxNs1852 O.a O₁.a), (∀ j, aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (x j)) (d.aux_sym_4638 (x' j))) ∧
      ∀ (O₂ : AuxNs12 K G) (c : AuxNs1852 O₁.a O₂.a),
        (∀ j, aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 (d.aux_sym_4638 (x j))) (c.aux_sym_4638 (d.aux_sym_4638 (x' j)))) →
        auxDef_13204 (d.trans c).toAuxStruct334 = auxDef_13204 d.toAuxStruct334 := by
  let S : Set (matrixDef_346 O.M → ℝ) := {f | ∃ (O₁ : AuxNs12 K G) (d : AuxNs1852 O.a O₁.a),
    (∀ j, aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (x j)) (d.aux_sym_4638 (x' j))) ∧ auxDef_13204 d.toAuxStruct334 = f}
  obtain ⟨f, ⟨O₁, d, hd, rfl⟩, aux_sym_2099⟩ := aux_lem_393 S ⟨_, O, (AuxNs651.aux_sym_169 O.a).aux_sym_10573, h, rfl⟩
    fun c hc hch y hy => by
    choose O' d hd e using fun z : c => hc z.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have dir : Directed (· ≥ ·) fun z : c => auxDef_13204 (d z).toAuxStruct334 := by
      simp only [e]
      exact hch.directedOn.directed_val
    obtain ⟨Ω, D, h_step_19063, hle⟩ := aux_le_lem_170 O O' d dir
    exact ⟨_, ⟨Ω, D, fun j => h_step_19063 _ _ fun z => hd z j, rfl⟩,
      fun z hz => (hle ⟨z, hz⟩).trans_eq (e ⟨z, hz⟩)⟩
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have hle : auxDef_13204 (d.trans c).toAuxStruct334 ≤ auxDef_13204 d.toAuxStruct334 := fun q =>
    le_of_matrix_lem_66 c.toAuxStruct334 q.2.2.1 fun i => d.aux_sym_8744 Unit (q.2.2.2 i)
  exact le_antisymm hle (aux_sym_2099 _ ⟨O₂, d.trans c, hc, rfl⟩ hle)

end aux_sym_4249.aux_sym_1256
