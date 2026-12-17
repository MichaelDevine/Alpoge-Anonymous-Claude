module
public import Proofs.Matrix.MatrixSubmoduleIdealEqZero
import Proofs.Measure.MeasureIntegrableMatrixDefs2
import Proofs.Measure.MeasureMatrixTendstoMem3

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_9833.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]

theorem AuxNs3803.aux_lem_23046 {B : AuxNs281 𝔽 O M P 𝔓} (l : AuxNs3803 B) (a : B.T.AuxStruct247 Γ)
    (aux_sym_9255 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.aux_decl_385 t S) = B.aux_decl_385 t (a.app g S)) :
    ∃ aux_sym_5446 : aux_sym_3844.AuxStruct247 Γ l.N, ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above ((aux_sym_5446.hom g).app κ X) = a.app g (l.above X) := by
  have hC : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above X ∈ B.T.C κ :=
    fun X => ((l.range _).1 ⟨X, rfl⟩).1
  have aux_sym_8976 : ∀ (g : Γ) {κ : Type} [Fintype κ],
      a.app g (MatrixAlgHomNs2.low B.T κ) = MatrixAlgHomNs2.low B.T κ := by
    intro g κ _
    exact a.aux_eq_lem_2090 g 1
  have hR : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), ∃ Y, l.above Y = a.app g (l.above X) := by
    intro g κ _ X
    obtain ⟨hX, hlo, hhi⟩ := (l.range (l.above X)).1 ⟨X, rfl⟩
    refine (l.range _).2 ⟨a.mem g _ hX, ?_, ?_⟩
    · have h := (a.aux_sym_85 g MatrixAlgHomNs2.aux_mem_lem_1745 hX).2 hlo
      rwa [aux_sym_8976] at h
    · have h := (a.aux_sym_85 g hX aux_sym_223.aux_mem_lem_2553).2 hhi
      rwa [a.o g κ] at h
  have hspec : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above (hR g X).choose = a.app g (l.above X) := by
    intro g κ _ X
    exact (hR g X).choose_spec
  have hinv : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g⁻¹ (hR g X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.aux_eq_lem_111 g (hC X)]
  have hinv' : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g (hR g⁻¹ X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.aux_eq_lem_249 g (hC X)]
  let φ : Γ → ∀ (κ : Type) [Fintype κ], l.N.Sub κ ≃o l.N.Sub κ := fun g κ _ =>
    { toFun := fun X => (hR g X).choose
      invFun := fun X => (hR g⁻¹ X).choose
      left_inv := fun X => hinv g X
      right_inv := fun X => hinv' g X
      map_rel_iff' := by
        intro X Y
        change (hR g X).choose ≤ (hR g Y).choose ↔ X ≤ Y
        rw [← l.above.le_iff_le, hspec, hspec, a.aux_sym_85 g (hC X) (hC Y), l.above.le_iff_le] }
  have hφ : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above (φ g κ X) = a.app g (l.above X) := by
    intro g κ _ X
    exact hspec g X
  have h_step_43967 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (Y : B.T.Sub κ)
      (S' : B.T.Sub κ'), Y ≤ B.aux_sym_1175 t S' ↔ B.aux_decl_385 t Y ≤ S' := by
    intro κ κ' _ _ t Y S'
    have h1 : Y ≤ B.aux_sym_1175 t S' ↔ (B.iso κ).symm Y ≤ ((B.iso κ').symm S').aux_sym_254 t :=
      (B.iso κ).symm.le_symm_apply
    have h2 : B.aux_decl_385 t Y ≤ S' ↔ ((B.iso κ).symm Y).map t ≤ (B.iso κ').symm S' :=
      (B.iso κ').le_symm_apply.symm
    rw [h1, h2]
    exact Submodule.map_le_iff_le_comap.symm
  have h_step_50695 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → B.aux_sym_1175 t S' ⊓ B.T.o.pow κ ∈ B.T.C κ := by
    intro κ κ' _ _ t S' hS'
    rw [inf_comm]
    exact B.matrix_fld_22 t _ aux_sym_223.aux_mem_lem_2553 S' hS'
  have h_step_2030 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.aux_sym_1175 t S' ⊓ B.T.o.pow κ) ≤ B.aux_sym_1175 t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    have hU := h_step_50695 t S' hS'
    refine le_inf ?_ ?_
    · rw [h_step_43967, ← aux_sym_9255 g t _ hU, a.aux_sym_85 g (show B.aux_decl_385 t _ ∈ B.T.C κ' from B.matrix_fld_21 t _ hU) hS', ← h_step_43967]
      exact inf_le_left
    · have h := (a.aux_sym_85 g hU aux_sym_223.aux_mem_lem_2553).2 inf_le_right
      rwa [a.o g κ] at h
  have hcop : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.aux_sym_1175 t S' ⊓ B.T.o.pow κ) = B.aux_sym_1175 t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    refine le_antisymm (h_step_2030 g t S' hS') ?_
    have hS'' := a.mem g S' hS'
    have hV := h_step_50695 t _ hS''
    have h1 := h_step_2030 g⁻¹ t _ hS''
    rw [a.aux_eq_lem_111 g hS'] at h1
    rw [← a.aux_eq_lem_249 g hV]
    exact (a.aux_sym_85 g (a.mem g⁻¹ _ hV) (h_step_50695 t S' hS')).2 h1
  let hom : Γ → l.N.toAuxStruct26.Hom l.N.toAuxStruct26 := fun g =>
    { app := fun κ _ =>
        { toFun := φ g κ
          map_sup' := fun X Y => SupHomClass.map_sup (φ g κ) X Y
          map_inf' := fun X Y => InfHomClass.map_inf (φ g κ) X Y
          map_top' := TopHomClass.map_top (φ g κ)
          map_bot' := BotHomClass.map_bot (φ g κ) }
      aux_sym_2216 := by
        intro κ κ' _ _ t X
        change φ g κ' (X.map t) = (φ g κ X).map t
        apply l.above.injective
        rw [hφ, l.map, l.map, hφ, a.sup g _ (show B.aux_decl_385 t (l.above X) ∈ B.T.C κ' from B.matrix_fld_21 t _ (hC X)) _ MatrixAlgHomNs2.aux_mem_lem_1745, aux_sym_9255 g t _ (hC X),
          aux_sym_8976]
      matrix_fld_24 := by
        intro κ κ' _ _ t X
        change φ g κ (X.aux_sym_254 t) = (φ g κ' X).aux_sym_254 t
        apply l.above.injective
        rw [hφ, l.comap, l.comap, hφ, hcop g t _ (hC X)] }
  refine ⟨{ hom := hom, one := ?_, mul := ?_, aux_sym_6360 := ?_ }, ?_⟩
  · intro κ _ X
    change φ 1 κ X = X
    apply l.above.injective
    rw [hφ, a.one _ (hC X)]
  · intro g g' κ _ X
    change φ (g * g') κ X = φ g κ (φ g' κ X)
    apply l.above.injective
    rw [hφ, hφ, hφ, a.mul g g' _ (hC X)]
  · intro g κ _ X
    change aux_sym_3844.aux_sym_6360 (φ g κ X) = aux_sym_3844.aux_sym_6360 X
    rw [l.aux_sym_6360, l.aux_sym_6360, hφ]
    have h := a.rel g _ (hC X) _ (MatrixAlgHomNs2.aux_mem_lem_1745 (T := B.T) (ι := κ))
    rw [aux_sym_8976] at h
    exact congrArg ENNReal.toReal h
  · intro g κ _ X
    exact hφ g X

theorem aux_eq_lem_16127 {N : aux_sym_3844.{0} O} {N' : aux_sym_3844.{0} (O ⧸ 𝔓)} (e : aux_sym_3844.AuxNs1824 N N')
    (aux_sym_5446 : aux_sym_3844.AuxStruct247 Γ N) :
    ∃ h_step_2399 : aux_sym_3844.AuxStruct247 Γ N', ∀ (g : Γ) {κ : Type} [Fintype κ] (X : N.Sub κ),
      e.app κ ((aux_sym_5446.hom g).app κ X) = (h_step_2399.hom g).app κ (e.app κ X) := by
  have hlift : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (O ⧸ 𝔓)),
      ∃ t₀ : Matrix κ ι O, t₀.map (algebraMap O (O ⧸ 𝔓)) = t := by
    intro ι κ _ _ t
    refine ⟨fun i j => (Ideal.Quotient.mk_surjective (t i j)).choose, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Ideal.Quotient.algebraMap_eq]
    exact (Ideal.Quotient.mk_surjective (t i j)).choose_spec
  have aux_sym_4595 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (A : N'.Sub ι),
      (e.app κ).symm (A.map (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app ι).symm A).map t₀ := by
    intro ι κ _ _ t₀ A
    rw [OrderIso.symm_apply_eq, e.aux_sym_2216, OrderIso.apply_symm_apply]
  have aux_sym_9897 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (B : N'.Sub κ),
      (e.app ι).symm (B.aux_sym_254 (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app κ).symm B).aux_sym_254 t₀ := by
    intro ι κ _ _ t₀ B
    rw [OrderIso.symm_apply_eq, e.matrix_fld_24, OrderIso.apply_symm_apply]
  let h : Γ → N'.toAuxStruct26.Hom N'.toAuxStruct26 := fun g =>
    { app := fun ι _ =>
        { toFun := fun A => e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm A))
          map_sup' := fun A B => by
            change e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm (A ⊔ B))) = _
            rw [SupHomClass.map_sup, SupHomClass.map_sup, SupHomClass.map_sup]
          map_inf' := fun A B => by
            change e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm (A ⊓ B))) = _
            rw [InfHomClass.map_inf, InfHomClass.map_inf, InfHomClass.map_inf]
          map_top' := by
            change e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm ⊤)) = ⊤
            rw [TopHomClass.map_top, TopHomClass.map_top, TopHomClass.map_top]
          map_bot' := by
            change e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm ⊥)) = ⊥
            rw [BotHomClass.map_bot, BotHomClass.map_bot, BotHomClass.map_bot] }
      aux_sym_2216 := by
        intro ι κ _ _ t A
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app κ ((aux_sym_5446.hom g).app κ ((e.app κ).symm (A.map _))) =
          (e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm A))).map _
        rw [aux_sym_4595, (aux_sym_5446.hom g).aux_sym_2216, e.aux_sym_2216]
      matrix_fld_24 := by
        intro ι κ _ _ t B
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm (B.aux_sym_254 _))) =
          (e.app κ ((aux_sym_5446.hom g).app κ ((e.app κ).symm B))).aux_sym_254 _
        rw [aux_sym_9897, (aux_sym_5446.hom g).matrix_fld_24, e.matrix_fld_24] }
  refine ⟨{ hom := h, one := ?_, mul := ?_, aux_sym_6360 := ?_ }, ?_⟩
  · intro ι _ A
    show e.app ι ((aux_sym_5446.hom 1).app ι ((e.app ι).symm A)) = A
    rw [aux_sym_5446.one, OrderIso.apply_symm_apply]
  · intro g g' ι _ A
    show e.app ι ((aux_sym_5446.hom (g * g')).app ι ((e.app ι).symm A)) =
      e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm (e.app ι ((aux_sym_5446.hom g').app ι ((e.app ι).symm A)))))
    rw [aux_sym_5446.mul, OrderIso.symm_apply_apply]
  · intro g ι _ A
    show aux_sym_3844.aux_sym_6360 (e.app ι ((aux_sym_5446.hom g).app ι ((e.app ι).symm A))) = aux_sym_3844.aux_sym_6360 A
    rw [e.fld_2093, aux_sym_5446.aux_sym_6360, ← e.fld_2093, OrderIso.apply_symm_apply]
  · intro g κ _ X
    show _ = e.app κ ((aux_sym_5446.hom g).app κ ((e.app κ).symm (e.app κ X)))
    rw [OrderIso.symm_apply_apply]

end aux_sym_10207.AuxNs1824
