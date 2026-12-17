module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Matrix.MatrixAlgHomZmodMem2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_9833.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

structure AuxNs3803 (B : AuxNs281 𝔽 O M P 𝔓) where
  N : aux_sym_3844.{0} O
  above : ∀ {κ : Type} [Fintype κ], N.Sub κ ↪o B.T.Sub κ
  range : ∀ {κ : Type} [Fintype κ] (S : B.T.Sub κ),
    (∃ X, above X = S) ↔ S ∈ B.T.C κ ∧ MatrixAlgHomNs2.low B.T κ ≤ S ∧ S ≤ B.T.o.pow κ
  aux_sym_6360 : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), aux_sym_3844.aux_sym_6360 X = B.T.aux_sym_332 (above X)
  map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ),
    above (X.map t) = B.aux_decl_385 t (above X) ⊔ MatrixAlgHomNs2.low B.T κ'
  comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ'),
    above (X.aux_sym_254 t) = B.aux_sym_1175 t (above X) ⊓ B.T.o.pow κ

namespace MatrixIdealNs

variable (B : AuxNs281 𝔽 O M P 𝔓) {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem aux_eq_lem_1128 {κ ι : Type} (f : κ → ι) : aux_sym_10991 O f = toAuxStruct4 (aux_sym_10991 ℤ f) := by
  ext k i
  simp [aux_sym_10991, toAuxStruct4, Matrix.map_apply, apply_ite]

theorem aux_lem_12122 (U : B.aux_sym_9743.toAuxStruct26.Sub Unit) : B.iso ι (U.pow ι) = (B.iso Unit U).pow ι := by
  rw [AuxStruct26.Sub.aux_lem_486, AuxStruct26.Sub.aux_lem_486, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, aux_eq_lem_1128, B.matrix_fld_19]

@[reducible] def auxDef_936 : AuxStruct328.{0} O where
  toAuxStruct318 := B.aux_sym_9743
  strict := by
    intro κ _ A A' h
    rw [← B.fld_122] at h
    exact (B.iso κ).le_iff_le.1 (B.T.strict h)
  complete :=
    { up := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.up (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.fld_122] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.fld_122, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.fld_122, OrderIso.apply_symm_apply] using h1
      down := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.down (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.fld_122] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.fld_122, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.fld_122, OrderIso.apply_symm_apply] using h1 }

abbrev aux_sym_7411 : B.aux_sym_9743.toAuxStruct26.Sub Unit := (B.iso Unit).symm B.T.o

abbrev aux_sym_7225 : B.aux_sym_9743.toAuxStruct26.Sub Unit := (B.iso Unit).symm (B.T.aux_sym_9569 1 B.T.o)

theorem aux_le_lem_5127 : aux_sym_7225 B ≤ aux_sym_7411 B := (B.iso Unit).symm.monotone MatrixAlgHomNs2.aux_le_lem_4646

theorem aux_ne_lem_33 : (auxDef_936 B).rel (aux_sym_7411 B) (aux_sym_7225 B) ≠ ∞ := by
  show B.aux_sym_9743.rel _ _ ≠ ∞
  rw [← B.fld_122, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact MatrixAlgHomNs2.aux_ne_lem_189

abbrev auxDef_8056 : aux_sym_3844.{0} O := (auxDef_936 B).aux_sym_273 (aux_sym_7411 B) (aux_sym_7225 B) (aux_le_lem_5127 B) (aux_ne_lem_33 B)

def AuxNs334 : (auxDef_8056 B).Sub ι ↪o B.T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => B.iso ι ((AuxNs1697.up ι).symm (AuxStruct328.lift X)))
    fun _ _ => (B.iso ι).le_iff_le.trans ((AuxNs1697.up ι).symm.le_iff_le.trans AuxStruct328.aux_lem_239)

theorem aux_eq_lem_3635 (X : (auxDef_8056 B).Sub ι) :
    AuxNs334 B X = B.iso ι ((AuxNs1697.up ι).symm (AuxStruct328.lift X)) := rfl

theorem aux_eq_lem_12819 : AuxNs334 B (⊥ : (auxDef_8056 B).Sub ι) = MatrixAlgHomNs2.low B.T ι := by
  rw [aux_eq_lem_3635, AuxStruct328.aux_eq_lem_192, ← AuxNs1697.aux_lem_23716, OrderIso.symm_apply_apply, aux_lem_12122,
    OrderIso.apply_symm_apply]
  exact MatrixAlgHomNs2.aux_eq_lem_4301.symm

theorem aux_eq_lem_9540 : AuxNs334 B (⊤ : (auxDef_8056 B).Sub ι) = B.T.o.pow ι := by
  rw [aux_eq_lem_3635, AuxStruct328.aux_lem_232, ← AuxNs1697.aux_lem_23716, OrderIso.symm_apply_apply, aux_lem_12122,
    OrderIso.apply_symm_apply]

theorem aux_eq_lem_3828 (X Y : (auxDef_8056 B).Sub ι) : AuxNs334 B (X ⊓ Y) = AuxNs334 B X ⊓ AuxNs334 B Y := by
  rw [aux_eq_lem_3635, aux_eq_lem_3635, aux_eq_lem_3635, AuxStruct328.aux_lem_275, OrderIso.map_inf, OrderIso.map_inf]

theorem aux_eq_lem_7827 (X Y : (auxDef_8056 B).Sub ι) : AuxNs334 B (X ⊔ Y) = AuxNs334 B X ⊔ AuxNs334 B Y := by
  rw [aux_eq_lem_3635, aux_eq_lem_3635, aux_eq_lem_3635, AuxStruct328.aux_eq_lem_137, OrderIso.map_sup, OrderIso.map_sup]

theorem eq_of_matrix_lem_156 (t : Matrix ι' ι O) (X : (auxDef_8056 B).Sub ι) :
    AuxNs334 B (X.map t) = B.aux_decl_385 t (AuxNs334 B X) ⊔ MatrixAlgHomNs2.low B.T ι' := by
  obtain ⟨Y, hY⟩ := (AuxNs1697.up ι).surjective (AuxStruct328.lift X)
  rw [aux_eq_lem_3635, aux_eq_lem_3635, AuxStruct328.aux_lem_116, ← hY, ← AuxNs1697.aux_eq_lem_6579, ← AuxNs1697.aux_lem_23716,
    ← OrderIso.map_sup, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_sup, aux_lem_12122,
    OrderIso.apply_symm_apply, ← MatrixAlgHomNs2.aux_eq_lem_4301]
  simp only [AuxNs281.aux_decl_385, OrderIso.symm_apply_apply]

theorem eq_of_matrix_lem_777 (t : Matrix ι' ι O) (X : (auxDef_8056 B).Sub ι') :
    AuxNs334 B (X.aux_sym_254 t) = B.aux_sym_1175 t (AuxNs334 B X) ⊓ B.T.o.pow ι := by
  obtain ⟨Y, hY⟩ := (AuxNs1697.up ι').surjective (AuxStruct328.lift X)
  rw [aux_eq_lem_3635, aux_eq_lem_3635, AuxStruct328.of_matrix_lem_263, ← hY, ← AuxNs1697.eq_of_matrix_lem_613, ← AuxNs1697.aux_lem_23716,
    ← OrderIso.map_inf, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_inf, aux_lem_12122,
    OrderIso.apply_symm_apply]
  simp only [AuxNs281.aux_sym_1175, OrderIso.symm_apply_apply]

theorem aux_eq_lem_15866 (X Y : (auxDef_8056 B).Sub ι) : B.T.rel (AuxNs334 B X) (AuxNs334 B Y) = (auxDef_8056 B).rel X Y := by
  rw [aux_eq_lem_3635, aux_eq_lem_3635, B.fld_122, AuxStruct328.aux_eq_lem_7250, ← AuxNs1697.aux_eq_lem_4026 B.aux_sym_9743, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

theorem aux_lem_19667 {S : B.T.Sub ι} (aux_sym_8976 : MatrixAlgHomNs2.low B.T ι ≤ S) (ho : S ≤ B.T.o.pow ι) :
    ∃ X : (auxDef_8056 B).Sub ι, AuxNs334 B X = S := by
  have h1 : (aux_sym_7225 B).pow ι ≤ (B.iso ι).symm S := by
    rw [← (B.iso ι).le_iff_le, aux_lem_12122, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      ← MatrixAlgHomNs2.aux_eq_lem_4301]
    exact aux_sym_8976
  have h2 : (B.iso ι).symm S ≤ (aux_sym_7411 B).pow ι := by
    rw [← (B.iso ι).le_iff_le, aux_lem_12122, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact ho
  refine ⟨AuxStruct328.aux_sym_81 (aux_le_lem_5127 B) (aux_ne_lem_33 B) (AuxNs1697.up ι ((B.iso ι).symm S)), ?_⟩
  rw [aux_eq_lem_3635, AuxStruct328.aux_eq_lem_4415, ← AuxNs1697.aux_lem_23716, ← AuxNs1697.aux_lem_23716,
    inf_eq_left.2 ((AuxNs1697.up ι).monotone h2), sup_eq_left.2 ((AuxNs1697.up ι).monotone h1),
    OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]

theorem aux_mem_lem_1030 : B.T.o.pow ι ∈ B.T.C ι := B.T.fld_1412 ι (B.T.aux_sym_2712 ι)

def aux_sym_205 (ι : Type) [Fintype ι] : Set ((auxDef_8056 B).Sub ι) := {X | AuxNs334 B X ∈ B.T.C ι}

theorem aux_lem_3201 : AuxStruct26.AuxNs1105 (M := (auxDef_8056 B).toAuxStruct26) (aux_sym_205 B) where
  bot := by
    intro κ _
    show AuxNs334 B (⊥ : (auxDef_8056 B).Sub κ) ∈ B.T.C κ
    rw [aux_eq_lem_12819]
    exact MatrixAlgHomNs2.aux_mem_lem_1745
  inf := by
    intro κ _ X Y hX hY
    show AuxNs334 B (X ⊓ Y) ∈ B.T.C κ
    rw [aux_eq_lem_3828]
    exact (B.T.C κ).inf_mem hX hY
  sup := by
    intro κ _ X Y hX hY
    show AuxNs334 B (X ⊔ Y) ∈ B.T.C κ
    rw [aux_eq_lem_7827]
    exact (B.T.C κ).sup_mem hX hY
  map := by
    intro κ κ' _ _ t X hX
    show AuxNs334 B (X.map t) ∈ B.T.C κ'
    rw [eq_of_matrix_lem_156]
    exact (B.T.C κ').sup_mem (B.matrix_fld_21 t _ hX) MatrixAlgHomNs2.aux_mem_lem_1745
  comap := by
    intro κ κ' _ _ t X hX
    show AuxNs334 B (X.aux_sym_254 t) ∈ B.T.C κ
    rw [eq_of_matrix_lem_777, inf_comm]
    exact B.matrix_fld_22 t _ (aux_mem_lem_1030 B) _ hX

theorem aux_subset_lem_136 (ι : Type) [Fintype ι] : AuxStruct315.aux_decl_224 (L := (auxDef_8056 B).Sub ι) (aux_sym_205 B ι) ⊆ aux_sym_205 B ι := by
  intro X hX
  have hε : ∀ n : ℕ, ∃ Y ∈ aux_sym_205 B ι, AuxStruct315.aux_decl_247 X Y < 1 / ((n : ℝ) + 1) := fun n =>
    hX _ Nat.one_div_pos_of_nat
  choose Y hY hd using hε
  have hL : ∀ n, AuxNs334 B (Y n) ∈ B.T.L ι := by
    intro n
    have h1 : MatrixAlgHomNs2.low B.T ι ≤ AuxNs334 B (Y n) :=
      (aux_eq_lem_12819 B).symm.trans_le ((AuxNs334 B).monotone bot_le)
    have h2 := B.T.fld_2495 1 (AuxNs334 B (Y n)) (hY n)
    rwa [sup_eq_left.2 h1] at h2
  refine B.T.fld_1412 ι (B.T.closed (fun n => AuxNs334 B (Y n)) (AuxNs334 B X) hL ?_)
  simp only [aux_eq_lem_15866]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ (fun _ => zero_le) (fun n => ?_)
  · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [aux_sym_3844.ennreal_eq_lem_27, aux_sym_3844.ennreal_eq_lem_27,
      ← ENNReal.ofReal_add (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _), ← AuxStruct315.aux_eq_lem_3486, AuxStruct315.aux_eq_lem_10867]
    exact ENNReal.ofReal_le_ofReal (hd n).le

def auxDef_11733 : aux_sym_3844.{0} O :=
  aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 _ _ (aux_sym_3844.aux_lem_20702 (aux_lem_3201 B))) (aux_sym_3844.aux_lem_4779 (aux_lem_3201 B) (aux_subset_lem_136 B))

def auxDef_5553 {κ : Type} [Fintype κ] : (auxDef_11733 B).Sub κ ↪o B.T.Sub κ :=
  OrderEmbedding.ofMapLEIff (fun X => AuxNs334 B ((aux_lem_3201 B).aux_sym_362.app κ X)) fun _ _ =>
    (AuxNs334 B).le_iff_le.trans Iff.rfl

theorem aux_eq_lem_4045 {κ : Type} [Fintype κ] (X : (auxDef_11733 B).Sub κ) :
    auxDef_5553 B X = AuxNs334 B ((aux_lem_3201 B).aux_sym_362.app κ X) := rfl

end MatrixIdealNs

open MatrixIdealNs in
theorem aux_nonempty_lem_58 (B : AuxNs281 𝔽 O M P 𝔓) : Nonempty (AuxNs3803 B) := by
  refine ⟨{ N := auxDef_11733 B, above := auxDef_5553 B, range := ?_, aux_sym_6360 := ?_, map := ?_, comap := ?_ }⟩
  · intro κ _ S
    constructor
    · rintro ⟨X, rfl⟩
      have hX : (aux_lem_3201 B).aux_sym_362.app κ X ∈ aux_sym_205 B κ := by
        rw [← (aux_lem_3201 B).aux_eq_lem_222]
        exact ⟨X, rfl⟩
      refine ⟨hX, ?_, ?_⟩
      · exact (aux_eq_lem_12819 B).symm.trans_le ((AuxNs334 B).monotone bot_le)
      · exact ((AuxNs334 B).monotone le_top).trans_eq (aux_eq_lem_9540 B)
    · rintro ⟨hS, aux_sym_8976, ho⟩
      obtain ⟨X', hX'⟩ := aux_lem_19667 B aux_sym_8976 ho
      have hmem : X' ∈ aux_sym_205 B κ := by
        show AuxNs334 B X' ∈ B.T.C κ
        rw [hX']
        exact hS
      rw [← (aux_lem_3201 B).aux_eq_lem_222] at hmem
      obtain ⟨X, rfl⟩ := hmem
      exact ⟨X, hX'⟩
  · intro κ _ X
    show ((auxDef_8056 B).rel ((aux_lem_3201 B).aux_sym_362.app κ X) ⊥).toReal =
      B.T.aux_sym_332 (AuxNs334 B ((aux_lem_3201 B).aux_sym_362.app κ X))
    rw [← aux_eq_lem_15866, aux_eq_lem_12819]
    rfl
  · intro κ κ' _ _ t X
    rw [aux_eq_lem_4045, aux_eq_lem_4045, ← eq_of_matrix_lem_156]
    rfl
  · intro κ κ' _ _ t X
    rw [aux_eq_lem_4045, aux_eq_lem_4045, ← eq_of_matrix_lem_777]
    rfl

theorem AuxNs3803.aux_sym_127 {B : AuxNs281 𝔽 O M P 𝔓} (l : AuxNs3803 B) : l.N.aux_sym_127 = 1 := by
  have htop : l.above (⊤ : l.N.Sub Unit) = B.T.o.pow Unit := by
    refine le_antisymm ((l.range _).1 ⟨⊤, rfl⟩).2.2 ?_
    obtain ⟨X, hX⟩ := (l.range (B.T.o.pow Unit)).2
      ⟨MatrixIdealNs.aux_mem_lem_1030 B, MatrixAlgHomNs2.aux_sym_7602, le_rfl⟩
    rw [← hX]
    exact l.above.monotone le_top
  rw [aux_sym_3844.aux_sym_127, l.aux_sym_6360, htop, (aux_sym_223.aux_lem_29874 (T := B.T) (ι := Unit)).2]
  simp

end aux_sym_10207.AuxNs1824
