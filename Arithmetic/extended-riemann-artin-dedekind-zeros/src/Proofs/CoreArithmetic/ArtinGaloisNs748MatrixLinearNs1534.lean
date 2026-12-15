module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.WittSubspace.PlacedTensorLiouvilleLowPart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville AnalyticZeroFree.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

structure MatrixLinearNs1534 (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) where
  N : ConvexMeasureNs826.{0} O
  above : ∀ {κ : Type} [Fintype κ], N.Sub κ ↪o B.T.Sub κ
  range : ∀ {κ : Type} [Fintype κ] (S : B.T.Sub κ),
    (∃ X, above X = S) ↔ S ∈ B.T.C κ ∧ WittSubspaceNs538.low B.T κ ≤ S ∧ S ≤ B.T.o.pow κ
  matrixLinearDef_900 : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), ConvexMeasureNs826.matrixLinearDef_900 X = B.T.artinGaloisDef_56 (above X)
  map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ),
    above (X.map t) = B.polynomial_rings_le_of_nat_deg_lem t (above X) ⊔ WittSubspaceNs538.low B.T κ'
  comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ'),
    above (X.tensorLiouvilleDef_10 t) = B.core_arithmetic_eq_of_prime_lem_4 t (above X) ⊓ B.T.o.pow κ

namespace CoreArithmeticNs1132

variable (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem matrix_eq_lem_240 {κ ι : Type} (f : κ → ι) : IsCoreArithmeticExistsPred526 O f = toCoreArithmeticNs16 (IsCoreArithmeticExistsPred526 ℤ f) := by
  ext k i
  simp [IsCoreArithmeticExistsPred526, toCoreArithmeticNs16, Matrix.map_apply, apply_ite]

theorem matrix_le_lem_112 (U : B.val_fld_5954.toCoreArithmeticNs170.Sub Unit) : B.iso ι (U.pow ι) = (B.iso Unit U).pow ι := by
  rw [CoreArithmeticNs170.Sub.submodule_le_lem_2, CoreArithmeticNs170.Sub.submodule_le_lem_2, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, matrix_eq_lem_240, B.matrix_fld_22]

@[reducible] def coreArithmeticDef_242 : CoreArithmeticNs3872.{0} O where
  toCoreArithmeticNs3730 := B.val_fld_5954
  strict := by
    intro κ _ A A' h
    rw [← B.prop_fld_112] at h
    exact (B.iso κ).le_iff_le.1 (B.T.strict h)
  complete :=
    { up := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.up (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.prop_fld_112] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.prop_fld_112, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.prop_fld_112, OrderIso.apply_symm_apply] using h1
      down := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.down (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.prop_fld_112] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.prop_fld_112, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.prop_fld_112, OrderIso.apply_symm_apply] using h1 }

abbrev coreArithmeticDef_1982 : B.val_fld_5954.toCoreArithmeticNs170.Sub Unit := (B.iso Unit).symm B.T.o

abbrev IsCoreArithmeticLePred324 : B.val_fld_5954.toCoreArithmeticNs170.Sub Unit := (B.iso Unit).symm (B.T.tensorPower 1 B.T.o)

theorem core_arithmetic_ne_lem_126 : IsCoreArithmeticLePred324 B ≤ coreArithmeticDef_1982 B := (B.iso Unit).symm.monotone WittSubspaceNs538.witt_subspace_ne_lem_22

theorem core_arithmetic_ne_lem_50 : (coreArithmeticDef_242 B).rel (coreArithmeticDef_1982 B) (IsCoreArithmeticLePred324 B) ≠ ∞ := by
  show B.val_fld_5954.rel _ _ ≠ ∞
  rw [← B.prop_fld_112, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact WittSubspaceNs538.tendsto_ne_lem_8

abbrev coreArithmeticDef_1698 : ConvexMeasureNs826.{0} O := (coreArithmeticDef_242 B).cont_measurable_norm_eq_lem (coreArithmeticDef_1982 B) (IsCoreArithmeticLePred324 B) (core_arithmetic_ne_lem_126 B) (core_arithmetic_ne_lem_50 B)

def SchemesCurvesNs32 : (coreArithmeticDef_1698 B).Sub ι ↪o B.T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => B.iso ι ((CoreArithmeticNs926.up ι).symm (CoreArithmeticNs3872.lift X)))
    fun _ _ => (B.iso ι).le_iff_le.trans ((CoreArithmeticNs926.up ι).symm.le_iff_le.trans CoreArithmeticNs3872.inj_iff_lem)

theorem core_arithmetic_eq_lem_5470 (X : (coreArithmeticDef_1698 B).Sub ι) :
    SchemesCurvesNs32 B X = B.iso ι ((CoreArithmeticNs926.up ι).symm (CoreArithmeticNs3872.lift X)) := rfl

theorem abs_lt_lem_412 : SchemesCurvesNs32 B (⊥ : (coreArithmeticDef_1698 B).Sub ι) = WittSubspaceNs538.low B.T ι := by
  rw [core_arithmetic_eq_lem_5470, CoreArithmeticNs3872.convex_measure_eq_lem_102, ← CoreArithmeticNs926.core_arithmetic_le_lem_4890, OrderIso.symm_apply_apply, matrix_le_lem_112,
    OrderIso.apply_symm_apply]
  exact WittSubspaceNs538.matrix_le_lem_70.symm

theorem matrix_abs_lt_lem_48 : SchemesCurvesNs32 B (⊤ : (coreArithmeticDef_1698 B).Sub ι) = B.T.o.pow ι := by
  rw [core_arithmetic_eq_lem_5470, CoreArithmeticNs3872.matrix_linear_eq_lem_76, ← CoreArithmeticNs926.core_arithmetic_le_lem_4890, OrderIso.symm_apply_apply, matrix_le_lem_112,
    OrderIso.apply_symm_apply]

theorem witt_subspace_eq_lem_786 (X Y : (coreArithmeticDef_1698 B).Sub ι) : SchemesCurvesNs32 B (X ⊓ Y) = SchemesCurvesNs32 B X ⊓ SchemesCurvesNs32 B Y := by
  rw [core_arithmetic_eq_lem_5470, core_arithmetic_eq_lem_5470, core_arithmetic_eq_lem_5470, CoreArithmeticNs3872.submodule_eq_lem_6, OrderIso.map_inf, OrderIso.map_inf]

theorem witt_subspace_eq_lem_1692 (X Y : (coreArithmeticDef_1698 B).Sub ι) : SchemesCurvesNs32 B (X ⊔ Y) = SchemesCurvesNs32 B X ⊔ SchemesCurvesNs32 B Y := by
  rw [core_arithmetic_eq_lem_5470, core_arithmetic_eq_lem_5470, core_arithmetic_eq_lem_5470, CoreArithmeticNs3872.convex_measure_eq_lem_76, OrderIso.map_sup, OrderIso.map_sup]

theorem witt_subspace_eq_of_matrix_lem_28 (t : Matrix ι' ι O) (X : (coreArithmeticDef_1698 B).Sub ι) :
    SchemesCurvesNs32 B (X.map t) = B.polynomial_rings_le_of_nat_deg_lem t (SchemesCurvesNs32 B X) ⊔ WittSubspaceNs538.low B.T ι' := by
  obtain ⟨Y, hY⟩ := (CoreArithmeticNs926.up ι).surjective (CoreArithmeticNs3872.lift X)
  rw [core_arithmetic_eq_lem_5470, core_arithmetic_eq_lem_5470, CoreArithmeticNs3872.matrix_eq_lem_4, ← hY, ← CoreArithmeticNs926.matrix_eq_lem_1210, ← CoreArithmeticNs926.core_arithmetic_le_lem_4890,
    ← OrderIso.map_sup, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_sup, matrix_le_lem_112,
    OrderIso.apply_symm_apply, ← WittSubspaceNs538.matrix_le_lem_70]
  simp only [TensorLiouvilleNs6.polynomial_rings_le_of_nat_deg_lem, OrderIso.symm_apply_apply]

theorem witt_subspace_eq_of_matrix_lem_114 (t : Matrix ι' ι O) (X : (coreArithmeticDef_1698 B).Sub ι') :
    SchemesCurvesNs32 B (X.tensorLiouvilleDef_10 t) = B.core_arithmetic_eq_of_prime_lem_4 t (SchemesCurvesNs32 B X) ⊓ B.T.o.pow ι := by
  obtain ⟨Y, hY⟩ := (CoreArithmeticNs926.up ι').surjective (CoreArithmeticNs3872.lift X)
  rw [core_arithmetic_eq_lem_5470, core_arithmetic_eq_lem_5470, CoreArithmeticNs3872.matrix_eq_lem_2056, ← hY, ← CoreArithmeticNs926.core_arithmetic_eq_of_matrix_lem_592, ← CoreArithmeticNs926.core_arithmetic_le_lem_4890,
    ← OrderIso.map_inf, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_inf, matrix_le_lem_112,
    OrderIso.apply_symm_apply]
  simp only [TensorLiouvilleNs6.core_arithmetic_eq_of_prime_lem_4, OrderIso.symm_apply_apply]

theorem witt_subspace_exists_lem_186 (X Y : (coreArithmeticDef_1698 B).Sub ι) : B.T.rel (SchemesCurvesNs32 B X) (SchemesCurvesNs32 B Y) = (coreArithmeticDef_1698 B).rel X Y := by
  rw [core_arithmetic_eq_lem_5470, core_arithmetic_eq_lem_5470, B.prop_fld_112, CoreArithmeticNs3872.convex_measure_iff_lem_162, ← CoreArithmeticNs926.core_arithmetic_eq_lem_6136 B.val_fld_5954, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

theorem core_arithmetic_prop_lem_2340 {S : B.T.Sub ι} (polynomial_rings_le_of_mvpoly_poly_lem_152 : WittSubspaceNs538.low B.T ι ≤ S) (ho : S ≤ B.T.o.pow ι) :
    ∃ X : (coreArithmeticDef_1698 B).Sub ι, SchemesCurvesNs32 B X = S := by
  have h1 : (IsCoreArithmeticLePred324 B).pow ι ≤ (B.iso ι).symm S := by
    rw [← (B.iso ι).le_iff_le, matrix_le_lem_112, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      ← WittSubspaceNs538.matrix_le_lem_70]
    exact polynomial_rings_le_of_mvpoly_poly_lem_152
  have h2 : (B.iso ι).symm S ≤ (coreArithmeticDef_1982 B).pow ι := by
    rw [← (B.iso ι).le_iff_le, matrix_le_lem_112, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact ho
  refine ⟨CoreArithmeticNs3872.tensor_liouville_le_lem_2 (core_arithmetic_ne_lem_126 B) (core_arithmetic_ne_lem_50 B) (CoreArithmeticNs926.up ι ((B.iso ι).symm S)), ?_⟩
  rw [core_arithmetic_eq_lem_5470, CoreArithmeticNs3872.convex_measure_le_lem_1126, ← CoreArithmeticNs926.core_arithmetic_le_lem_4890, ← CoreArithmeticNs926.core_arithmetic_le_lem_4890,
    inf_eq_left.2 ((CoreArithmeticNs926.up ι).monotone h2), sup_eq_left.2 ((CoreArithmeticNs926.up ι).monotone h1),
    OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]

theorem core_arithmetic_mem_lem_508 : B.T.o.pow ι ∈ B.T.C ι := B.T.prop_fld_1106 ι (B.T.matrix_mem_lem_52 ι)

def IsSubmoduleIffPred (ι : Type) [Fintype ι] : Set ((coreArithmeticDef_1698 B).Sub ι) := {X | SchemesCurvesNs32 B X ∈ B.T.C ι}

theorem abs_mem_lem_48 : CoreArithmeticNs170.CoreArithmeticNs576 (M := (coreArithmeticDef_1698 B).toCoreArithmeticNs170) (IsSubmoduleIffPred B) where
  bot := by
    intro κ _
    show SchemesCurvesNs32 B (⊥ : (coreArithmeticDef_1698 B).Sub κ) ∈ B.T.C κ
    rw [abs_lt_lem_412]
    exact WittSubspaceNs538.core_arithmetic_mem_of_matrix_lem_40
  inf := by
    intro κ _ X Y hX hY
    show SchemesCurvesNs32 B (X ⊓ Y) ∈ B.T.C κ
    rw [witt_subspace_eq_lem_786]
    exact (B.T.C κ).inf_mem hX hY
  sup := by
    intro κ _ X Y hX hY
    show SchemesCurvesNs32 B (X ⊔ Y) ∈ B.T.C κ
    rw [witt_subspace_eq_lem_1692]
    exact (B.T.C κ).sup_mem hX hY
  map := by
    intro κ κ' _ _ t X hX
    show SchemesCurvesNs32 B (X.map t) ∈ B.T.C κ'
    rw [witt_subspace_eq_of_matrix_lem_28]
    exact (B.T.C κ').sup_mem (B.prop_fld_2064 t _ hX) WittSubspaceNs538.core_arithmetic_mem_of_matrix_lem_40
  comap := by
    intro κ κ' _ _ t X hX
    show SchemesCurvesNs32 B (X.tensorLiouvilleDef_10 t) ∈ B.T.C κ
    rw [witt_subspace_eq_of_matrix_lem_114, inf_comm]
    exact B.prop_fld_2102 t _ (core_arithmetic_mem_lem_508 B) _ hX

theorem core_arithmetic_exists_lem_796 (ι : Type) [Fintype ι] : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := (coreArithmeticDef_1698 B).Sub ι) (IsSubmoduleIffPred B ι) ⊆ IsSubmoduleIffPred B ι := by
  intro X hX
  have hε : ∀ n : ℕ, ∃ Y ∈ IsSubmoduleIffPred B ι, ConvexMeasureNs2062.convexMeasureDef_34 X Y < 1 / ((n : ℝ) + 1) := fun n =>
    hX _ Nat.one_div_pos_of_nat
  choose Y hY hd using hε
  have hL : ∀ n, SchemesCurvesNs32 B (Y n) ∈ B.T.L ι := by
    intro n
    have h1 : WittSubspaceNs538.low B.T ι ≤ SchemesCurvesNs32 B (Y n) :=
      (abs_lt_lem_412 B).symm.trans_le ((SchemesCurvesNs32 B).monotone bot_le)
    have h2 := B.T.prop_fld_1992 1 (SchemesCurvesNs32 B (Y n)) (hY n)
    rwa [sup_eq_left.2 h1] at h2
  refine B.T.prop_fld_1106 ι (B.T.closed (fun n => SchemesCurvesNs32 B (Y n)) (SchemesCurvesNs32 B X) hL ?_)
  simp only [witt_subspace_exists_lem_186]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ (fun _ => zero_le) (fun n => ?_)
  · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs826.convex_measure_eq_lem_6992,
      ← ENNReal.ofReal_add (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _), ← ConvexMeasureNs2062.convex_measure_le_lem_906, ConvexMeasureNs2062.convex_measure_le_lem_2826]
    exact ENNReal.ofReal_le_ofReal (hd n).le

def coreArithmeticDef_2418 : ConvexMeasureNs826.{0} O :=
  ConvexMeasureNs826.convexMeasureDef_16 (CoreArithmeticNs3730.convexMeasureDef_16 _ _ (ConvexMeasureNs826.core_arithmetic_eq_lem_15994 (abs_mem_lem_48 B))) (ConvexMeasureNs826.core_arithmetic_eq_lem_3664 (abs_mem_lem_48 B) (core_arithmetic_exists_lem_796 B))

def coreArithmeticDef_1152 {κ : Type} [Fintype κ] : (coreArithmeticDef_2418 B).Sub κ ↪o B.T.Sub κ :=
  OrderEmbedding.ofMapLEIff (fun X => SchemesCurvesNs32 B ((abs_mem_lem_48 B).IsTensorLiouvilleEqPred10.app κ X)) fun _ _ =>
    (SchemesCurvesNs32 B).le_iff_le.trans Iff.rfl

theorem core_arithmetic_eq_lem_6158 {κ : Type} [Fintype κ] (X : (coreArithmeticDef_2418 B).Sub κ) :
    coreArithmeticDef_1152 B X = SchemesCurvesNs32 B ((abs_mem_lem_48 B).IsTensorLiouvilleEqPred10.app κ X) := rfl

end CoreArithmeticNs1132

open CoreArithmeticNs1132 in
theorem core_arithmetic_eq_lem_13986 (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) : Nonempty (MatrixLinearNs1534 B) := by
  refine ⟨{ N := coreArithmeticDef_2418 B, above := coreArithmeticDef_1152 B, range := ?_, matrixLinearDef_900 := ?_, map := ?_, comap := ?_ }⟩
  · intro κ _ S
    constructor
    · rintro ⟨X, rfl⟩
      have hX : (abs_mem_lem_48 B).IsTensorLiouvilleEqPred10.app κ X ∈ IsSubmoduleIffPred B κ := by
        rw [← (abs_mem_lem_48 B).core_arithmetic_mem_lem_28]
        exact ⟨X, rfl⟩
      refine ⟨hX, ?_, ?_⟩
      · exact (abs_lt_lem_412 B).symm.trans_le ((SchemesCurvesNs32 B).monotone bot_le)
      · exact ((SchemesCurvesNs32 B).monotone le_top).trans_eq (matrix_abs_lt_lem_48 B)
    · rintro ⟨hS, polynomial_rings_le_of_mvpoly_poly_lem_152, ho⟩
      obtain ⟨X', hX'⟩ := core_arithmetic_prop_lem_2340 B polynomial_rings_le_of_mvpoly_poly_lem_152 ho
      have hmem : X' ∈ IsSubmoduleIffPred B κ := by
        show SchemesCurvesNs32 B X' ∈ B.T.C κ
        rw [hX']
        exact hS
      rw [← (abs_mem_lem_48 B).core_arithmetic_mem_lem_28] at hmem
      obtain ⟨X, rfl⟩ := hmem
      exact ⟨X, hX'⟩
  · intro κ _ X
    show ((coreArithmeticDef_1698 B).rel ((abs_mem_lem_48 B).IsTensorLiouvilleEqPred10.app κ X) ⊥).toReal =
      B.T.artinGaloisDef_56 (SchemesCurvesNs32 B ((abs_mem_lem_48 B).IsTensorLiouvilleEqPred10.app κ X))
    rw [← witt_subspace_exists_lem_186, abs_lt_lem_412]
    rfl
  · intro κ κ' _ _ t X
    rw [core_arithmetic_eq_lem_6158, core_arithmetic_eq_lem_6158, ← witt_subspace_eq_of_matrix_lem_28]
    rfl
  · intro κ κ' _ _ t X
    rw [core_arithmetic_eq_lem_6158, core_arithmetic_eq_lem_6158, ← witt_subspace_eq_of_matrix_lem_114]
    rfl

theorem MatrixLinearNs1534.mass_2 {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} (l : MatrixLinearNs1534 B) : l.N.mass_2 = 1 := by
  have htop : l.above (⊤ : l.N.Sub Unit) = B.T.o.pow Unit := by
    refine le_antisymm ((l.range _).1 ⟨⊤, rfl⟩).2.2 ?_
    obtain ⟨X, hX⟩ := (l.range (B.T.o.pow Unit)).2
      ⟨CoreArithmeticNs1132.core_arithmetic_mem_lem_508 B, WittSubspaceNs538.abs_le_lem_1646, le_rfl⟩
    rw [← hX]
    exact l.above.monotone le_top
  rw [ConvexMeasureNs826.mass_2, l.matrixLinearDef_900, htop, (Closed2.card_eq_zero_lem_52 (T := B.T) (ι := Unit)).2]
  simp

end ArtinDedekindLSeries.ArtinGaloisNs748
