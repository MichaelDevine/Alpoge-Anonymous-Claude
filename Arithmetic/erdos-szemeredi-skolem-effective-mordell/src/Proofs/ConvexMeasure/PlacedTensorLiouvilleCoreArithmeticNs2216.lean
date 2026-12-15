module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594
import Proofs.WittSubspace.PlacedTensorLiouvilleLow

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 WittSubspaceNs538
set_option warn.classDefReducibility false
universe u

namespace Closed2

structure CoreArithmeticNs2216 (T : Closed2) (K : Type) [Field K] where
  M : ConvexMeasureNs826.{0} K
  mass : M.mass_2 = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  prop_fld_1532 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ConvexMeasureNs826.matrixLinearDef_900 (M := M) (ρ S) = T.artinGaloisDef_56 S
  prop_fld_606 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.coreArithmeticDef_804 1 S) = ρ S
  prop_fld_458 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  matrix_le_fld_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (matrixMatrixDef_262 K t)
  matrix_le_fld : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.coreArithmeticDef_804 1 S ⊓ (T.coreArithmeticDef_804 1 B).tensorLiouvilleDef_10 t) = ρ S ⊓ (ρ B).tensorLiouvilleDef_10 (matrixMatrixDef_262 K t)
  prop_fld_1758 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.convex_measure_eq_lem_4092 B) = ((ρ S).convex_measure_eq_lem_4092 (ρ B) : M.Sub (ι ⊕ κ))

section h_step_hyp_31462
variable {T : Closed2} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def IsSubmoduleIffPred (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.coreArithmeticDef_804 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem convex_measure_eq_lem_3986 (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (IsSubmoduleIffPred l S) = T.coreArithmeticDef_804 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.coreArithmeticDef_804 1 S)).2 ⟨core_arithmetic_le_lem_2632 hS, le_sup_right, convex_measure_prop_of_matrix_lem_32 ho⟩
  have e : IsSubmoduleIffPred l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]

private def convexMeasureDef_488 (l : Lift T K) : T.CoreArithmeticNs2216 K where
  M := l.M
  mass := l.mass_2
  ρ := IsSubmoduleIffPred l
  surj B := ⟨l.above B, l.convex_measure_mem_lem_12 B, l.convex_measure_le_lem_2962 B,
    l.above.injective ((convex_measure_eq_lem_3986 l (l.convex_measure_mem_lem_12 B) (l.convex_measure_le_lem_2962 B)).trans (witt_subspace_eq_lem_1362 (l.abs_le_lem_1646 B)))⟩
  prop_fld_1532 S hS ho := by rw [l.matrixLinearDef_900, convex_measure_eq_lem_3986 l hS ho, artinGaloisDef_56, coreArithmeticDef_804, T.matrix_linear_eq_lem_12718, artinGaloisDef_56]
  prop_fld_606 S hS ho := l.above.injective <| by
    rw [convex_measure_eq_lem_3986 l (core_arithmetic_le_lem_2632 hS) (convex_measure_prop_of_matrix_lem_32 ho), convex_measure_eq_lem_3986 l hS ho]
    exact witt_subspace_eq_lem_1362 le_sup_right
  prop_fld_458 {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [convex_measure_eq_lem_3986 l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.matrix_eq_lem_2522, convex_measure_eq_lem_3986 l hS ho, convex_measure_eq_lem_3986 l hS' ho']
    exact sup_sup_distrib_right _ _ _
  matrix_le_fld_2 t S hS ho := l.above.injective <| by
    rw [convex_measure_eq_lem_3986 l (T.matrix_mem_fld_2 t S hS) (core_arithmetic_le_of_matrix_lem_12 t ho), l.map, convex_measure_eq_lem_3986 l hS ho, coreArithmeticDef_804, coreArithmeticDef_804, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2,
      sup_assoc, sup_eq_right.2 (witt_subspace_le_of_matrix_lem_34 t)]
  matrix_le_fld t S hS ho B hB ho' := l.above.injective <| by
    rw [convex_measure_eq_lem_3986 l (T.convex_measure_prop_of_matrix_lem_4 t _ (core_arithmetic_le_lem_2632 hS) _ (core_arithmetic_le_lem_2632 hB)) (inf_le_of_left_le (convex_measure_prop_of_matrix_lem_32 ho)), l.core_arithmetic_eq_lem_19672,
      l.comap, convex_measure_eq_lem_3986 l hS ho, convex_measure_eq_lem_3986 l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (convex_measure_prop_of_matrix_lem_32 ho))]
    exact witt_subspace_eq_lem_1362 (le_inf le_sup_right (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ((witt_subspace_le_of_matrix_lem_34 t).trans le_sup_right)))
  prop_fld_1758 S hS ho B hB ho' := l.above.injective <| by
    rw [convex_measure_eq_lem_3986 l (T.prop_fld_1370 S hS B hB) (witt_subspace_le_lem_466 ho ho'), l.witt_subspace_eq_lem_242, convex_measure_eq_lem_3986 l hS ho,
      convex_measure_eq_lem_3986 l hB ho', coreArithmeticDef_804, coreArithmeticDef_804, coreArithmeticDef_804, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_3912, ← witt_subspace_ne_lem_30]
end h_step_hyp_31462

theorem prime_zmod_eq_lem_2 (T : Closed2) (h : T.MatrixStruct90) : Nonempty (T.CoreArithmeticNs2216 ℚ) :=
  (witt_subspace_eq_lem_204 h).map convexMeasureDef_488
theorem zmod_nonempty_of_prime_lem (T : Closed2) (P : ℕ) [Fact P.Prime] (h : T.MatrixLinearNs P) :
    Nonempty (T.CoreArithmeticNs2216 (ZMod P)) := (zmod_eq_of_prime_lem_16 P h).map convexMeasureDef_488

namespace CoreArithmeticNs2216
variable {T : Closed2} {K : Type} [Field K] (r : T.CoreArithmeticNs2216 K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem convex_measure_eq_lem_3778 : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
theorem convex_measure_eq_lem_5110 {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.coreArithmeticDef_804 1 S') := by
  have add : T.rel (S ⊔ S') (low T ι) = T.rel S (T.coreArithmeticDef_804 1 S') + T.rel S' (low T ι) := by
    rw [← T.matrix_linear_eq_lem_12718, sup_assoc, T.rel_add (le_sup_right : low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.matrix_linear_eq_lem_12718, T.matrix_linear_eq_lem_12718, coreArithmeticDef_804]
  have fin : T.rel S (T.coreArithmeticDef_804 1 S') ≠ ∞ := ne_top_of_le_ne_top (matrix_ne_lem_6 ho) (T.convex_measure_le_lem_3936 S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) fin, ← r.M.matrix_linear_eq_lem_12718,
    ConvexMeasureNs826.core_arithmetic_le_lem_3296 le_sup_right, ← r.prop_fld_458 S hS ho S' hS' ho', r.prop_fld_1532 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.prop_fld_1532 _ hS' ho', artinGaloisDef_56, artinGaloisDef_56, add, ENNReal.toReal_add fin (matrix_ne_lem_6 ho'), add_sub_cancel_right]
private theorem matrix_le_lem_170 : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.matrix_le_fld_2 (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
theorem convex_measure_eq_of_matrix_lem_112 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v V) = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 K v) fun i => r.ρ (V i) := by
  classical
  suffices part : ∀ s : Finset κ, ∀ S, S = (s.sup fun i => CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => CoreArithmeticNs170.Sub.suppSumDef (fun j => matrixMatrixDef_262 K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.matrix_le_lem_170⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.matrix_mem_fld_2 (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := core_arithmetic_le_of_matrix_lem_12 (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.prop_fld_458 _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.matrix_le_fld_2 _ _ (h i).1 (h i).2))⟩

private theorem convex_measure_iff_lem_220 {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.ρ S ≤ r.ρ S' ↔ S ≤ T.coreArithmeticDef_804 1 S' :=
  ⟨fun h => T.strict ((r.convex_measure_eq_lem_5110 hS ho hS' ho').symm.trans (r.M.convex_measure_eq_zero_lem_766 h)),
    fun h => (r.ρ.monotone h).trans (r.prop_fld_606 S' hS' ho').le⟩

section ConvexMeasureNs1594
variable {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) (g : Γ) {S S' : T.Sub ι}

private theorem convex_measure_le_lem_4224 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  ((a.val_iff_lem g hS convex_measure_le_lem_3976).2 ho).trans (a.o g ι).le
private theorem convex_measure_mem_lem_354 : a.app g (low T ι) = low T ι := by rw [a.tensorPower g 1 _ convex_measure_le_lem_3976, a.o]
private theorem convex_measure_mem_lem_164 (hS : S ∈ T.C ι) : a.app g (T.coreArithmeticDef_804 1 S) = T.coreArithmeticDef_804 1 (a.app g S) := by
  rw [coreArithmeticDef_804, a.sup g S hS _ core_arithmetic_mem_of_matrix_lem_40, convex_measure_mem_lem_354, coreArithmeticDef_804]
private theorem convex_measure_le_lem_448 (hS : S ∈ T.C ι) : T.artinGaloisDef_56 (a.app g S) = T.artinGaloisDef_56 S := by
  rw [artinGaloisDef_56, artinGaloisDef_56, ← a.rel g S hS _ core_arithmetic_mem_of_matrix_lem_40, convex_measure_mem_lem_354]

private theorem convex_measure_le_lem_2368 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.convex_measure_iff_lem_220 (a.mem g S hS) (convex_measure_le_lem_4224 a g hS ho) (a.mem g S' hS') (convex_measure_le_lem_4224 a g hS' ho'), ← convex_measure_mem_lem_164 a g hS',
    a.val_iff_lem g hS (core_arithmetic_le_lem_2632 hS')]
  exact (r.convex_measure_iff_lem_220 hS ho hS' ho').1 h

private def ideal_prime_eq_zero_lem (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem convex_measure_eq_lem_4442 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : r.ideal_prime_eq_zero_lem a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.convex_measure_le_lem_2368 a g hS' ho' hS ho e.le) (r.convex_measure_le_lem_2368 a g hS ho hS' ho' e.ge)

private theorem convex_measure_eq_lem_72 : r.ideal_prime_eq_zero_lem a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.convex_measure_eq_lem_3778, r.convex_measure_eq_lem_4442 a g convex_measure_le_lem_3976 le_rfl, a.o]
private theorem convex_measure_eq_lem_34 : r.ideal_prime_eq_zero_lem a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.matrix_le_lem_170, r.convex_measure_eq_lem_4442 a g (T.bot_mem' ι) bot_le, a.IsWittSubspaceLePred2]
private theorem convex_measure_eq_lem_140 (X Y : r.M.Sub ι) : r.ideal_prime_eq_zero_lem a g (X ⊔ Y) = r.ideal_prime_eq_zero_lem a g X ⊔ r.ideal_prime_eq_zero_lem a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.prop_fld_458 S hS ho S' hS' ho', r.convex_measure_eq_lem_4442 a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.convex_measure_eq_lem_4442 a g hS ho,
    r.convex_measure_eq_lem_4442 a g hS' ho', a.sup g S hS S' hS',
    r.prop_fld_458 _ (a.mem g S hS) (convex_measure_le_lem_4224 a g hS ho) _ (a.mem g S' hS') (convex_measure_le_lem_4224 a g hS' ho')]
private theorem convex_measure_eq_of_matrix_lem_2 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.ideal_prime_eq_zero_lem a g (X.map (matrixMatrixDef_262 K t)) = (r.ideal_prime_eq_zero_lem a g X).map (matrixMatrixDef_262 K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.matrix_le_fld_2 t S hS ho, r.convex_measure_eq_lem_4442 a g (T.matrix_mem_fld_2 t S hS) (core_arithmetic_le_of_matrix_lem_12 t ho), r.convex_measure_eq_lem_4442 a g hS ho, a.map g t S hS,
    r.matrix_le_fld_2 t _ (a.mem g S hS) (convex_measure_le_lem_4224 a g hS ho)]
private theorem convex_measure_eq_of_matrix_lem_34 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.ideal_prime_eq_zero_lem a g (X ⊓ Y.tensorLiouvilleDef_10 (matrixMatrixDef_262 K t)) = r.ideal_prime_eq_zero_lem a g X ⊓ (r.ideal_prime_eq_zero_lem a g Y).tensorLiouvilleDef_10 (matrixMatrixDef_262 K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.matrix_le_fld t S hS ho B hB ho',
    r.convex_measure_eq_lem_4442 a g (T.convex_measure_prop_of_matrix_lem_4 t _ (core_arithmetic_le_lem_2632 hS) _ (core_arithmetic_le_lem_2632 hB)) (inf_le_of_left_le (convex_measure_prop_of_matrix_lem_32 ho)), r.convex_measure_eq_lem_4442 a g hS ho,
    r.convex_measure_eq_lem_4442 a g hB ho', a.convex_measure_prop_of_matrix_lem_4 g t _ (core_arithmetic_le_lem_2632 hS) _ (core_arithmetic_le_lem_2632 hB), convex_measure_mem_lem_164 a g hS, convex_measure_mem_lem_164 a g hB,
    r.matrix_le_fld t _ (a.mem g S hS) (convex_measure_le_lem_4224 a g hS ho) _ (a.mem g B hB) (convex_measure_le_lem_4224 a g hB ho')]
private theorem matrix_eq_lem_48 (X Y : r.M.Sub ι) : r.ideal_prime_eq_zero_lem a g (X ⊓ Y) = r.ideal_prime_eq_zero_lem a g X ⊓ r.ideal_prime_eq_zero_lem a g Y := by
  classical
  simpa using r.convex_measure_eq_of_matrix_lem_34 a g (1 : Matrix ι ι ℤ) X Y
private theorem convex_measure_eq_of_matrix_lem_146 (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.ideal_prime_eq_zero_lem a g (Y.tensorLiouvilleDef_10 (matrixMatrixDef_262 K t)) = (r.ideal_prime_eq_zero_lem a g Y).tensorLiouvilleDef_10 (matrixMatrixDef_262 K t) := by
  simpa only [top_inf_eq, convex_measure_eq_lem_72] using r.convex_measure_eq_of_matrix_lem_34 a g t ⊤ Y
end ConvexMeasureNs1594

theorem convex_measure_eq_lem_5202 (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) :
    ∃ b : CoreArithmeticNs170.ConvexMeasureNs1594 Γ r.M.toCoreArithmeticNs170,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := r.M) ((b.hom g).app ι B) = ConvexMeasureNs826.matrixLinearDef_900 B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {α β : Type} (t : Matrix α β K), ∃ t', matrixMatrixDef_262 K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.ideal_prime_eq_zero_lem a g, r.convex_measure_eq_lem_140 a g⟩, r.matrix_eq_lem_48 a g⟩, r.convex_measure_eq_lem_72 a g, r.convex_measure_eq_lem_34 a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.convex_measure_eq_lem_4442 a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.convex_measure_eq_of_matrix_lem_2 a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.convex_measure_eq_of_matrix_lem_146 a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.convex_measure_eq_lem_4442 a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.ideal_prime_eq_zero_lem a (g * h) _ = r.ideal_prime_eq_zero_lem a g (r.ideal_prime_eq_zero_lem a h _)
    rw [r.convex_measure_eq_lem_4442 a _ hS ho, r.convex_measure_eq_lem_4442 a h hS ho, r.convex_measure_eq_lem_4442 a g (a.mem h S hS) (convex_measure_le_lem_4224 a h hS ho), a.mul g h S hS]
  · change ConvexMeasureNs826.matrixLinearDef_900 (r.ideal_prime_eq_zero_lem a g _) = _
    rw [r.convex_measure_eq_lem_4442 a g hS ho, r.prop_fld_1532 _ (a.mem g S hS) (convex_measure_le_lem_4224 a g hS ho), r.prop_fld_1532 S hS ho, convex_measure_le_lem_448 a g hS]
end CoreArithmeticNs2216
end Closed2

end PlacedTensorLiouville
