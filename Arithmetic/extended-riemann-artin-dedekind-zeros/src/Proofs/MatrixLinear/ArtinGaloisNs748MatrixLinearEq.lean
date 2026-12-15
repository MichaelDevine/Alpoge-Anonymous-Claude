module
public import Proofs.CoreArithmetic.ArtinGaloisNs748MatrixLinearNs1534

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville AnalyticZeroFree.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

theorem matrix_linear_eq_zero_of_matrix_lem_2 (N : ConvexMeasureNs826.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) {a : O} (ha : a ∈ 𝔓)
    (x : N.W) : a • x = 0 := by
  have hx : (fun _ : Unit => a • x) ∈ ((⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a)).1 := by
    refine Submodule.mem_map.2 ⟨fun _ => x, Submodule.mem_top, ?_⟩
    funext k
    simp [matrix_sum_iff_lem_12]
  rw [h a ha] at hx
  change _ ∈ (⊥ : Submodule O (Unit → N.W)) at hx
  exact congrFun ((Submodule.mem_bot O).1 hx) ()

theorem matrix_linear_nonempty_of_matrix_surj_lem (N : ConvexMeasureNs826.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) :
    ∃ N' : ConvexMeasureNs826.{0} (O ⧸ 𝔓), Nonempty (ConvexMeasureNs826.ArtinGaloisNs748 N N') := by
  have hT : Module.IsTorsionBySet O N.W (𝔓 : Set O) := fun x a => matrix_linear_eq_zero_of_matrix_lem_2 N h a.2 x
  letI : Module (O ⧸ 𝔓) N.W := hT.module
  haveI : IsScalarTower O (O ⧸ 𝔓) N.W := ⟨fun a s x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change (a * b) • x = a • (b • x)
    exact mul_smul a b x⟩
  haveI : SMulCommClass (O ⧸ 𝔓) O N.W := ⟨fun s a x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change b • (a • x) = a • (b • x)
    exact smul_comm b a x⟩
  have h_step_hyp_50860 : ∀ s : O ⧸ 𝔓, N.toCoreArithmeticNs170.MatrixLinearNs2004 (DistribSMul.toLinearMap O N.W s) := by
    intro s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    have e : DistribSMul.toLinearMap O N.W (Ideal.Quotient.mk 𝔓 b) =
        algebraMap O (Module.End O N.W) b := by
      ext x
      rw [Module.algebraMap_end_apply, ← Ideal.Quotient.algebraMap_eq]
      exact algebraMap_smul (O ⧸ 𝔓) b x
    rw [e]
    exact CoreArithmeticNs170.matrix_linear_eq_lem_9302 (M := N.toCoreArithmeticNs170) b
  have hact : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι O) (y : ι → N.W),
      arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = arithmeticAction N.W t y := by
    intro ι κ _ t y
    funext k
    simp only [matrix_sum_iff_lem_12, Matrix.map_apply, algebraMap_smul]
  let up : ∀ {ι : Type}, Submodule O (ι → N.W) → Submodule (O ⧸ 𝔓) (ι → N.W) := fun A =>
    { carrier := A
      add_mem' := A.add_mem
      zero_mem' := A.zero_mem
      smul_mem' := fun s x hx => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
        exact A.smul_mem b hx }
  have hres : ∀ {ι : Type} (A : Submodule O (ι → N.W)), (up A).restrictScalars O = A :=
    fun A => Submodule.ext fun _ => Iff.rfl
  let e : ∀ (ι : Type) [Fintype ι], N.Sub ι ≃o (ConvexMeasureNs826.matrixLinearDef_1508 N h_step_hyp_50860).Sub ι := fun ι _ =>
    { toFun := fun A => ⟨up A.1, by change (up A.1).restrictScalars O ∈ N.D ι; rw [hres]; exact A.2⟩
      invFun := fun B => ConvexMeasureNs826.submoduleDef_108 N h_step_hyp_50860 B
      left_inv := fun A => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      right_inv := fun B => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      map_rel_iff' := ⟨fun hle _ hx => hle hx, fun hle _ hx => hle hx⟩ }
  refine ⟨ConvexMeasureNs826.matrixLinearDef_1508 N h_step_hyp_50860, ⟨{ app := e, prop_fld_1656 := ?_, core_arithmetic_eq_lem_4674 := ?_, matrix_fld_26 := ?_ }⟩⟩
  · intro ι _ A
    have h1 : ConvexMeasureNs826.submoduleDef_108 N h_step_hyp_50860 (e ι A) = A := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
    change (N.rel (ConvexMeasureNs826.submoduleDef_108 N h_step_hyp_50860 (e ι A)) (ConvexMeasureNs826.submoduleDef_108 N h_step_hyp_50860 ⊥)).toReal = (N.rel A ⊥).toReal
    rw [h1]
    exact congrArg (fun X => (N.rel A X).toReal) (Subtype.ext (Submodule.ext fun _ => Iff.rfl))
  · intro ι κ _ _ t A
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ A.1.map (arithmeticAction N.W t) ↔ x ∈ (up A.1).map (arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change (∃ y, y ∈ A.1 ∧ arithmeticAction N.W t y = x) ↔
      ∃ y, y ∈ A.1 ∧ arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = x
    simp only [hact]
  · intro ι κ _ _ t B
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ B.1.comap (arithmeticAction N.W t) ↔ x ∈ (up B.1).comap (arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change arithmeticAction N.W t x ∈ B.1 ↔ arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))) x ∈ up B.1
    exact Iff.of_eq (congrArg (fun y => y ∈ B.1) (hact t x).symm)

theorem MatrixLinearNs1534.matrix_linear_eq_zero_of_det_lem {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} (l : MatrixLinearNs1534 B) :
    ∀ a ∈ 𝔓, (⊤ : l.N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥ := by
  intro a ha
  have hrange : ∀ X : l.N.Sub Unit, l.above X ∈ B.T.C Unit ∧ WittSubspaceNs538.low B.T Unit ≤ l.above X ∧
      l.above X ≤ B.T.o.pow Unit := fun X => (l.range (l.above X)).1 ⟨X, rfl⟩
  have hbot : l.above (⊥ : l.N.Sub Unit) = WittSubspaceNs538.low B.T Unit := by
    obtain ⟨X₀, h_step_hyp_40824⟩ := (l.range (WittSubspaceNs538.low B.T Unit)).2
      ⟨WittSubspaceNs538.core_arithmetic_mem_of_matrix_lem_40, le_rfl, WittSubspaceNs538.abs_le_lem_1646⟩
    refine le_antisymm ?_ (hrange ⊥).2.1
    rw [← h_step_hyp_40824]
    exact l.above.monotone bot_le
  apply l.above.injective
  rw [hbot, l.map]
  refine sup_eq_right.2 ?_
  by_cases h0 : a = 0
  · subst h0
    have hz : ((B.iso Unit).symm (l.above ⊤)).map (Matrix.of fun _ _ : Unit => (0 : O)) = ⊥ := by
      refine Subtype.ext ?_
      change Submodule.map (arithmeticAction _ (0 : Matrix Unit Unit O)) _ = ⊥
      rw [matrix_eq_zero_lem_194, Submodule.map_zero]
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [hz, (B.iso Unit).map_bot]
    exact bot_le
  · have ht : (Matrix.of fun _ _ : Unit => a) = a • (1 : Matrix Unit Unit O) := by
      ext ⟨⟩ ⟨⟩
      simp
    have zmodDef_48 : 1 ≤ B.val a := (B.matrix_linear_prop_lem_254 a h0 1).1 (by simpa using ha)
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [ht, B.scalar a h0 _ (hrange ⊤).1]
    calc B.T.tensorPower (B.val a : ℝ) (l.above ⊤) ≤ B.T.tensorPower 1 (l.above ⊤) :=
          Closed2.convex_measure_le_lem_3892 (by exact_mod_cast zmodDef_48) (hrange ⊤).1
      _ ≤ B.T.tensorPower 1 (B.T.o.pow Unit) :=
          (Closed2.submodule_abs_le_lem_32 1 (hrange ⊤).1 Closed2.convex_measure_le_lem_3976).2 (hrange ⊤).2.2

end ArtinDedekindLSeries.ArtinGaloisNs748
