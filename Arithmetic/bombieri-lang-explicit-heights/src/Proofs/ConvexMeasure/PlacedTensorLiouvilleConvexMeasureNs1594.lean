module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
import Proofs.CoreArithmetic.CoreArithmeticNs3206CoreArithmeticLe
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace Closed2

structure ConvexMeasureNs1594 (T : Closed2) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  convex_measure_prop_of_matrix_lem_4 : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.tensorLiouvilleDef_10 t) = app g S ⊓ (app g B).tensorLiouvilleDef_10 t
  convex_measure_eq_lem_4092 : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.convex_measure_eq_lem_4092 B) = (app g S).convex_measure_eq_lem_4092 (app g B)
  tensorPower : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.tensorPower t S) = T.tensorPower t (app g S)

namespace ConvexMeasureNs1594
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem convex_measure_mem_lem_4 (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem convex_measure_iff_lem_10 (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem val_iff_lem (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.convex_measure_eq_zero_lem_766 h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.convex_measure_eq_zero_lem_766 h))⟩
theorem convex_measure_prop_lem_8 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using a.convex_measure_prop_of_matrix_lem_4 g 1 S hS S' hS'
theorem IsWittSubspaceLePred2 (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem convex_measure_mem_lem_94 (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ convex_measure_le_lem_3976 S hS, a.o]
theorem convex_measure_mem_lem_430 (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ convex_measure_le_lem_3976, a.o]
theorem convex_measure_mem_lem_458 (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.prop_fld_1106 ι hS
  rw [convex_measure_iff_lem_172 (a.mem g S hC), a.convex_measure_mem_lem_94 g hC]
  exact (T.fin S hS).2
theorem convex_measure_eq_lem_7024 (g : Γ) (hS : S ∈ T.L ι) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (a.app g S) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S := by
  rw [ConvexMeasureNs1682.convex_measure_eq_lem_7024, ConvexMeasureNs1682.convex_measure_eq_lem_7024, a.convex_measure_mem_lem_94 g (T.prop_fld_1106 ι hS), a.convex_measure_mem_lem_430 g (T.prop_fld_1106 ι hS)]
theorem convex_measure_mem_lem_80 (g : Γ) (t : ℝ) : a.app g (T.tensorPower t (T.o.pow ι)) = T.tensorPower t (T.o.pow ι) := by rw [a.tensorPower g t _ convex_measure_le_lem_3976, a.o]
theorem convex_measure_le_lem_18 (g : Γ) (h : T.ConvexMeasureNs26 S) : T.ConvexMeasureNs26 (a.app g S) ∧ T.artinGaloisDef_56 (a.app g S) = T.artinGaloisDef_56 S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.val_iff_lem g h.1 convex_measure_le_lem_3976).2 h.2.1
  · rw [← a.convex_measure_mem_lem_80 g t, ← a.convex_measure_prop_lem_8 g h.1 (T.submodule_lt_lem_10 t _ convex_measure_le_lem_3976), h.2.2 t ht, a.tensorPower g t S h.1]
  · rw [artinGaloisDef_56, artinGaloisDef_56, ← a.rel g S h.1 _ (T.submodule_lt_lem_10 1 _ convex_measure_le_lem_3976), a.convex_measure_mem_lem_80]
private theorem convex_measure_le_lem_276 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.IsAbsExistsPred10 (a.app g S) ≤ a.app g (T.IsAbsExistsPred10 S) :=
  let ⟨p, le, _⟩ := tendsto_le_lem_8 hS ho
  convex_measure_le_lem_1360 (a.mem g S hS) (a.convex_measure_le_lem_18 g p).1 ((a.val_iff_lem g hS p.1).2 le)
theorem IsAbsExistsPred10 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.IsAbsExistsPred10 S) = T.IsAbsExistsPred10 (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.val_iff_lem g hS convex_measure_le_lem_3976).2 ho
  have mem := (tendsto_le_lem_8 (a.mem g S hS) ho').1.1
  have back := a.convex_measure_le_lem_276 g⁻¹ (a.mem g S hS) ho'
  rw [a.convex_measure_mem_lem_4 g hS, ← a.val_iff_lem g (tendsto_le_lem_8 hS ho).1.1 (a.mem _ _ mem), a.convex_measure_iff_lem_10 g mem] at back
  exact le_antisymm back (a.convex_measure_le_lem_276 g hS ho)
theorem convex_measure_prop_lem_64 (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.CoreArithmeticNs2624 s S) :
    T.CoreArithmeticNs2624 (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.val_iff_lem g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.convex_measure_iff_lem_10 g hB, a.val_iff_lem g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.val_iff_lem g hB' (hs A hA)).1 ?_
  rw [a.convex_measure_iff_lem_10 g hB]
  exact low _ ⟨A, hA, rfl⟩

def core_arithmetic_eq_lem_18178 (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.convex_measure_mem_lem_458 g A.2⟩
theorem convex_measure_eq_lem_3760 (g : Γ) (A B : T.L Unit) : a.core_arithmetic_eq_lem_18178 g (A ⊓ B) = a.core_arithmetic_eq_lem_18178 g A ⊓ a.core_arithmetic_eq_lem_18178 g B :=
  Subtype.ext (a.convex_measure_prop_lem_8 g (T.prop_fld_1106 _ A.2) (T.prop_fld_1106 _ B.2))
theorem convex_measure_eq_lem_5286 (g : Γ) (A : T.L Unit) : val (a.core_arithmetic_eq_lem_18178 g A) = val A := a.convex_measure_eq_lem_7024 g A.2
theorem convex_measure_eq_lem_5292 (g : Γ) (s : ℝ) (A : T.L Unit) : a.core_arithmetic_eq_lem_18178 g (ConvexMeasureNs1242.shift s A) = ConvexMeasureNs1242.shift s (a.core_arithmetic_eq_lem_18178 g A) := by
  have e : ∀ B : T.L Unit, (ConvexMeasureNs1242.shift s B).1 = T.tensorPower (-s) B.1 := fun B => by rw [T.prop_fld_156, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.tensorPower g _ _ (T.prop_fld_1106 _ A.2)).trans (e (a.core_arithmetic_eq_lem_18178 g A)).symm))
theorem convex_measure_le_lem_1834 (g : Γ) : a.core_arithmetic_eq_lem_18178 g ConvexMeasureNs1242.base = ConvexMeasureNs1242.base := Subtype.ext (a.o g Unit)
theorem convex_measure_le_lem_4178 (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.core_arithmetic_eq_lem_18178 g n.pt ≤ ConvexMeasureNs1242.shift s (a.core_arithmetic_eq_lem_18178 g n.pt) :=
  (Chain2.convexMeasureDef_6 _ (a.convex_measure_eq_lem_3760 g) (a.convex_measure_eq_lem_5286 g) (a.convex_measure_eq_lem_5292 g) (a.convex_measure_le_lem_1834 g) n).chain s hs
theorem integrable_eq_lem_244 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ConvexMeasureNs2062.rel (a.core_arithmetic_eq_lem_18178 g n.pt) (ConvexMeasureNs1242.shift r ConvexMeasureNs1242.base)) (Set.Ioi 0) :=
  (Chain2.convexMeasureDef_6 _ (a.convex_measure_eq_lem_3760 g) (a.convex_measure_eq_lem_5286 g) (a.convex_measure_eq_lem_5292 g) (a.convex_measure_le_lem_1834 g) n).integrable_eq_fld_4
theorem integrable_eq_lem_50 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ConvexMeasureNs2062.rel ConvexMeasureNs1242.base (ConvexMeasureNs1242.shift r (a.core_arithmetic_eq_lem_18178 g n.pt))) (Set.Ioi 0) :=
  (Chain2.convexMeasureDef_6 _ (a.convex_measure_eq_lem_3760 g) (a.convex_measure_eq_lem_5286 g) (a.convex_measure_eq_lem_5292 g) (a.convex_measure_le_lem_1834 g) n).integrable_eq_fld_2
def convexMeasureDef_598 (g : Γ) (n : T.X) : T.X := ⟨a.core_arithmetic_eq_lem_18178 g n.pt, a.convex_measure_le_lem_4178 g n, a.integrable_eq_lem_244 g n, a.integrable_eq_lem_50 g n⟩
theorem convex_measure_eq_lem_6906 (n : T.X) : a.convexMeasureDef_598 1 n = n := Chain2.ext (Subtype.ext (a.one _ (T.prop_fld_1106 _ n.pt.2)))
theorem convex_measure_eq_lem_5586 (g h : Γ) (n : T.X) : a.convexMeasureDef_598 (g * h) n = a.convexMeasureDef_598 g (a.convexMeasureDef_598 h n) :=
  Chain2.ext (Subtype.ext (a.mul g h _ (T.prop_fld_1106 _ n.pt.2)))
theorem convex_measure_eq_lem_5640 (g : Γ) : Isometry (a.convexMeasureDef_598 g) :=
  Chain2.convex_measure_eq_lem_2126 _ (a.convex_measure_eq_lem_3760 g) (a.convex_measure_eq_lem_5286 g) (a.convex_measure_eq_lem_5292 g) (a.convex_measure_le_lem_1834 g)
theorem convex_measure_eq_lem_6376 (g : Γ) : a.convexMeasureDef_598 g Chain2.o = Chain2.o := Chain2.ext (a.convex_measure_le_lem_1834 g)
def convexMeasureDef_44 : MulAction Γ T.X where
  smul := a.convexMeasureDef_598
  one_smul := a.convex_measure_eq_lem_6906
  mul_smul := a.convex_measure_eq_lem_5586
theorem convex_measure_eq_lem_3660 : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.convexMeasureDef_598 g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.convexMeasureDef_598 g
      invFun := a.convexMeasureDef_598 g⁻¹
      left_inv := fun n => by rw [← convex_measure_eq_lem_5586, inv_mul_cancel, convex_measure_eq_lem_6906]
      right_inv := fun n => by rw [← convex_measure_eq_lem_5586, mul_inv_cancel, convex_measure_eq_lem_6906]
      isometry_toFun := a.convex_measure_eq_lem_5640 g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.convex_measure_eq_lem_5586 g h), fun _ _ => rfl⟩
end ConvexMeasureNs1594

theorem convex_measure_eq_lem_5202 (T : Closed2) {A : Type} (U : A → T.Sub Unit) (gen : T.toConvexMeasureNs1682.GeneralPosition U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (convex_measure_eq_lem_7024 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), CoreArithmeticEvalNs v →
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => U (ψ g (α i))) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.tensorPower t (U α) ∧ ∀ g, U (ψ g α') = T.tensorPower t (U (ψ g α))) :
    ∃ a : T.ConvexMeasureNs1594 Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, CoreArithmeticNs3206.CoreArithmeticNs194 U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (CoreArithmeticNs3316.convex_measure_eq_of_matrix_lem_130 T.toConvexMeasureNs1682 T.toConvexMeasureNs1682 U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α core_arithmetic_eq_lem_15176 => by rw [NNReal.coe_one, one_mul]; exact convex_measure_eq_lem_7024 g v α core_arithmetic_eq_lem_15176) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have h_step_hyp_4070 : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → CoreArithmeticNs3206.CoreArithmeticNs262 U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .core_arithmetic_eq_lem_114 gen hS
  have h_step_hyp_46344 : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, CoreArithmeticNs3206.CoreArithmeticNs262 U (U ∘ ψ h) S S' →
      CoreArithmeticNs3206.CoreArithmeticNs262 U (U ∘ ψ g) S' S'' → CoreArithmeticNs3206.CoreArithmeticNs262 U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).core_arithmetic_prop_lem_198 h₁ h₂
  have combinatorics_graph_eq_lem_462 : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, CoreArithmeticNs3206.CoreArithmeticNs262 U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).core_arithmetic_eq_lem_2290 hS'
    have h₂ := (c g).core_arithmetic_eq_lem_2290 h₁.right
    have h := h_step_hyp_46344 g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).convex_measure_mem_lem_14 h (h_step_hyp_4070 hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).matrix_linear_exists_lem_20
    mem := fun g _ _ _ hS => ((c g).core_arithmetic_eq_lem_2290 hS).right
    one := fun _ hS => (c 1).core_arithmetic_eq_lem_262 (h_step_hyp_4070 hS)
    mul := fun g h _ _ _ hS =>
      (c _).core_arithmetic_eq_lem_262 (h_step_hyp_46344 g h ((c h).core_arithmetic_eq_lem_2290 hS) ((c g).core_arithmetic_eq_lem_2290 ((c h).core_arithmetic_eq_lem_2290 hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).tensor_liouville_eq_of_matrix_lem_4 ((c g).core_arithmetic_eq_lem_2290 hS) ((c g).core_arithmetic_eq_lem_2290 hS')
    o := fun g _ _ => (c g).core_arithmetic_eq_lem_262 (c g).core_arithmetic_mem_lem_356
    sup := fun g _ _ _ hS _ hS' => (c g).core_arithmetic_eq_lem_262 (((c g).core_arithmetic_eq_lem_2290 hS).abs_eq_lem_14 ((c g).core_arithmetic_eq_lem_2290 hS'))
    map := fun g _ _ _ _ t _ hS => (c g).core_arithmetic_eq_lem_262 ((c g).core_arithmetic_eq_of_matrix_lem_888 t ((c g).core_arithmetic_eq_lem_2290 hS))
    convex_measure_prop_of_matrix_lem_4 := fun g _ _ _ _ t _ hS _ hB =>
      (c g).core_arithmetic_eq_lem_262 ((c g).core_arithmetic_prop_of_matrix_lem_96 (combinatorics_graph_eq_lem_462 g) t ((c g).core_arithmetic_eq_lem_2290 hS) ((c g).core_arithmetic_eq_lem_2290 hB))
    convex_measure_eq_lem_4092 := fun g _ _ _ _ _ hS _ hB => (c g).core_arithmetic_eq_lem_262 (((c g).core_arithmetic_eq_lem_2290 hS).convex_measure_eq_lem_4092 ((c g).core_arithmetic_eq_lem_2290 hB))
    tensorPower := fun g t _ _ _ hS => (c g).core_arithmetic_eq_lem_262 ((c g).core_arithmetic_eq_lem_25374 t ((c g).core_arithmetic_eq_lem_2290 hS)) },
    fun g α => (c g).core_arithmetic_eq_lem_262 ((c g).core_arithmetic_eq_lem_15780 α)⟩
end Closed2

end PlacedTensorLiouville
