module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
import Proofs.CoreArithmetic.CoreArithmeticNs3206CoreArithmeticMem
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974Part2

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
  rw [← a.mul g⁻¹ g S hS, inv_mul_cancel, a.one S hS]
theorem convex_measure_iff_lem_10 (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem val_iff_lem (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  constructor <;> intro h <;> apply T.strict
  · rw [← a.rel g S hS S' hS']; exact T.convex_measure_eq_zero_lem_766 h
  · rw [a.rel g S hS S' hS']; exact T.convex_measure_eq_zero_lem_766 h
private theorem convex_measure_iff_lem_98 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.val_iff_lem g (a.mem _ _ hS) hS', a.convex_measure_iff_lem_10 g hS]
theorem convex_measure_prop_lem_8 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  have hI := (T.C ι).inf_mem hS hS'
  have matrix_eq_zero_lem_168 := (T.C ι).inf_mem (a.mem g S hS) (a.mem g S' hS')
  refine le_antisymm (le_inf ((a.val_iff_lem g hI hS).2 inf_le_left) ((a.val_iff_lem g hI hS').2 inf_le_right)) ?_
  rw [a.convex_measure_iff_lem_98 g matrix_eq_zero_lem_168 hI]
  exact le_inf ((a.convex_measure_iff_lem_98 g matrix_eq_zero_lem_168 hS).1 inf_le_left) ((a.convex_measure_iff_lem_98 g matrix_eq_zero_lem_168 hS').1 inf_le_right)
theorem IsWittSubspaceLePred2 (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.val_iff_lem g h (a.mem _ _ h)).2 bot_le).trans_eq (a.convex_measure_iff_lem_10 g h))
theorem convex_measure_mem_lem_94 (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ convex_measure_le_lem_3976 S hS, a.o]
theorem convex_measure_mem_lem_430 (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ convex_measure_le_lem_3976, a.o]
theorem convex_measure_mem_lem_458 (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.prop_fld_1106 ι hS
  rw [convex_measure_iff_lem_172 (a.mem g S hC), a.convex_measure_mem_lem_94 g hC]
  exact (convex_measure_iff_lem_172 hC).1 hS
theorem convex_measure_eq_lem_7024 (g : Γ) (hS : S ∈ T.L ι) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (a.app g S) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S := by
  rw [ConvexMeasureNs1682.convex_measure_eq_lem_7024, ConvexMeasureNs1682.convex_measure_eq_lem_7024, a.convex_measure_mem_lem_94 g (T.prop_fld_1106 ι hS), a.convex_measure_mem_lem_430 g (T.prop_fld_1106 ι hS)]
theorem convex_measure_mem_lem_80 (g : Γ) (t : ℝ) : a.app g (T.tensorPower t (T.o.pow ι)) = T.tensorPower t (T.o.pow ι) := by
  rw [a.tensorPower g t _ convex_measure_le_lem_3976, a.o]
theorem convex_measure_le_lem_18 (g : Γ) (h : T.ConvexMeasureNs26 S) : T.ConvexMeasureNs26 (a.app g S) ∧ T.artinGaloisDef_56 (a.app g S) = T.artinGaloisDef_56 S := by
  obtain ⟨hS, ho, hw⟩ := h
  have hp : ∀ t, T.tensorPower t (T.o.pow ι) ∈ T.C ι := fun t => T.submodule_lt_lem_10 t _ convex_measure_le_lem_3976
  refine ⟨⟨a.mem g S hS, ((a.val_iff_lem g hS convex_measure_le_lem_3976).2 ho).trans (a.o g ι).le, fun t ht => ?_⟩, ?_⟩
  · rw [← a.convex_measure_mem_lem_80 g t, ← a.convex_measure_prop_lem_8 g hS (hp t), hw t ht, a.tensorPower g t S hS]
  · rw [Closed2.artinGaloisDef_56, Closed2.artinGaloisDef_56, ← a.rel g S hS _ (hp 1), a.convex_measure_mem_lem_80]
private theorem convex_measure_le_lem_276 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.IsAbsExistsPred10 (a.app g S) ≤ a.app g (T.IsAbsExistsPred10 S) := by
  obtain ⟨hp, hle, -⟩ := tendsto_le_lem_8 hS ho
  exact convex_measure_le_lem_1360 (a.mem g S hS) (a.convex_measure_le_lem_18 g hp).1 ((a.val_iff_lem g hS hp.1).2 hle)
theorem IsAbsExistsPred10 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.IsAbsExistsPred10 S) = T.IsAbsExistsPred10 (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' : a.app g S ≤ T.o.pow ι := ((a.val_iff_lem g hS convex_measure_le_lem_3976).2 ho).trans (a.o g ι).le
  have hp := (tendsto_le_lem_8 hS' ho').1.1
  have key := a.convex_measure_le_lem_276 g⁻¹ hS' ho'
  rw [a.convex_measure_mem_lem_4 g hS] at key
  refine le_antisymm ?_ (a.convex_measure_le_lem_276 g hS ho)
  rw [← a.convex_measure_iff_lem_10 g hp, a.val_iff_lem g (tendsto_le_lem_8 hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem convex_measure_prop_lem_64 (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.CoreArithmeticNs2624 s S) :
    T.CoreArithmeticNs2624 (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, h_step_hyp_56544⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.val_iff_lem g hS (hs A hA)).2 (low A hA)
  · rw [a.convex_measure_iff_lem_98 g hB hS]
    exact h_step_hyp_56544 _ (a.mem _ _ hB) fun A hA => (a.convex_measure_iff_lem_98 g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

def core_arithmetic_eq_lem_18178 (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.convex_measure_mem_lem_458 g A.2⟩
theorem convex_measure_eq_lem_3760 (g : Γ) (A B : T.L Unit) : a.core_arithmetic_eq_lem_18178 g (A ⊓ B) = a.core_arithmetic_eq_lem_18178 g A ⊓ a.core_arithmetic_eq_lem_18178 g B :=
  Subtype.ext (a.convex_measure_prop_lem_8 g (T.prop_fld_1106 _ A.2) (T.prop_fld_1106 _ B.2))
theorem convex_measure_eq_lem_5286 (g : Γ) (A : T.L Unit) : val (a.core_arithmetic_eq_lem_18178 g A) = val A := a.convex_measure_eq_lem_7024 g A.2
private theorem mvpoly_poly_eq_lem_76 (s : ℝ) (A : T.L Unit) : (ConvexMeasureNs1242.shift s A).1 = T.tensorPower (-s) A.1 := by
  show (T.shift s Unit A).1 = _
  rw [T.prop_fld_156, neg_neg]
theorem convex_measure_eq_lem_5292 (g : Γ) (s : ℝ) (A : T.L Unit) : a.core_arithmetic_eq_lem_18178 g (ConvexMeasureNs1242.shift s A) = ConvexMeasureNs1242.shift s (a.core_arithmetic_eq_lem_18178 g A) := by
  apply Subtype.ext
  show a.app g (ConvexMeasureNs1242.shift s A).1 = (ConvexMeasureNs1242.shift s (a.core_arithmetic_eq_lem_18178 g A)).1
  rw [mvpoly_poly_eq_lem_76, mvpoly_poly_eq_lem_76]
  exact a.tensorPower g _ _ (T.prop_fld_1106 _ A.2)
theorem convex_measure_le_lem_1834 (g : Γ) : a.core_arithmetic_eq_lem_18178 g ConvexMeasureNs1242.base = ConvexMeasureNs1242.base := Subtype.ext (a.o g Unit)
private theorem convex_measure_le_lem_1550 (g : Γ) (A B : T.L Unit) : ConvexMeasureNs2062.rel (a.core_arithmetic_eq_lem_18178 g A) (a.core_arithmetic_eq_lem_18178 g B) = ConvexMeasureNs2062.rel A B := by
  rw [ConvexMeasureNs2062.rel, ConvexMeasureNs2062.rel, ← a.convex_measure_eq_lem_3760, a.convex_measure_eq_lem_5286, a.convex_measure_eq_lem_5286]
theorem convex_measure_le_lem_4178 (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.core_arithmetic_eq_lem_18178 g n.pt ≤ ConvexMeasureNs1242.shift s (a.core_arithmetic_eq_lem_18178 g n.pt) := by
  rw [← a.convex_measure_eq_lem_5292]
  exact (a.val_iff_lem g (T.prop_fld_1106 _ n.pt.2) (T.prop_fld_1106 _ (ConvexMeasureNs1242.shift s n.pt).2)).2 (n.chain s hs)
theorem integrable_eq_lem_244 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ConvexMeasureNs2062.rel (a.core_arithmetic_eq_lem_18178 g n.pt) (ConvexMeasureNs1242.shift r ConvexMeasureNs1242.base)) (Set.Ioi 0) := by
  refine n.integrable_eq_fld_4.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.convex_measure_le_lem_1550 g n.pt, a.convex_measure_eq_lem_5292, a.convex_measure_le_lem_1834]
theorem integrable_eq_lem_50 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ConvexMeasureNs2062.rel ConvexMeasureNs1242.base (ConvexMeasureNs1242.shift r (a.core_arithmetic_eq_lem_18178 g n.pt))) (Set.Ioi 0) := by
  refine n.integrable_eq_fld_2.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.convex_measure_le_lem_1550 g ConvexMeasureNs1242.base, a.convex_measure_le_lem_1834, a.convex_measure_eq_lem_5292]
def convexMeasureDef_598 (g : Γ) (n : T.X) : T.X := ⟨a.core_arithmetic_eq_lem_18178 g n.pt, a.convex_measure_le_lem_4178 g n, a.integrable_eq_lem_244 g n, a.integrable_eq_lem_50 g n⟩
theorem convex_measure_eq_lem_6906 (n : T.X) : a.convexMeasureDef_598 1 n = n := Chain2.ext (Subtype.ext (a.one _ (T.prop_fld_1106 _ n.pt.2)))
theorem convex_measure_eq_lem_5586 (g h : Γ) (n : T.X) : a.convexMeasureDef_598 (g * h) n = a.convexMeasureDef_598 g (a.convexMeasureDef_598 h n) := Chain2.ext (Subtype.ext (a.mul g h _ (T.prop_fld_1106 _ n.pt.2)))
theorem convex_measure_eq_lem_5640 (g : Γ) : Isometry (a.convexMeasureDef_598 g) := Isometry.of_dist_eq fun n n' => by
  simp only [Chain2.integral_eq_lem_128, Chain2.coeffAbsSumDef, convexMeasureDef_598, ← a.convex_measure_eq_lem_5292, a.convex_measure_le_lem_1550]
theorem convex_measure_eq_lem_6376 (g : Γ) : a.convexMeasureDef_598 g Chain2.o = Chain2.o := Chain2.ext (a.convex_measure_le_lem_1834 g)
def convexMeasureDef_44 : MulAction Γ T.X where
  smul := a.convexMeasureDef_598
  one_smul := a.convex_measure_eq_lem_6906
  mul_smul := a.convex_measure_eq_lem_5586
theorem convex_measure_eq_lem_3660 : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.convexMeasureDef_598 g n :=
  ⟨{ toFun := fun g => ⟨⟨a.convexMeasureDef_598 g, a.convexMeasureDef_598 g⁻¹, fun n => by rw [← a.convex_measure_eq_lem_5586, inv_mul_cancel, a.convex_measure_eq_lem_6906],
       fun n => by rw [← a.convex_measure_eq_lem_5586, mul_inv_cancel, a.convex_measure_eq_lem_6906]⟩, a.convex_measure_eq_lem_5640 g⟩
     map_one' := IsometryEquiv.ext a.convex_measure_eq_lem_6906
     map_mul' := fun g h => IsometryEquiv.ext (a.convex_measure_eq_lem_5586 g h) }, fun _ _ => rfl⟩
end ConvexMeasureNs1594

theorem convex_measure_eq_lem_5202 (T : Closed2) {A : Type} (U : A → T.Sub Unit) (gen : T.toConvexMeasureNs1682.GeneralPosition U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (convex_measure_eq_lem_7024 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), CoreArithmeticEvalNs v →
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => U (ψ g (α i))) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.tensorPower t (U α) ∧ ∀ g, U (ψ g α') = T.tensorPower t (U (ψ g α))) :
    ∃ a : T.ConvexMeasureNs1594 Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, CoreArithmeticNs3206.CoreArithmeticNs194 U fun α => U (ψ g α) := fun g =>
    { gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        have h := (CoreArithmeticNs3316.convex_measure_eq_of_matrix_lem_130 T.toConvexMeasureNs1682 T.toConvexMeasureNs1682 U (fun α => U (ψ g α)) gen.1 (fun α => gen.1 _) 1
          (fun v α core_arithmetic_eq_lem_15176 => by simpa using convex_measure_eq_lem_7024 g v α core_arithmetic_eq_lem_15176) e e').2
        simpa using h
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α => let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  have c1 : CoreArithmeticNs3206.CoreArithmeticNs194 U U := by
    have h := c 1
    rwa [show (fun α => U (ψ 1 α)) = U from funext one] at h
  have comp : ∀ g h, ((fun α => U (ψ g α)) ∘ ψ h) = fun α => U (ψ (g * h) α) :=
    fun g h => funext fun α => (mul g h α).symm
  have combinatorics_graph_eq_lem_462 : ∀ g {ι : Type} [Fintype ι], ∀ Y ∈ T.C ι, ∃ X, CoreArithmeticNs3206.CoreArithmeticNs262 U (fun α => U (ψ g α)) X Y := by
    intro g ι _ Y hY
    have h₁ := (c g⁻¹).core_arithmetic_eq_lem_2290 hY
    have h₂ := (c g).core_arithmetic_eq_lem_2290 h₁.right
    have h₃ := (c g).core_arithmetic_prop_lem_198 (f := ψ g⁻¹) h₁ h₂
    rw [comp, mul_inv_cancel, show (fun α => U (ψ 1 α)) = U from funext one] at h₃
    exact ⟨_, c1.convex_measure_mem_lem_14 h₃ (CoreArithmeticNs3206.CoreArithmeticNs262.core_arithmetic_eq_lem_114 gen hY) ▸ h₂⟩
  refine ⟨{ app := fun g {ι} [Fintype ι] S => (c g).matrix_linear_exists_lem_20 S
            mem := fun g {ι} [Fintype ι] S hS => ((c g).core_arithmetic_eq_lem_2290 hS).right
            one := fun {ι} [Fintype ι] S hS => (c 1).core_arithmetic_eq_lem_262 (by
              rw [show (fun α => U (ψ 1 α)) = U from funext one]; exact CoreArithmeticNs3206.CoreArithmeticNs262.core_arithmetic_eq_lem_114 gen hS)
            mul := fun g h {ι} [Fintype ι] S hS => (c (g * h)).core_arithmetic_eq_lem_262 (by
              have h' := (c g).core_arithmetic_prop_lem_198 (f := ψ h) ((c h).core_arithmetic_eq_lem_2290 hS) ((c g).core_arithmetic_eq_lem_2290 ((c h).core_arithmetic_eq_lem_2290 hS).right)
              rwa [comp] at h')
            rel := fun g {ι} [Fintype ι] S hS S' hS' => (c g).tensor_liouville_eq_of_matrix_lem_4 ((c g).core_arithmetic_eq_lem_2290 hS) ((c g).core_arithmetic_eq_lem_2290 hS')
            o := fun g ι [Fintype ι] => (c g).core_arithmetic_eq_lem_262 (c g).core_arithmetic_mem_lem_356
            sup := fun g {ι} [Fintype ι] S hS S' hS' => (c g).core_arithmetic_eq_lem_262 (((c g).core_arithmetic_eq_lem_2290 hS).abs_eq_lem_14 ((c g).core_arithmetic_eq_lem_2290 hS'))
            map := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS => (c g).core_arithmetic_eq_lem_262 ((c g).core_arithmetic_eq_of_matrix_lem_888 t ((c g).core_arithmetic_eq_lem_2290 hS))
            convex_measure_prop_of_matrix_lem_4 := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS B hB =>
              (c g).core_arithmetic_eq_lem_262 ((c g).core_arithmetic_prop_of_matrix_lem_96 (combinatorics_graph_eq_lem_462 g) t ((c g).core_arithmetic_eq_lem_2290 hS) ((c g).core_arithmetic_eq_lem_2290 hB))
            convex_measure_eq_lem_4092 := fun g {ι κ} [Fintype ι] [Fintype κ] S hS B hB => (c g).core_arithmetic_eq_lem_262 (((c g).core_arithmetic_eq_lem_2290 hS).convex_measure_eq_lem_4092 ((c g).core_arithmetic_eq_lem_2290 hB))
            tensorPower := fun g t {ι} [Fintype ι] S hS => (c g).core_arithmetic_eq_lem_262 ((c g).core_arithmetic_eq_lem_25374 t ((c g).core_arithmetic_eq_lem_2290 hS)) },
    fun g α => (c g).core_arithmetic_eq_lem_262 ((c g).core_arithmetic_eq_lem_15780 α)⟩
end Closed2

end PlacedTensorLiouville
