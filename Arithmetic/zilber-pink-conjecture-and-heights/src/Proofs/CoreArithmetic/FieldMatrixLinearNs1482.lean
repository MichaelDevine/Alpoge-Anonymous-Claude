module
public import Proofs.CoreArithmetic.FieldStableCoreArithmeticEq

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure MatrixLinearNs1482 (T : Closed2) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.ConvexMeasureNs26 (u κ)
  pure' : ∀ (κ : Type) [Fintype κ], T.ConvexMeasureNs26 (u' κ)
  schemes_curves_eq_lem_248 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], IsMatrixLePred38 T ω (u κ)
  prop_fld_476 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], IsMatrixLePred38 T ω (u' κ)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), matrixMatrixDef_244 T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.artinGaloisDef_56 (u κ) = f * Fintype.card κ

namespace MatrixLinearNs1482
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (B : MatrixLinearNs1482 T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def ArtinGaloisNs846 (S : T.Sub (κ × D)) : Prop := Tendsto (fun φ : ℝ => T.rel S (T.tensorPower (-φ) (B.u κ))) atTop (𝓝 0)

theorem core_arithmetic_mem_lem_318 : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem core_arithmetic_mem_lem_544 : B.u' κ ∈ T.C (κ × D) := (B.pure' κ).1

theorem core_arithmetic_le_lem_1424 (a b : ℝ) : T.tensorPower a (B.u κ) ⊓ T.tensorPower b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc T.tensorPower a (B.u κ) ⊓ T.tensorPower b (B.u' κ) ≤ T.tensorPower (min a b) (B.u κ) ⊓ T.tensorPower (min a b) (B.u' κ) :=
        inf_le_inf (Closed2.convex_measure_le_lem_3892 (min_le_left a b) B.core_arithmetic_mem_lem_318) (Closed2.convex_measure_le_lem_3892 (min_le_right a b) B.core_arithmetic_mem_lem_544)
    _ = ⊥ := by rw [← Closed2.convex_measure_eq_lem_2640 _ B.core_arithmetic_mem_lem_318 B.core_arithmetic_mem_lem_544, B.inf, Closed2.convex_measure_mem_lem_446]

theorem ArtinGaloisNs846.mono {S S' : T.Sub (κ × D)} (h : B.ArtinGaloisNs846 S) (le : S' ≤ S) : B.ArtinGaloisNs846 S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => core_arithmetic_le_lem_4302 le _)

theorem ArtinGaloisNs846.abs_eq_lem_14 {S S' : T.Sub (κ × D)} (h : B.ArtinGaloisNs846 S) (h' : B.ArtinGaloisNs846 S') : B.ArtinGaloisNs846 (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    (fun _ => core_arithmetic_le_lem_2424 _ _ _)

theorem core_arithmetic_eq_lem_15882 : B.ArtinGaloisNs846 (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine (T.convex_measure_eq_zero_lem_766 ?_).symm
  calc B.u κ = T.tensorPower 0 (B.u κ) := (Closed2.convex_measure_mem_lem_46 B.core_arithmetic_mem_lem_318).symm
    _ ≤ T.tensorPower (-φ) (B.u κ) := Closed2.convex_measure_le_lem_3892 (by linarith) B.core_arithmetic_mem_lem_318

theorem core_arithmetic_mem_lem_1276 : B.ArtinGaloisNs846 (⊥ : T.Sub (κ × D)) := ArtinGaloisNs846.mono B (core_arithmetic_eq_lem_15882 B) bot_le

theorem ArtinGaloisNs846.tensorPower {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.ArtinGaloisNs846 S) (r : ℝ) : B.ArtinGaloisNs846 (T.tensorPower r S) := by
  have h2 : Tendsto (fun φ : ℝ => φ + r) atTop atTop := tendsto_atTop_add_const_right _ r tendsto_id
  refine (h.comp h2).congr (fun φ => ?_)
  show T.rel S (T.tensorPower (-(φ + r)) (B.u κ)) = T.rel (T.tensorPower r S) (T.tensorPower (-φ) (B.u κ))
  rw [← Closed2.convex_measure_eq_lem_4098 r hS (T.submodule_lt_lem_10 _ _ B.core_arithmetic_mem_lem_318), ← Closed2.core_arithmetic_eq_lem_15122 r _ B.core_arithmetic_mem_lem_318, show r + -(φ + r) = -φ by ring]

theorem core_arithmetic_eq_lem_21648 {S : T.Sub (κ × D)} (h : B.ArtinGaloisNs846 S) (ψ : ℝ) : S ⊓ T.tensorPower ψ (B.u' κ) = ⊥ := by
  set Z := S ⊓ T.tensorPower ψ (B.u' κ)
  have key : ∀ φ : ℝ, T.rel Z ⊥ ≤ T.rel S (T.tensorPower (-φ) (B.u κ)) := fun φ => by
    have IsConvexMeasureExistsPred82 : Z ⊓ T.tensorPower (-φ) (B.u κ) = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc Z ⊓ T.tensorPower (-φ) (B.u κ) ≤ T.tensorPower (-φ) (B.u κ) ⊓ T.tensorPower ψ (B.u' κ) :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ = ⊥ := B.core_arithmetic_le_lem_1424 _ _
    calc T.rel Z ⊥ = T.rel Z (T.tensorPower (-φ) (B.u κ)) := by rw [← IsConvexMeasureExistsPred82, T.prop_fld_2318]
      _ ≤ _ := core_arithmetic_le_lem_4302 inf_le_left _
  have h0 : T.rel Z ⊥ ≤ 0 := ge_of_tendsto' h key
  exact le_antisymm (T.strict (le_antisymm h0 bot_le)) bot_le

theorem core_arithmetic_eq_lem_17320 {S S' : T.Sub (κ × D)} (h : B.ArtinGaloisNs846 S) (h' : B.ArtinGaloisNs846 S') (ψ : ℝ) :
    T.rel (S ⊔ T.tensorPower ψ (B.u' κ)) (S' ⊔ T.tensorPower ψ (B.u' κ)) = T.rel S S' := by
  set V := T.tensorPower ψ (B.u' κ)
  have hW : S ⊓ (S' ⊔ V) = S ⊓ S' := by
    refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
    have h1 : S ⊓ (S' ⊔ V) ⊔ S' = S' := by
      have e := core_arithmetic_eq_lem_20150 V (le_sup_right : S' ≤ S ⊓ (S' ⊔ V) ⊔ S')
      rw [inf_eq_right.2 (sup_le inf_le_right le_sup_left)] at e
      rw [e]
      have : V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') ≤ (S ⊔ S') ⊓ V :=
              le_inf (inf_le_right.trans (sup_le_sup_right inf_le_left _)) inf_le_left
          _ = ⊥ := core_arithmetic_eq_lem_21648 B (ArtinGaloisNs846.abs_eq_lem_14 B h h') ψ
      rw [this, sup_bot_eq]
    exact le_inf inf_le_left (le_sup_left.trans h1.le)
  rw [core_arithmetic_le_lem_5056 S (le_sup_right : V ≤ S' ⊔ V), ← T.prop_fld_2318 S (S' ⊔ V), hW, T.prop_fld_2318]

theorem ArtinGaloisNs846.polynomial_rings_le_of_nat_deg_lem {S : T.Sub (κ × D)} (h : B.ArtinGaloisNs846 S) (t : Matrix κ' κ O) : B.ArtinGaloisNs846 (matrixMatrixDef_244 T ω t S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
  have hle : matrixMatrixDef_244 T ω t (T.tensorPower (-φ) (B.u κ)) ≤ T.tensorPower (-φ) (B.u κ') := by
    unfold matrixMatrixDef_244
    rw [← Closed2.convex_measure_eq_of_matrix_lem_154 _ _ B.core_arithmetic_mem_lem_318]
    exact (Closed2.submodule_abs_le_lem_32 _ (T.matrix_mem_fld_2 _ _ B.core_arithmetic_mem_lem_318) B.core_arithmetic_mem_lem_318).2 (B.op t)
  calc T.rel (matrixMatrixDef_244 T ω t S) (T.tensorPower (-φ) (B.u κ')) ≤ T.rel (matrixMatrixDef_244 T ω t S) (matrixMatrixDef_244 T ω t (T.tensorPower (-φ) (B.u κ))) :=
        core_arithmetic_le_lem_2124 _ hle
    _ ≤ T.rel S (T.tensorPower (-φ) (B.u κ)) := CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _

theorem convex_measure_mem_lem_80 (r : ℝ) : T.tensorPower r (T.o.pow (κ × D)) = T.tensorPower r (B.u κ) ⊔ T.tensorPower r (B.u' κ) := by
  rw [← Closed2.convex_measure_eq_lem_2176 _ B.core_arithmetic_mem_lem_318 B.core_arithmetic_mem_lem_544, B.sup]

end MatrixLinearNs1482

theorem core_arithmetic_prop_lem_2086 {T : Closed2} {ω : Module.Basis D ℤ O} {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : IsMatrixLePred38 T ω S) (r : ℝ) : IsMatrixLePred38 T ω (T.tensorPower r S) := fun a => by
  unfold matrixDef_708 matrixMatrixDef_244 at *
  rw [← Closed2.convex_measure_eq_of_matrix_lem_154 _ _ hS]
  exact (Closed2.submodule_abs_le_lem_32 _ (T.matrix_mem_fld_2 _ _ hS) hS).2 (h a)

end AnalyticZeroFree.Field
