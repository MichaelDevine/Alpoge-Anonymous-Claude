module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs798
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsZmodZmodLePred14 (E : SchemesCurvesNs564 L) (r : ℕ) (a : ZMod (E.P ^ r)) (h : ZMod (E.artinGaloisDef_740 r)) : ZMod E.top :=
  ((a.val + E.P ^ r * h.val : ℕ) : ZMod E.top)

theorem artin_galois_eq_of_zmod_lem_40 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (a : ZMod (E.P ^ r)) (h : ZMod (E.artinGaloisDef_740 r)) :
    (IsZmodZmodLePred14 E r a h).val = a.val + E.P ^ r * h.val := by
  have htop : E.P ^ r * E.artinGaloisDef_740 r = E.top := by
    simp only [SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have ha := ZMod.val_lt a
  have hh := ZMod.val_lt h
  have hlt : a.val + E.P ^ r * h.val < E.top := by
    rw [← htop]
    have : E.P ^ r * h.val + E.P ^ r ≤ E.P ^ r * E.artinGaloisDef_740 r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh
    omega
  unfold IsZmodZmodLePred14
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem artin_galois_eq_of_zmod_lem_44 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    {a a' : ZMod (E.P ^ r)} {h h' : ZMod (E.artinGaloisDef_740 r)} (he : IsZmodZmodLePred14 E r a h = IsZmodZmodLePred14 E r a' h') :
    a = a' ∧ h = h' := by
  have core_arithmetic_eq_lem_15176 := congrArg ZMod.val he
  rw [artin_galois_eq_of_zmod_lem_40 E hr, artin_galois_eq_of_zmod_lem_40 E hr] at core_arithmetic_eq_lem_15176
  have h_prod_le_hyp_18 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have h1 : a.val = a'.val := by
    have := congrArg (· % E.P ^ r) core_arithmetic_eq_lem_15176
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    exact this
  have h2 : h.val = h'.val := by
    have := congrArg (· / E.P ^ r) core_arithmetic_eq_lem_15176
    simp only [Nat.add_mul_div_left _ _ h_prod_le_hyp_18, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem zmod_eq_lem_50 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (z : ZMod E.top) : ∃ p : ZMod (E.P ^ r) × ZMod (E.artinGaloisDef_740 r), IsZmodZmodLePred14 E r p.1 p.2 = z := by
  have htop : E.P ^ r * E.artinGaloisDef_740 r = E.top := by
    simp only [SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have h_prod_le_hyp_18 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz := ZMod.val_lt z
  have log_height_le_lem_26 : z.val / E.P ^ r < E.artinGaloisDef_740 r := by
    rw [Nat.div_lt_iff_lt_mul h_prod_le_hyp_18, mul_comm, htop]; exact hz
  refine ⟨(((z.val % E.P ^ r : ℕ) : ZMod (E.P ^ r)), ((z.val / E.P ^ r : ℕ) : ZMod (E.artinGaloisDef_740 r))), ?_⟩
  apply ZMod.val_injective
  rw [artin_galois_eq_of_zmod_lem_40 E hr, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt log_height_le_lem_26,
    Nat.mod_add_div]

theorem combinatorics_graph_exists_lem_296 (E : SchemesCurvesNs564 L) {ν : Type} [Fintype ν] [DecidableEq ν] (r : ℕ) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Ê : ν → towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ] (V : towerBound → Γ)
    (h : MatrixLinearNs1134 (fun ω => ((fun i => Ê i ω), V ω))) :
    ∃ CombinatoricsGraphNs270 : ν → towerBound → convexMeasureDef_696 E.w.D E.top, MatrixLinearNs1134 (fun ω => ((fun i => CombinatoricsGraphNs270 i ω), V ω)) ∧ ∀ i, E.tensor_liouville_le_lem_2 r (CombinatoricsGraphNs270 i) = Ê i := by
  classical
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  set CoreArithmeticNs4006 : towerBound → (ν → convexMeasureDef_696 E.w.D (E.P ^ r)) × Γ := fun ω => ((fun i => Ê i ω), V ω) with h_step_hyp_25710
  obtain ⟨H, hH, hind⟩ := ArtinGaloisNs36.artin_galois_eq_lem_1820 (fun _ : Unit => CoreArithmeticNs4006) (fun _ => h.1)
    (ν × E.w.D → ZMod (E.artinGaloisDef_740 r))
  have h_inj_hyp_40 : PlacedTensorLiouville.MatrixLinearNs370.Indep CoreArithmeticNs4006 H := PlacedTensorLiouville.MatrixLinearNs370.Indep.mono hind (fun ω ω' e => congrFun e ()) (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 H)
  have hU := ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 h hH h_inj_hyp_40
  have hbij : Function.Bijective (fun p : ((ν → convexMeasureDef_696 E.w.D (E.P ^ r)) × Γ) × (ν × E.w.D → ZMod (E.artinGaloisDef_740 r)) =>
      (((fun i j => IsZmodZmodLePred14 E r (p.1.1 i j) (p.2 (i, j))) : ν → convexMeasureDef_696 E.w.D E.top), p.1.2)) := by
    constructor
    · rintro ⟨⟨a, v⟩, k⟩ ⟨⟨a', v'⟩, k'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      have hij : ∀ i j, a i j = a' i j ∧ k (i, j) = k' (i, j) := fun i j =>
        artin_galois_eq_of_zmod_lem_44 E hr (congrFun (congrFun he1 i) j)
      exact Prod.ext (Prod.ext (funext fun i => funext fun j => (hij i j).1) rfl)
        (funext fun p => (hij p.1 p.2).2)
    · rintro ⟨x, v⟩
      refine ⟨⟨⟨fun i j => (zmod_eq_lem_50 E hr (x i j)).choose.1, v⟩,
        fun p => (zmod_eq_lem_50 E hr (x p.1 p.2)).choose.2⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      funext i j
      exact (zmod_eq_lem_50 E hr (x i j)).choose_spec
  refine ⟨fun i ω j => IsZmodZmodLePred14 E r (Ê i ω j) (H ω (i, j)), ?_, fun i => ?_⟩
  · exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (Equiv.ofBijective _ hbij)
  · funext ω j
    have key : E.tensor_liouville_le_lem_2 r (fun ω j => IsZmodZmodLePred14 E r (Ê i ω j) (H ω (i, j))) ω j =
        (((IsZmodZmodLePred14 E r (Ê i ω j) (H ω (i, j))).val : ℤ) : ZMod (E.P ^ r)) := by
      simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, artin_galois_eq_lem_6138]
    rw [key, artin_galois_eq_of_zmod_lem_40 E hr, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs798

end
