module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem zmod_eq_lem_760 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  show ((((E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  have h : AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) = (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).equivFun.symm (fun c => ((X o c).val : ℤ)) := by
    simp [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Int.cast_natCast]

private theorem artin_galois_le_lem_836 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    hr.trans ((pow_le_pow_right₀ IsConvexMeasureExistsPred82 (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

private theorem artin_galois_eq_lem_6942 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) :
    E.P ^ r * E.artinGaloisDef_740 r = E.top := by
  unfold SchemesCurvesNs564.artinGaloisDef_740 SchemesCurvesNs564.top
  rw [← pow_add, Nat.add_sub_cancel' (artin_galois_le_lem_836 E hr)]

private def IsCombinatoricsGraphIffPred (m n N : ℕ) (x : ZMod m × ZMod n) : ZMod N := ((x.1.val + m * x.2.val : ℕ) : ZMod N)

private theorem bij_prop_lem_6 {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    Function.Bijective (IsCombinatoricsGraphIffPred m n N) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · refine ⟨(((z.val : ℕ) : ZMod m), ((z.val / m : ℕ) : ZMod n)), ?_⟩
    have hz : z.val < N := ZMod.val_lt z
    have hq : z.val / m < n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))]
      rw [mul_comm] at h
      omega
    simp only [IsCombinatoricsGraphIffPred, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · simp [ZMod.card, h]

private def zmodDef_18 {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    ZMod m × ZMod n ≃ ZMod N :=
  Equiv.ofBijective _ (bij_prop_lem_6 h)

private def artinGaloisDef_224 (D : Type) {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    convexMeasureDef_696 D m × convexMeasureDef_696 D n ≃ convexMeasureDef_696 D N where
  toFun x := fun j => zmodDef_18 h (x.1 j, x.2 j)
  invFun z := (fun j => ((zmodDef_18 h).symm (z j)).1, fun j => ((zmodDef_18 h).symm (z j)).2)
  left_inv x := by
    ext j <;> simp
  right_inv z := by
    funext j
    simp

private theorem zmod_eq_lem_1016 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) :
    E.tensor_liouville_le_lem_2 r Ê = Ê := by
  funext o j
  rw [zmod_eq_lem_760, ZMod.natCast_zmod_val]

private theorem artin_galois_eq_lem_1842 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
    (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : E.P ^ r * E.artinGaloisDef_740 r = E.top) :
    E.zmodDef_134 r Ê H E.top = fun ω => artinGaloisDef_224 E.w.D h (Ê ω, H ω) := by
  funext ω j
  show (((E.tensor_liouville_le_lem_2 r Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod E.top) = _
  rw [zmod_eq_lem_1016]
  rfl

theorem artin_galois_le_lem_2688 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (r : ℕ) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H₁ H₂ : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (r : ℝ) ≤ E.Z ^ 3 →
      E.artin_galois_prop_of_card_lem_82 r (E.zmodDef_134 r Ê H₁ E.top) H₂ = E.zmodDef_134 r Ê H₂ E.top := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (artin_galois_le_lem_836 E hr)
  have key : ∀ o j, E.tensor_liouville_le_lem_2 r (E.zmodDef_134 r Ê H₁ E.top) o j = Ê o j := by
    intro o j
    rw [zmod_eq_lem_760]
    show ((((((E.tensor_liouville_le_lem_2 r Ê o j).val + E.P ^ r * (H₁ o j).val : ℕ) : ZMod E.top)).val : ℕ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd),
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, zmod_eq_lem_1016]
  funext o j
  show (((E.tensor_liouville_le_lem_2 r (E.zmodDef_134 r Ê H₁ E.top) o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top) =
    (((E.tensor_liouville_le_lem_2 r Ê o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top)
  rw [key, zmod_eq_lem_1016]

theorem artin_galois_le_lem_3418 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (r : ℕ) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H₁ H₂ : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (r : ℝ) ≤ E.Z ^ 3 →
      MatrixLinearNs1134 (fun ω => (Ê ω, H₁ ω, H₂ ω)) → MatrixLinearNs1134 (fun ω => (E.zmodDef_134 r Ê H₁ E.top ω, H₂ ω)) := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := artin_galois_eq_lem_6942 E hr
  rw [artin_galois_eq_lem_1842 E r Ê H₁ h]
  let e : convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) ≃
      convexMeasureDef_696 E.w.D E.top × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) :=
    { toFun := fun x => (artinGaloisDef_224 E.w.D h (x.1, x.2.1), x.2.2)
      invFun := fun y => (((artinGaloisDef_224 E.w.D h).symm y.1).1, ((artinGaloisDef_224 E.w.D h).symm y.1).2, y.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e

theorem artin_galois_prop_lem_1558 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (r : ℕ) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (r : ℝ) ≤ E.Z ^ 3 →
      MatrixLinearNs1134 (fun ω => (Ê ω, H ω)) → MatrixLinearNs1134 (E.zmodDef_134 r Ê H E.top) := by
  refine ⟨0, fun E _ r Ê H hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := artin_galois_eq_lem_6942 E hr
  rw [artin_galois_eq_lem_1842 E r Ê H h]
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (artinGaloisDef_224 E.w.D h)

theorem convex_measure_eq_lem_2242 {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] {A : towerBound → α} {B C : towerBound → β}
    {D : towerBound → δ} (h : MatrixLinearNs1134 (fun ω => (A ω, B ω, C ω, D ω))) :
    MatrixLinearNs1134 (fun ω => ((A ω, B ω, C ω), D ω)) ∧ MatrixLinearNs1134 (fun ω => (A ω, B ω, C ω)) ∧
      MatrixLinearNs1134 (fun ω => (A ω, B ω)) ∧ MatrixLinearNs1134 (fun ω => (A ω, C ω)) ∧ MatrixLinearNs1134 D := by
  let e₁ : α × β × β × δ ≃ (α × β × β) × δ :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)), fun y => (y.1.1, y.1.2, y.2.1, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₃ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)), fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : MatrixLinearNs1134 (fun ω => ((A ω, B ω, C ω), D ω)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e₁
  have h₂ : MatrixLinearNs1134 (fun ω => ((A ω, B ω), (C ω, D ω))) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e₂
  have h₃ : MatrixLinearNs1134 (fun ω => ((A ω, C ω), (B ω, D ω))) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e₃
  exact ⟨h₁, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := D) h₁, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω => (C ω, D ω)) h₂,
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω => (B ω, D ω)) h₃,
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun ω => (A ω, B ω, C ω)) h₁⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720

end
