module

public import Proofs.ConvexMeasure.FieldSumExists126
public import Proofs.CoreArithmetic.FieldZmodEqInj
public import Proofs.CoreArithmetic.CoreArithmeticNs2192SumProd16

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinDedekindLSeries.CoreArithmeticNs2870
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

def coreArithmeticDef_1350 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n) × convexMeasureDef_696 D M' ≃ convexMeasureDef_696 D (G.M 0) :=
  CoreArithmeticNs1058.coreArithmeticDef_788 _ _ _ hM.symm

def coreArithmeticDef_2732 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    towerBound → convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n) :=
  fun ω => ((coreArithmeticDef_1350 G M' hM).symm (CoreArithmeticNs562.top G 0 ω)).1

def coreArithmeticDef_1394 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) :
    towerBound → convexMeasureDef_696 D M' :=
  fun ω => ((coreArithmeticDef_1350 G M' hM).symm (CoreArithmeticNs562.top G j ω)).2

namespace CoreArithmeticNs2192

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem core_arithmetic_eq_lem_15038 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : towerBound) :
    CoreArithmeticNs562.top G j ω = coreArithmeticDef_1350 G M' hM (polynomialRingsDef_244 G (fun k => G.X k ω),
      mvpoly_poly_coeff_le_lem_92 G M' (fun k => G.X k ω) + coreArithmeticDef_2404 G M' (G.CoreArithmeticNs286 j ω) (G.MatrixLinearNs332 j ω)) := by
  funext d
  rw [zmod_eq_lem_2 G hπ, coreArithmeticDef_1350, CoreArithmeticNs1058.zmod_eq_lem_994]
  simp only [polynomialRingsDef_244, mvpoly_poly_coeff_le_lem_92, coreArithmeticDef_2404, Pi.add_apply, ← Nat.cast_add, ZMod.val_natCast]
  obtain ⟨w, h_step_hyp_24272⟩ : ∃ w, w = sumDef_628 G (fun k => G.X k ω) d / (G.q₀ : ℕ) ^ G.n +
      (sumProdDef_16 G * (G.CoreArithmeticNs286 j ω d).val + (G.q₀ : ℕ) ^ mvpolyPolyMvpolyDef_106 G * (G.MatrixLinearNs332 j ω d).val) := ⟨_, rfl⟩
  rw [← h_step_hyp_24272]
  have hL := Nat.mod_add_div (sumDef_628 G (fun k => G.X k ω) d) ((G.q₀ : ℕ) ^ G.n)
  have hw := Nat.mod_add_div w M'
  have key : sumDef_628 G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * sumProdDef_16 G * (G.CoreArithmeticNs286 j ω d).val + G.S * (G.MatrixLinearNs332 j ω d).val =
      sumDef_628 G (fun k => G.X k ω) d % (G.q₀ : ℕ) ^ G.n + (G.q₀ : ℕ) ^ G.n * (w % M') + G.M 0 * (w / M') := by
    rw [hM, convex_measure_iff_lem_252]
    zify at hL hw h_step_hyp_24272 ⊢
    linear_combination -hL - ((G.q₀ : ℕ) : ℤ) ^ G.n * hw - ((G.q₀ : ℕ) : ℤ) ^ G.n * h_step_hyp_24272
  rw [key, Nat.cast_add _ (G.M 0 * (w / M')), Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem core_arithmetic_eq_lem_13644 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (ω : towerBound) : coreArithmeticDef_2732 G M' hM ω = polynomialRingsDef_244 G (fun k => G.X k ω) := by
  unfold coreArithmeticDef_2732
  rw [core_arithmetic_eq_lem_15038 G hπ M' hM 0 ω, Equiv.symm_apply_apply]

theorem core_arithmetic_eq_lem_6988 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : towerBound) :
    coreArithmeticDef_1394 G M' hM j ω = mvpoly_poly_coeff_le_lem_92 G M' (fun k => G.X k ω) + coreArithmeticDef_2404 G M' (G.CoreArithmeticNs286 j ω) (G.MatrixLinearNs332 j ω) := by
  unfold coreArithmeticDef_1394
  rw [core_arithmetic_eq_lem_15038 G hπ M' hM j ω, Equiv.symm_apply_apply]

end CoreArithmeticNs2192

theorem artin_galois_prop_lem_2910 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    MatrixLinearNs1134 (fun ω => (coreArithmeticDef_2732 G M' hM ω, coreArithmeticDef_1394 G M' hM 0 ω, coreArithmeticDef_1394 G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) := by
  classical
  have hM' := CoreArithmeticNs2192.core_arithmetic_eq_lem_6778 G hM
  have h1 := (convex_measure_iff_lem_102 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω)))).mp G.deriv_norm_eventually_lem
  have h2 := (convex_measure_iff_lem_102 (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω)))).mp h1.2.1
  have h3 := (convex_measure_iff_lem_102 (E := G.R) (E' := fun ω (i : Fin G.N) => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω))).mp h2.2.1
  have val_fld_4070 : 0 < G.N := by omega
  have hN1 : 1 < G.N := by omega
  let tensorLiouvilleDef_94 : (Fin G.N → convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀) → (convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀) × (convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀) :=
    fun f => (f ⟨0, val_fld_4070⟩, f ⟨1, hN1⟩)
  have hbij : Function.Bijective tensorLiouvilleDef_94 := by
    constructor
    · intro f g hfg
      funext i
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := i
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · exact congrArg Prod.fst hfg
      · exact congrArg Prod.snd hfg
    · intro q
      refine ⟨fun i => if i.1 = 0 then q.1 else q.2, ?_⟩
      simp [tensorLiouvilleDef_94]
  have hcp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (G.CoreArithmeticNs286 0 ω, G.MatrixLinearNs332 0 ω)) (fun ω => (G.CoreArithmeticNs286 1 ω, G.MatrixLinearNs332 1 ω))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h3.2.1 (Equiv.ofBijective tensorLiouvilleDef_94 hbij)
  obtain ⟨hc0, hc1, h_le_hyp_6492⟩ := convex_measure_iff_lem_102.mp hcp
  have hV0 := CoreArithmeticNs2192.core_arithmetic_eq_lem_15472 G hn hM'.symm (R := G.CoreArithmeticNs286 0) (Z := G.MatrixLinearNs332 0) hc0
  have hV1 := CoreArithmeticNs2192.core_arithmetic_eq_lem_15472 G hn hM'.symm (R := G.CoreArithmeticNs286 1) (Z := G.MatrixLinearNs332 1) hc1
  have h_step_hyp_3372 : Indep (fun ω => CoreArithmeticNs2192.coreArithmeticDef_2404 G M' (G.CoreArithmeticNs286 0 ω) (G.MatrixLinearNs332 0 ω))
      (fun ω => CoreArithmeticNs2192.coreArithmeticDef_2404 G M' (G.CoreArithmeticNs286 1 ω) (G.MatrixLinearNs332 1 ω)) :=
    h_le_hyp_6492.mono (fun ω ω' e => by obtain ⟨matrix_linear_eq_lem_13958, artin_galois_le_lem_2990⟩ := Prod.mk.inj e; simp only [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990])
      (fun ω ω' e => by obtain ⟨matrix_linear_eq_lem_13958, artin_galois_le_lem_2990⟩ := Prod.mk.inj e; simp only [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990])
  have h_exp_le_hyp_62 := convex_measure_iff_lem_102.mpr ⟨hV0, hV1, h_step_hyp_3372⟩
  have h_step_hyp_5732 : Indep (fun ω (k : Fin G.n) => G.X k ω) (mvpoly_poly_eq_lem_28 (fun ω => CoreArithmeticNs2192.coreArithmeticDef_2404 G M' (G.CoreArithmeticNs286 0 ω) (G.MatrixLinearNs332 0 ω))
      (fun ω => CoreArithmeticNs2192.coreArithmeticDef_2404 G M' (G.CoreArithmeticNs286 1 ω) (G.MatrixLinearNs332 1 ω))) :=
    h1.2.2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (fun ω ω' e => by
      have matrix_linear_eq_lem_9940 := congrArg (fun p => p.2.2) e
      have matrix_linear_eq_lem_13958 := congrFun matrix_linear_eq_lem_9940 ⟨0, val_fld_4070⟩
      have artin_galois_le_lem_2990 := congrFun matrix_linear_eq_lem_9940 ⟨1, hN1⟩
      obtain ⟨h_step_hyp_44594, h_eq_hyp_3042⟩ := Prod.mk.inj matrix_linear_eq_lem_13958
      obtain ⟨matrix_linear_eq_lem_2068, h_step_hyp_51946⟩ := Prod.mk.inj artin_galois_le_lem_2990
      simp only at h_step_hyp_44594 h_eq_hyp_3042 matrix_linear_eq_lem_2068 h_step_hyp_51946
      simp only [mvpoly_poly_eq_lem_28, h_step_hyp_44594, h_eq_hyp_3042, matrix_linear_eq_lem_2068, h_step_hyp_51946])
  let cF : (∀ k : Fin G.n, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) → convexMeasureDef_696 D M' :=
    fun x d => ((CoreArithmeticNs2192.derivAbsDef_4 G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')
  have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 h_exp_le_hyp_62 h_step_hyp_5732.symm fun x => Equiv.addRight (cF x, cF x)
  have h_mem_hyp_1784 : MatrixLinearNs1134 (fun ω => CoreArithmeticNs2192.IsTensorLiouvillePropPred G (fun k : Fin G.n => G.X k ω)) :=
    h1.1.comp (convex_measure_prop_of_surj_lem_8 _ (CoreArithmeticNs2192.surj_eq_lem_56 G hn))
  have hind := h_coeff_eq_hyp_48.2.symm.mono (Y := fun ω => CoreArithmeticNs2192.IsTensorLiouvillePropPred G (fun k : Fin G.n => G.X k ω))
    (fun ω ω' e => congrArg (CoreArithmeticNs2192.IsTensorLiouvillePropPred G) e) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have hP := convex_measure_iff_lem_102.mpr ⟨h_mem_hyp_1784, h_coeff_eq_hyp_48.1, hind⟩
  let h_le_hyp_9952 : (convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k.1))) ×
      (convexMeasureDef_696 D M' × convexMeasureDef_696 D M') ≃ convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n) × convexMeasureDef_696 D M' × convexMeasureDef_696 D M' ×
        (∀ k : {k : Fin G.n // 1 ≤ k.1}, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k.1)) :=
    { toFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hU := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP h_le_hyp_9952
  have heq : (fun ω => (coreArithmeticDef_2732 G M' hM ω, coreArithmeticDef_1394 G M' hM 0 ω, coreArithmeticDef_1394 G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) = fun ω => h_le_hyp_9952 (mvpoly_poly_eq_lem_28
        (fun ω => CoreArithmeticNs2192.IsTensorLiouvillePropPred G (fun k : Fin G.n => G.X k ω))
        (fun ω => (Equiv.addRight (cF fun k : Fin G.n => G.X k ω, cF fun k : Fin G.n => G.X k ω))
          ((mvpoly_poly_eq_lem_28 (fun ω => CoreArithmeticNs2192.coreArithmeticDef_2404 G M' (G.CoreArithmeticNs286 0 ω) (G.MatrixLinearNs332 0 ω))
            (fun ω => CoreArithmeticNs2192.coreArithmeticDef_2404 G M' (G.CoreArithmeticNs286 1 ω) (G.MatrixLinearNs332 1 ω))) ω)) ω) := by
    funext ω
    have hc : CoreArithmeticNs2192.mvpoly_poly_coeff_le_lem_92 G M' (fun k => G.X k ω) = cF fun k : Fin G.n => G.X k ω := by
      funext d
      simp only [CoreArithmeticNs2192.mvpoly_poly_coeff_le_lem_92, cF, CoreArithmeticNs2192.core_arithmetic_eq_lem_7120]
    have he : CoreArithmeticNs2192.polynomialRingsDef_244 G (fun k => G.X k ω) = (CoreArithmeticNs2192.IsTensorLiouvillePropPred G fun k : Fin G.n => G.X k ω).1 := by
      funext d
      simp only [CoreArithmeticNs2192.polynomialRingsDef_244, CoreArithmeticNs2192.core_arithmetic_eq_lem_7120]
      rfl
    rw [CoreArithmeticNs2192.core_arithmetic_eq_lem_13644 G hπ M' hM, CoreArithmeticNs2192.core_arithmetic_eq_lem_6988 G hπ M' hM, CoreArithmeticNs2192.core_arithmetic_eq_lem_6988 G hπ M' hM, hc, he]
    simp only [h_le_hyp_9952, Equiv.coe_fn_mk, mvpoly_poly_eq_lem_28, Equiv.coe_addRight, Prod.mk_add_mk, add_comm]
    rfl
  rw [heq]
  exact hU

end ArtinDedekindLSeries.CoreArithmeticNs2870
