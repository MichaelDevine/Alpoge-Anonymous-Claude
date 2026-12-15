import Proofs.SchemesCurves.SchemesCurvesNs650MatrixSumEq
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.SchemesCurvesNs650
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 Filter Topology
open MatrixLinearNs2048 (MatrixLinearNs1610 ArtinGaloisNs1534 MatrixLinearNs62 ArtinGaloisNs2926 CoreArithmeticNs1252 cont_eq_lem_14 IsConvexMeasureExistsPred152 IsSumEqPred52)
theorem core_arithmetic_prop_of_inj_lem_6 {A A' B F : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing F] {N n : ℕ} {P : MatrixLinearNs1610 A N n} {P' : MatrixLinearNs1610 A' N n}
    {φ : A →+* B} {φ' : A' →+* B} (ψ : B →+* F) (i : Function.Injective ψ) {d d'} {c : CoreArithmeticNs1920 N B} (u : IsUnit c)
    (e : ∀ k b, ψ (d k b) = d' k (ψ b)) (h : P.ArtinGaloisNs82 (ψ.comp φ) P' (ψ.comp φ') d' (c.map ψ)) : P.ArtinGaloisNs82 φ P' φ' d c := by
  have ad : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := fun x => matrix_sum_eq_lem_194 ψ x fun i => (P'.c i).map φ'
  refine ⟨fun k => ⟨fun a => i ((e _ _).trans ((h.ext k).1 a)), fun a => i ((e _ _).trans (((h.ext k).2 a).trans (by simp [e])))⟩,
    ⟨u, fun x => Matrix.map_injective i ?_⟩, i.comp_left ?_, fun k => Matrix.map_injective i ?_, Matrix.map_injective i ?_⟩ <;>
    beta_reduce
  · rw [Matrix.map_mul, Matrix.map_mul, ad, sum_eq_lem_322, ← h.lie.2]
    exact congrArg _ (matrix_sum_eq_lem_194 ψ x fun i => (P.c i).map φ)
  · rw [sum_eq_lem_322, ad, show ψ ∘ (_ - _) = ψ ∘ _ - ψ ∘ _ from funext fun _ => map_sub ψ _ _, sum_eq_lem_322]
    exact h.convexMeasureDef_370
  · rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, MatrixLinearNs1610.convex_measure_le_lem_46, matrix_sum_eq_lem_194,
      show (c.map (d k)).map ψ = (c.map ψ).map (d' k) from Matrix.ext fun _ _ => e _ _]
    simp only [e]
    exact h.flat k
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact h.jac.trans (congrArg (· * _) (Matrix.ext fun _ _ => (e _ _).symm))

theorem matrix_linear_mem_lem_1994 (de : IsAnalyticDerivExistsPred) (complexAnalyticDef_58 : IsMatrixIffPred16) (cl : IsMatrixLinearEqPred1916) (co : IsConvexMeasureExistsPred152) (mvpolyPolyDef_182 : IsSumEqPred52) : IsSchemesCurvesExistsPred64 := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h M' R' _ δ' b ι' h_eq_hyp_66 h'
  refine ⟨((cl p _ _ _ Fact.out δ'.matrixLinearDef_1292).2 _ ι' h'.cp).2.2.2.2.1 _ _ a.tendsto_eq_lem_400, fun η e => ?_⟩
  have e' : ∀ r, η (ι' r) = ι (h_eq_hyp_66 r) := DFunLike.congr_fun e
  obtain ⟨d', a', b'⟩ := ArtinGaloisStruct12 δ' de co A
  have c' : ∀ d, ArtinGaloisNs2926 (W.P δ'.j) ((ι.comp h_eq_hyp_66).comp δ'.φ) (δ'.g.map (ι.comp h_eq_hyp_66)) d (∑ j, d (η (b.t j)) • fun c => η (b.A j c)) :=
    fun d => (b'.cn _ _ _).2 (Finset.sum_congr rfl fun j _ => by simp only [(h'.t j).1, (b'.convex_measure_prop_lem_1812 h' j).1, Function.comp_def, e']; rfl)
  have ex : ∀ x : a.R →+* v.V, (x.comp η).comp ι' = (x.comp ι).comp h_eq_hyp_66 := fun x => congrArg x.comp e
  refine ⟨fun α ⟨⟨d, k⟩, m1, log_sum_prod_exists_lem⟩ => ?_, fun ⟨j, g, q⟩ w => ?_⟩
  · choose m0 m1 using m1
    let φ' : W.S δ'.j →+* δ.S := ((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ.S fun x => m0 ⟨x, δ'.primeDef_224.le x.2⟩
    have f : (ι.comp h_eq_hyp_66).comp δ'.φ = (ι.comp δ.lam).comp φ' := RingHom.ext fun x => congrArg ι (m1 ⟨x, δ'.primeDef_224.le x.2⟩)
    obtain ⟨⟨d₁, u₁⟩, k₁⟩ := de _ _ _ (ArtinGaloisNs2300.measurableDef_2 complexAnalyticDef_58 A δ).2.2
    obtain ⟨r1, r2⟩ := A.hk δ.j δ'.j d α k
    let c : CoreArithmeticNs1920 s.N δ.S := of fun x y => ⟨_, (log_sum_prod_exists_lem x y).2⟩
    have u : IsUnit c := .of_mul_eq_one (of fun x y => ⟨_, (log_sum_prod_exists_lem x y).1⟩) (Matrix.map_injective δ.S.subtype_injective
      (Matrix.map_mul.trans ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 r1.lie.1)).trans (map_one δ.S.subtype.mapMatrix).symm)))
    have g := matrix_eq_lem_2716 ι δ.iso.1
    have g' := matrix_eq_lem_2716 (ι.comp h_eq_hyp_66) δ'.iso.1
    rw [f] at g' c'
    have gi := (isUnit_iff_isUnit_det _).1 g.1
    obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := mvpolyPolyDef_182 s _ _ _ _ _ _ _ φ' d₁ c (ι.comp δ.lam) _ _ (matrix_det_eq_lem_296 (ι.comp δ.φ) (A.measurableDef_2 δ.j).2.2.1)
      (core_arithmetic_prop_of_inj_lem_6 δ.S.subtype δ.S.subtype_injective u (fun i x => (((k₁ d₁ u₁).2 _ _ _ (coreArithmeticDef_106 δ.S.subtype (W.d δ.j i)) x).trans (by
        have : ∀ j, W.d δ.j i ((W.P δ.j).t j).1 = if i = j then 1 else 0 := fun j => by
          rw [← (A.measurableDef_2 δ.j).2.2.2.1, ((A.measurableDef_2 δ.j).2.1.dt i j).1, apply_ite Subtype.val]; rfl
        simp [this])).symm) r1) g g'
    refine ⟨((g'.1.mul (u.map (ι.comp δ.lam).mapMatrix)).mul (isUnit_nonsing_inv_iff.2 g.1)).unit,
      fun i => core_arithmetic_le_lem_1400 _ _ _ (h.t i).2 (c' _) ((k₁ d₁ u₁).2 _ _ _ (coreArithmeticDef_106 (ι.comp δ.lam) (a.d i))), matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, fun x y E n => ?_⟩
    obtain ⟨t, rfl⟩ := (h.on x y E).1 n
    have t' : δ'.ArtinGaloisNs1958 ((x.comp η).comp ι') (mvpoly_poly_eq_lem_4 α y) := fun z => (A.pull d α k y t.convex_measure_mem_lem_12 _ _).1
      ((congrArg (fun r => W.PolynomialRingsNs1928 y (W.π α z) (x r)) ((e' _).trans (congrArg ι (m1 z)))).mpr (t ⟨_, m0 z⟩))
    obtain ⟨c₀, s1, s2⟩ := r2 y t.convex_measure_mem_lem_12 (δ.primeDef_224.le.trans t.le) (δ'.primeDef_224.le.trans t'.le)
    refine ⟨_, _, n, (h'.on _ _ _).2 ⟨t', rfl⟩, ?_⟩
    rw [Nat.cast_one, one_smul, Matrix.mul_assoc, s2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ex,
      show c₀ = (c.map (ι.comp δ.lam)).map (polynomialRingsDef_562 v x) from Matrix.ext fun i j => (s1 i j).matrix_linear_eq_of_mvpoly_poly_lem_8 (t (c i j))]
    have := congrArg (·.map (polynomialRingsDef_562 v x)) (nonsing_inv_mul_cancel_right _ (δ'.g.map (ι.comp h_eq_hyp_66) * c.map (ι.comp δ.lam)) gi)
    beta_reduce at this
    rw [Matrix.map_mul, Matrix.map_mul (L := δ'.g.map (ι.comp h_eq_hyp_66))] at this
    exact congrArg (· * W.E δ.j y) this.symm
  · obtain ⟨j', S', h_finrank_log_le_hyp_6, h_step_hyp_39514, h_step_hyp_60558, g', h_step_hyp_50778, mvpoly_poly_iff_lem_142, mvpoly_poly_eq_zero_lem_82⟩ := δ'
    obtain rfl : j' = δ.j := j
    have t : ∀ i, η (b.t i) = a.t i := fun i => by rw [(h'.t i).1, (h.t i).1, e', q]
    have k : ∀ i, a.A i = ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c) := fun i =>
      ((co s _ _ _ _ (A.measurableDef_2 δ.j).2.1 (matrix_det_eq_lem_296 (ι.comp δ.φ) (A.measurableDef_2 δ.j).2.2.1) _ (matrix_eq_lem_2716 ι δ.iso.1)).1 _ (h.t i).2.1).unique (h.t i).2 (by
        rw [← g, show ι.comp (δ.lam.comp _) = (ι.comp h_eq_hyp_66).comp (h_step_hyp_60558.comp (Subring.inclusion h_finrank_log_le_hyp_6.le)) from
          RingHom.ext fun x => congrArg ι (q x).symm]
        exact c' (a.d i))
    refine ⟨fun i => ⟨t i, fun c => by rw [k i]; simp only [t, a.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]⟩, fun i => ?_, fun c c' z => one_apply_ne fun y => (y ▸ z).false,
      fun x => by simp, fun x y E n => ⟨E, E, n, ?_, by rw [matrix_mem_lem_142]; simp [Matrix.map_one]⟩⟩
    · rw [← k, Units.val_one, one_mul, mul_one, add_eq_right]
      ext x y
      simp [one_apply, apply_ite (a.d i)]
    · obtain ⟨t, rfl⟩ := (h.on x y E).1 n
      rw [matrix_linear_ne_zero_lem_240, h'.on, ex]
      exact ⟨w _ _ t, congrArg (fun g => Matrix.map g _ * _) g.symm⟩

end PureShimura.PolynomialRingsNs526.SchemesCurvesNs650
