import Proofs.MatrixLinear.MatrixLinearNs2398MatrixLinearNs290
import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.PolynomialRings.PPolynomialRingsNe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem WittSubspaceNs8)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300)
open PureShimuraBounds.C.MatrixLinearNs2398 (MatrixLinearNs290)
section
variable {B B' : Type} [CommRing B] [CommRing B'] {N n R j : ℕ} {P : MatrixLinearNs1610 B N n}
theorem matrix_linear_prop_of_sum_lem_54 {S : ℕ → B → Prop} (k : MatrixLinearNs290 R S) (WittSubspaceWeightNs10 : N ≤ R) (n1 : n ≤ R) (ok : P.ConvexMeasureSitesNs2) (IsConvexMeasureLePred102 : ∀ i l a, j ≤ l → S l a → S (l + 3) (P.d i a))
    (idealSubmoduleDef : ∀ u a, u.length ≤ 3 → ∀ q, S j (P.mvpoly_poly_ideal_eq_zero_lem_10 u a q))
    (bs : ∀ b p q, (P.l b ᵥ* P.c p) q = ∑ i, (P.l i q * P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b p - P.l i p * P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b q))
    (h : ∀ i, ∃ w b, w.length ≤ 2 ∧ P.mvpoly_poly_ideal_eq_zero_lem_10 w b = Pi.single i 1) : (∀ i p q, S j (P.Γ i p q)) ∧ ∀ p i q, S (j + 12) (P.c p i q) := by
  replace WittSubspaceWeightNs10 := (Fintype.card_fin N).trans_le WittSubspaceWeightNs10
  have e : ∀ i u a, P.mvpoly_poly_ideal_eq_zero_lem_10 (i :: u) a = P.d i ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 u a + P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* P.Γ i := fun _ _ _ => rfl
  have g : ∀ i p q, S j (P.Γ i p q) := fun i p q => by
    obtain ⟨w, b, l, s⟩ := h p
    simpa [e, s, Pi.single_apply, apply_ite (P.d i)] using idealSubmoduleDef (i :: w) b (Nat.succ_le_succ l) q
  have x : ∀ a u p q, S (j + 4 * u.length + 4) ((P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* P.c p) q) := fun a u => by
    induction u with
    | nil => exact fun p q => (congrArg (S _) (bs a p q)).mpr (k.artin_galois_lt_of_sum_lem ((Fintype.card_fin n).trans_le n1) fun i =>
        k.core_arithmetic_prop_lem_12 (k.mul (idealSubmoduleDef [] i (by simp) q) (idealSubmoduleDef _ _ (by simp) p)) (k.mul (idealSubmoduleDef [] i (by simp) p) (idealSubmoduleDef _ _ (by simp) q)))
    | cons i u ih =>
      intro p q
      have : (P.mvpoly_poly_ideal_eq_zero_lem_10 (i :: u) a ᵥ* P.c p) q = P.d i ((P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* P.c p) q) + (∑ l, (P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* P.c p) l * P.Γ i l q +
          ∑ l, P.Γ i l p * (P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* P.c l) q) := by
        rw [e, add_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.deriv_sum_eq_of_coeff_lem i p), vecMul_add, vecMul_add, ← vecMul_vecMul, cont_eq_lem_14, vecMul_sum]
        simp only [vecMul_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul]
        simp only [vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, map_apply, Function.comp_apply,
          mul_comm (P.c p _ q)]
        ring
      rw [this]
      exact k.add (IsConvexMeasureLePred102 i _ _ (by omega) (ih p q)) (k.add (k.sum_eq_lem_42 WittSubspaceWeightNs10 (ih p) fun l => k.le (g i l q)) (k.sum_eq_lem_42 WittSubspaceWeightNs10 (fun l => k.le (g i l p)) fun l => ih l q))
  refine ⟨g, fun p i q => ?_⟩
  obtain ⟨w, b, l, s⟩ := h i
  simpa [s] using k.le (x b w p q) (j := j + 12)
theorem matrix_linear_prop_of_inj_coeff_lem (ok : P.ConvexMeasureSitesNs2) (𝒬) {φ : B' →+* B} (inj : Function.Injective φ) (a : ∀ b, P.t b ∈ φ.range ∧ ∀ i, P.l b i ∈ φ.range ∧
    ∀ j, P.Γ b i j ∈ φ.range) (a' : ∀ i, P.h i ∈ φ.range ∧ ∀ j k, P.c i j k ∈ φ.range) (q : ∀ Q ∈ 𝒬, ∀ e, (P.τ Q).coeff e ∈ φ.range)
    (st : ∀ i a, P.d i (φ a) ∈ φ.range) (g : ∀ i, ∃ w b, P.mvpoly_poly_ideal_eq_zero_lem_10 w b = Pi.single i 1) : ∃ P' : MatrixLinearNs1610 B' N n, P'.ConvexMeasureSitesNs2 ∧ P'.CoreArithmeticNs3786 φ 𝒬 P := by
  choose t ht using fun i => (a i).1
  choose c hc using fun i j k => (a' i).2 j k
  choose h hh using fun i => (a' i).1
  choose Γ hΓ using fun i j k => ((a i).2 j).2 k
  choose l hl using fun i j => ((a i).2 j).1
  choose! τ hτ using fun Q (u : Q ∈ 𝒬) => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := φ) (x := P.τ Q)).2 fun b p =>
    let ⟨e, _, v⟩ := MvPolynomial.mem_coeffs_iff.1 p; v ▸ q Q u e
  choose d hd using st
  let P' : MatrixLinearNs1610 B' N n := ⟨t, fun i => .mk' (AddMonoidHom.mk' (d i) fun a b => inj (by simp only [hd, map_add])).toIntLinearMap
    fun a b => inj (by simp [hd]), fun i => of (c i), h, fun i => of (Γ i), of l, τ⟩
  have up : P'.CoreArithmeticNs3786 φ 𝒬 P := ⟨(funext hh).symm, (Matrix.ext hl).symm, fun i => (Matrix.ext (hc i)).symm,
    fun Q a => (hτ Q a).symm, fun i => ⟨(ht i).symm, (Matrix.ext (hΓ i)).symm, fun a => (hd i a).symm⟩⟩
  refine ⟨P', matrix_linear_prop_of_submodule_inj_lem_2 up inj ok fun i => ?_, up⟩
  obtain ⟨w, b, s⟩ := g i
  exact Submodule.subset_span ⟨w, b, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ])
    (congrFun ((matrix_linear_eq_lem_602 up w b).trans s) k).symm)⟩
end
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ψ : T.F →+* μ.M} {x : T.X}
theorem matrix_linear_eq_lem_7862 (el : MatrixLinearNs806.IsFinrankExistsPred98) (mvpoly_poly_eq_lem_1152 : CoreArithmeticNs1416) (fs : IsMatrixCardExistsPred2) (va : IsFinrankLogAbsExistsPred) (pt : IsPolynomialRingsExistsPred100) (fr : IsMatrixLinearExistsPred404) (hk : IsMatrixLinearExistsPred510) (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ) {s : WittSubspaceNs8} {l : ℕ}
    {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {ν 𝒬 E₀} (sh : PolynomialRingsNs1658 s H ν 𝒬) (matrixMatrixDef_114 : ArtinGaloisNs1484 D s E₀) {a : SchemesCurvesNs4 m s.m} {P : MatrixLinearNs1610 a.A s.N s.m} {c : MatrixLinearNs44 μ s.m} {𝓔}
    (dt : ArtinGaloisNs2300 o ψ a P c 𝓔) (polynomial_rings_iff_lem_474 : CoreArithmeticNs1216 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀) (contDef_48 : T.ev x a.u ≠ 0)
    (W : ∀ a : SchemesCurvesNs4 m s.m, MatrixLinearNs1610 a.A s.N s.m → Prop) (hW : W a P) :
    ∃ b : CoreArithmeticNs228 o m H 𝒬 E₀, ArtinGaloisNs2300 o ψ b.toSchemesCurvesNs4 b.P c 𝓔 ∧ (b.E = fun y => 𝓔.map (μ.val y)) ∧ W b.toSchemesCurvesNs4 b.P := by
  classical
  obtain ⟨scheme_eq_lem_284, ex, al⟩ := (pt T m s.m).1 a
  have ok := dt.ok
  have polynomial_rings_eq_lem_3886 := dt.polynomial_rings_eq_lem_3886
  have f := fun x ε (h : a.ArtinGaloisNs1958 x ε) => fr D s l H ν 𝒬 E₀ sh matrixMatrixDef_114 K μ c a.A P _ 𝓔 _ ε ok dt.re (polynomial_rings_eq_lem_3886 x (polynomial_rings_eq_lem_5652 a h.1)) (artin_galois_eq_of_mvpoly_poly_lem_166 abs_exists_lem_148 h)
  have iso : ∀ x ε, a.ArtinGaloisNs1958 x ε → ∃ g, MatrixLinearNs62 P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 polynomial_rings_iff_lem_474).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.convex_measure_prop_lem_1812, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q polynomial_rings_iff_lem_474).1, fun γ p => ?_, fun complex_analytic_eq_lem_432 z hd => ?_⟩, fun x w u matrix_linear_iff_lem_906 polynomial_rings_lt_lem_158 => ?_⟩,
    dt, rfl, hW⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => contDef_48 (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ matrix_eq_lem_2716 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← mvpoly_poly_eq_lem_1088, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := core_arithmetic_exists_lem_758 mvpoly_poly_eq_lem_1152 va pt hk abs_exists_lem_148 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (polynomial_rings_mem_lem_228 a γ p ▸ (T.matrix_linear_eq_lem_3452 γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => core_arithmetic_eq_lem_25726 q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.convex_measure_prop_lem_1812 b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (mvpoly_poly_eq_lem_1152 _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : CoreArithmeticNs1920 s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, MatrixLinearNs1610.convex_measure_le_lem_46]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((abs_exists_lem_148.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (MatrixLinearNs1360.mvpoly_poly_eq_lem (polynomial_rings_ne_zero_lem_376 o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (polynomial_rings_ne_zero_lem_376 o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (polynomial_rings_exists_of_coprime_lem a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := core_arithmetic_exists_lem_758 mvpoly_poly_eq_lem_1152 va pt hk abs_exists_lem_148 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := matrix_eq_lem_28 rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have tensorPower : ∀ Q : Polynomial ℚ, V * coeff_deg_sum_mem_lem (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show coeff_deg_sum_mem_lem _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine submoduleMatrixAbsDef (sh.submodule_eq_lem_354.1 ▸ sh.submodule_eq_lem_354.2.1.matrix_linear_mem_lem_2370) gi (fun f => complex_analytic_eq_lem_432 _ _ (tensor_liouville_eq_zero_lem_4 (h.2 f))) (fun i j => complex_analytic_eq_lem_432 _ _ (v i j)) Q
      (gi.1.mul_left_cancel (matrix_linear_eq_of_ideal_lem (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← tensorPower, ← a3]
    exact congrArg (fun M : CoreArithmeticNs1920 D.n ℂ => g * (V * M)) (matrix_sum_eq_lem_132 (Rat.castHom ℂ) z).symm
  · have absDef_436 : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := diff_eventually_lem_12 K matrix_linear_iff_lem_906 (Metric.mem_ball_self one_pos)
      polynomial_rings_lt_lem_158 ▸ ((MatrixLinearNs826.Ab.tendsto_eq_lem_348 K.toComplexAnalyticNs30 (matrix_linear_iff_lem_906.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (polynomial_rings_ne_zero_lem_376 o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((cont_eq_lem_262 K o a.hu.1 _
      (polynomial_rings_ne_zero_lem_376 o x)).tendsto.comp absDef_436).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (matrix_linear_iff_lem_906.2.1 z p1)).1
    have r := e ▸ polynomial_rings_eq_lem_3886 _ (polynomial_rings_eq_lem_5652 a p2)
    have v := e ▸ artin_galois_eq_of_mvpoly_poly_lem_166 abs_exists_lem_148 h
    have h_step_hyp_49314 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (artin_galois_eq_of_mvpoly_poly_lem_166 abs_exists_lem_148 (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (matrix_linear_iff_lem_906.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((has_deriv_deriv_sum_eq_lem matrix_linear_iff_lem_906 p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (has_deriv_deriv_sum_eq_lem matrix_linear_iff_lem_906 p1 r (h_step_hyp_49314 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (MatrixLinearNs1360.mul r.1 (fun _ _ => v _) (fun i k => ⟨h_step_hyp_49314 i k, rfl⟩) i k).2)

end PureShimura.MatrixLinearNs2048.P
