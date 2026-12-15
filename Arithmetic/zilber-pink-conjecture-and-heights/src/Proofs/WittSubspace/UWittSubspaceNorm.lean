import Proofs.WittSubspace.UConvexMeasure372
import Proofs.MatrixLinear.MatrixLinearNs1454ConvexMeasureNs860

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.U
open Cardinal Polynomial Filter Function Topology IsLocalRing
open scoped PowerSeries
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝕎" => WittVector p
open E.ArtinGaloisNs2094
open scoped nonZeroDivisors

theorem witt_subspace_prop_of_norm_lem {K C : Type} [NormedField K] [CompleteSpace K] [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (J : ℂ ≃+* C) (f : K →+* C) (j : ℚ_[p] →+* K) (φ : K ≃+* K) (Φ : C ≃+* C) (hf : ∀ a, ‖f a‖ = ‖a‖) (hj : ∀ a, ‖j a‖ = ‖a‖)
    (h_mem_hyp_1050 : ∀ a, ‖Φ a‖ = ‖a‖) (h_cont_hyp_192 : ∀ a, Φ (f a) = f (φ a)) (fr : ∀ a, ‖a‖ ≤ 1 → ‖Φ a - a ^ p‖ < 1)
    (u1 : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ (p : ℝ)⁻¹) (core_arithmetic_eq_lem_20322 : ∀ a : C, ‖a‖ ≤ 1 → ∃ b, ‖a - f b‖ < 1) (d : Dense (WittSubspaceNs1056 f)) :
    ∃ (u : CoreArithmeticNs3786 p) (g : K →+* ℂ), ∀ a, ‖a‖ ≤ 1 → g a ∈ u.W := by
  obtain ⟨g, rfl⟩ : ∃ g : K →+* ℂ, J.toRingHom.comp g = f :=
    ⟨J.symm.toRingHom.comp f, RingHom.ext fun a => J.apply_symm_apply _⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, hσ⟩ : ∃ v : ArtinGaloisNs2550 p, (∀ a, v.ν a = ‖J a‖) ∧ ∀ a, v.σ (g a) = g (φ a) :=
    ⟨⟨(matrixLinearDef_184 C).comp (f := J.toRingHom) J.injective, J.trans (Φ.trans J.symm), fun a b => (congrArg norm (map_add J a b)).trans_le
      (IsUltrametricDist.norm_add_le_max _ _), ⟨hp.out, (congrArg (fun x => ‖J x‖) (map_natCast (g.comp j) p).symm).trans
        ((hf _).trans ((hj _).trans Padic.norm_p))⟩, fun a => ⟨(congrArg norm (J.apply_symm_apply _)).trans (h_mem_hyp_1050 _), fun c =>
          (congrArg norm (by simp)).trans_lt (fr (J a) c)⟩⟩, fun _ => rfl, fun a => J.symm_apply_eq.2 (h_cont_hyp_192 a)⟩
  have n : ∀ a, v.ν (g a) = ‖a‖ := fun a => (core_arithmetic_eq_lem_15176 _).trans (hf a)
  refine ⟨⟨v, g.fieldRange, g.fieldRange.toSubring ⊓ (V v).toSubring, g.comp j, fun _ => Iff.rfl, fun a =>
    ⟨⟨_, rfl⟩, (n _).trans (hj a)⟩, fun x c => ?_, ⟨?_, fun a c => (core_arithmetic_eq_lem_20322 _ ((core_arithmetic_eq_lem_15176 a).symm.trans_le c)).elim fun b e =>
      ⟨g b, ⟨b, rfl⟩, by rwa [core_arithmetic_eq_lem_15176, map_sub]⟩⟩, fun a ε l => ?_, fun a => ⟨fun ⟨b, e⟩ => ⟨φ.symm b, v.σ.injective (by
        rw [hσ, φ.apply_symm_apply, e])⟩, fun ⟨b, e⟩ => ⟨φ b, by rw [← hσ, e]⟩⟩⟩, g, fun a c => ⟨⟨a, rfl⟩, (n a).trans_le c⟩⟩
  · obtain ⟨a, t, t'⟩ := tendsto_norm_exists_lem_2 J (c.congr fun _ => core_arithmetic_eq_lem_15176 _)
    exact ⟨a, t.congr fun _ => (core_arithmetic_eq_lem_15176 _).symm, fun b => ((AddMonoidHomClass.isometry_of_norm _
      hf).isClosedEmbedding.isClosed_range.mem_of_tendsto t' (.of_forall fun i => (b i).imp fun _ => congrArg J)).imp
        fun _ e => J.injective e⟩
  · rintro _ ⟨a, rfl⟩
    rw [n]
    exact u1 a
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := d.exists_dist_lt (J a) l
  exact ⟨J.symm b, WittSubspaceNs1056.to (WittSubspaceNs1056.map mvpoly_poly_eq_lem_1986 J.symm.toRingHom) fun x => ⟨x, (J.symm_apply_apply _).symm⟩, by
    rwa [core_arithmetic_eq_lem_15176, map_sub, J.apply_symm_apply, ← dist_eq_norm]⟩
theorem mk (k : Type) [Field k] [CharP k p] [IsAlgClosed k] (c : #k ≤ 𝔠) : ∃ (u : CoreArithmeticNs3786 p) (θ : 𝕎 k →+* ℂ), ∀ x, θ x ∈ u.W := by
  obtain ⟨K, _, _, _, _, _, h⟩ := matrixLinearDef_42 p k
  obtain ⟨j, -, hj⟩ := combinatorics_graph_eq_lem_5040 (matrixLinearDef_184 ℚ_[p]) (matrixLinearDef_184 K) (((algebraMap (𝕎 k) K).comp (WittVector.map (ZMod.castHom dvd_rfl k))).comp
    (WittVector.equiv p).symm.toRingHom) fun a => (ConvexMeasureNs1494.eq (θ := (algebraMap (𝕎 k) K).comp (WittVector.map (ZMod.castHom dvd_rfl k)))
      (ν' := matrixLinearDef_184 ℚ_[p]) (θ' := (algebraMap ℤ_[p] ℚ_[p]).comp (WittVector.equiv p).toRingHom) ⟨h.1, fun _ => h.2 _⟩
      ⟨Padic.norm_p, fun x => (WittVector.equiv p x).2⟩ ((WittVector.equiv p).symm a)).trans
        (congrArg (fun z : ℤ_[p] => ‖(z : ℚ_[p])‖) ((WittVector.equiv p).apply_symm_apply a))
  have : CharZero K := (RingHom.charZero_iff j.injective).1 inferInstance
  obtain ⟨C, _, _, _, _, J, f, hf, d⟩ := val_mem_lem (K := K) ((IsLocalization.cardinalMk K (𝕎 k)⁰ le_rfl).trans_le
    ((mk_le_of_injective (f := WittVector.coeff) fun _ _ e => WittVector.ext (congrFun e)).trans (witt_subspace_le_lem_996 c)))
  obtain ⟨F, hF⟩ : ∃ F : 𝕎 k ≃+* 𝕎 k, ∀ x, (F x).coeff 0 = x.coeff 0 ^ p := ⟨RingEquiv.ofBijective (WittVector.map (frobenius k p))
    ⟨WittVector.map_injective _ (frobeniusEquiv k p).injective, WittVector.map_surjective _ (frobeniusEquiv k p).surjective⟩,
      fun x => (WittVector.map_coeff _ x 0).trans (frobenius_def _ _)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : K ≃+* K, ∀ x, φ (algebraMap _ K x) = algebraMap _ K (F x) :=
    ⟨IsFractionRing.ringEquivOfRingEquiv F, IsFractionRing.ringEquivOfRingEquiv_algebraMap F⟩
  have n : ∀ x, ‖algebraMap _ K (F x)‖ = ‖algebraMap (𝕎 k) K x‖ :=
    ConvexMeasureNs1494.eq (θ := (algebraMap _ K).comp F.toRingHom) ⟨h.1, fun _ => h.2 _⟩ h
  have d' : Dense (WittSubspaceNs1056 f) := d.mono (by
    rintro a ⟨q, m, e, -⟩
    exact ⟨q, m.ne_zero, e⟩)
  obtain ⟨Φ, h_mem_hyp_1050, h_cont_hyp_192⟩ := ext f (f.comp φ.toRingHom) hf (fun a => (hf (φ a)).trans (by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝕎 k) a
    rw [map_div₀, hφ, hφ, norm_div, norm_div, n, n])) d' (d'.mono (by
      rintro a ⟨q, q0, e⟩
      exact ⟨q.map φ.symm.toRingHom, map_ne_zero q0, by
        rwa [eval₂_map, RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id]⟩))
  have w : ConvexMeasureNs1494 p (matrixLinearDef_184 C) (f.comp (algebraMap (𝕎 k) K)) :=
    ⟨(congrArg norm (map_natCast f p).symm).trans ((hf _).trans h.1), fun x => (hf _).trans_le (h.2 x)⟩
  have r : ∀ a : C, ‖a‖ ≤ 1 → ∃ x, ‖a - f (algebraMap (𝕎 k) K x)‖ < 1 := fun a c => by
    obtain ⟨b, ⟨q, m, e, l⟩, mvpoly_poly_eq_lem_1986⟩ := d.exists_dist_lt a one_pos
    rw [dist_eq_norm] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 : ‖b‖ ≤ 1 := by
      simpa using (IsUltrametricDist.norm_add_le_max a (b - a)).trans (max_le c ((norm_sub_rev _ _).trans_le mvpoly_poly_eq_lem_1986.le))
    obtain ⟨q, rfl, -, m'⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (𝕎 k) K)
      ((lifts_iff_coeff_lifts _).2 fun n => h.int (l polynomial_rings_eq_lem_4406 n)) m
    exact (tensor_liouville_le_lem_2 w m' ((eval₂_map _ _ _).symm.trans e) polynomial_rings_eq_lem_4406).imp fun x c => det_eq_lem_342 mvpoly_poly_eq_lem_1986 c
  obtain ⟨u, g, t⟩ := witt_subspace_prop_of_norm_lem J f j φ Φ hf hj h_mem_hyp_1050 h_cont_hyp_192 (fun a c => by
    obtain ⟨x, e⟩ := r a c
    refine det_eq_lem_342 (det_eq_lem_342 (c := Φ (f (algebraMap _ K x))) (by rwa [← map_sub, h_mem_hyp_1050]) ?_) (convex_measure_le_lem_766 c (w.2 x) e p)
    have := (w.core_arithmetic_le_lem_36 (x ^ p - F x)).2 ((map_sub WittVector.constantCoeff (x ^ p) (F x)).trans
      (sub_eq_zero.2 ((map_pow WittVector.constantCoeff x p).trans (hF x).symm)))
    rw [map_sub, map_pow] at this
    rwa [show Φ (f _) = _ from (h_cont_hyp_192 _).trans (congrArg f (hφ x))]) (fun a c => by
      obtain ⟨x, rfl⟩ := h.int c.le
      exact h.le ((h.core_arithmetic_le_lem_36 x).1 c)) (fun a c => (r a c).elim fun _ e => ⟨_, e⟩) d'
  exact ⟨u, g.comp (algebraMap _ K), fun x => t _ (h.2 x)⟩
theorem mvpoly_poly_eq_of_lin_indep_val_lem (u : CoreArithmeticNs3786 p) : ∃ (u' : CoreArithmeticNs3786 p) (g : u.W⟦X⟧ →+* ℂ) (τ : ℕ → ℂ), (∀ f, g f ∈ u'.W ∧ (u'.v.ν (g f) < 1 ↔ (p : u.W⟦X⟧) ∣ f)) ∧
    τ 0 = g .X ∧ ∀ j, τ (j + 1) ^ p = τ j ∧ τ j ∈ u'.K := by
  obtain ⟨θ, -, t⟩ := convexMeasureDef_48 u
  have w : ConvexMeasureNs1494 p u.v.ν ((V u.v).subtype.comp θ) := ⟨u.v.hp.2, fun x => (θ x).2⟩
  obtain ⟨ω⟩ : Nonempty (𝕎 (convexMeasureDef_372 u.v) ≃+* u.W) := ⟨RingEquiv.ofBijective (((V u.v).subtype.comp θ).codRestrict u.W fun x =>
    (t _).1 ⟨x, rfl⟩) ⟨fun _ _ e => w.inj (congrArg (fun z : u.W => z.1) e), fun a => ((t a).2 a.2).imp fun _ => Subtype.ext⟩⟩
  obtain ⟨ψ, a, b⟩ := sumDef_340 p (convexMeasureDef_372 u.v)
  obtain ⟨k, _, _, i, hi, c⟩ := tac_step_34 (S := (convexMeasureDef_372 u.v)⟦X⟧) ((mk_le_of_injective (f := fun f n => PowerSeries.coeff n f)
    fun _ _ e => PowerSeries.ext (congrFun e)).trans (witt_subspace_le_lem_996 (witt_subspace_iff_lem_32 _)))
  have := charP_of_injective_ringHom (i.comp PowerSeries.C).injective p
  obtain ⟨u', θ', m⟩ := mk (p := p) k c
  have w' : ConvexMeasureNs1494 p u'.v.ν θ' := ⟨u'.v.hp.2, fun x => ((u'.hW _).1 (m x)).2⟩
  obtain ⟨Ψ, h_step_hyp_22688, h_step_hyp_48568⟩ : ∃ Ψ : u.W⟦X⟧ →+* 𝕎 k, Ψ .X = WittVector.teichmuller p (i .X) ∧
      ∀ f, (Ψ f).coeff 0 = 0 ↔ (p : u.W⟦X⟧) ∣ f := by
    refine ⟨((WittVector.map i).comp ψ).comp (PowerSeries.map ω.symm.toRingHom), by
      simp only [RingHom.comp_apply, PowerSeries.map_X, a, WittVector.map_teichmuller], fun f => ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.map_coeff, map_eq_zero_iff i hi, b, PowerSeries.ext_iff, computable_dvd_lem_2]
    refine forall_congr' fun n => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, map_zero, ← map_dvd_iff ω.symm, map_natCast, ← Ideal.mem_span_singleton,
      WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    rfl
  refine ⟨u', θ'.comp Ψ, fun j => θ' (WittVector.teichmuller p ((frobeniusEquiv k p).symm^[j] (i .X))), fun f =>
    ⟨m (Ψ f), (w'.core_arithmetic_le_lem_36 (Ψ f)).trans (h_step_hyp_48568 f)⟩, (congrArg θ' h_step_hyp_22688).symm, fun j => ⟨?_, ((u'.hW _).1 (m _)).1⟩⟩
  rw [← map_pow, ← map_pow, iterate_succ_apply', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
theorem matrix_linear_mem_lem_1406 : MatrixLinearNs1454.MvpolyPolyStruct196 := fun p hp u e t _ o ar IsMvpolyPolyCoeffNeZeroPred => by
  obtain ⟨u', g, τ, h, h_lt_hyp_930, h_le_hyp_8912⟩ := mvpoly_poly_eq_of_lin_indep_val_lem u
  have z : ∀ n f, g f = 0 → ∀ m, (p : u.W) ^ n ∣ PowerSeries.coeff m f := fun n => by
    induction n with
    | zero => exact fun _ _ _ => (pow_zero _).dvd.trans (one_dvd _)
    | succ n ih =>
      intro f c m
      obtain ⟨f, rfl⟩ := (h f).2.1 (by rw [c, map_zero]; exact one_pos)
      rw [map_mul, map_natCast, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 hp.out.ne_zero)] at c
      rw [← map_natCast (PowerSeries.C (R := u.W)), PowerSeries.coeff_C_mul, pow_succ']
      exact mul_dvd_mul_left _ (ih f c m)
  have gi : Injective g := (injective_iff_map_eq_zero g).2 fun f c => PowerSeries.ext fun m => (Subtype.ext (u.v.ν.eq_zero.1
    ((ge_of_tendsto' witt_tendsto_eq_lem fun n => (witt_subspace_iff_lem_72 u.W.subtype_injective u.v.hp.2 (primeDef_4 u) n _).1 (z n f c m)).antisymm
      (u.v.ν.nonneg _)))).trans (map_zero _).symm
  have l : ∀ e : u.W⟦X⟧ →+* ℂ, Injective e → ∃ e' : FractionRing u.W⟦X⟧ →+* ℂ, ∀ x, e' (algebraMap _ _ x) = e x := fun e i =>
    ⟨_, IsFractionRing.lift_algebraMap i⟩
  obtain ⟨e', e1⟩ := l e ar.inj
  obtain ⟨g', g1⟩ := l g gi
  obtain ⟨s, a, b⟩ := InjMvpolyPolyStruct e' g' (fun x => by
    let _ := e'.toAlgebra
    obtain ⟨q, q0, c⟩ := ar.alg x
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ e.rangeRestrict_surjective q
    rw [aeval_def, eval₂_map] at c
    exact IsAlgebraic.isIntegral (K := FractionRing u.W⟦X⟧) ⟨q.map (algebraMap _ _), (Polynomial.map_ne_zero_iff
      (IsFractionRing.injective _ _)).2 fun w => q0 (by rw [w, Polynomial.map_zero]), (eval₂_map _ e' x).trans
        ((congrArg (eval₂ · x q) (RingHom.ext e1)).trans c)⟩) hp.out o.ne' (witt_subspace_ne_of_prime_lem hp.out) (IsMvpolyPolyCoeffNeZeroPred.1.trans (e1 _).symm) IsMvpolyPolyCoeffNeZeroPred.2
    (h_lt_hyp_930.trans (g1 _).symm) fun j => (h_le_hyp_8912 j).1
  exact ⟨u', s, fun f => by rw [← e1, a, g1]; exact h f, fun j => by rw [b]; exact (h_le_hyp_8912 j).2⟩

end PureShimura.ArtinGaloisNs880.U
