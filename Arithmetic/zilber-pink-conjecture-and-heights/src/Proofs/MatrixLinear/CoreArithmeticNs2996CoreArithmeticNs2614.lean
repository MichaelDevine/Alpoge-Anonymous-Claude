import Proofs.CombinatoricsGraph.CoreArithmeticNs2996CombinatoricsGraph24
import Proofs.CoreArithmetic.PMatrixEq1374
import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs2996
open Matrix Filter Topology Metric
open PureShimura.N.CoreArithmeticNs322 (core_arithmetic_eq_zero_lem_696 convexMeasureDef_696)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) {y : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsMatrixDetPrimeExistsPred2 D} {k : ℕ}

abbrev CoreArithmeticNs2614 (y : IsPolynomialRingsEqPred490 D.n ℝ) (k : ℕ) := CoreArithmeticNs2252 (fun x z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ => (0, ad D.L ℂ x.2 *ᵥ z.2))
  {x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.mvpoly_poly_coeff_ne_zero_lem y * ad D.L ℂ x.2).trace} (1, 0) k
abbrev polynomial_rings_exists_lem_10 (l : Fin D.n) : ℂ × IsPolynomialRingsEqPred490 D.n ℂ := (0, Pi.single l 1)
abbrev artinGaloisDef_44 (i : Fin K.N) : ℂ × IsPolynomialRingsEqPred490 D.n ℂ := (0, K.B *ᵥ Pi.single i 1)
theorem matrix_linear_eq_lem_10836 (val_le_lem_110 : IsLogHeightSeparableExistsPred) (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (h : IsMatrixLinearEventuallyPred26 D f y) :
    CoreArithmeticNs2614 y k fun w => idealSubmoduleDef K.V w (K.hat k f) (s, K.cd y) := by
  obtain ⟨matrix_linear_eq_lem_6810, li, cm, -, r⟩ := val_le_lem_110 D K
  obtain ⟨i, e⟩ := (r y hy).2 s
  have v := fun x => matrix_linear_eq_lem_6810 x (s, K.cd y)
  have a := abs_mem_lem_162 v (((e k f).1 s0).1 h)
  have c : ∀ x w F, idealSubmoduleDef K.V (x :: w) F = val_iff_lem_160 K.V x (idealSubmoduleDef K.V w F) := fun _ _ _ => rfl
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩
  · simp only [polynomial_rings_eq_lem_4720]
    refine Eq.trans (congrArg (idealSubmoduleDef K.V u · _) (funext fun q => ?_)) (abs_eq_lem_276 v (a (x :: w)) (a (z :: w)) u).eq_of_nhds
    rw [c, val_iff_lem_160, (li q).1.map_add, map_add]; rfl
  · simp only [polynomial_rings_eq_lem_4720]
    refine Eq.trans (congrArg (idealSubmoduleDef K.V u · _) (funext fun q => ?_)) (congrFun (deriv_abs_eq_lem_6 t u) _)
    rw [c, val_iff_lem_160, (li q).1.map_smul, map_smul]; rfl
  · simp only [polynomial_rings_eq_lem_4720]
    exact sub_eq_iff_eq_add'.2 (eq_add_neg_of_add_eq ((abs_eq_lem_276 v (a _) (a _) u).symm.trans (abs_eq_zero_lem_430
      ((a w).eventually_analyticAt.mono fun q b => add_eq_of_eq_add_neg (sub_eq_iff_eq_add'.1 (cm x z q _ b))) u)).eq_of_nhds)
  · beta_reduce
    rw [c, val_iff_lem_160, show x = (x.1, 0) + (0, x.2) by simp, (li _).1.map_add, i _ m.1, ← (li _).1.map_add, m.2, Prod.mk_add_mk,
      add_neg_cancel, add_zero, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
  · rw [polynomial_rings_eq_lem_4720]
    refine (abs_eq_zero_lem_430 ((e k f).2 h _) w).eq_of_nhds.trans
      (Eq.trans (congrArg (idealSubmoduleDef K.V w · _) (funext fun q => ?_)) (congrFun (deriv_abs_eq_lem_6 (k : ℂ) w) _))
    simp only [CoreArithmeticNs812.hat, CoreArithmeticNs812.IsHasSumEqPred, val_iff_lem_160, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
    ring
theorem linear_recurrence_eq_lem_50 (σ : ℂ ≃+* ℂ) (G : CoreArithmeticNs1920 D.n ℂ) (v : IsPolynomialRingsEqPred490 D.n ℂ) : G.map σ *ᵥ (σ ∘ v) = σ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec (σ : ℂ →+* ℂ) G v j).symm
include K in
theorem matrix_linear_lt_lem_380 (det_deriv_eq_lem_6 : IsBijIffPred) (d : CoreArithmeticNs3204 D) {ν} (h : CoreArithmeticNs2614 d.y' k ν) : CoreArithmeticNs2614 d.y k fun w => d.σ.symm (ν (w.map d.τ)) := by
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩ <;>
    simp only [List.map_append, List.map_cons]
  · rw [show d.τ (x + z) = d.τ x + d.τ z from Prod.ext (map_add d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_add d.σ _ _)).trans (mulVec_add d.h (d.σ ∘ x.2) (d.σ ∘ z.2))), (h.lin _ _).map_add, map_add]
  · rw [show d.τ (t • x) = d.σ t • d.τ x from Prod.ext (map_mul d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_mul d.σ _ _)).trans (mulVec_smul d.h (d.σ t) (d.σ ∘ x.2))), (h.lin _ _).map_smul, smul_eq_mul, map_mul, d.σ.symm_apply_apply, smul_eq_mul]
  · rw [← map_sub, h.matrix_linear_eq_lem_2540, map_neg]
    simp only [CoreArithmeticNs3204.τ, map_zero]
    rw [mulVec_mulVec, ← d.ok.2.2.1.2, ← mulVec_mulVec, ← linear_recurrence_eq_lem_50, show ad D.L ℂ (d.σ ∘ x.2) = (ad D.L ℂ x.2).map d.σ by
      ext i j; simp [ad, Matrix.sum_apply]]
  · obtain ⟨a, b⟩ := (det_deriv_eq_lem_6 D K d).2.2.1 x.2
    rw [h.iso (d.τ x) ⟨a.1 m.1, (congrArg _ m.2).trans (b m.1)⟩, map_zero]
  · rw [show d.τ (1, 0) = (1, 0) from Prod.ext (map_one d.σ)
      ((congrArg d.h.mulVec (funext fun _ => map_zero d.σ)).trans (mulVec_zero _)), List.map_nil, h.norm_sum_le_lem_4, map_mul, map_natCast]
theorem submodule_abs_sum_eq_zero_lem_2 (v : Fin K.N → ℂ) : ∑ i, v i • artinGaloisDef_44 K i = (0, K.B *ᵥ v) := by
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum]
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero, mulVec_smul, and_self]
theorem artin_galois_le_of_submodule_sum_lem (ch : N.PolynomialRingsMapsNs) (hy : y ∈ D.X) (x : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) : x ∈ Submodule.span ℂ (insert (1, 0)
    ({x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.mvpoly_poly_coeff_ne_zero_lem y * ad D.L ℂ x.2).trace} ∪ Set.range (artinGaloisDef_44 K))) := by
  have d := (((ch D).1 _ mvpoly_poly_coeff_le_lem_62).2 y hy).2.2.1
  have q : D.pm y * D.pm y = D.pm y := core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 hy)
  obtain ⟨η, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) x.2
  obtain ⟨z, hz⟩ : ∃ z, z = x.2 - K.B *ᵥ K.A *ᵥ η := ⟨_, rfl⟩
  rw [show x = (x.1 - (D.mvpoly_poly_coeff_ne_zero_lem y * ad D.L ℂ z).trace) • (1, 0) + (((D.mvpoly_poly_coeff_ne_zero_lem y * ad D.L ℂ z).trace, z) + ∑ i, (K.A *ᵥ η) i • artinGaloisDef_44 K i) by
    rw [submodule_abs_sum_eq_zero_lem_2]; simp [hz]]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))) (add_mem (Submodule.subset_span
    (.inr (.inl ⟨?_, rfl⟩))) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr (.inr ⟨i, rfl⟩)))))
  rw [hz, ← e, mulVec_mulVec, K.matrixLinearDef_184.2, ← sub_mulVec, mulVec_mulVec, mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_sub _ 1 (D.pm y), q,
    mul_one, sub_self, zero_mul, add_zero, sub_self, zero_mulVec]
variable (k f y) in
def mvpoly_poly_exists_lem_2 (h : CoreArithmeticNs1920 D.n ℂ) (σ : ℂ ≃+* ℂ) (w : List (Fin K.N)) : ℂ :=
  absDef_436 (fun l i => (h⁻¹ * K.B) l i) w fun u => σ (idealSubmoduleDef K.V (u.map polynomial_rings_exists_lem_10) (K.hat k f) (1, K.cd y))
theorem slice (val_le_lem_110 : IsLogHeightSeparableExistsPred) {F : ℂ × (Fin K.N → ℂ) → ℂ} {s v} (a : AnalyticAt ℂ F (s, v)) (w : List (Fin K.N)) :
    idealSubmoduleDef coeff_eq_lem_6 w (fun v => F (s, v)) v = idealSubmoduleDef K.V (w.map (artinGaloisDef_44 K)) F (s, v) := (pull (W := coeff_eq_lem_6) (β := artinGaloisDef_44 K)
  (fun x => (val_le_lem_110 D K).1 x _) rfl _ (hasFDerivAt_prodMk_right s) (fun _ _ => (((val_le_lem_110 D K).2.1 _).2 _).symm) a w).eq_of_nhds
theorem core_arithmetic_eq_lem_18940 {h : CoreArithmeticNs1920 D.n ℂ} (u : IsUnit h.det) (i : Fin K.N) :
    artinGaloisDef_44 K i = ∑ l, (h⁻¹ * K.B) l i • ((0, h *ᵥ Pi.single l 1) : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) := by
  refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
  have := congrFun (congrFun (mul_nonsing_inv_cancel_left h K.B u) j) i
  simpa [Prod.snd_sum, mul_apply (M := h), mul_comm] using this.symm
theorem sum_eq_lem_20 (ch : N.PolynomialRingsMapsNs) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (det_deriv_eq_lem_6 : IsBijIffPred) (c : CoreArithmeticNs3204 D) (h : IsMatrixLinearEventuallyPred26 D f c.y) :
    (∀ l l', l.Perm l' → mvpoly_poly_exists_lem_2 K c.y f k c.h c.σ l = mvpoly_poly_exists_lem_2 K c.y f k c.h c.σ l') ∧ ∀ f', IsMatrixLinearEventuallyPred26 D f' c.y' →
      (∀ w, idealSubmoduleDef K.V (w.map (artinGaloisDef_44 K)) (K.hat k f') (c.s, K.cd c.y') = mvpoly_poly_exists_lem_2 K c.y f k c.h c.σ w) → K.J c k f f' := by
  obtain ⟨d, d1, d2, d3, core_arithmetic_le_lem_3474, -⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  have i : ∀ w : List (ℂ × IsPolynomialRingsEqPred490 D.n ℂ), (w.map c.τ).map d.τ = w := fun w => List.map_map.trans (List.map_id'' (fun x => by
    simp only [Function.comp_apply, CoreArithmeticNs3204.τ, d1, core_arithmetic_le_lem_3474]
    rw [linear_recurrence_eq_lem_50, mulVec_mulVec, nonsing_inv_mul _ c.ok.2.2.1.1, one_mulVec]
    exact Prod.ext (c.σ.symm_apply_apply _) (funext fun _ => c.σ.symm_apply_apply _)) w)
  have F := matrix_linear_lt_lem_380 K det_deriv_eq_lem_6 d (d3 ▸ matrix_linear_eq_lem_10836 (k := k) K val_le_lem_110 c.ok.1 one_ne_zero h :)
  rw [d1, d2, d3, RingEquiv.symm_symm] at F
  have e := fun w => (inj_card_abs_le_lem (a := c.τ ∘ polynomial_rings_exists_lem_10) (fun i => (core_arithmetic_eq_lem_18940 K c.ok.2.2.1.1 i).trans (Finset.sum_congr rfl fun l _ => by
    simp only [Function.comp_apply, CoreArithmeticNs3204.τ, map_zero]
    congr 3; ext j; simp [Pi.single_apply, apply_ite c.σ])) w F.lin).trans
      (show _ = mvpoly_poly_exists_lem_2 K c.y f k c.h c.σ w by simp only [← List.map_map, i]; rfl)
  have b : ∀ v, D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := fun v => by rw [mulVec_mulVec, K.op.2.2.2.2]
  have o := fun y m s f n => (((((val_le_lem_110 D K).2.2.2.2 y m).2 s).2 k f).1 n).1
  refine ⟨fun l l' p => (e l).symm.trans ((F.sym (fun i j => Prod.ext rfl ?_) p).trans (e l')), fun f' h' z =>
    ⟨o _ c.ok.1 _ _ one_ne_zero h, o _ c.ok.2.1 _ _ c.ok.2.2.2.1 h', fun w => ?_⟩⟩
  · exact ((congrArg _ (b _).symm).trans (mulVec_mulVec _ _ _)).trans
      ((congrArg (· *ᵥ _) (N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_684 (convexMeasureDef_696 mvpoly_poly_coeff_le_lem_62) (b _))).trans (zero_mulVec _))
  · have := F.ext (matrix_linear_eq_lem_10836 K val_le_lem_110 c.ok.2.1 c.ok.2.2.2.1 h') (artin_galois_le_of_submodule_sum_lem K ch c.ok.2.1) (fun w => (e w).trans (z w).symm) (w.map c.τ)
    rwa [i] at this
theorem matrix_linear_mem_lem_362 (hy : y ∈ D.X) {S : (Fin K.N → ℂ) → ℂ} (a : AnalyticAt ℂ S (K.cd y)) : IsMatrixLinearEventuallyPred26 D (fun x => S (K.cd x)) y :=
  have e : ∀ x ∈ D.X, K.A *ᵥ D.co D.y₀ x = K.cd x := fun x m => by
    rw [← (K.bij.2 x m).2.2, mulVec_mulVec, K.matrixLinearDef_184.1, one_mulVec]
  ⟨_, a.comp_of_eq ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _) (e y hy),
    eventually_mem_nhdsWithin.mono fun x m => congrArg S (e x m).symm⟩
theorem matrix_linear_eq_lem_7802 (ch : N.PolynomialRingsMapsNs) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (det_deriv_eq_lem_6 : IsBijIffPred) (c : CoreArithmeticNs3204 D) (h : IsMatrixLinearEventuallyPred26 D f c.y) {S : (Fin K.N → ℂ) → ℂ}
    (a : AnalyticAt ℂ S (K.cd c.y')) (z : (∀ l l', l.Perm l' → mvpoly_poly_exists_lem_2 K c.y f k c.h c.σ l = mvpoly_poly_exists_lem_2 K c.y f k c.h c.σ l') →
      ∀ w, idealSubmoduleDef coeff_eq_lem_6 w S (K.cd c.y') = mvpoly_poly_exists_lem_2 K c.y f k c.h c.σ w) : K.J c k f fun x => (c.s ^ k)⁻¹ * S (K.cd x) := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := sum_eq_lem_20 (k := k) K ch val_le_lem_110 det_deriv_eq_lem_6 c h
  have h' := matrix_linear_mem_lem_362 K c.ok.2.1 (S := fun v => (c.s ^ k)⁻¹ * S v) (analyticAt_const.mul a)
  refine linear_recurrence_eq_lem_500 _ h' fun w => ?_
  rw [← slice K val_le_lem_110 ((((((val_le_lem_110 D K).2.2.2.2 _ c.ok.2.1).2 _).2 k _).1 c.ok.2.2.2.1).1 h'), ← z linear_recurrence_eq_lem_486]
  refine (abs_eq_zero_lem_430 (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ c.ok.2.1).1) fun v m => ?_) w).eq_of_nhds
  change c.s ^ k * (_ * S (K.cd (K.pt v))) = S v
  rw [(K.bij.1 v m).2, mul_inv_cancel_left₀ (pow_ne_zero _ c.ok.2.2.2.1)]

theorem matrix_linear_eq_lem_408 (ch : N.PolynomialRingsMapsNs) (matrix_linear_mem_of_norm_lem_8 : IsInfPlaceExistsPred6) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (det_deriv_eq_lem_6 : IsBijIffPred) : IsCardExistsPred114 := by
  intro D K k f y hy pf
  classical
  have h : IsMatrixLinearEventuallyPred26 D f y := (((((val_le_lem_110 D K).2.2.2.2 y hy).2 1).2 k f).1 one_ne_zero).2
    (let ⟨_, _, i, e, a⟩ := pf; (a i).1.congr e.symm)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_mem_of_norm_lem_8 _ _ K.V (val_le_lem_110 D K).1 _ _ pf (Finset.univ.image polynomial_rings_exists_lem_10)
  have m : ∀ u : List (Fin D.n), ∀ x ∈ u.map polynomial_rings_exists_lem_10, x ∈ Finset.univ.image polynomial_rings_exists_lem_10 := fun u =>
    List.forall_mem_map.2 fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have IsMvpolyPolyCardExistsPred10 : ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ g σ, ∑ i, ∑ l, ‖(g⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖σ z‖ ≤ R → AbelianHeightsNs314 C (mvpoly_poly_exists_lem_2 K y f k g σ) := fun R => by
    obtain ⟨C, hC⟩ := polynomial_rings_eq_lem_4406 R
    refine ⟨(|R| + 1) * |C|, by positivity, fun g σ r w => ?_⟩
    have r1 := fun i => Finset.single_le_sum (f := fun i => ∑ l, ‖(g⁻¹ * K.B) l i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
    have r2 : 0 ≤ ∑ z ∈ b, ‖σ z‖ := by positivity
    refine (abs_le_lem_734 (M := |R| + 1) (R := |C| ^ (w.length + 1) * w.length.factorial) (fun i => by linarith [r1 i, le_abs_self R])
      (by positivity) (by positivity) w fun u e => (hC σ (fun z n => ((Finset.single_le_sum (f := fun z => ‖σ z‖)
        (fun _ _ => norm_nonneg _) n).trans (le_add_of_nonneg_left (by positivity))).trans r) _ (m u)).trans ?_).trans ?_
    · rw [List.length_map, e, ← abs_pow]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    · rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.le_succ _)) (by positivity)
  have fx : ∀ c : CoreArithmeticNs3204 D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f := fun c e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 z => by
    refine (sum_eq_lem_20 K ch val_le_lem_110 det_deriv_eq_lem_6 c (e1 ▸ h)).2 f (e2 ▸ h) fun w => ?_
    rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
    refine (inj_card_abs_le_lem (core_arithmetic_eq_lem_18940 K (h := 1) (by simp)) w (matrix_linear_eq_lem_10836 K val_le_lem_110 hy one_ne_zero h).lin).trans (congrArg _ (funext fun u => ?_))
    simp only [one_mulVec]
    exact (RingHom.eqOn_set_closure (f := (c.σ : ℂ →+* ℂ)) (g := .id ℂ) z (mvpoly_poly_eq_lem_1986 _ (m u))).symm
  refine ⟨?_, ⟨b, fx⟩, fun c e t => ?_⟩
  · rintro c rfl
    obtain ⟨C, C0, hC⟩ := IsMvpolyPolyCardExistsPred10 _
    obtain ⟨r, abelianHeightsDef_526, S, s1, -⟩ := analytic_tendsto_eventually_lem C0 (K.cd c.y')
    obtain ⟨a, j⟩ := s1 _ (hC c.h c.σ le_rfl)
    exact ⟨_, matrix_linear_eq_lem_7802 K ch val_le_lem_110 det_deriv_eq_lem_6 c h (a _ (mem_ball_self abelianHeightsDef_526)) j⟩
  obtain ⟨C, C0, hC⟩ := IsMvpolyPolyCardExistsPred10 (∑ i, ∑ l, ‖((1 : CoreArithmeticNs1920 D.n ℂ)⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖z‖ + 1)
  obtain ⟨r, abelianHeightsDef_526, S, s1, s2⟩ := analytic_tendsto_eventually_lem C0 (K.cd y)
  have t1 : ∀ z, Tendsto (fun σ : ℂ ≃+* ℂ => σ z) norm_sum_eq_lem_28 (𝓝 z) := fun z => tendsto_iff_comap.2 (inf_le_right.trans (iInf_le _ z))
  have t2 : ∀ l i, Tendsto (fun σ => ((c σ).h⁻¹ * K.B) l i) norm_sum_eq_lem_28 (𝓝 (((1 : CoreArithmeticNs1920 D.n ℂ)⁻¹ * K.B) l i)) := fun l i =>
    (((continuous_id.matrix_mul continuous_const).matrix_elem l i).tendsto _).comp (((continuousAt_matrix_inv _
      (by rw [det_one]; exact NormedRing.inverse_continuousAt 1)).tendsto).comp t)
  have B := (((tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun l _ => (t2 l i).norm).add
    (tendsto_finset_sum b fun z _ => (t1 z).norm)).eventually_le_const (lt_add_one _)).mono fun σ => hC _ σ
  have B₀ := hC 1 (.refl ℂ) (lt_add_one _).le
  let c₁ : CoreArithmeticNs3204 D := ⟨.refl ℂ, y, y, 1, 1, hy, hy, N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90, one_ne_zero, by
    rw [mul_one, one_mul]; exact CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 hy⟩
  have u := (((det_deriv_eq_lem_6 D K c₁).2.2.2.1 k f f (fx c₁ rfl rfl rfl rfl fun _ _ => rfl)).2.2.2.1 _).1
    (matrix_linear_eq_lem_7802 K ch val_le_lem_110 det_deriv_eq_lem_6 c₁ h ((s1 _ B₀).1 _ (mem_ball_self abelianHeightsDef_526)) (s1 _ B₀).2)
  refine ⟨_, (u.and eventually_mem_nhdsWithin).and ((K.matrix_linear_eq_lem_6810.2 y hy).tendsto.eventually (ball_mem_nhds _ abelianHeightsDef_526)),
    fun σ => S (mvpoly_poly_exists_lem_2 K y f k (c σ).h σ) ∘ K.cd, (e.and B).mono fun σ ⟨⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩, a⟩ =>
      ⟨?_, fun x n => matrix_linear_mem_lem_362 K n.1.2 ((s1 _ a).1 _ n.2)⟩, (((s2 _ _ _ _ B B₀ fun w => tendsto_eq_lem_14 t2 w fun u => t1 _).comp
        K.cd).mono fun x n => n.2).congr_right fun x n => (n.1.1.trans (by simp [c₁])).symm⟩
  have := matrix_linear_eq_lem_7802 (k := k) K ch val_le_lem_110 det_deriv_eq_lem_6 (c σ) (e2 ▸ h) (S := S (mvpoly_poly_exists_lem_2 K y f k (c σ).h σ)) (matrix_linear_eq_lem_9940 ▸ (s1 _ a).1 _ (mem_ball_self abelianHeightsDef_526))
    (by rw [e1, e2, matrix_linear_eq_lem_9940]; exact (s1 _ a).2)
  simpa only [matrix_linear_eq_lem_662, one_pow, inv_one, one_mul, Function.comp_def] using this

end PureShimura.MatrixLinearNs826.CoreArithmeticNs2996
