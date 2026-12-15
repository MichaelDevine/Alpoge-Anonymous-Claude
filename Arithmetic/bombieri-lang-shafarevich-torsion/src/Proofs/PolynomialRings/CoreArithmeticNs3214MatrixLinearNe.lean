import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
import Proofs.PolynomialRings.PolynomialRingsNs804ArtinGalois1672
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs804
variable {n N d : ℕ} {J : Type} {G ξ : J → MatrixLinearNs2040 N}
theorem matrix_linear_ne_zero_of_matrix_lem_2 {p : E n → E N} {y : E n} (h : IsDerivEqZeroPred8 p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem submoduleMvpolyPolyDef (fl : IsDerivSumIffPred2) {p : E n → E N} {y : E n} (h : IsDerivEqZeroPred8 p y) (Y Y' : E n → E N) (a b : ℂ) (u : E n) (e : Y' y = b • Y y + a • p y + fderiv ℂ p y u) :
    tensorLiouvilleDef_46 p Y' y = b • tensorLiouvilleDef_46 p Y y + u := by
  refine ((fl n N p Y' y h).2.2.2.2.1 _).2 fun v => ?_
  have k : Y' y - fderiv ℂ p y (b • tensorLiouvilleDef_46 p Y y + u) = b • (Y y - fderiv ℂ p y (tensorLiouvilleDef_46 p Y y)) + a • p y := by
    rw [e, map_add, map_smul, smul_sub]
    abel
  rw [k]
  exact (IsCoreArithmeticEqPred2 (matrix_linear_ne_zero_of_matrix_lem_2 h) _ _ a b).trans (mul_eq_zero_of_right _ (((fl n N p Y y h).2.2.2.2.1 _).1 rfl v))
theorem polynomial_rings_eq_lem_2268 (x u v : E N) (j : J) : derivSumDef_2 G x (u - v) j = derivSumDef_2 G x u j - derivSumDef_2 G x v j := by
  simp only [derivSumDef_2, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
variable {Z : MatrixLinearNs2890 n} {ε : Z.M → CoreArithmeticNs1920 N} {w : Z.M → E n} {f : Z.M → ℂ} {c c' : ComplexAnalyticNs64 n Z.M} {p p' : E n → E N} {m : Z.M} {v v' : E N}
variable (G ξ w f c p) in
def T (y : E n) (v : E N) : Prop := (∀ j, derivSumDef_2 G (p y) v j = eval (p y) (ξ j)) ∧ tensorLiouvilleDef_126 (p y) v = f (c.symm y) * tensorLiouvilleDef_126 (p y) (p y) ∧ tensorLiouvilleDef_46 p (fun _ => v) y = convexMeasureDef_910 w c y
theorem cont_eq_zero_lem (fl : IsDerivSumIffPred2) (h : ConvexMeasureNs1122 G ε c p m) (t : T G ξ w f c p (c m) v) (t' : T G ξ w f c p (c m) v') : v = v' := by
  obtain ⟨i, -, -, k⟩ := h.2.self_of_nhds
  obtain ⟨a, u, e⟩ := (k (v - v')).1 (_root_.funext fun j => (polynomial_rings_eq_lem_2268 _ _ _ j).trans (sub_eq_zero.2 ((t.1 j).trans (t'.1 j).symm)))
  have s := submoduleMvpolyPolyDef fl i (fun _ => v') (fun _ => v) a 1 u (by rw [one_smul, add_assoc, ← e, add_sub_cancel])
  rw [t.2.2, t'.2.2, one_smul, left_eq_add] at s
  rw [s, map_zero, add_zero] at e
  have q : a * tensorLiouvilleDef_126 (p (c m)) (p (c m)) = 0 := (dotProduct_smul a _ _).symm.trans ((congrArg (tensorLiouvilleDef_126 (p (c m))) e.symm).trans
    ((dotProduct_sub _ _ _).trans (sub_eq_zero.2 (t.2.1.trans t'.2.1.symm))))
  rwa [(mul_eq_zero.1 q).resolve_right (nz (matrix_linear_ne_zero_of_matrix_lem_2 i)), zero_smul, sub_eq_zero] at e
theorem tensorLiouvilleDef_6 (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (a : ℂ) (h : ∀ j, derivSumDef_2 G x v j = eval x (ξ j)) (j : J) :
    derivSumDef_2 G (a • x) (a • v) j = eval (a • x) (ξ j) := (deriv_sum_eq_of_mvpoly_poly_lem_98 (hG j) a x v).trans ((congrArg _ (h j)).trans (hom (hξ j) a x).symm)
theorem artin_galois_eq_lem_6736 (fl : IsDerivSumIffPred2) (pt : IsTensorLiouvilleEventuallyPred8) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : IsDiffMemPred c) (h : ConvexMeasureNs1122 G ε c p m) (h' : ConvexMeasureNs1122 G ε c' p' m)
    (t : T G ξ w f c p (c m) v) : ∃ s : ℂ, p' (c' m) = s • p (c m) ∧ T G ξ w f c' p' (c' m) (s • v) := by
  obtain ⟨-, h_step_hyp_44574, s, as, hs⟩ := (pt n N d J Z.M G ε c c' p p' m).2 ((pt n N d J Z.M G ε c c' p p' m).1 h).1 ((pt n N d J Z.M G ε c' c p' p m).1 h').1
  have e : (c' ∘ c.symm) (c m) = c' m := congrArg c' (c.left_inv h.1)
  have q : p' (c' m) = s (c m) • p (c m) := (congrArg p' e).symm.trans hs.self_of_nhds.2
  have k := ((fl n N p (fun _ => v) (c m) h.2.self_of_nhds.1).2.2.2.2.2.2.2 p' (fun _ => s (c m) • v) (c' ∘ c.symm) s 0
    ((congrArg (IsDerivEqZeroPred8 p') e).mpr h'.2.self_of_nhds.1) h_step_hyp_44574 as (hs.mono fun _ k => k.2)).2 (by rw [zero_smul, add_zero])
  refine ⟨s (c m), q, ?_, ?_, ?_⟩
  · rw [q]
    exact tensorLiouvilleDef_6 hG hξ _ t.1
  · have := t.2.1
    rw [c.left_inv h.1] at this
    rw [q, c'.left_inv h'.1]
    exact (submodule_eq_lem_242 _ _ _).trans ((congrArg _ this).trans ((mul_left_comm _ _ _).trans (congrArg _ (submodule_eq_lem_242 _ _ _).symm)))
  · rw [e, t.2.2] at k
    rw [k]
    simp only [convexMeasureDef_910, convexMeasureDef_260, mvpoly_poly_eq_lem_4, c.left_inv h.1, c'.left_inv h'.1]
    exact log_card_sum_le_lem _ c c' (mem_chart_source _ m) h.1 (hc m m ⟨h.1, mem_chart_source _ m⟩).2 h_step_hyp_44574.differentiableAt _
theorem core_arithmetic_eq_lem_236 (matrix_linear_eq_lem_6810 : IsTensorLiouvilleEqPred4) (fl : IsDerivSumIffPred2) {μ : Z.M → E n →L[ℝ] E n} (pr : MatrixLinearNs80 d G Z ε) (core_arithmetic_iff_lem_206 : IsTensorLiouvilleExistsPred34 d G ξ ε μ) (hc : IsDiffMemPred c) (h : ConvexMeasureNs1122 G ε c p m)
    (hw : ∀ x ∈ c.source, ConvexMeasureNs16 μ c (convexMeasureDef_910 w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, polynomialRingsDef_2 l (f ∘ c.symm) (c x) = ∑ j, convexMeasureDef_910 w c (c x) j * convexMeasureDef_610 Z.g c (c x) j l) :
    ∃ V, AnalyticAt ℂ V (c m) ∧ ∀ᶠ y in 𝓝 (c m), T G ξ w f c p y (V y) := by
  obtain ⟨Y, L⟩ := core_arithmetic_iff_lem_206.2.1 c p m hc h
  obtain ⟨H, hH⟩ : ∃ H, H = -tensorLiouvilleDef_46 p Y - convexMeasureDef_910 w c := ⟨_, rfl⟩
  have aH : AnalyticAt ℂ H (c m) := matrix_linear_eq_lem_6810 n _ H _ (((core_arithmetic_iff_lem_206.2.2 c p Y m L).2.2.and (hw m h.1).1.2.2).mono fun y k => hH ▸
    diff_prop_of_deriv_lem (k.1.1.differentiableAt (by simp)) (k.2.1.differentiableAt (by simp)) fun u =>
      smul_right_injective (E n) (by norm_num : (1 / 2 : ℝ) ≠ 0) (DFunLike.congr_fun (k.1.2.symm.trans k.2.2) u))
  have ap := h.2.self_of_nhds.1.1
  obtain ⟨W, hW⟩ : ∃ W : E n → E N, W = Y + fun z => fderiv ℂ p z (H z) := ⟨_, rfl⟩
  have convexMeasureDef_756 : AnalyticAt ℂ W (c m) := hW ▸ L.2.2.1.add (matrix_linear_exists_lem_20 ap aH)
  have h_step_hyp_40694 : ∀ y, W y = Y y + fderiv ℂ p y (H y) := congrFun hW
  have coreArithmeticDef_776 : ∀ y, H y = -tensorLiouvilleDef_46 p Y y - convexMeasureDef_910 w c y := congrFun hH
  have h_step_hyp_24326 : AnalyticAt ℂ ((fun z => tensorLiouvilleDef_126 (p z) (W z) / tensorLiouvilleDef_126 (p z) (p z)) + f ∘ c.symm) (c m) := matrix_linear_eq_lem_6810 n _ _ _ (by
    filter_upwards [h.2, convexMeasureDef_756.eventually_analyticAt, c.open_target.mem_nhds (c.map_source h.1), pr.metric c p m hc h] with y i a o g
    obtain ⟨-, s, q⟩ := hw _ (c.map_target o)
    rw [c.right_inv o] at s q
    refine diff_prop_of_deriv_lem_4 (mvpoly_poly_ne_zero_lem_320 i.1.1 a (matrix_linear_ne_zero_of_matrix_lem_2 i.1)) (s.differentiableAt (by simp)) fun l => (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).1 ((smul_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (((fl n N p W y i.1).2.2.2.2.2.2.1 a).1 l) (q l)).trans ?_
    rw [submoduleMvpolyPolyDef fl i.1 Y W 0 1 (H y) (by rw [h_step_hyp_40694, one_smul, zero_smul, add_zero]), g, coreArithmeticDef_776, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring)
  refine ⟨_, (h_step_hyp_24326.smul ap).sub convexMeasureDef_756, ?_⟩
  filter_upwards [h.2, L.2.2.2] with y i k
  obtain ⟨a, ha⟩ : ∃ a, a = tensorLiouvilleDef_126 (p y) (W y) / tensorLiouvilleDef_126 (p y) (p y) + f (c.symm y) := ⟨_, rfl⟩
  refine (congrArg (fun a : ℂ => T G ξ w f c p y (a • p y - W y)) ha).mp ⟨fun j => ?_, ?_, ?_⟩
  · rw [show a • p y - W y = a • p y + fderiv ℂ p y (-H y) - Y y by rw [h_step_hyp_40694, map_neg]; abel, polynomial_rings_eq_lem_2268, (i.2.2.2 _).2 ⟨_, _, rfl⟩, Pi.zero_apply]
    linear_combination -k j
  · have z : tensorLiouvilleDef_126 (p y) (p y) ≠ 0 := nz (matrix_linear_ne_zero_of_matrix_lem_2 i.1)
    have : tensorLiouvilleDef_126 (p y) (a • p y - W y) = a * tensorLiouvilleDef_126 (p y) (p y) - tensorLiouvilleDef_126 (p y) (W y) := (dotProduct_sub _ _ _).trans (congrArg (· - _) (dotProduct_smul a _ _))
    rw [this, ha, add_mul, div_mul_cancel₀ _ z, add_sub_cancel_left]
  · rw [submoduleMvpolyPolyDef fl i.1 Y _ a (-1) (-H y) (show a • p y - W y = _ by rw [h_step_hyp_40694, map_neg, neg_one_smul]; abel), coreArithmeticDef_776, neg_one_smul]
    abel
variable (G ξ ε w f) in
def S (x v : E N) : Prop := ∃ (c : ComplexAnalyticNs64 n Z.M) (p : E n → E N) (m : Z.M) (a : ℂ) (u : E N), a ≠ 0 ∧ IsDiffMemPred c ∧ ConvexMeasureNs1122 G ε c p m ∧ x = a • p (c m) ∧ v = a • u ∧ T G ξ w f c p (c m) u
theorem S.cont_eq_zero_lem (fl : IsDerivSumIffPred2) (pt : IsTensorLiouvilleEventuallyPred8) (pr : MatrixLinearNs80 d G Z ε) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (s : S G ξ ε w f x v) (s' : S G ξ ε w f x v') : v = v' := by
  obtain ⟨c, p, m, a, u, a0, hc, h, e, rfl, t⟩ := s
  obtain ⟨c', p', m', a', u', h_ne_zero_hyp_606, -, h', e', rfl, t'⟩ := s'
  have k : ∀ {c : ComplexAnalyticNs64 n Z.M} {p m} {a : ℂ}, a ≠ 0 → ConvexMeasureNs1122 G ε c p m → matrix_linear_iff_of_submodule_lem_24 (a • p (c m)) = ε m := fun {c p m a} a0 h =>
    (Matrix.ext fun i j => complexAnalyticDef_130 _ a0 i j).trans (h.2.self_of_nhds.2.2.1.trans (congrArg ε (c.left_inv h.1)))
  obtain rfl : m = m' := pr.lines.1.injective ((k a0 h).symm.trans ((congrArg matrix_linear_iff_of_submodule_lem_24 (e.symm.trans e')).trans (k h_ne_zero_hyp_606 h')))
  obtain ⟨s, q, r⟩ := artin_galois_eq_lem_6736 fl pt pr.form hξ hc h h' t
  rw [q, smul_smul, e] at e'
  rw [← PolynomialRingsNs804.cont_eq_zero_lem fl h' r t', smul_smul, smul_left_injective ℂ (matrix_linear_ne_zero_of_matrix_lem_2 h.2.self_of_nhds.1) e']
end PolynomialRingsNs804
open PolynomialRingsNs804 in
theorem polynomial_rings_eq_lem_4450 : IsTensorLiouvilleEqPred4 → IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → matrixLinearDef_1530 := by
  intro matrix_linear_eq_lem_6810 fl pt ge gc n N k d a b J _ U G Z ε lin_indep_exists_lem matrix_linear_iff_of_submodule_lem_24 t ht ξ μ w f core_arithmetic_iff_lem_206 hw
  have pr := matrix_linear_iff_of_submodule_lem_24 t ht
  have cs : ∀ x ∈ cone_2 (G t), ∀ a : ℂ, a ≠ 0 → a • x ∈ cone_2 (G t) := fun x h a n => ⟨smul_ne_zero n h.1, fun j => (hom (pr.form j) a x).trans (mul_eq_zero_of_right _ (h.2 j))⟩
  have key : ∀ x ∈ cone_2 (G t), ∃ F : E N → E N, (∀ i, AnalyticAt ℂ (F · i) x) ∧ ∀ᶠ z in 𝓝 x, z ∈ cone_2 (G t) → S (G t) ξ (ε t) w f z (F z) := fun x hx => by
    obtain ⟨Ω, D, O, l, L, P, g, h_step_hyp_60710, h_mem_hyp_1224, -, lx⟩ := ge n N k d a b J U G lin_indep_exists_lem t ht x hx
    have wittDef_66 := (g.combinatorics_graph_eq_lem_462 t h_mem_hyp_1224 x ⟨hx, h_step_hyp_60710⟩ lx).1
    obtain ⟨A, -, φ, -, q⟩ := gc n N k d J G Ω D O l L P g ⟨_, wittDef_66⟩
    obtain ⟨c, rfl, -, r⟩ := q t h_mem_hyp_1224 pr.form _ _ pr.lines
    have hc : IsDiffMemPred c := (pr.artin_galois_prop_lem_1672 c).2 fun m o => ⟨_, (r m o).2.2⟩
    obtain ⟨V, sumZmodDef_22, hV⟩ := core_arithmetic_eq_lem_236 matrix_linear_eq_lem_6810 fl pr core_arithmetic_iff_lem_206 hc (r _ (c.map_target wittDef_66)).2.2 fun m o => hw c m hc o
    rw [c.right_inv wittDef_66] at sumZmodDef_22 hV
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := PolynomialRingsNs804.ext l x L lx sumZmodDef_22
    refine ⟨_, e1, ?_⟩
    filter_upwards [matrix_linear_eq_lem_9940, e2.eventually (g.val_fld_1310.1.mem_nhds h_step_hyp_60710), ((L.continuous.tendsto x).comp e2).eventually hV] with z z0 h_eq_hyp_9182 s hz
    obtain ⟨o, e⟩ := g.combinatorics_graph_eq_lem_462 t h_mem_hyp_1224 _ ⟨cs z hz _ (inv_ne_zero z0), h_eq_hyp_9182⟩ ((dotProduct_smul _ _ _).trans (inv_mul_cancel₀ z0))
    refine ⟨c, _, _, _, _, z0, hc, (r _ (c.map_target o)).2.2, ?_, rfl, ?_⟩
    · rw [c.right_inv o, e, smul_inv_smul₀ z0]
    · rw [c.right_inv o]
      exact s
  choose! F polynomial_rings_le_lem_80 hF using key
  have sF := fun x hx => (hF x hx).self_of_nhds hx
  refine ⟨fun i x => F x x i, fun i x hx => ⟨_, polynomial_rings_le_lem_80 x hx i, ?_⟩, fun x hx => ⟨fun i s s0 => ?_, fun j => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin, (hF x hx).filter_mono nhdsWithin_le_nhds] with z hz s
    exact congrFun ((sF z hz).cont_eq_zero_lem fl pt pr core_arithmetic_iff_lem_206.1 (s hz)) i
  · obtain ⟨c, p, m, a, u, a0, hc, h, e, e', r⟩ := sF x hx
    exact congrFun ((sF _ (cs x hx s s0)).cont_eq_zero_lem fl pt pr core_arithmetic_iff_lem_206.1 (v' := s • F x x)
      ⟨c, p, m, s * a, u, mul_ne_zero s0 a0, hc, h, (congrArg _ e).trans (smul_smul _ _ _), (congrArg _ e').trans (smul_smul _ _ _), r⟩) i
  · obtain ⟨c, p, m, a, u, -, -, -, e, e', r⟩ := sF x hx
    have := tensorLiouvilleDef_6 pr.form core_arithmetic_iff_lem_206.1 a r.1 j
    rwa [← e, ← e'] at this
end ProjectiveVarieties.CoreArithmeticNs3214
