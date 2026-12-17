import Proofs.MvPolynomial.MvpolyMatrixDet30
import Proofs.Derivation.DerivationMvpolyComplexEq
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_9640
variable {n N d : ℕ} {J M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {G ξ aux_sym_444 : J → aux_sym_7951 N} {ε : M → aux_sym_5046 N} {c c' : AuxStruct121 n M} {p p' Y Y' : E n → E N} {x : M}
theorem aux_sym_4070 (p Y Y' : E n → E N) (a : ℂ) : aux_decl_538 p (a • Y + Y') = a • aux_decl_538 p Y + aux_decl_538 p Y' := funext fun y => by
  have : (fun l => complexDef_530 (p y) ((a • Y + Y') y) (aux_decl_36 p y l)) = a • (fun l => complexDef_530 (p y) (Y y) (aux_decl_36 p y l)) + fun l => complexDef_530 (p y) (Y' y) (aux_decl_36 p y l) := funext fun l => by
    show complexDef_530 (p y) (a • Y y + Y' y) (aux_decl_36 p y l) = a * complexDef_530 (p y) (Y y) (aux_decl_36 p y l) + complexDef_530 (p y) (Y' y) (aux_decl_36 p y l)
    simp only [complexDef_530, aux_sym_6129, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  show aux_decl_538 p (a • Y + Y') y = a • aux_decl_538 p Y y + aux_decl_538 p Y' y
  rw [aux_decl_538, this, Matrix.add_vecMul, Matrix.smul_vecMul]
  rfl
theorem aux_decl_274 (a : ℂ) (X X' : E n →L[ℝ] E n) : aux_sym_19 (a • X + X') = a • aux_sym_19 X + aux_sym_19 X' := by
  ext u i
  simp [aux_sym_19, aux_sym_5531]
  ring
theorem aux_decl_275 (X : E n →L[ℂ] E n) : aux_sym_19 (X.restrictScalars ℝ) = 0 := by
  ext u i
  simp [aux_sym_19, aux_sym_5531, ← mul_assoc]
theorem aux_sym_5243 (a : ℂ) (h : Loc G ξ ε c p Y x) (h' : Loc G aux_sym_444 ε c p Y' x) : Loc G (a • ξ + aux_sym_444) ε c p (a • Y + Y') x := by
  refine ⟨h.1, h.2.1, (h.2.2.1.const_smul (c := a)).add h'.2.2.1, ?_⟩
  filter_upwards [h.2.2.2, h'.2.2.2] with y u v j
  have e : aux_sym_3888 G (p y) ((a • Y + Y') y) j = a * aux_sym_3888 G (p y) (Y y) j + aux_sym_3888 G (p y) (Y' y) j := by
    simp only [aux_sym_3888, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Pi.add_apply, Pi.smul_apply, map_add, smul_eval]
  linear_combination a * u j + v j
theorem aux_sym_4565 {μ μ' : M → E n →L[ℝ] E n} {W W' : E n → E n} (a : ℂ) (h : aux_sym_57 μ c W x) (h' : aux_sym_57 μ' c W' x) : aux_sym_57 (a • μ + μ') c (a • W + W') x := by
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, h'.2.2, c.open_target.mem_nhds (c.map_source h.2.1)] with y u v m
  have d1 := u.1.differentiableAt (by simp)
  have d2 := v.1.differentiableAt (by simp)
  have e : auxDef_3530 (a • μ + μ') c y = a • auxDef_3530 μ c y + auxDef_3530 μ' c y := by
    have o : auxDef_3953 c y = _ := (h.1 (c.symm y) (c.symm y) ⟨c.map_target m, mem_chart_source _ _⟩).2.fderiv_restrictScalars ℝ
    refine ContinuousLinearMap.ext fun w => ?_
    show auxDef_3953 c y (a • μ (c.symm y) (toP c y w) + μ' (c.symm y) (toP c y w)) = a • auxDef_3953 c y (μ (c.symm y) (toP c y w)) + auxDef_3953 c y (μ' (c.symm y) (toP c y w))
    rw [o, ContinuousLinearMap.coe_restrictScalars', map_add, map_smul]
  refine ⟨(u.1.const_smul a).add v.1, ?_⟩
  rw [e, aux_decl_274, u.2, v.2, ← aux_decl_274]
  exact congrArg aux_sym_19 ((d1.hasFDerivAt.const_smul a).add d2.hasFDerivAt).fderiv.symm
theorem aux_sym_7933 (f : complexAnalyticDerivDef_6) (h : Loc G 0 ε c p Y x) : AnalyticAt ℂ (aux_decl_538 p Y) (c x) := by
  refine ((f n N p Y (c x) h.2.1.2.self_of_nhds.1).2.2.2.2.2.2.1 h.2.2.1).2 ?_
  filter_upwards [h.2.1.2, h.2.2.2] with y u v
  exact (u.2.2.2 _).1 (funext fun j => by simpa using v j)
theorem aux_sym_3679 (f : complexAnalyticDerivDef_6) (t : complexAnalyticEventuallyDef_16) (h : Loc G ξ ε c p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (-aux_decl_538 p Y) y ∧ Loc G ξ ε c p Y (c.symm y) := by
  filter_upwards [h.2.1.2, ((t n N 0 J M G ε c c p p x).1 h.2.1).2, h.2.2.1.eventually_analyticAt, h.2.2.2.eventually_nhds, c.eventually_right_inverse' h.2.1.1] with y u v a z e
  exact ⟨((f n N p Y y u.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, h.1, v, e.symm ▸ a, e.symm ▸ z⟩
theorem move (f : complexAnalyticDerivDef_6) (t : complexAnalyticEventuallyDef_16) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : complexDerivDef_28 c) (hp : aux_sym_5591 G ε c p x) (h : Loc G ξ ε c' p' Y' x) :
    AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ Y, Loc G ξ ε c p Y x ∧ ∀ᶠ y in 𝓝 (c x), aux_decl_538 p' Y' (c' (c.symm y)) = aux_sym_79 c c' y (aux_decl_538 p Y y) := by
  obtain ⟨-, hτ, s, hs, e⟩ := (t n N d J M G ε c c' p p' x).2 ((t n N d J M G ε c c p p x).1 hp).1 ((t n N d J M G ε c' c' p' p' x).1 h.2.1).1
  have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hp.1)
  have T : Tendsto (c' ∘ c.symm) (𝓝 (c x)) (𝓝 (c' x)) := e0 ▸ hτ.continuousAt.tendsto
  refine ⟨hτ, fun y => (s y)⁻¹ • Y' (c' (c.symm y)), ⟨hc, hp, (hs.inv e.self_of_nhds.1).smul (h.2.2.1.comp_of_eq hτ e0), ?_⟩, ?_⟩
  · filter_upwards [e, T.eventually h.2.2.2] with y u v j
    have w : aux_sym_3888 G (p' (c' (c.symm y))) (Y' (c' (c.symm y))) j + eval (p' (c' (c.symm y))) (ξ j) = 0 := v j
    rw [u.2, ← smul_inv_smul₀ u.1 (Y' (c' (c.symm y))), aux_sym_3888, aux_sym_6205 (hG j), aux_sym_5617 (hξ j), ← mul_add] at w
    exact (mul_eq_zero.1 w).resolve_left (pow_ne_zero _ u.1)
  · filter_upwards [e.eventually_nhds, hp.2, T.eventually h.2.1.2, hτ.eventually_analyticAt, hs.eventually_analyticAt] with y u v w a b
    exact ((f n N p (fun y => (s y)⁻¹ • Y' (c' (c.symm y))) y v.1).2.2.2.2.2.2.2 p' Y' (c' ∘ c.symm) s 0 w.1 a b (u.mono fun z q => q.2)).2
      (by rw [zero_smul, add_zero]; exact (smul_inv_smul₀ u.self_of_nhds.1 _).symm)
theorem ex (f : complexAnalyticDerivDef_6) (t : complexAnalyticEventuallyDef_16) (co : auxDef_266) {Z : AuxNs6851 n} {ε : Z.M → aux_sym_5046 N} (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d)
    (h : ∀ x, ∃ (c : AuxStruct121 n Z.M), ∃ p Y, Loc G ξ ε c p Y x) : ∃ μ, auxDef_6963 (n := n) d G ξ ε μ := by
  obtain ⟨μ, hμ⟩ := (co n Z (fun c W x => ∃ p Y, Loc G ξ ε c p Y x ∧ W = -aux_decl_538 p Y) (by
    rintro c _ x ⟨p, Y, l, rfl⟩
    exact ⟨l.1, l.2.1.1, (aux_sym_3679 f t l).mono fun y u => ⟨u.1, p, Y, u.2, rfl⟩⟩)).1 (by
    rintro c _ c' _ x ⟨p, Y, l, rfl⟩ ⟨p', Y', l', rfl⟩
    obtain ⟨hτ, Y₁, l₁, e⟩ := move f t hG hξ l.1 l.2.1 l'
    have l₂ := aux_sym_5243 (-1) l₁ l
    rw [neg_one_smul ℂ ξ, neg_add_cancel] at l₂
    have q : (fun y => (-aux_decl_538 p' Y') (c' (c.symm y)) - aux_sym_79 c c' y ((-aux_decl_538 p Y) y)) =ᶠ[𝓝 (c x)] fun y => fderiv ℂ (c' ∘ c.symm) y (aux_decl_538 p ((-1 : ℂ) • Y₁ + Y) y) := by
      filter_upwards [e, hτ.eventually_analyticAt] with y u a
      rw [aux_sym_4070, neg_one_smul, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, u, aux_sym_79, a.differentiableAt.fderiv_restrictScalars ℝ,
        ContinuousLinearMap.coe_restrictScalars', map_add, map_neg, map_neg, sub_neg_eq_add]
    filter_upwards [q.eventually_nhds, hτ.fderiv.eventually_analyticAt, (aux_sym_7933 f l₂).eventually_analyticAt] with y u a b
    exact (a.differentiableAt.clm_apply b.differentiableAt).congr_of_eventuallyEq u)
  refine ⟨μ, hξ, fun c p x hc hp => ?_, fun c p Y x l => hμ c _ x ⟨p, Y, l, rfl⟩⟩
  obtain ⟨c', p', Y', l⟩ := h x
  exact (move f t hG hξ hc hp l).2.imp fun _ u => u.1
end aux_sym_9640
open aux_sym_9640 in
theorem aux_lem_18093 : complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → complexDef_130 → continuousDef_27 → auxDef_266 → complexAnalyticDerivDef_12 := by
  intro f t ge gc co
  refine ⟨fun n N d J G ξ Z ε h => ⟨ex f t co h.form, ⟨fun j => isHomogeneous_zero _ _ _, fun c p x hc hp => ⟨0, hc, hp, analyticAt_const, .of_forall fun y j => by simp [aux_sym_3888]⟩,
    fun c p Y x l => ⟨l.1, l.2.1.1, ?_⟩⟩, fun μ hμ => ?_⟩, fun n N k d a b J _ U G Z ε hF hP s hs v => ?_⟩
  · filter_upwards [aux_sym_3679 f t l, (aux_sym_7933 f l).neg.eventually_analyticAt] with y u a
    refine ⟨u.1, ?_⟩
    rw [a.differentiableAt.fderiv_restrictScalars ℝ, aux_decl_275]
    simp [auxDef_3530, aux_sym_19]
  · have loc : ∀ x, ∃ p Y, Loc G ξ ε (chartAt (E n) x) p Y x := fun x =>
      ((h.aux_sym_5811 _).1 (Z.aux_sym_5811 x) x (mem_chart_source _ x)).imp fun p hp => hμ.2.1 _ p x (Z.aux_sym_5811 x) hp
    refine ⟨fun x => ?_, fun μ' h' => ⟨0, fun x => ?_⟩, fun a aux_sym_444 μ' h' => ⟨fun j => ((homogeneousSubmodule _ ℂ d).smul_mem a (hμ.1 j) : (a • ξ j).IsHomogeneous d).add (h'.1 j),
      fun c p x hc hp => ?_, fun c p Y x l => ?_⟩⟩
    · obtain ⟨p, Y, l⟩ := loc x
      exact ⟨_, _, hμ.2.2 _ p Y x l⟩
    · obtain ⟨p, Y, l⟩ := loc x
      have := aux_sym_4565 (-1) (h'.2.2 _ p Y x l) (hμ.2.2 _ p Y x l)
      rw [neg_one_smul, neg_one_smul, neg_add_cancel, neg_add_eq_sub] at this
      have e : auxDef_14233 (0 : Z.M → E n) (chartAt (E n) x) = 0 := funext fun y => map_zero (auxDef_3953 (chartAt (E n) x) y)
      exact ⟨chartAt (E n) x, e.symm ▸ this⟩
    · obtain ⟨Y, l⟩ := hμ.2.1 c p x hc hp
      obtain ⟨Y', l'⟩ := h'.2.1 c p x hc hp
      exact ⟨_, aux_sym_5243 a l l'⟩
    · obtain ⟨Y₁, l₁⟩ := hμ.2.1 c p x l.1 l.2.1
      have l₂ := aux_sym_5243 (-a) l₁ l
      rw [neg_smul a ξ, neg_add_cancel_left] at l₂
      have := aux_sym_4565 a (hμ.2.2 c p _ x l₁) (h'.2.2 c p _ x l₂)
      rwa [aux_sym_4070, neg_smul, smul_neg, neg_add, add_neg_cancel_left] at this
  have two : ∀ (c : AuxStruct121 n (Z s).M) (P : E n × E k → E N) x, complexDerivDef_28 c → aux_sym_5591 (G s) (ε s) c (fun y => P (y, s)) x → AnalyticAt ℂ P (c x, s) →
      (∀ᶠ q in 𝓝 (c x, s), P q ∈ aux_decl_194 (G q.2)) → Loc (G s) (aux_sym_2737 d G s v) (ε s) c (fun y => P (y, s)) (fun y => fderiv ℂ P (y, s) (0, v)) x := fun c P x hc hp a z => by
    have i : AnalyticAt ℂ (fun y : E n => (y, s)) (c x) := analyticAt_id.prod analyticAt_const
    refine ⟨hc, hp, ((ContinuousLinearMap.apply ℂ (E N) ((0, v) : E n × E k)).analyticAt _).comp (a.fderiv.comp_of_eq i rfl), ?_⟩
    filter_upwards [i.continuousAt.tendsto.eventually a.eventually_analyticAt, i.continuousAt.tendsto.eventually z.eventually_nhds] with y u w j
    exact aux_sym_425 (G := fun s' => G s' j) (mem_of_superset (hF.isOpen.mem_nhds hs) fun s' m => hF.form s' m j) (fun α => (hF.holo j α s hs).differentiableAt)
      u.differentiableAt (w.mono fun q m => m.2 j) v
  refine ⟨ex f t co (hF.form s hs) (fun j => hom d _) fun x => ?_, two⟩
  obtain ⟨z, hz, e⟩ := (hP s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, aux_sym_8744, m1, aux_sym_1112, -, aux_sym_9946⟩ := ge n N k d a b J U G hF s hs z hz
  obtain ⟨aux_sym_3185, aux_sym_8362⟩ := aux_sym_8744.aux_sym_1139 s aux_sym_1112 z ⟨hz, m1⟩ aux_sym_9946
  obtain ⟨A, -, g, -, q⟩ := gc n N k d J G Ω D O l L P aux_sym_8744 ⟨_, aux_sym_3185⟩
  obtain ⟨c, c1, -, c2⟩ := q s aux_sym_1112 (hF.form s hs) _ (ε s) (hP s hs).lines
  have aux_sym_4723 : L z ∈ c.target := c1.ge aux_sym_3185
  have xs : x ∈ c.source := by
    have := (c2 _ (c.map_target aux_sym_4723)).2.1
    rw [c.right_inv aux_sym_4723, aux_sym_8362, e] at this
    exact (hP s hs).lines.1.injective this ▸ c.map_target aux_sym_4723
  have aux_sym_6905 : (c x, s) ∈ D ×ˢ O := ⟨c1.le (c.map_source xs), aux_sym_1112⟩
  exact ⟨c, _, _, two c P x (((hP s hs).aux_sym_5811 c).2 fun x' m => ⟨_, (c2 x' m).2.2⟩) (c2 x xs).2.2 (aux_sym_8744.aux_sym_5420 _ aux_sym_6905)
    (mem_of_superset ((aux_sym_8744.fld_601.2.1.prod aux_sym_8744.fld_601.2.2).mem_nhds aux_sym_6905) fun q m => (aux_sym_8744.mem q.1 m.1 q.2 m.2).1.1)⟩
end aux_sym_7646.aux_sym_8701
