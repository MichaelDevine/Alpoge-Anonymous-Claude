import Proofs.MvPolynomial.MvpolyMatrixDet30
import Proofs.MvPolynomial.MvpolyMatrixComplex58
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs2539
variable {n N d : ℕ} {J : Type} {G ξ : J → aux_sym_7951 N}
theorem aux_sym_82 {p : E n → E N} {y : E n} (h : auxDef_8270 p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem aux_decl_35 (fl : complexAnalyticDerivDef_6) {p : E n → E N} {y : E n} (h : auxDef_8270 p y) (Y Y' : E n → E N) (a b : ℂ) (u : E n) (e : Y' y = b • Y y + a • p y + fderiv ℂ p y u) :
    aux_decl_538 p Y' y = b • aux_decl_538 p Y y + u := by
  refine ((fl n N p Y' y h).2.2.2.2.1 _).2 fun v => ?_
  have k : Y' y - fderiv ℂ p y (b • aux_decl_538 p Y y + u) = b • (Y y - fderiv ℂ p y (aux_decl_538 p Y y)) + a • p y := by
    rw [e, map_add, map_smul, smul_sub]
    abel
  rw [k]
  exact (aux_sym_105 (aux_sym_82 h) _ _ a b).trans (mul_eq_zero_of_right _ (((fl n N p Y y h).2.2.2.2.1 _).1 rfl v))
theorem aux_eq_lem_5200 (x u v : E N) (j : J) : aux_sym_3888 G x (u - v) j = aux_sym_3888 G x u j - aux_sym_3888 G x v j := by
  simp only [aux_sym_3888, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
variable {Z : AuxNs6851 n} {ε : Z.M → aux_sym_5046 N} {w : Z.M → E n} {f : Z.M → ℂ} {c c' : AuxStruct121 n Z.M} {p p' : E n → E N} {m : Z.M} {v v' : E N}
variable (G ξ w f c p) in
def T (y : E n) (v : E N) : Prop := (∀ j, aux_sym_3888 G (p y) v j = eval (p y) (ξ j)) ∧ aux_sym_6129 (p y) v = f (c.symm y) * aux_sym_6129 (p y) (p y) ∧ aux_decl_538 p (fun _ => v) y = auxDef_14233 w c y
theorem aux_sym_1952 (fl : complexAnalyticDerivDef_6) (h : aux_sym_5591 G ε c p m) (t : T G ξ w f c p (c m) v) (t' : T G ξ w f c p (c m) v') : v = v' := by
  obtain ⟨i, -, -, k⟩ := h.2.self_of_nhds
  obtain ⟨a, u, e⟩ := (k (v - v')).1 (_root_.funext fun j => (aux_eq_lem_5200 _ _ _ j).trans (sub_eq_zero.2 ((t.1 j).trans (t'.1 j).symm)))
  have s := aux_decl_35 fl i (fun _ => v') (fun _ => v) a 1 u (by rw [one_smul, add_assoc, ← e, add_sub_cancel])
  rw [t.2.2, t'.2.2, one_smul, left_eq_add] at s
  rw [s, map_zero, add_zero] at e
  have q : a * aux_sym_6129 (p (c m)) (p (c m)) = 0 := (dotProduct_smul a _ _).symm.trans ((congrArg (aux_sym_6129 (p (c m))) e.symm).trans
    ((dotProduct_sub _ _ _).trans (sub_eq_zero.2 (t.2.1.trans t'.2.1.symm))))
  rwa [(mul_eq_zero.1 q).resolve_right (nz (aux_sym_82 i)), zero_smul, sub_eq_zero] at e
theorem aux_sym_226 (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (a : ℂ) (h : ∀ j, aux_sym_3888 G x v j = eval x (ξ j)) (j : J) :
    aux_sym_3888 G (a • x) (a • v) j = eval (a • x) (ξ j) := (aux_sym_6421 (hG j) a x v).trans ((congrArg _ (h j)).trans (hom (hξ j) a x).symm)
theorem aux_sym_7180 (fl : complexAnalyticDerivDef_6) (pt : complexAnalyticEventuallyDef_16) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : complexDerivDef_28 c) (h : aux_sym_5591 G ε c p m) (h' : aux_sym_5591 G ε c' p' m)
    (t : T G ξ w f c p (c m) v) : ∃ s : ℂ, p' (c' m) = s • p (c m) ∧ T G ξ w f c' p' (c' m) (s • v) := by
  obtain ⟨-, h_step_39366, s, as, hs⟩ := (pt n N d J Z.M G ε c c' p p' m).2 ((pt n N d J Z.M G ε c c' p p' m).1 h).1 ((pt n N d J Z.M G ε c' c p' p m).1 h').1
  have e : (c' ∘ c.symm) (c m) = c' m := congrArg c' (c.left_inv h.1)
  have q : p' (c' m) = s (c m) • p (c m) := (congrArg p' e).symm.trans hs.self_of_nhds.2
  have k := ((fl n N p (fun _ => v) (c m) h.2.self_of_nhds.1).2.2.2.2.2.2.2 p' (fun _ => s (c m) • v) (c' ∘ c.symm) s 0
    ((congrArg (auxDef_8270 p') e).mpr h'.2.self_of_nhds.1) h_step_39366 as (hs.mono fun _ k => k.2)).2 (by rw [zero_smul, add_zero])
  refine ⟨s (c m), q, ?_, ?_, ?_⟩
  · rw [q]
    exact aux_sym_226 hG hξ _ t.1
  · have := t.2.1
    rw [c.left_inv h.1] at this
    rw [q, c'.left_inv h'.1]
    exact (aux_decl_721 _ _ _).trans ((congrArg _ this).trans ((mul_left_comm _ _ _).trans (congrArg _ (aux_decl_721 _ _ _).symm)))
  · rw [e, t.2.2] at k
    rw [k]
    simp only [auxDef_14233, auxDef_3953, aux_sym_79, c.left_inv h.1, c'.left_inv h'.1]
    exact aux_decl_49 _ c c' (mem_chart_source _ m) h.1 (hc m m ⟨h.1, mem_chart_source _ m⟩).2 h_step_39366.differentiableAt _
theorem aux_decl_367 (aux_sym_5420 : complexAnalyticNormDef) (fl : complexAnalyticDerivDef_6) {μ : Z.M → E n →L[ℝ] E n} (pr : AuxNs244 d G Z ε) (aux_sym_1850 : auxDef_6963 d G ξ ε μ) (hc : complexDerivDef_28 c) (h : aux_sym_5591 G ε c p m)
    (hw : ∀ x ∈ c.source, aux_sym_57 μ c (auxDef_14233 w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, aux_decl_11 l (f ∘ c.symm) (c x) = ∑ j, auxDef_14233 w c (c x) j * auxDef_9352 Z.g c (c x) j l) :
    ∃ V, AnalyticAt ℂ V (c m) ∧ ∀ᶠ y in 𝓝 (c m), T G ξ w f c p y (V y) := by
  obtain ⟨Y, L⟩ := aux_sym_1850.2.1 c p m hc h
  obtain ⟨H, hH⟩ : ∃ H, H = -aux_decl_538 p Y - auxDef_14233 w c := ⟨_, rfl⟩
  have aH : AnalyticAt ℂ H (c m) := aux_sym_5420 n _ H _ (((aux_sym_1850.2.2 c p Y m L).2.2.and (hw m h.1).1.2.2).mono fun y k => hH ▸
    aux_lem_27299 (k.1.1.differentiableAt (by simp)) (k.2.1.differentiableAt (by simp)) fun u =>
      smul_right_injective (E n) (by norm_num : (1 / 2 : ℝ) ≠ 0) (DFunLike.congr_fun (k.1.2.symm.trans k.2.2) u))
  have ap := h.2.self_of_nhds.1.1
  obtain ⟨W, hW⟩ : ∃ W : E n → E N, W = Y + fun z => fderiv ℂ p z (H z) := ⟨_, rfl⟩
  have aux_sym_9400 : AnalyticAt ℂ W (c m) := hW ▸ L.2.2.1.add (aux_sym_387 ap aH)
  have h_step_35953 : ∀ y, W y = Y y + fderiv ℂ p y (H y) := congrFun hW
  have aux_sym_2954 : ∀ y, H y = -aux_decl_538 p Y y - auxDef_14233 w c y := congrFun hH
  have h_step_21561 : AnalyticAt ℂ ((fun z => aux_sym_6129 (p z) (W z) / aux_sym_6129 (p z) (p z)) + f ∘ c.symm) (c m) := aux_sym_5420 n _ _ _ (by
    filter_upwards [h.2, aux_sym_9400.eventually_analyticAt, c.open_target.mem_nhds (c.map_source h.1), pr.metric c p m hc h] with y i a o g
    obtain ⟨-, s, q⟩ := hw _ (c.map_target o)
    rw [c.right_inv o] at s q
    refine complex_deriv_lem_206 (aux_sym_10745 i.1.1 a (aux_sym_82 i.1)) (s.differentiableAt (by simp)) fun l => (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).1 ((smul_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (((fl n N p W y i.1).2.2.2.2.2.2.1 a).1 l) (q l)).trans ?_
    rw [aux_decl_35 fl i.1 Y W 0 1 (H y) (by rw [h_step_35953, one_smul, zero_smul, add_zero]), g, aux_sym_2954, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring)
  refine ⟨_, (h_step_21561.smul ap).sub aux_sym_9400, ?_⟩
  filter_upwards [h.2, L.2.2.2] with y i k
  obtain ⟨a, ha⟩ : ∃ a, a = aux_sym_6129 (p y) (W y) / aux_sym_6129 (p y) (p y) + f (c.symm y) := ⟨_, rfl⟩
  refine (congrArg (fun a : ℂ => T G ξ w f c p y (a • p y - W y)) ha).mp ⟨fun j => ?_, ?_, ?_⟩
  · rw [show a • p y - W y = a • p y + fderiv ℂ p y (-H y) - Y y by rw [h_step_35953, map_neg]; abel, aux_eq_lem_5200, (i.2.2.2 _).2 ⟨_, _, rfl⟩, Pi.zero_apply]
    linear_combination -k j
  · have z : aux_sym_6129 (p y) (p y) ≠ 0 := nz (aux_sym_82 i.1)
    have : aux_sym_6129 (p y) (a • p y - W y) = a * aux_sym_6129 (p y) (p y) - aux_sym_6129 (p y) (W y) := (dotProduct_sub _ _ _).trans (congrArg (· - _) (dotProduct_smul a _ _))
    rw [this, ha, add_mul, div_mul_cancel₀ _ z, add_sub_cancel_left]
  · rw [aux_decl_35 fl i.1 Y _ a (-1) (-H y) (show a • p y - W y = _ by rw [h_step_35953, map_neg, neg_one_smul]; abel), aux_sym_2954, neg_one_smul]
    abel
variable (G ξ ε w f) in
def S (x v : E N) : Prop := ∃ (c : AuxStruct121 n Z.M) (p : E n → E N) (m : Z.M) (a : ℂ) (u : E N), a ≠ 0 ∧ complexDerivDef_28 c ∧ aux_sym_5591 G ε c p m ∧ x = a • p (c m) ∧ v = a • u ∧ T G ξ w f c p (c m) u
theorem S.aux_sym_1952 (fl : complexAnalyticDerivDef_6) (pt : complexAnalyticEventuallyDef_16) (pr : AuxNs244 d G Z ε) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (s : S G ξ ε w f x v) (s' : S G ξ ε w f x v') : v = v' := by
  obtain ⟨c, p, m, a, u, a0, hc, h, e, rfl, t⟩ := s
  obtain ⟨c', p', m', a', u', h_step_17221, -, h', e', rfl, t'⟩ := s'
  have k : ∀ {c : AuxStruct121 n Z.M} {p m} {a : ℂ}, a ≠ 0 → aux_sym_5591 G ε c p m → aux_sym_3763 (a • p (c m)) = ε m := fun {c p m a} a0 h =>
    (Matrix.ext fun i j => aux_sym_9687 _ a0 i j).trans (h.2.self_of_nhds.2.2.1.trans (congrArg ε (c.left_inv h.1)))
  obtain rfl : m = m' := pr.lines.1.injective ((k a0 h).symm.trans ((congrArg aux_sym_3763 (e.symm.trans e')).trans (k h_step_17221 h')))
  obtain ⟨s, q, r⟩ := aux_sym_7180 fl pt pr.form hξ hc h h' t
  rw [q, smul_smul, e] at e'
  rw [← AuxNs2539.aux_sym_1952 fl h' r t', smul_smul, smul_left_injective ℂ (aux_sym_82 h.2.self_of_nhds.1) e']
end AuxNs2539
open AuxNs2539 in
theorem aux_lem_20087 : complexAnalyticNormDef → complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → complexDef_130 → continuousDef_27 → auxDef_13519 := by
  intro aux_sym_5420 fl pt ge gc n N k d a b J _ U G Z ε aux_sym_425 aux_sym_3763 t ht ξ μ w f aux_sym_1850 hw
  have pr := aux_sym_3763 t ht
  have cs : ∀ x ∈ aux_decl_194 (G t), ∀ a : ℂ, a ≠ 0 → a • x ∈ aux_decl_194 (G t) := fun x h a n => ⟨smul_ne_zero n h.1, fun j => (hom (pr.form j) a x).trans (mul_eq_zero_of_right _ (h.2 j))⟩
  have key : ∀ x ∈ aux_decl_194 (G t), ∃ F : E N → E N, (∀ i, AnalyticAt ℂ (F · i) x) ∧ ∀ᶠ z in 𝓝 x, z ∈ aux_decl_194 (G t) → S (G t) ξ (ε t) w f z (F z) := fun x hx => by
    obtain ⟨Ω, D, O, l, L, P, g, h_step_53734, h_step_15089, -, lx⟩ := ge n N k d a b J U G aux_sym_425 t ht x hx
    have aux_sym_6866 := (g.aux_sym_1139 t h_step_15089 x ⟨hx, h_step_53734⟩ lx).1
    obtain ⟨A, -, φ, -, q⟩ := gc n N k d J G Ω D O l L P g ⟨_, aux_sym_6866⟩
    obtain ⟨c, rfl, -, r⟩ := q t h_step_15089 pr.form _ _ pr.lines
    have hc : complexDerivDef_28 c := (pr.aux_sym_5811 c).2 fun m o => ⟨_, (r m o).2.2⟩
    obtain ⟨V, aux_sym_9279, hV⟩ := aux_decl_367 aux_sym_5420 fl pr aux_sym_1850 hc (r _ (c.map_target aux_sym_6866)).2.2 fun m o => hw c m hc o
    rw [c.right_inv aux_sym_6866] at aux_sym_9279 hV
    obtain ⟨e1, e2, aux_sym_7858⟩ := AuxNs2539.ext l x L lx aux_sym_9279
    refine ⟨_, e1, ?_⟩
    filter_upwards [aux_sym_7858, e2.eventually (g.fld_601.1.mem_nhds h_step_53734), ((L.continuous.tendsto x).comp e2).eventually hV] with z z0 h_step_52603 s hz
    obtain ⟨o, e⟩ := g.aux_sym_1139 t h_step_15089 _ ⟨cs z hz _ (inv_ne_zero z0), h_step_52603⟩ ((dotProduct_smul _ _ _).trans (inv_mul_cancel₀ z0))
    refine ⟨c, _, _, _, _, z0, hc, (r _ (c.map_target o)).2.2, ?_, rfl, ?_⟩
    · rw [c.right_inv o, e, smul_inv_smul₀ z0]
    · rw [c.right_inv o]
      exact s
  choose! F aux_sym_624 hF using key
  have sF := fun x hx => (hF x hx).self_of_nhds hx
  refine ⟨fun i x => F x x i, fun i x hx => ⟨_, aux_sym_624 x hx i, ?_⟩, fun x hx => ⟨fun i s s0 => ?_, fun j => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin, (hF x hx).filter_mono nhdsWithin_le_nhds] with z hz s
    exact congrFun ((sF z hz).aux_sym_1952 fl pt pr aux_sym_1850.1 (s hz)) i
  · obtain ⟨c, p, m, a, u, a0, hc, h, e, e', r⟩ := sF x hx
    exact congrFun ((sF _ (cs x hx s s0)).aux_sym_1952 fl pt pr aux_sym_1850.1 (v' := s • F x x)
      ⟨c, p, m, s * a, u, mul_ne_zero s0 a0, hc, h, (congrArg _ e).trans (smul_smul _ _ _), (congrArg _ e').trans (smul_smul _ _ _), r⟩) i
  · obtain ⟨c, p, m, a, u, -, -, -, e, e', r⟩ := sF x hx
    have := aux_sym_226 pr.form aux_sym_1850.1 a r.1 j
    rwa [← e, ← e'] at this
end aux_sym_7646.aux_sym_8701
