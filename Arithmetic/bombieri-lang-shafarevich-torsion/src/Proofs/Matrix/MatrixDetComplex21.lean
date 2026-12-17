import Proofs.MvPolynomial.MvpolyMatrixDet30
import Proofs.Matrix.MatrixDetComplexNeZero3
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701.AuxNs6461
variable {n N d k : ℕ} {J : Type}
section
variable {Z : AuxNs6851 n} {G ξ : J → aux_sym_7951 N} {ε : Z.M → aux_sym_5046 N} {κ : Z.M → ℝ → aux_sym_5046 N} {c c' : AuxStruct121 n Z.M} {W W' : E n → E n} {p Y p' Y' : E n → E N} {x : Z.M}

def AuxStruct54 (G ξ : J → aux_sym_7951 N) (ε : Z.M → aux_sym_5046 N) (κ : Z.M → ℝ → aux_sym_5046 N) (c : AuxStruct121 n Z.M) (W : E n → E n) (p Y : E n → E N) (x : Z.M) : Prop := Loc G ξ ε c p Y x ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ ∃ γ : ℝ → E N, γ 0 = p y ∧ HasDerivAt γ (Y y + fderiv ℂ p y (W y)) 0 ∧ ∀ᶠ τ in 𝓝 (0 : ℝ), aux_sym_3763 (γ τ) = κ (c.symm y) τ

theorem aux_sym_10587 (pt : complexAnalyticEventuallyDef_16) (h : AuxStruct54 G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), AuxStruct54 G ξ ε κ c W p Y (c.symm y) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  filter_upwards [((pt n N 0 J Z.M G ε c c p p x).1 h2).2, h3.eventually_analyticAt, h4.eventually_nhds, h5.eventually_nhds, c.eventually_right_inverse' h2.1] with y a1 a2 a3 aux_sym_6438 e
  refine ⟨⟨h1, a1, ?_, ?_⟩, ?_⟩ <;> rw [e]
  exacts [a2, a3, aux_sym_6438]

theorem eventually_nhds_lem_10 (pt : complexAnalyticEventuallyDef_16) (h : AuxStruct54 G ξ ε κ c W p Y x) : ∀ᶠ x' in 𝓝 x, AuxStruct54 G ξ ε κ c W p Y x' := by
  filter_upwards [(c.continuousAt h.1.2.1.1).eventually (aux_sym_10587 pt h), c.eventually_left_inverse h.1.2.1.1] with z a e
  rwa [e] at a

theorem aux_sym_10448 (fl : complexAnalyticDerivDef_6) (h : AuxStruct54 G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (aux_decl_538 p Y) y := by
  filter_upwards [h.1.2.1.2, h.1.2.2.1.eventually_analyticAt] with y a b
  exact (fl n N p Y y a.1).2.2.2.2.2.1 (b.contDiffAt.restrict_scalars ℝ)

theorem aux_sym_5955 (fl : complexAnalyticDerivDef_6) {y : E n} (i : auxDef_8270 p y) (w : E n) : aux_decl_538 p (fun _ => Y y + fderiv ℂ p y w) y = w + aux_decl_538 p Y y := by
  refine ((fl n N p _ y i).2.2.2.2.1 _).2 fun u => ?_
  have e : Y y + fderiv ℂ p y w - fderiv ℂ p y (w + aux_decl_538 p Y y) = Y y - fderiv ℂ p y (aux_decl_538 p Y y) := by
    rw [map_add]
    abel
  exact (congrArg (complexDef_530 (p y) · (fderiv ℂ p y u)) e).trans (((fl n N p Y y i).2.2.2.2.1 _).1 rfl u)

theorem aux_lem_10085 (fl : complexAnalyticDerivDef_6) (pt : complexAnalyticEventuallyDef_16) (h : AuxStruct54 G ξ ε κ c W p Y x) (h' : AuxStruct54 G ξ ε κ c' W' p' Y' x) :
    (W' + aux_decl_538 p' Y') (c' x) = aux_sym_79 c c' (c x) ((W + aux_decl_538 p Y) (c x)) := by
  obtain ⟨-, a, s, aux_sym_6198, hs⟩ := (pt n N 0 J Z.M G ε c c' p p' x).2 ((pt n N 0 J Z.M G ε c c p p x).1 h.1.2.1).1 ((pt n N 0 J Z.M G ε c' c' p' p' x).1 h'.1.2.1).1
  have l := c.left_inv h.1.2.1.1
  have l' := c'.left_inv h'.1.2.1.1
  have i := h.1.2.1.2.self_of_nhds
  have i' := h'.1.2.1.2.self_of_nhds
  obtain ⟨-, γ, aux_sym_6713, g1, g2⟩ := h.2.self_of_nhds
  obtain ⟨-, γ', h_step_34184, aux_sym_5354, h_step_54695⟩ := h'.2.self_of_nhds
  rw [l] at g2
  rw [l'] at h_step_54695
  have z := hs.self_of_nhds.2
  rw [l] at z
  obtain ⟨b, hb⟩ := aux_lem_538 (s := s (c x)) g1 aux_sym_5354 (h_step_34184.trans_ne i'.2.1.1) (by rw [aux_sym_6713, h_step_34184, z])
    ((g2.and h_step_54695).mono fun τ u i j => congrFun (congrFun (u.1.trans u.2.symm) i) j)
  have e : (c' ∘ c.symm) (c x) = c' x := congrArg c' l
  have := ((fl n N p (fun _ => Y (c x) + fderiv ℂ p (c x) (W (c x))) (c x) i.1).2.2.2.2.2.2.2 p' (fun _ => Y' (c' x) + fderiv ℂ p' (c' x) (W' (c' x))) (c' ∘ c.symm) s b
    (by rw [e]; exact i'.1) a aux_sym_6198 (hs.mono fun _ u => u.2)).2 (hb.trans (by rw [aux_sym_6713]))
  rw [e, aux_sym_5955 fl i.1, aux_sym_5955 fl i'.1] at this
  exact this

theorem aux_sym_9686 {μ ν : Z.M → E n →L[ℝ] E n} (h : aux_sym_57 μ c W x) (h' : aux_sym_57 ν c W' x) : aux_sym_57 (μ + ν) c (W + W') x := by
  refine ⟨h.1, h.2.1, (h.2.2.and h'.2.2).mono fun y ⟨a, b⟩ => ⟨a.1.add b.1, ?_⟩⟩
  have e : auxDef_3530 (μ + ν) c y = auxDef_3530 μ c y + auxDef_3530 ν c y := by
    simp only [auxDef_3530, Pi.add_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have u : ∀ X Y : E n →L[ℝ] E n, aux_sym_19 (X + Y) = aux_sym_19 X + aux_sym_19 Y := fun X Y => aux_sym_5896 _ X Y
  rw [e, fderiv_add (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), u, u, a.2, b.2]

theorem aux_sym_229 (fl : complexAnalyticDerivDef_6) (pt : complexAnalyticEventuallyDef_16) (co : auxDef_266) (κ : Z.M → ℝ → aux_sym_5046 N) {μ₀ : Z.M → E n →L[ℝ] E n} (h₀ : auxDef_6963 (n := n) d G ξ ε μ₀) :
    ∃ μ' : Z.M → E n →L[ℝ] E n, (∀ c W p Y x, AuxStruct54 G ξ ε κ c W p Y x → aux_sym_57 μ' c W x) ∧
      ((∀ x, ∃ c W p Y, AuxStruct54 G ξ ε κ c W p Y x) → ∀ μ, auxDef_6963 (n := n) d G ξ ε μ → auxDef_2403 (μ' - μ)) := by
  obtain ⟨c1, c2⟩ := co n Z (fun c U x => ∃ W p Y, AuxStruct54 G ξ ε κ c W p Y x ∧ U = W + aux_decl_538 p Y) (by
    rintro c _ x ⟨W, p, Y, h, rfl⟩
    refine ⟨h.1.1, h.1.2.1.1, ?_⟩
    filter_upwards [h.2, aux_sym_10448 fl h, aux_sym_10587 pt h] with y a b e
    exact ⟨a.1.add b, W, p, Y, e, rfl⟩)
  obtain ⟨ν, hν⟩ := c1 (by
    rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    have z : ∀ᶠ y in 𝓝 (c x), (W' + aux_decl_538 p' Y') (c' (c.symm y)) - aux_sym_79 c c' y ((W + aux_decl_538 p Y) y) = 0 := by
      filter_upwards [aux_sym_10587 pt h, (c.tendsto_symm h.1.2.1.1).eventually (eventually_nhds_lem_10 pt h'), c.eventually_right_inverse' h.1.2.1.1] with y a b e
      have := aux_lem_10085 fl pt a b
      rw [e] at this
      exact sub_eq_zero.2 this
    exact z.eventually_nhds.mono fun y a => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq a)
  have l : ∀ c W p Y x, AuxStruct54 G ξ ε κ c W p Y x → aux_sym_57 (μ₀ + ν) c W x := fun c W p Y x h => by
    have := aux_sym_9686 (h₀.2.2 c p Y x h.1) (hν c _ x ⟨W, p, Y, h, rfl⟩)
    rwa [show -aux_decl_538 p Y + (W + aux_decl_538 p Y) = W by abel] at this
  refine ⟨μ₀ + ν, l, fun a μ h => c2 ?_ _ _ fun x => ?_⟩
  · rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    exact aux_lem_10085 fl pt h h'
  · obtain ⟨c, W, p, Y, b⟩ := a x
    exact ⟨c, W, _, l c W p Y x b, h.2.2 c p Y x b.1, W, p, Y, b, sub_neg_eq_add _ _⟩
end

variable {G : E k → J → aux_sym_7951 N} {O : Set (E k)} {Z : E k → AuxNs6851 n} {ε : ∀ t, (Z t).M → aux_sym_5046 N} {s : E k} {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {D : Set (E n × E k)}
  {c₀ : AuxStruct121 n (Z s).M} {c : ∀ t : O, AuxStruct121 n (Z t).M} {φ : E n × E k → E n} {P : E n × E k → E N}

def aux_sym_3836 (ε : ∀ t, (Z t).M → aux_sym_5046 N) (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (t : O) (v : E k) (x : (Z t).M) (τ : ℝ) : aux_sym_5046 N :=
  if h : t.1 + τ • v ∈ O then ε (t.1 + τ • v) (Φ ⟨_, h⟩ ((Φ t).symm x)) else 0

theorem aux_sym_10990 (m : DetComplexAnalyticStruct G O Z ε s Φ D c₀ c φ P) (t : O) (v : E k) {ξ : J → aux_sym_7951 N} {y : E n} (hy : (y, t.1) ∈ D)
    (l : Loc (G t) ξ (ε t) (c t) (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y))) : ∃ W,
      AuxStruct54 (G t) ξ (ε t) (aux_sym_3836 ε Φ t v) (c t) W (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y)) ∧
        fderiv ℝ W (φ (y, t)) ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y := by
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph (E n) (E n), ∀ y, (y, t.1) ∈ D → y ∈ e.source ∧ e y = φ (y, t) ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det :=
    ⟨c₀.symm.trans ((Φ t).toOpenPartialHomeomorph.trans (c t)), fun y a => ⟨⟨(m.sub a).1, trivial, (m.eq t y a).2.1.1⟩, (m.eq t y a).1, m.det _ a⟩⟩
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_decl_130 m.isOpen m.smooth hy e he v
  refine ⟨_, ⟨l, ?_⟩, aux_sym_4725⟩
  rw [(m.eq t y hy).1]
  refine aux_sym_7635.mono ?_
  rintro _ ⟨z, a, rfl⟩
  have u : e.symm (φ (z, t)) = z := by rw [← (he z a).2.1, e.left_inv (he z a).1]
  refine ⟨aux_lem_31040 m.isOpen m.smooth a e he v, fun τ => P (φ (z, t.1 + τ • v), t.1 + τ • v), by simp, ?_, (of_complex_lem_270 m.isOpen a v).mono fun τ b => ?_⟩
  · simp only [u]
    exact aux_sym_8190 m.isOpen m.smooth a (m.eq t z a).2.2.2.1 v
  · have o : t.1 + τ • v ∈ O := (m.sub b).2
    have q := m.eq ⟨_, o⟩ z b
    have r := q.2.1.2.self_of_nhds.2.2.1
    rw [(c ⟨_, o⟩).left_inv q.2.1.1, q.1] at r
    rw [aux_sym_3836, dif_pos o, ← (m.eq t z a).1, (c t).left_inv (m.eq t z a).2.1.1, Homeomorph.symm_apply_apply]
    exact r
end AuxNs6461

open AuxNs6461 in
theorem aux_lem_26880 : complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → auxDef_266 → complexAnalyticDerivDef_12 → auxDef_3964 → auxDef_10248 → auxDef_11816 := by
  intro fl pt co aux_sym_2124 aux_sym_5495 cl n N k d a b J _ U G Z ε aux_sym_425 pj s hs
  obtain ⟨O, h_step_54488, aux_sym_2887, h_step_10270, Φ, mv⟩ := aux_sym_5495 n N k d a b J U G Z ε aux_sym_425 pj s hs
  have vr := aux_sym_2124.2 n N k d a b J U G Z ε aux_sym_425 pj
  have aux_sym_572 := fun D c₀ c φ P (m : DetComplexAnalyticStruct G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => aux_sym_10990 m t v hy ((vr t (h_step_10270 t.2) v).2 (c t) P _ (m.aux_sym_5811 t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, AuxStruct54 (G t) (aux_sym_2737 d G t v) (ε t) (aux_sym_3836 ε Φ ⟨t, h⟩ v) c W p Y x → aux_sym_57 μ' c W x) ∧
      ∀ μ, auxDef_6963 (n := n) d (G t) (aux_sym_2737 d G t v) (ε t) μ → auxDef_2403 (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (h_step_10270 h) v).1
      obtain ⟨μ', u, w⟩ := aux_sym_229 fl pt co (aux_sym_3836 ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, aux_sym_6866⟩ := mv x t h
      obtain ⟨W, e, -⟩ := aux_sym_572 D c₀ c φ P m ⟨t, h⟩ v _ aux_sym_6866
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨O, aux_sym_2887, h_step_10270, Φ, μ', ⟨h_step_54488, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (h_step_10270 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, aux_sym_6866⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.fld_224, m.aux_sym_5811, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => complexDef_530 (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, aux_sym_6866⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => aux_sym_1859 m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) complexDef_530 (fun _ _ _ => rfl) _ _
    · have := ((pj t (h_step_10270 t.2)).metric _ _ _ (m.aux_sym_5811 t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [aux_sym_98, aux_decl_36, aux_sym_187 (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := aux_sym_572 D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, aux_sym_6866⟩ := mv x t t.2
    have q := m.eq t _ aux_sym_6866
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.fld_224, m.aux_sym_5811 t, q.2.2.1, q.2.1, ?_, (aux_sym_1783 m.isOpen aux_sym_6866).mono fun y a => aux_sym_4101 m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end aux_sym_7646.aux_sym_8701
