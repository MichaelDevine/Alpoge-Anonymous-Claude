import Proofs.Matrix.MatrixSubmoduleFinset8
import Proofs.MvPolynomial.MvpolyMatrixSubmodule49
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)

variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}

theorem aux_lem_12122 {α : aux_sym_5046 D.n ℚ} (h : D.AuxNs199 D α) (m : ℕ) : D.AuxNs199 D (α ^ m) := by
  have u : IsUnit α := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.1.trans (finrank_fin_fun ℚ).symm)))
  refine ⟨(rank_of_isUnit _ (u.pow m)).trans (Fintype.card_fin _), rfl, ?_⟩
  induction m with
  | zero => exact ⟨fun x => by simp, fun x hx => by
      rw [pow_zero, show (1 : aux_sym_5046 D.n ℚ).map _ = 1 from aux_eq_lem_4667, one_mulVec]; exact hx⟩
  | succ m ih =>
    rw [pow_succ']
    refine ⟨aux_sym_10576.mul h.2.2.1 ih.1, fun x hx => ?_⟩
    rw [show (α * α ^ m).map _ = _ from aux_eq_lem_15563 α _, ← mulVec_mulVec]
    exact h.2.2.2 _ (ih.2 x hx)

theorem aux_sym_8818 {α : aux_sym_5046 D.n ℚ} (h : aux_sym_4062 α *ᵥ y = y) (m : ℕ) : aux_sym_4062 (α ^ m) *ᵥ y = y := by
  induction m with
  | zero => rw [pow_zero, aux_eq_lem_4667, one_mulVec]
  | succ m ih => rw [pow_succ', aux_eq_lem_15563, ← mulVec_mulVec, ih, h]

theorem aux_lem_12643 {T : AuxNs3698 D} {σ u} {α β : aux_sym_5046 D.n ℚ} (h : AuxNs2909 T T σ u u α β) (m : ℕ) : AuxNs2909 T T σ u u (α ^ m) (β ^ m) := by
  induction m with
  | zero => exact fun M a => ⟨M, a, fun x x' b => by rwa [pow_zero, pow_zero, aux_eq_lem_4667, one_mulVec, one_mulVec]⟩
  | succ m ih =>
    intro M a
    obtain ⟨M', b, c⟩ := h M a
    obtain ⟨M'', d, e⟩ := ih M' b
    refine ⟨M'', d, fun x x' f => ?_⟩
    rw [pow_succ', pow_succ', aux_eq_lem_15563, aux_eq_lem_15563, ← mulVec_mulVec, ← mulVec_mulVec]
    exact c _ _ (e x x' f)

open Complex in
theorem trace_complex_eq_lem_4 (y : aux_sym_3583 D.n ℝ) (a : aux_sym_3583 D.n ℚ) :
    ((ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) * D.pm y).trace = 2⁻¹ * (I * (aux_decl_12 D y (aux_sym_8218 a) : ℝ)) := by
  have e1 : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (aux_sym_135 (aux_sym_8218 a)) := Matrix.ext fun i j => by
    simp [ad, aux_sym_135, aux_sym_8218, Matrix.sum_apply]
  have e2 : ((aux_decl_12 D y (aux_sym_8218 a) : ℝ) : ℂ) = (ad D.L ℂ (aux_sym_135 (aux_sym_8218 a)) * D.aux_sym_905 y).trace := by
    rw [aux_sym_905, trace_mul_comm, ← trace_eq_lem_82]
    simp [aux_decl_12, aux_sym_135, aux_sym_9261, mulVec, dotProduct]
  have aux_sym_7858 : (ad D.L ℂ (aux_sym_135 (aux_sym_8218 a)) * D.aux_sym_905 y ^ 2).trace = 0 := by
    obtain ⟨K', k⟩ : ∃ K', aux_sym_9261 D.L ℂ * K' = 1 := ⟨_, mul_nonsing_inv _ (det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit⟩
    have a1 := aux_eq_lem_351 (L := D.L) (aux_sym_135 (aux_sym_8218 a))
    have a2 := aux_eq_lem_351 (L := D.L) (aux_sym_135 y)
    rw [aux_sym_905, sq]
    generalize ad D.L ℂ (aux_sym_135 (aux_sym_8218 a)) = A, ad D.L ℂ (aux_sym_135 y) = Y, aux_sym_9261 D.L ℂ = K at *
    have : (A * (Y * Y))ᵀ = -(K * (Y * Y * A) * K') := by
      rw [← mul_one _ᵀ, ← k, transpose_mul, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, a1, mul_assoc, neg_mul, mul_neg,
        mul_assoc K, ← mul_assoc Yᵀ K, a2, neg_mul, neg_neg, mul_assoc K, ← mul_assoc Yᵀ K, a2]
      simp only [neg_mul, mul_assoc]
    refine self_eq_neg.1 ((trace_transpose _).symm.trans ?_)
    rw [this, trace_neg, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 k, one_mul, trace_mul_comm]
  rw [e1, e2, pm, mul_smul_comm, mul_sub, mul_smul_comm, trace_smul, trace_sub, trace_smul, aux_sym_7858, sub_zero]
  rfl

theorem aux_lem_22573 (m0 : aux_sym_67) (aux_sym_3262 : aux_sym_7836) (pc : aux_sym_5976) (hk : aux_sym_7685) (el : auxDef_7869) (ta : auxDef_12293) : auxDef_3463 := by
  intro D C σ y y' u a a' m h l
  obtain ⟨u', w, -⟩ := (m0 D (auxDef_13783 C) σ y y' u m).1
  obtain ⟨α, Q, a1, a2, -, aux_sym_6438⟩ := el D y (C.wf _ _ _ _ m).1 a h
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := hk D D _ _ σ α y y' y' u u (pc D D C C) a1 m (a2.symm ▸ m)
  obtain ⟨a'', c1, c2⟩ := (aux_sym_3262 D u u' w).2.2.1 a _ (aux_sym_6438 ▸ (aux_sym_3262 D u u' w).2.2.2 α β Q aux_sym_6691)
  obtain rfl := (((aux_sym_3262 D u u' w).1 _ _ l).2.2.1 _ _ c1).2.2.2 rfl
  have key : ∀ Q : Polynomial ℚ, σ ((Polynomial.aeval α Q).map (Rat.cast : ℚ → ℂ) * D.pm y).trace =
      ((Polynomial.aeval β Q).map (Rat.cast : ℚ → ℂ) * D.pm y').trace := fun Q => by
    have ad : ∀ A B : aux_sym_5046 D.n ℚ, (A + B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast + B.map Rat.cast := fun A B =>
      Matrix.ext fun i j => Rat.cast_add _ _
    have aux_sym_10448 : ∀ (c : ℚ) (A : aux_sym_5046 D.n ℚ), (c • A).map (Rat.cast : ℚ → ℂ) = (c : ℂ) • A.map Rat.cast := fun c A =>
      Matrix.ext fun i j => Rat.cast_mul _ _
    induction Q using Polynomial.induction_on' with
    | add P Q p q => simp only [map_add, ad, add_mul, trace_add, p, q]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, aux_sym_10448, smul_mul_assoc, trace_smul, smul_eq_mul, map_mul,
        map_ratCast]
      rw [ta D C σ _ _ y y' u (aux_lem_12122 a1 k) (aux_lem_12122 aux_sym_8407 k) (aux_sym_8818 a2 k) (aux_sym_8818 aux_sym_5404.symm k) m (aux_lem_12643 aux_sym_9087 k)]
  have := key Q
  rwa [← aux_sym_6438, c2, trace_complex_eq_lem_4, trace_complex_eq_lem_4, map_mul, map_inv₀, map_ofNat, mul_right_inj' (inv_ne_zero two_ne_zero)] at this

theorem aux_lem_32785 {u v : ℕ → aux_sym_5046 D.n ℤ} {U U' : aux_sym_5898 D.n} (c : AuxNs339 u U U') (h : ∀ N, 0 < N → ∃ γ : aux_sym_5527 D.n,
    U'.map (aux_sym_5088 γ).mulVecLin ≤ U' ∧ aux_sym_2711 N (v N) (γ.1 * u N)) : AuxNs339 v U U' := fun N hN a ha => by
  obtain ⟨γ, e1, e2⟩ := h N hN
  obtain ⟨b, hb, aux_sym_7858⟩ := c N hN a ha
  refine ⟨γ.1 *ᵥ b, e1 ⟨_, hb, (aux_sym_122.aux_eq_lem_11509 _ _).symm⟩, fun i => ?_⟩
  rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
  refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
  · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
  · exact Finset.dvd_sum fun j _ => (aux_sym_7858 j).mul_left _

theorem aux_lem_17110 : auxDef_12731 := by
  intro aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_1033 c2 m0 k c1 aux_sym_1771 aux_sym_9575 S D
  generalize S.C D = C
  have key : ∀ σ y y' u, C.AuxNs1714 σ y y' u → finrank ℚ (D.aux_decl_364 y') ≤ finrank ℚ (D.aux_decl_364 y) ∧ D.sd y' ≤ D.sd y ∧
      (finrank ℚ (D.aux_decl_364 y) ≤ finrank ℚ (D.aux_decl_364 y') → AuxNs339 u (D.aux_decl_364 y) (D.aux_decl_364 y')) := fun σ y y' u m => by
    have A := aux_lem_32166 (C.wf _ _ _ _ m).1
    obtain ⟨U, le, aux_sym_1530, e⟩ := (aux_sym_5655 D _ y).1 (aux_lem_4423 A)
    obtain ⟨x, hx, cm⟩ := closure_nonempty_iff.1 ⟨y, (aux_sym_1033 D).2.2 _ y A⟩
    have x1 : D.aux_decl_364 x ≤ D.aux_decl_364 y := sInf_le (((aux_sym_9088 D _ y).1 A).1 x hx).2
    rw [← e] at hx
    obtain ⟨U', h_step_47765, a1, a2, a3, aux_sym_6438⟩ := aux_sym_1771 D (auxDef_13783 C) σ y y' u U (c1 D C) m aux_sym_1530
    obtain ⟨x', hx', v, mv, aux_sym_6135⟩ := aux_sym_6438 x hx
    obtain ⟨v', w, h_step_56152, -⟩ := (m0 D (auxDef_13783 C) σ x x' v mv).1
    obtain ⟨aux_sym_8320, aux_sym_8407⟩ := aux_sym_9575 D C σ x x' v mv cm
    have aux_sym_6691 := (aux_sym_9575 D C _ x' x v' h_step_56152 aux_sym_8320).2
    have aux_sym_5404 : AuxNs339 v U U' := aux_lem_32785 a1 fun N hN => (aux_sym_6135 N hN).imp fun γ h => ⟨(c2 D U' y' γ h.1 h_step_47765 h.2.1).1.le, h.2.2⟩
    have up : ∀ {U y x}, D.aux_sym_5787 U y → x ∈ D.aux_sym_179 U y → y ∈ D.aux_sym_179 (U ⊔ D.aux_decl_364 x) x := fun n h =>
      ⟨n.1, aux_sym_2070.2 le_sup_left (sub_mem_comm_iff.1 h.2)⟩
    have e1 : D.aux_decl_364 y = U ⊔ D.aux_decl_364 x := le_antisymm (sInf_le (((aux_sym_9088 D _ x).1 ((aux_sym_9088 D U x).2 ((aux_sym_5791 D U y aux_sym_1530.1).1 x hx).1).1).1 y
      (up aux_sym_1530.1 hx)).2) (sup_le le x1)
    obtain ⟨n', d1⟩ := (aux_sym_5791 D U' y' h_step_47765.1).1 x' hx'
    obtain ⟨V, d2⟩ := (aux_sym_9088 D U' x').2 n'
    have V' := ((aux_sym_9088 D _ x').1 V).1 y' (up h_step_47765.1 hx')
    have l' : D.aux_decl_364 y' ≤ U' ⊔ D.aux_decl_364 x' := sInf_le V'.2
    have r := (k D v' v (aux_lem_33123 w) _ _ ((k D v' v (aux_lem_33123 w) _ _ ((k D v v' w _ _ aux_sym_5404).2.2.2.2 a2.le).1).2.1 _ _ aux_sym_6691).2).1
    have aux_sym_9087 := ((k D v v' w _ _ aux_sym_5404).2.1 _ _ aux_sym_8407).2
    rw [← e1] at r aux_sym_9087
    refine ⟨(Submodule.finrank_mono l').trans r, ?_, fun h => ?_⟩
    · have d3 := ((aux_sym_9088 D _ y').1 V').2.1
      have aux_sym_5663 := ((aux_sym_5791 D _ x' (aux_lem_4423 V)).1 y' (up h_step_47765.1 hx')).2
      have aux_sym_6133 := ((aux_sym_1033 D).2.1 x' hx'.1).1 aux_sym_8320
      have aux_sym_7310 : D.aux_sym_5355 U y ≤ D.sd y := ((aux_sym_5791 D U y aux_sym_1530.1).2.1 _ (aux_lem_4423 A) e.le).1
      omega
    · have e2 := Submodule.eq_of_le_of_finrank_le l' (r.trans h)
      rw [← e2] at aux_sym_9087
      refine aux_lem_32785 aux_sym_9087 fun N hN => ?_
      obtain ⟨γ, g1, g2, aux_sym_8244⟩ := aux_sym_6135 N hN
      obtain ⟨z, hz, aux_sym_10718⟩ := g2.ge (aux_sym_122.aux_mem_lem_1481 V'.1)
      have aux_sym_1654 := (aux_lem_25332 D D _ _ y' ((aux_lem_8125 D 3).2 _ (((aux_lem_8125 D 3).1 _).1 (inv_mem g1)).1) h_step_47765.1).2.2.2.1
      rw [aux_sym_122.aux_eq_lem_9447, show aux_sym_47 γ⁻¹ y' = z by rw [← aux_sym_10718, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]] at aux_sym_1654
      refine ⟨γ⁻¹, aux_sym_1654.ge.trans (sInf_le ⟨(aux_lem_32166 V'.1).2.1, ?_⟩), fun i j => ?_⟩
      · exact sub_add_cancel z y' ▸ add_mem (aux_sym_2070.2 (le_sup_left.trans e2.ge) hz.2) (aux_lem_32166 V'.1).2.2
      · have := aux_lem_7282 γ⁻¹.1 aux_sym_8244 i j
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact dvd_sub_comm.1 this
  intro σ y y' u m
  obtain ⟨u', -, m', -⟩ := (m0 D (auxDef_13783 C) σ y y' u m).1
  obtain ⟨-, a2, a3⟩ := key σ y y' u m
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := key _ y' y u' m'
  exact ⟨a2.antisymm aux_sym_6691, a3 aux_sym_8407, fun U t => aux_sym_1771 D (auxDef_13783 C) σ y y' u U (c1 D C) m t⟩

theorem iff_of_complex_lem_70 {x : ℂ} : x ∈ aux_sym_9078.F.aux_sym_4014 ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
theorem aux_lem_20754 {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem aux_sym_1647 {x : ℂ} (h : IsAlgebraic aux_sym_9078.F.aux_sym_4014 x) : x ∈ aux_sym_9078.F.aux_sym_4014 := iff_of_complex_lem_70.2 (aux_lem_20754 h)
theorem aux_lem_22399 : Countable aux_sym_9078.F.aux_sym_4014 := ((Algebraic.countable ℚ ℂ).mono fun _ => iff_of_complex_lem_70.1).to_subtype

theorem aux_lem_19881 : auxDef_14132 := by
  intro aux_sym_1524 aux_sym_3657 lv aux_sym_9088 aux_sym_6849 aux_sym_1033 fd t0 ho re al aux_sym_4629 S D
  replace aux_sym_4629 := aux_sym_4629 S D
  generalize S.C D = C at aux_sym_4629 ⊢
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  replace t0 := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_step_29963 : ∀ U y, aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact aux_sym_122.aux_sym_7798 (((lv D 3).1 γ).1 a).1 b.1
  have aux_sym_7594 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → ∀ p ∈ D.X, ∃ p', aux_sym_9078.F.AuxNs39 D.X (C.θ 3) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 p hp
      exact ⟨p', (C.ex 3 σ three_pos dvd_rfl h).2 p p' u m c, (aux_sym_4629 σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, aux_lem_29828⟩, Set.Subset.antisymm
    (fun x h => aux_sym_122.subset_of_subgroup_lem_4 _ _ ⟨h, aux_lem_29828⟩) (h_step_29963 _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (aux_sym_7594 σ h p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D 3 _ _ _ three_pos dvd_rfl B U y (aux_lem_4423 a)).1, (aux_sym_3657 _ _ D.X (C.θ 3)).2 aux_sym_9078.F.aux_sym_4014 _ {x ∈ D.aux_sym_179 U y | D.aux_sym_3590 x}
      (fun x h => aux_sym_122.subset_of_subgroup_lem_4 _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => aux_sym_1647 ((aux_sym_1524 _ aux_lem_22399).2.1 _
        (((aux_sym_1033 D).1.image fun z => C.θ 3 z j / C.θ 3 z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := aux_sym_7594 σ (s _ (iff_of_complex_lem_70.2 hζ)) x h.1.1
      exact ⟨x', ((aux_sym_1033 D).2.1 x' c.2.1).2 (e.trans (((aux_sym_1033 D).2.1 x h.1.1).1 h.2)),
        (aux_lem_26092 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.aux_sym_179 U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.aux_sym_5811 i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.aux_sym_179 U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => aux_sym_122.aux_eq_lem_15017 h.2 ▸ (aux_sym_1033 D).2.2 U x (((aux_sym_9088 D U y).1 a).1 x h)
      intro p hp
      have hX := h_step_29963 U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (aux_sym_8411.aux_lem_14402 (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D 3).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := aux_sym_122.aux_sym_79 lv aux_sym_6849 u (aux_lem_4423 a)
    refine ⟨_, Set.mem_biUnion hP ⟨aux_sym_122.aux_lem_17073 u d, _, r, n⟩, ?_⟩
    rw [aux_sym_122.aux_eq_lem_15017 (x := aux_sym_47 γ y) (y := 0) (by rw [sub_zero]; exact aux_sym_122.aux_mem_lem_127 a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (aux_sym_122.aux_sym_10662 _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel_right]⟩

end aux_sym_6671.aux_sym_2902.aux_sym_6501
