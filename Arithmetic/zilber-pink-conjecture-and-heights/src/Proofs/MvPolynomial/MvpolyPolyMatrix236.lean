import Proofs.IntermediateField.IntermediateFieldMvpolyPoly147

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int AuxNs292 auxDef_194 aux_sym_8415 auxDef_2239 AuxStruct50 AuxNs79 aux_sym_2804 AuxNs5263 aux_sym_995 aux_sym_4831 aux_sym_10481 aux_sym_3402 aux_sym_816 aux_sym_1372 matrixDef_334)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval IsHomogeneous)
open aux_sym_9078.aux_sym_3096
variable {D : AuxStruct54} {w k c δ Y : ℕ} {s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ} {f g : aux_sym_3583 D.n ℝ → ℂ} {Γ : Subgroup (aux_sym_5527 D.n)}
abbrev aux_sym_1633 (D : AuxStruct54) := MvPolynomial (Fin (aux_decl_190 D + 1)) ℂ

theorem finset_card_le_of_subgroup_lem {G : Type} [Group G] {Γ Λ : Subgroup G} (h : 0 < Γ.relIndex Λ) :
    ∃ Δ : Finset G, Δ.card ≤ Γ.relIndex Λ ∧ (∀ δ ∈ Δ, δ ∈ Λ) ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  classical
  have := Subgroup.index_ne_zero_iff_finite.1 h.ne'
  haveI := Fintype.ofFinite (Λ ⧸ Γ.subgroupOf Λ)
  refine ⟨Finset.univ.image fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm,
    Finset.forall_mem_image.2 fun q _ => (q.out⁻¹).2, fun γ a =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩⁻¹)), ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm
theorem aux_lem_12812 {k' : ℕ} (a : aux_sym_4509 D Γ 1 k f) (b : aux_sym_4509 D Γ 1 k' g) : aux_sym_4509 D Γ 1 (k + k') fun x => f x * g x :=
  aux_iff_lem_1079.2 ⟨(aux_sym_10006 D).mul_mem (aux_iff_lem_1079.1 a).1 (aux_iff_lem_1079.1 b).1, fun γ i y m => by
    simp only [(aux_iff_lem_1079.1 a).2 γ i y m, (aux_iff_lem_1079.1 b).2 γ i y m]; ring⟩
theorem aux_lem_21709 (a : aux_sym_4509 D Γ 1 k f) (n : ℕ) : aux_sym_4509 D Γ 1 (n * k) fun x => f x ^ n :=
  aux_iff_lem_1079.2 ⟨(aux_sym_10006 D).pow_mem (aux_iff_lem_1079.1 a).1 n, fun γ i y m => by simp only [(aux_iff_lem_1079.1 a).2 γ i y m]; ring⟩
theorem sum_lem_197 {ι : Type} [Fintype ι] {F : ι → aux_sym_3583 D.n ℝ → ℂ} (a : ∀ i, aux_sym_4509 D Γ 1 k (F i)) (u : ι → ℂ) :
    aux_sym_4509 D Γ 1 k fun x => ∑ i, u i * F i x :=
  aux_iff_lem_1079.2 ⟨aux_sym_5526 _ fun i => (aux_sym_10006 D).smul_mem (aux_iff_lem_1079.1 (a i)).1 _, fun γ i y m => by
    simp only [fun j => (aux_iff_lem_1079.1 (a j)).2 γ i y m, Finset.mul_sum, mul_left_comm]⟩
theorem aux_lem_14809 (l : Γ ≤ D.aux_sym_5807 3) (h : D.AuxStruct153 3 k f) : aux_sym_4509 D Γ 1 k f := aux_iff_lem_1079.2 ⟨h.1, fun γ i => h.2 γ (l i)⟩
theorem aux_eq_lem_411 (cn : auxDef_10560) (l : Γ ≤ D.aux_sym_5807 3) (a : aux_sym_4509 D Γ 1 k f) {γ β : aux_sym_5527 D.n} (i : β ∈ D.aux_sym_5807 3) (q : γ * β⁻¹ ∈ Γ) {x} (m : x ∈ D.X) :
    aux_sym_10665.aux_sym_120 D γ k f x = aux_sym_10665.aux_sym_120 D β k f x := by
  have m' := aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 i) m
  rw [← inv_mul_cancel_right γ β, ← aux_sym_2962.K.aux_eq_lem_1253 cn _ i m, aux_sym_10665.aux_sym_120, aux_sym_10665.aux_sym_120, aux_sym_10665.aux_sym_120, (aux_iff_lem_1079.1 a).2 _ q _ m',
    mul_div_cancel_left₀ _ (pow_ne_zero _ (aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 (l q)) m').1)]

theorem poly_complex_ne_zero_of_lin_indep_lem (fs : ∀ i, D.AuxStruct153 3 w (s · i)) {C : ℕ} (d0 : ∀ k j (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), (∀ i, D.AuxStruct153 3 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ C * (k + 1) ^ (2 * aux_decl_190 D + 1))
    (hδ : δ = C * (w * (c + aux_decl_190 D) + 1) ^ (2 * aux_decl_190 D + 1)) (h : D.AuxStruct153 3 (w * c) f) : ∃ P : Polynomial (aux_sym_1633 D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0 := by
  let t : Fin (δ + 1) × (Fin (aux_decl_190 D) → Fin (δ + 1)) → Fin (aux_decl_190 D + 1) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((c + aux_decl_190 D) * δ - (∑ i, (α.2 i : ℕ) + c * α.1)) fun i => α.2 i)
  have aux_sym_7758 : ∀ α, (t α).degree + c * α.1 = (c + aux_decl_190 D) * δ := fun α => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
    exact Nat.sub_add_cancel ((add_le_add ((Finset.sum_le_card_nsmul _ _ δ fun i _ => Nat.lt_succ_iff.1 (α.2 i).2))
      (Nat.mul_le_mul_left c (Nat.lt_succ_iff.1 α.1.2))).trans_eq (by simp; ring))
  have hm := fun α (a : ℂ) => MvPolynomial.isHomogeneous_monomial (d := t α) a rfl
  obtain ⟨a, ha, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent ℂ fun α (x : D.X) =>
      eval (s x) (MvPolynomial.monomial (t α) 1) * f x ^ (α.1 : ℕ) => by
    have := d0 (w * ((c + aux_decl_190 D) * δ)) _ (fun i x => eval (s x) (MvPolynomial.monomial (t ((Fintype.equivFin _).symm i)) 1) *
      f x ^ (((Fintype.equivFin _).symm i).1 : ℕ)) (fun i => by
        rw [← aux_sym_7758 ((Fintype.equivFin _).symm i), mul_add, ← mul_assoc, mul_comm (w * c)]
        exact aux_lem_6664 (aux_lem_1535 fs (hm _ 1)) (aux_lem_8273 h _)) (li.comp _ (Fintype.equivFin _).symm.injective)
    have a : w * ((c + aux_decl_190 D) * δ) + 1 ≤ (w * (c + aux_decl_190 D) + 1) * (δ + 1) := by nlinarith [Nat.zero_le (w * (c + aux_decl_190 D))]
    have b := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a _))
    rw [mul_pow, ← mul_assoc, ← hδ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show ((δ + 1) * (δ + 1) ^ aux_decl_190 D) ^ 2 = (δ + 1) * (δ + 1) ^ (2 * aux_decl_190 D + 1) by generalize δ + 1 = u; ring] at b
    exact absurd (Nat.le_of_mul_le_mul_right b (by positivity)) (by omega)
  refine ⟨∑ α, Polynomial.monomial α.1 (MvPolynomial.monomial (t α) (a α)), fun z => h0 ?_, Polynomial.natDegree_sum_le_of_forall_le _ _
    fun α _ => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 α.1.2), fun x m u => ?_⟩
  · have := congrArg (fun P => (P.coeff α₀.1).coeff (t α₀)) z
    simp only [Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single α₀ (fun α _ n => ?_) (by simp)] at this
    · simpa using this
    rw [Polynomial.coeff_monomial]
    split_ifs with q
    · exact (MvPolynomial.coeff_monomial _ _ _).trans (if_neg fun r => n (Prod.ext (Fin.ext q) (funext fun i =>
        Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective r) i.succ))))
    · rfl
  · have := congrFun ha ⟨x, m⟩
    rw [Finset.sum_apply] at this
    rw [Polynomial.eval₂_finset_sum, ← mul_zero (u ^ ((c + aux_decl_190 D) * δ)), ← show _ = (0 : ℂ) from this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.eval₂_monomial, aux_sym_4804.aux_lem_5346 (hm α _), ← aux_sym_7758 α, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial]
    ring

section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (aux_sym_1633 D) B] [IsScalarTower ℂ (aux_sym_1633 D) B] [Algebra.IsIntegral (aux_sym_1633 D) B]
  [FaithfulSMul (aux_sym_1633 D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (aux_sym_1633 D) B Q) = eval (t ^ w • s x) Q) (aux_sym_6643 : 0 < w)
  (aux_sym_7858 : ∀ k f, aux_sym_4509 D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : AuxNs5727 D Γ Y)
include e2 in
theorem aeval_eq_lem_122 {b : B} (h : ∀ x t, ev x t b = t ^ (w * k) * f x) (P : Polynomial (aux_sym_1633 D)) (x : D.X) (t : ℂ) :
    ev x t (Polynomial.aeval b P) = P.eval₂ (eval (t ^ w • s x)) ((t ^ w) ^ k * f x) :=
  (Polynomial.hom_eval₂ P _ (ev x t).toRingHom _).trans (congrArg₂ P.eval₂ (RingHom.ext fun Q => e2 Q x t) (pow_mul t w k ▸ h x t))
include e1 e2 aux_sym_6643 aux_sym_7858 l
theorem aux_sym_347 (aux_sym_641 : ∀ y ∈ D.X, ∃ f, D.AuxStruct153 3 (w * c) f ∧ f y = 1 ∧ ∀ x ∈ D.X, aux_sym_9078.aux_sym_5591 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.aux_sym_5807 3, x = aux_sym_47 γ y)
    (re : ∀ f, D.AuxStruct153 3 (w * c) f → ∃ P : Polynomial (aux_sym_1633 D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0) (v : Fin (aux_decl_190 D + 1) → ℂ) (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ)
    (h : ∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧ ∀ b ∈ T, ∀ γ ∈ D.aux_sym_5807 3, (x b).1 = aux_sym_47 γ (x a) → b = a) : T.card ≤ δ := by
  classical
  choose F f1 f2 aux_sym_2616 using fun a : T => aux_sym_641 _ (x a).2
  have o := aux_iff_lem_1079.1 (sum_lem_197 (fun a => aux_lem_14809 le_rfl (f1 a)) fun a => a / u a ^ c)
  obtain ⟨b, hb⟩ := aux_sym_7858 _ _ (aux_lem_14809 l.1 o)
  obtain ⟨P, p0, p1, p2⟩ := re _ o
  have i := Algebra.IsIntegral.isIntegral (R := (aux_sym_1633 D)) b
  refine (Finset.card_le_card (t := ((minpoly (aux_sym_1633 D) b).map (eval v)).roots.toFinset) fun a m => Multiset.mem_toFinset.2
    ((Polynomial.mem_roots ((minpoly.monic i).map _).ne_zero).2 ?_)).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_le_of_dvd
        (minpoly.isIntegrallyClosed_dvd i (e1 _ _ fun y t =>
          (aeval_eq_lem_122 (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb P y t).trans ((p2 _ y.2 _).trans (map_zero _).symm))) p0).trans p1))))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (u a) aux_sym_6643
  have := aeval_eq_lem_122 (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb (minpoly (aux_sym_1633 D) b) (x a) t
  rw [minpoly.aeval, map_zero, ht, ← (h a m).2.1, Finset.sum_eq_single ⟨a, m⟩ (fun a' _ n => mul_eq_zero_of_right _
    ((aux_sym_2616 a' _ (x a).2 ⟨(u a')⁻¹ * u a, mul_ne_zero (inv_ne_zero (h _ a'.2).1) (h a m).1, by
      rw [mul_smul, ← (h a m).2.1, (h _ a'.2).2.1, inv_smul_smul₀ (h _ a'.2).1]⟩).resolve_right fun ⟨γ, i, q⟩ =>
        n (Subtype.ext ((h _ a'.2).2.2 a m γ i q).symm))) (by simp), f2 ⟨a, m⟩, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ (h a m).1)] at this
  exact (Polynomial.eval_map _ _).trans this.symm
theorem poly_le_of_complex_finset_lem (lv : F.aux_sym_3085) (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10261 : auxDef_369) (aux_sym_4960 : aux_sym_7103.auxDef_3028) (fs : ∀ i, D.AuxStruct153 3 w (s · i))
    (fb : ∀ v (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ), (∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧
      ∀ b ∈ T, ∀ γ ∈ D.aux_sym_5807 3, (x b).1 = aux_sym_47 γ (x a) → b = a) → T.card ≤ δ) (a : aux_sym_4509 D Γ 1 (w * k) f) {b : B}
    (hb : ∀ x t, ev x t b = t ^ (w * k) * f x) : (minpoly (aux_sym_1633 D) b).natDegree ≤ Y * δ := by
  classical
  obtain ⟨r, θ, 𝒯, bs⟩ := aux_sym_10261 D 3 three_pos dvd_rfl
  obtain ⟨k₀, wt⟩ : ∃ k, AuxStruct23.aux_sym_7418 D 3 θ k := bs.full
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  choose Θ hΘ using fun i => aux_sym_7858 _ _ (aux_lem_14809 l.1 (of_complex_lem_817 wt i))
  have h_step_49177 : ∀ Q x t, ev x t (aeval Θ Q) = eval (t ^ (k₀ + 1) • θ x) Q := fun Q x t =>
    (aeval_eq_of_mvpoly_lem_45 (ev x t) _ Q).trans (congrArg (eval · Q) (funext fun i => hΘ _ _ _))
  obtain ⟨Δ, d1, d2, d3⟩ := finset_card_le_of_subgroup_lem l.2.1
  have a' : aux_sym_4509 D Γ 1 ((k₀ + 1) * (w * k)) fun x => f x * s x 0 ^ (k₀ * k) := by
    rw [show (k₀ + 1) * (w * k) = w * k + k₀ * k * w by ring]; exact aux_lem_12812 a (aux_lem_21709 (aux_lem_14809 l.1 (fs 0)) _)
  obtain ⟨p, -, -, p1, p2⟩ := aux_sym_4960 D 3 _ (w * k) _ θ (Δ.image fun β => D.X.restrict (aux_sym_10665.aux_sym_120 D β ((k₀ + 1) * (w * k))
    fun x => f x * s x 0 ^ (k₀ * k))) wt (Finset.forall_mem_image.2 fun β q => ⟨_, ((aux_lem_1976 cn aux_sym_1771 lv D).2.2 β _ _
      (aux_sym_298.aux_sym_9507.aux_lem_7335 (d2 β q))).1 (aux_iff_lem_1079.1 a').1, rfl, fun γ i => let ⟨β', q', r⟩ := d3 _ (mul_mem (d2 β q) i)
        Finset.mem_image.2 ⟨β', q', funext fun x => ((aux_sym_2962.K.aux_eq_lem_1253 cn β i x.2).trans (aux_eq_lem_411 cn l.1 a' (d2 _ q') r x.2)).symm⟩⟩)
  replace p1 := aux_sym_5205 (P := p) fun m => mul_comm (w * k) _ ▸ p1 m
  have aux_sym_838 : p.eval₂ (aeval Θ).toRingHom (b * algebraMap (aux_sym_1633 D) B (.X 0) ^ (k₀ * k)) = 0 := e1 _ _ fun x t => by
    obtain ⟨β, q, r⟩ := d3 1 (one_mem _)
    refine (Polynomial.hom_eval₂ p _ (ev x t).toRingHom _).trans (Eq.trans (congrArg₂ p.eval₂ (RingHom.ext fun Q => h_step_49177 Q x t)
      ((map_mul (ev x t) _ _).trans ?_)) ((p1 (t ^ (k₀ + 1)) (f x * s x 0 ^ (k₀ * k)) _).trans ((mul_eq_zero_of_right _ ((p2 x _).trans
        (Finset.prod_eq_zero (Finset.mem_image_of_mem _ q) (sub_eq_zero.2 (Eq.trans ?_ (aux_eq_lem_411 cn l.1 a' (d2 β q) r x.2)))))).trans
          (map_zero _).symm)))
    · rw [map_pow, hb, e2, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
    · rw [aux_sym_10665.aux_sym_120, aux_sym_324, show aux_sym_364 D 1 = 1 from aux_eq_lem_9070, aux_eq_lem_13875 cn x.2, one_pow, div_one]
  choose Q aux_sym_1323 aux_sym_1492 using fun i => (wt.2 w fun x => s x 0 ^ k₀ * s x i).1 (by rw [add_one_mul]; exact aux_lem_6664 (aux_lem_8273 (fs 0) _) (fs i))
  have aux_sym_4257 : ∀ i, algebraMap (aux_sym_1633 D) B (.X 0 ^ k₀ * .X i) = aeval Θ (Q i) := fun i => e1 _ _ fun x t => by
    rw [e2, h_step_49177, aux_sym_4804.aux_lem_5346 (aux_sym_1323 i), ← aux_sym_1492 i x x.2]; simp; ring
  obtain ⟨T, hT, t0⟩ := bs.model.aux_sym_4076 _ aux_sym_4150
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (bs.model.ne _ aux_sym_4150)
  obtain ⟨v, S, s1, s2⟩ := aux_lem_12873 (e := aux_decl_190 D) b (h := algebraMap (aux_sym_1633 D) B (.X 0) * aeval Θ (.X i₀ * ∏ i ∈ T, .X i)) (mul_ne_zero
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (MvPolynomial.X_ne_zero 0)) fun z => mul_ne_zero i0 t0 (by
      have := h_step_49177 (.X i₀ * ∏ i ∈ T, .X i) ⟨_, aux_sym_4150⟩ 1
      rw [z, map_zero] at this
      simpa using this.symm))
  have key : ∀ a ∈ S, ∃ (x : D.X) (u : ℂ), v 0 ≠ 0 ∧ v = u • s x ∧ ∃ γ ∈ D.aux_sym_5807 3, a = u ^ k * aux_sym_10665.aux_sym_120 D γ (w * k) f x := fun a m => by
    obtain ⟨ψ, n, rfl, c⟩ := s2 a m
    simp only [map_mul, map_prod, MvPolynomial.aeval_X, c, MvPolynomial.eval_X, mul_ne_zero_iff] at n
    obtain ⟨x, m, μ, -, e⟩ := bs.model.image (fun i => ψ (Θ i)) (fun z => n.2.1 (congrFun z i₀)) ⟨T, hT, n.2.2⟩ fun j P q z =>
      (aeval_eq_of_mvpoly_lem_45 ψ Θ P).symm.trans (by
        rw [e1 (aeval Θ P) 0 fun x t => by rw [h_step_49177, aux_sym_4804.aux_lem_5346 q, z x x.2, mul_zero, map_zero], map_zero])
    have h_step_11656 : ∀ P, ψ (aeval Θ P) = eval (μ • θ x) P := fun P => (aeval_eq_of_mvpoly_lem_45 ψ Θ P).trans (congrArg (eval · P) e)
    have n0 := n.1
    have aux_sym_1143 : ∀ i, v 0 ^ k₀ * v i = μ ^ w * (s x 0 ^ k₀ * s x i) := fun i => by
      have := congrArg ψ (aux_sym_4257 i)
      rw [c, h_step_11656, aux_sym_4804.aux_lem_5346 (aux_sym_1323 i), ← aux_sym_1492 i x m] at this
      simpa using this
    have aux_sym_3731 : μ ^ w ≠ 0 := left_ne_zero_of_mul ((aux_sym_1143 0).symm.trans_ne (mul_ne_zero (pow_ne_zero _ n0) n0))
    have := (Polynomial.hom_eval₂ p _ ψ.toRingHom _).symm.trans ((congrArg ψ aux_sym_838).trans (map_zero ψ))
    rw [show ψ.toRingHom.comp (aeval Θ).toRingHom = eval (μ • θ x) from RingHom.ext h_step_11656, show ψ.toRingHom _ =
      μ ^ (w * k) * (ψ b * v 0 ^ (k₀ * k) / μ ^ (w * k)) from (map_mul ψ _ _).trans (by
        rw [map_pow, c, MvPolynomial.eval_X, mul_div_cancel₀ _ (pow_mul μ w k ▸ pow_ne_zero _ aux_sym_3731)]), p1, p2 ⟨x, m⟩,
      mul_comm p.natDegree, mul_assoc, pow_mul, mul_eq_zero_iff_left (pow_ne_zero _ aux_sym_3731), Finset.prod_eq_zero_iff] at this
    obtain ⟨_, q', z⟩ := this
    obtain ⟨β, q, rfl⟩ := Finset.mem_image.1 q'
    have j := (aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 (d2 β q)) m).1
    refine ⟨⟨x, m⟩, μ ^ w * s x 0 ^ k₀ / v 0 ^ k₀, n0, funext fun i => ?_, β, d2 β q, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← aux_sym_1143, mul_div_cancel_left₀ _ (pow_ne_zero _ n0)]
    · replace z : _ = f (aux_sym_47 β x) * s (aux_sym_47 β x) 0 ^ (k₀ * k) / D.aux_sym_9256 (aux_sym_364 D β) x ^ ((k₀ + 1) * (w * k)) := sub_eq_zero.1 z
      rw [show s (aux_sym_47 β x) 0 = D.aux_sym_9256 (aux_sym_364 D β) x ^ w * s x 0 from (fs 0).2 β (d2 β q) x m,
        pow_mul μ, div_eq_iff (pow_ne_zero _ aux_sym_3731), ← eq_div_iff (pow_ne_zero _ n0)] at z
      change _ = _ * (f (aux_sym_47 β x) / D.aux_sym_9256 (aux_sym_364 D β) x ^ (w * k))
      rw [z, div_pow]
      field_simp
      ring
  haveI : Nonempty D.X := ⟨⟨_, aux_sym_4150⟩⟩
  choose! x u v0 aux_sym_6589 γ g1 g2 using key
  have aux_sym_4208 : ∀ y y', aux_sym_1032 (D.aux_sym_5807 3) {y'} = aux_sym_1032 (D.aux_sym_5807 3) {y} → ∃ γ ∈ D.aux_sym_5807 3, y' = aux_sym_47 γ y := fun y y' q =>
    let ⟨γ, i, _, r, q⟩ := q.le (aux_sym_122.subset_of_subgroup_lem_4 _ _ rfl); ⟨γ, i, r ▸ q⟩
  obtain ⟨T', t1, t2, aux_sym_9222⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun a => aux_sym_1032 (D.aux_sym_5807 3) {(x a).1}) (S : Set ℂ)
    (S.image fun a => aux_sym_1032 (D.aux_sym_5807 3) {(x a).1}) (by simp [Set.SurjOn])
  rw [← s1]
  refine (Finset.card_le_mul_card_image (f := fun a => aux_sym_1032 (D.aux_sym_5807 3) {(x a).1}) S Y (Finset.forall_mem_image.2 fun a₀ m₀ =>
    (Finset.card_le_card (t := Δ.image fun β => u a₀ ^ k * aux_sym_10665.aux_sym_120 D β (w * k) f (x a₀)) fun a₁ q => ?_).trans
      (Finset.card_image_le.trans (d1.trans l.2.2)))).trans (Nat.mul_le_mul_left _ (aux_sym_9222 ▸ Finset.card_image_le.trans
        (fb v T' x u fun a m => ⟨fun z => v0 a (t1 m) (by rw [aux_sym_6589 a (t1 m), z, zero_smul]; rfl), aux_sym_6589 a (t1 m), fun b m' β i q =>
          t2 m' m (Set.ext fun y => ⟨?_, ?_⟩)⟩)))
  · obtain ⟨m₁, q⟩ := Finset.mem_filter.1 q
    obtain ⟨β, i, e⟩ := aux_sym_4208 _ _ q
    obtain ⟨β', q', r⟩ := d3 _ (mul_mem (g1 a₁ m₁) i)
    have j := (aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 i) (x a₀).2).1
    have h1 : v 0 = u a₀ * s (x a₀) 0 := congrFun (aux_sym_6589 a₀ m₀) 0
    have h2 : v 0 = u a₁ * s (x a₁) 0 := congrFun (aux_sym_6589 a₁ m₁) 0
    rw [e, show s (aux_sym_47 β (x a₀)) 0 = D.aux_sym_9256 (aux_sym_364 D β) (x a₀) ^ w * s (x a₀) 0 from (fs 0).2 β i _ (x a₀).2, ← mul_assoc] at h2
    refine Finset.mem_image.2 ⟨β', q', Eq.trans ?_ (g2 a₁ m₁).symm⟩
    rw [← aux_eq_lem_411 cn l.1 a (d2 _ q') r (x a₀).2, ← aux_sym_2962.K.aux_eq_lem_1253 cn _ i (x a₀).2, aux_sym_10665.aux_sym_120, ← e,
      mul_right_cancel₀ (right_ne_zero_of_mul (h1.symm.trans_ne (v0 a₀ m₀))) (h1.symm.trans h2)]
    field_simp
    ring
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' i, _, rfl, by rw [q, aux_sym_10662]⟩
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' (inv_mem i), _, rfl, by rw [q, ← aux_sym_10662, inv_mul_cancel_right]⟩
end

theorem dim (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_4960 : aux_sym_7103.auxDef_3028) (aux_sym_10261 : auxDef_369) (bp : auxDef_6114) (fs : aux_sym_6529.matrixComplexNormDef_4) (aux_sym_641 : auxDef_1437)
    (d0 : linIndepComplexDef_10) (h0 : E.auxDef_6) : auxDef_10271 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := aux_sym_641 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : aux_sym_5800 fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := by pb
  refine ⟨e, fun D ι X Γ Y k j f aux_sym_2891 hn aux_sym_10091 l a li => ?_⟩
  obtain ⟨w, r, aux_sym_6643, aux_sym_3055, z, f₁, b₁⟩ := H₁ D X hn aux_sym_2891 aux_sym_10091.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, aux_sym_7098, aux_sym_9858⟩ := complex_lt_of_norm_lem lv fs three_pos dvd_rfl aux_sym_6643 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, aux_sym_7858⟩ := alg_hom_complex_eq_lem_10 aux_sym_10256 aux_sym_6643 (fun i => (s1 i).1) s2
  replace aux_sym_7858 := fun k f (q : aux_sym_4509 D Γ 1 k f) => aux_sym_7858 k f (aux_iff_lem_1079.1 q).1 (aux_sym_7098 Γ Y k _ l (aux_lem_21709 q w))
  have dg := fun f => @poly_le_of_complex_finset_lem D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 aux_sym_6643 aux_sym_7858 l lv cn aux_sym_1771 aux_sym_10261 aux_sym_4960 s1 (aux_sym_347 e1 e2 aux_sym_6643 aux_sym_7858 l (c := c₂) (fun y m =>
    (H₂ D X hn aux_sym_2891 aux_sym_10091.2.2.2.2.1 3 w s three_pos dvd_rfl aux_sym_6643 s1 (fun k f => aux_sym_9858 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((aux_sym_10006 D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => poly_complex_ne_zero_of_lin_indep_lem s1 (fun k j f => H₃ D ι X k j f aux_sym_2891 hn aux_sym_10091) rfl)
  have en : aux_decl_190 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | aux_sym_3336
  · exact Nat.zero_le _
  have a' : ∀ i, aux_sym_4509 D Γ 1 (w * k) fun x => f i x * f ⟨0, aux_sym_3336⟩ x ^ (w - 1) := fun i => by
    rw [aux_sym_8598 aux_sym_6643]; exact aux_lem_12812 (a i) (aux_lem_21709 (a _) _)
  choose b hb using fun i => aux_sym_7858 _ _ (a' i)
  have aux_sym_8738 : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, aux_sym_3336⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (aux_sym_8621 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((aux_sym_4779 aux_sym_10256 _ (aux_iff_lem_1079.1 (sum_lem_197 a u)).1 _ (aux_iff_lem_1079.1 (aux_lem_21709 (a ⟨0, aux_sym_3336⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (aux_sym_8738 u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, aux_sym_3336⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (sum_lem_197 a' u) (aux_sym_8738 u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (aux_sym_3055.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, aux_sym_838⟩ := aux_sym_7098 Γ Y k _ l (sum_lem_197 a' u)
  have := e1 _ 0 fun x t => (aeval_eq_lem_122 (f := fun x => ∑ i, u i * (f i x * f ⟨0, aux_sym_3336⟩ x ^ (w - 1))) e2 (aux_sym_8738 u) P x t).trans
    ((aux_sym_5205 (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (aux_sym_838 x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩

end aux_sym_6671.aux_sym_10278.J
