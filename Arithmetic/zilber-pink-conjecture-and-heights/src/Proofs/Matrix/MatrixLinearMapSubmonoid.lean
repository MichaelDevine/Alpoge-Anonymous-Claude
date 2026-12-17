import Proofs.Measure.MeasurableMeasureIntegrable162
import Proofs.Measure.MeasurableMatrixRingHom
import Proofs.Matrix.MatrixLinearMapSubgroup2
import Proofs.Matrix.MatrixComplexTendsto4
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3200
open Matrix Complex Metric Filter Topology
open W (aux_sym_11009 aux_sym_2804 aux_sym_995 aux_sym_4831 aux_sym_7106 AuxStruct113 aux_sym_10481)
open aux_sym_10278 (aux_sym_8639 aux_decl_452 aux_sym_7793 aux_sym_10170 aux_sym_10769 aux_sym_8323 auxDef_144 AuxNs1720 AuxStruct76 auxDef_11313 aux_sym_10369 eventuallyNhdsSumDef)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (mem_of_complex_lem_2 aux_eq_lem_13875)
variable {D : AuxStruct54}

def AuxNs233 (gp : auxDef_144) (D : AuxStruct54) : Submonoid (aux_sym_5046 D.n ℝ) where
  carrier := aux_sym_11009 D
  mul_mem' ha hb := ((gp D).2.2.1 _ ha).2.2 _ hb
  one_mem' := by simpa [L.aux_eq_zero_lem_1359] using (gp D).2.1 0
theorem aux_sym_5026 {gp : auxDef_144} (g : AuxNs233 gp D) : aux_sym_4497 D g.1 := ((gp D).2.2.1 _ g.2).1
instance (gp : auxDef_144) : Group (AuxNs233 gp D) := { (inferInstance : Monoid (AuxNs233 gp D)) with
  inv g := ⟨g.1⁻¹, ((gp D).2.2.1 _ g.2).2.1⟩
  inv_mul_cancel g := Subtype.ext (nonsing_inv_mul _ (aux_sym_5026 g).1.1) }
instance (gp : auxDef_144) : MulAction (AuxNs233 gp D) D.X where
  smul g x := ⟨g.1 *ᵥ x.1, (aux_sym_5026 g).2 _ x.2⟩
  one_smul _ := Subtype.ext (one_mulVec _)
  mul_smul g h x := Subtype.ext (mulVec_mulVec x.1 g.1 h.1).symm
def aux_sym_3129 (D : AuxStruct54) : D.X := ⟨D.y₀, mem_connectedComponentIn D.mem⟩

theorem aux_lt_lem_649 (x : D.X) {v : aux_sym_3583 D.n ℝ} (h : v ≠ 0) : 0 < aux_sym_8639 D x v :=
  (connectedComponentIn_subset _ _ x.2).2.dotProduct_mulVec_pos h
theorem aux_le_lem_9246 (x : D.X) (v : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_8639 D x v := by
  by_cases h : v = 0
  · simp [h, aux_sym_8639]
  · exact (aux_lt_lem_649 x h).le
theorem aux_sym_187 (y a b : aux_sym_3583 D.n ℝ) : aux_sym_8639 D y (a + b) + aux_sym_8639 D y (a - b) = 2 * aux_sym_8639 D y a + 2 * aux_sym_8639 D y b := by
  simp only [aux_sym_8639, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  ring
theorem aux_sym_4077 {g : aux_sym_5046 D.n ℝ} (h : aux_sym_4497 D g) : aux_sym_10481 D D g :=
  ⟨(rank_of_isUnit g ((isUnit_iff_isUnit_det g).2 h.1.1)).trans (Fintype.card_fin _), rfl, h.1.2, h.2 _ (aux_sym_3129 D).2⟩
theorem aux_lem_12599 {x z : D.X} (h : D.co D.y₀ x = D.co D.y₀ z) : x = z := by
  obtain ⟨a, b, -⟩ := ((L.aux_lem_6194 D).1 D.y₀ (aux_sym_3129 D).2).2 _ x.2
  obtain ⟨-, c, -⟩ := ((L.aux_lem_6194 D).1 D.y₀ (aux_sym_3129 D).2).2 _ z.2
  obtain ⟨-, u, -, v⟩ := (L.aux_lem_11768 D).2.2 D.y₀ (aux_sym_3129 D).2
  rw [← h] at c
  exact Subtype.ext ((v (D.e2 (D.co D.y₀ x)) z ((L.aux_lem_11768 D).1 _ (u _ a)) ⟨c.1, c.2⟩).1 x ⟨b.1, b.2⟩)
theorem aux_decl_371 {gp : auxDef_144} (g : AuxNs233 gp D) {l t : aux_sym_5046 D.n ℝ} (h : l * g.1 = g.1 * t) (x : D.X) : (g • x).1 ∈ aux_sym_4831 D l ↔ x.1 ∈ aux_sym_4831 D t := by
  refine and_congr (iff_of_true (g • x).2 x.2) ?_
  change l *ᵥ g.1 *ᵥ x.1 = g.1 *ᵥ x.1 ↔ _
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (aux_sym_5026 g).1.1)).eq_iff

theorem aux_sym_7565 {c d : ℕ} {t : aux_sym_5046 D.n ℝ} {β χ} (h : AuxStruct76 c D t D.y₀ (d := d) β χ) {C : ℝ} (h1 : 1 ≤ C) (hc : c ≤ C) :
    ∃ ψ : (Fin d → ℂ) → D.X, ψ 0 = aux_sym_3129 D ∧ (∀ a ∈ ball 0 1, (ψ a).1 ∈ aux_sym_4831 D t ∧ D.co D.y₀ (ψ a) = β a ∧ ∀ b ∈ ball 0 1,
      ‖a - b‖ ≤ C * √(aux_decl_452 D (ψ a) (ψ b)) ∧ √(aux_decl_452 D (ψ a) (ψ b)) ≤ ‖a - b‖) ∧
      (∀ x : D.X, x.1 ∈ aux_sym_4831 D t → C * √(aux_decl_452 D D.y₀ x) < 1 → x ∈ ψ '' ball 0 1) ∧
      ∀ f, D.aux_sym_8435 f → DifferentiableOn ℂ (fun a => f (ψ a)) (ball 0 1) := by
  have : ∀ a, ∃ x : D.X, a ∈ ball 0 1 → x.1 = χ a := fun a => by
    by_cases ha : a ∈ ball 0 1
    exacts [⟨⟨_, (h.pt a ha).1.1⟩, fun _ => rfl⟩, ⟨aux_sym_3129 D, fun n => (ha n).elim⟩]
  choose ψ e using this
  have sq : ∀ x z : D.X, c * aux_decl_452 D x z ≤ (C * √(aux_decl_452 D x z)) ^ 2 := fun x z => by
    have : 0 ≤ aux_decl_452 D x z := aux_le_lem_9246 x _
    rw [mul_pow, Real.sq_sqrt this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) this
  refine ⟨ψ, Subtype.ext ((e 0 (mem_ball_self one_pos)).trans h.aux_sym_1139.1), fun a ha => ?_, fun x hx l => ?_,
    fun f ⟨φ, p, q⟩ => ?_⟩
  · obtain ⟨p1, p2, aux_sym_838⟩ := h.pt a ha
    rw [← e a ha] at p1 p2 aux_sym_838
    refine ⟨p1, p2, fun b hb => ?_⟩
    have aux_sym_2364 := aux_sym_838 b hb
    rw [← e b hb] at aux_sym_2364
    exact ⟨(abs_le_of_sq_le_sq' (aux_sym_2364.1.trans (sq _ _)) (by positivity)).2, Real.sqrt_le_iff.2 ⟨norm_nonneg _, aux_sym_2364.2⟩⟩
  · obtain ⟨a, ha, q⟩ := h.aux_sym_1139.2 x hx ((sq (aux_sym_3129 D) x).trans_lt (pow_lt_one₀ (by positivity) l two_ne_zero))
    exact ⟨a, ha, Subtype.ext ((e a ha).trans q)⟩
  · refine (p.comp β.differentiableOn fun a ha => ⟨_, (h.pt a ha).1.1, (h.pt a ha).2.1⟩).congr fun a ha => ?_
    rw [q _ (ψ a).2, e a ha, (h.pt a ha).2.1]; rfl

theorem aux_sym_251 (tr : aux_sym_10769) (aux_sym_3546 : aux_sym_8323) (gp : auxDef_144) (nu : AuxNs1720) (cl : auxDef_11313) {t : Fin 2 → aux_sym_5046 D.n ℝ} (h : aux_sym_10369 D t) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : aux_sym_5458 (AuxNs233 gp D) D.X e d) (μ : aux_sym_3583 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = aux_sym_3129 D ∧
      (∀ x z, S.q x z = √(aux_decl_452 D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ i j, |(u.1 - 1) i j| ≤ r) ∧ (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ aux_sym_4831 D (t i)) ∧
      (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.aux_sym_8435 f → S.aux_sym_4292 fun x => f x) ∧
      (auxDef_10560 → S.AuxNs165 (fun g x => aux_sym_10170 D g x) fun x => aux_decl_156 D x) ∧
      ∀ f, D.aux_sym_8435 f → DifferentiableOn ℂ (fun a => f (S.χ a)) (ball 0 1) := by
  obtain ⟨c, -, nu⟩ := nu D.n
  obtain ⟨c', -, cl⟩ := cl D.n
  replace nu := nu D le_rfl
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := (gp D).2.2.2.2 _ (aux_sym_3129 D).2
  have aux_sym_5955 : ∀ x, ∃ g : AuxNs233 gp D, g • aux_sym_3129 D = x := fun x =>
    let ⟨v, _, e, _⟩ := aux_sym_3657 _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
  have cm : Continuous fun g : aux_sym_5046 D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨C₃, h3⟩ := aux_sym_1413 (D.aux_sym_6532 D.y₀) ((aux_sym_5336 1).image cm)
  obtain ⟨C, C1, aux_sym_2246, aux_sym_6164, aux_sym_8862, aux_sym_11020⟩ : ∃ C : ℝ, 1 ≤ C ∧ c ≤ C ∧ c' ≤ C ∧ 2 * 2 ^ c ≤ C ∧ 2 ^ c * C₃ ≤ C :=
    ⟨max 1 (max c (max c' (max (2 * 2 ^ c) (2 ^ c * C₃)))), by simp⟩
  obtain ⟨e, -, -, β, χ₀, hχ⟩ := cl D le_rfl 1 D.y₀ ⟨aux_sym_5026 (1 : AuxNs233 gp D), mul_one _, one_mulVec _, (aux_sym_3129 D).2⟩
  choose d _ _ B h_step_36782 hψ using fun i => cl D le_rfl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_7565 hχ C1 aux_sym_6164
  choose ψ p0 p1 p2 aux_sym_838 using fun i => aux_sym_7565 (hψ i) C1 aux_sym_6164
  have aux_sym_3389 : (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] aux_sym_3583 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 aux_sym_3389).1
    rw [aux_lem_12599 ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 aux_sym_3389).2.1.symm))] at this
    simpa [aux_decl_452, aux_sym_8639, s0.ne'] using this)
  let μ := LinearMap.toContinuousLinearMap μ₀
  have μβ : ∀ a, μ (β a) = a := fun a => LinearMap.congr_fun hμ a
  have aux_sym_4960 : ∀ x z : D.X, aux_decl_452 D x z = aux_decl_452 D z x := fun x z => ((aux_sym_3546 D _ x.2).2.2.1 _ z.2).2.2.1
  have cmp : ∀ x z : D.X, √(aux_decl_452 D z x) ≤ 1 → ∀ v, aux_sym_8639 D x v ≤ 2 ^ c * aux_sym_8639 D z v := fun x z l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (aux_le_lem_9246 z v))
  have hl : ∀ f, D.aux_sym_8435 f → ∀ (g : AuxNs233 gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    aux_sym_838 i _ (((tr D D _ (aux_sym_4077 (aux_sym_5026 g))).2.2.2.1 f).1 hf)
  refine ⟨e, d, {
    y := aux_sym_3129 D, q := fun x z => √(aux_decl_452 D x z), N := fun r => {u | ∀ i j, |(u.1 - 1) i j| ≤ r}, Λ := fun i => {x | x.1 ∈ aux_sym_4831 D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, aux_sym_6386 := fun x z => ?_, qs := fun x z => congrArg _ (aux_sym_4960 x z), aux_sym_2212 := fun g x z => ?_
    aux_sym_626 := fun x z w l => ?_, qc := ?_, tr := aux_sym_5955, cp := ?_, cn := ?_, nb := aux_decl_210 _
    nm := fun _ _ l u hu i j => (hu i j).trans l, aux_sym_8639 := fun r aux_sym_6612 u hu x l => ?_, aux_sym_551 := x0
    aux_sym_1569 := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], (x1 a ha).2.2⟩, dist_fld_3 := fun x => aux_sym_9368 x ⟨x.2, one_mulVec _⟩, aux_sym_2052 := p0
    aux_sym_1807 := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, ?_⟩, dist_fld := p2
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    aux_sym_625 := fun a => ?_ }, μ, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, hl, fun cn => ?_, aux_sym_9616⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (aux_lt_lem_649 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [aux_decl_452, aux_sym_8639]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans ((tr D D _ (aux_sym_4077 (aux_sym_5026 g))).2.1 _ _))
  · have a : √(aux_decl_452 D x z) ^ 2 = aux_sym_8639 D x (z - x) := Real.sq_sqrt (aux_le_lem_9246 x _)
    have b : √(aux_decl_452 D z w) ^ 2 = aux_sym_8639 D z (w - z) := Real.sq_sqrt (aux_le_lem_9246 z _)
    have p := aux_sym_187 x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (aux_sym_4960 x z ▸ l) (w - z)
    have v : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
    refine aux_sym_6229 C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_8862 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(aux_decl_452 D x z) * √(aux_decl_452 D z w)) := by positivity
    rw [add_sq, a, b, aux_decl_452]
    nlinarith [aux_le_lem_9246 x (w - z - (z - x)), mul_le_mul_of_nonneg_right v (aux_le_lem_9246 x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ AuxNs233 gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert aux_sym_5336 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert aux_sym_5555 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · obtain ⟨g, rfl⟩ := aux_sym_5955 x
    have := h3 r aux_sym_6612 _ hu _ ⟨g.1, ⟨g.2, Real.sqrt_le_one.1 l⟩, rfl⟩
    rw [sub_mulVec, one_mulVec] at this
    refine aux_sym_6229 C1 aux_sym_6612 ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right aux_sym_11020 (sq_nonneg r)
  · simpa only [p0, zero_sub, norm_neg] using (p1 i 0 (mem_ball_self one_pos)).2.2 a ha
  · obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_105 (J := ad D.L ℝ D.y₀) (t := t) D.mem.1 (fun i => by
        have := (h.1 i).1.1.2 D.y₀
        rwa [(h.1 i).2.2.1] at this) (fun i => (h.1 i).2.1) (fun v aux_sym_6589 e => h.2 v aux_sym_6589 (by
      have n : ∀ i, aux_sym_8639 D D.y₀ (t i *ᵥ v) = aux_sym_8639 D D.y₀ v := fun i => by
        have := (tr D D _ (aux_sym_4077 (h.1 i).1)).2.1 D.y₀ v
        rwa [(h.1 i).2.2.1] at this
      have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
      have p := aux_sym_187 D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
      have e2 : aux_sym_8639 D D.y₀ ((-2 : ℝ) • v) = 4 * aux_sym_8639 D D.y₀ v := by
        simp only [aux_sym_8639, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [e1, e2, n, n] at p
      have aux_sym_7858 : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
        have : 0 < aux_sym_8639 D D.y₀ _ := aux_lt_lem_649 (aux_sym_3129 D) m
        linarith
      exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • aux_sym_7858,
        by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • aux_sym_7858⟩))
      (P := D.pm D.y₀) (by rw [AuxStruct54.pm, AuxStruct54.aux_sym_905, L.complex_eq_lem_106]) ((hχ.aux_sym_4391 (β a)).1 ⟨a, rfl⟩).1
    choose b hb using fun i => ((hψ i).aux_sym_4391 (z i)).2 (aux_sym_7014 i)
    exact ⟨b 0, b 1, by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb, hb, ← map_add, aux_sym_619, μβ]⟩
  · have aux_sym_5270 : aux_sym_6806 D D.y₀ = 1 := by
      have := (x1 0 aux_sym_3389).2.1
      rw [x0, map_zero] at this
      simp [aux_sym_6806, show D.co D.y₀ D.y₀ = 0 from this, AuxStruct54.e2, L.aux_eq_zero_lem_1359]
    obtain ⟨_, _, aux_sym_6713, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans (congrArg (D.aux_sym_9256 · x.1) (Matrix.map_mul (f := ofRealHom))) ((aux_sym_2962.K.aux_sym_7843 cn (aux_sym_5026 g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(aux_sym_6713 _ x.2).1, (aux_sym_6713 _ x.2).2.1, ?_⟩, fun g => hl _ (mem_of_complex_lem_2 cn _).1, fun g => aux_sym_9616 _ (mem_of_complex_lem_2 cn _).1⟩
    · have := congrArg norm (((aux_sym_3546 D _ x.2).2.2.1 _ x.2).2.2.2 _ (aux_sym_5026 g))
      rwa [norm_mul, norm_mul, norm_star, mul_assoc, ← sq] at this
    · have := (nu _ x.2 D.y₀ (aux_sym_3129 D).2).2.2.1
      have z : 0 ≤ aux_decl_452 D D.y₀ x := aux_le_lem_9246 (aux_sym_3129 D) _
      have g1 : aux_decl_156 D D.y₀ = 1 := by rw [aux_sym_10665.aux_decl_156, aux_sym_5270, aux_eq_lem_13875 cn (y := D.y₀) (aux_sym_3129 D).2, norm_one]
      rw [aux_sym_7793, aux_sym_5270, g1, aux_eq_lem_13875 cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (aux_sym_6713 _ x.2).1.le)
      change _ ≤ Real.exp (C * √(aux_decl_452 D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right aux_sym_2246 z)

theorem aux_sym_2787 (tr : aux_sym_10769) (aux_sym_3546 : aux_sym_8323) (gp : auxDef_144) (nu : AuxNs1720) (cl : auxDef_11313) : eventuallyNhdsSumDef := fun D t h => by
  obtain ⟨e, d, S, μ, hy, hq, -, hΛ, -⟩ := aux_sym_251 tr aux_sym_3546 gp nu cl h
  obtain ⟨C, C0, O, hO, H⟩ := S.aux_sym_2787
  obtain ⟨O', h1, h2⟩ := (mem_nhds_subtype _ _ _).1 hO
  refine ⟨2 * C ^ 2, ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin 2 => (continuous_apply i).continuousAt (x := (1 : Fin 2 → aux_sym_5046 D.n ℝ)) h1] with u hu g
  obtain ⟨x, hx, z, hz, e, l⟩ := H ⟨u 0, g 0⟩ (h2 (hu 0)) ⟨u 1, g 1⟩ (h2 (hu 1))
  refine ⟨u 0 *ᵥ x.1, Fin.forall_fin_two.2 ⟨⟨x, (hΛ _ _).1 hx, rfl⟩, ⟨z, (hΛ _ _).1 hz, congrArg Subtype.val e.symm⟩⟩, ?_⟩
  rw [hq, hq, hq, hy] at l
  have l' : aux_decl_452 D D.y₀ (u 0 *ᵥ x.1) ≤ (C * (√(aux_decl_452 D D.y₀ (u 0 *ᵥ D.y₀)) + √(aux_decl_452 D D.y₀ (u 1 *ᵥ D.y₀)))) ^ 2 :=
    (Real.sqrt_le_iff.1 l).2
  have a : ∀ v, √(aux_decl_452 D D.y₀ v) ^ 2 = aux_decl_452 D D.y₀ v := fun v => Real.sq_sqrt (aux_le_lem_9246 (aux_sym_3129 D) _)
  rw [Fin.sum_univ_two]
  nlinarith [a (u 0 *ᵥ D.y₀), a (u 1 *ᵥ D.y₀), sq_nonneg (C * (√(aux_decl_452 D D.y₀ (u 0 *ᵥ D.y₀)) - √(aux_decl_452 D D.y₀ (u 1 *ᵥ D.y₀))))]
end aux_sym_6671.aux_sym_3200
