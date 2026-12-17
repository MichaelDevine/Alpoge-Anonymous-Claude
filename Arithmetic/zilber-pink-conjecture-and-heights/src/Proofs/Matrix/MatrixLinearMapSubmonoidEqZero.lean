import Proofs.Measure.MeasureIntegrableIntegral114
import Proofs.Calculus.ComplexDerivDistDefs
import Proofs.Polynomial.PolyMatrixLinearMapLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs915
open Matrix Complex Metric Filter Topology aux_sym_6671 aux_sym_6671.aux_sym_3200
open W (aux_sym_11009 aux_sym_4831)
open aux_sym_10278 (aux_sym_8639 aux_decl_452 aux_sym_7793 aux_sym_10170 aux_sym_10769 aux_sym_8323 auxDef_144 aux_sym_10369)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (mem_of_complex_lem_2 aux_eq_lem_13875)
open aux_sym_6529.Std (aux_eq_lem_15528)
variable {D : AuxStruct54}

theorem aux_sym_1110 {t : Fin 2 → aux_sym_5046 D.n ℝ} (h : aux_sym_10369 D t) (w : aux_sym_3583 D.n ℝ) (e : (1 + t 0 + (1 + t 1)) *ᵥ ad D.L ℝ D.y₀ *ᵥ w = 0) :
    ad D.L ℝ D.y₀ *ᵥ w = 0 := h.2 _ ⟨w, rfl⟩ (by
  simp only [add_mulVec, one_mulVec] at e
  generalize ad D.L ℝ D.y₀ *ᵥ w = v at e
  have n : ∀ i, aux_sym_8639 D D.y₀ (t i *ᵥ v) = aux_sym_8639 D D.y₀ v := fun i => by
    have := aux_eq_lem_15528 (h.1 i).1.1 D.y₀ v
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
    by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • aux_sym_7858⟩)
theorem complex_norm_le_lem_98 {t : Fin 2 → aux_sym_5046 D.n ℝ} (h : aux_sym_10369 D t) {R e : ℕ} (am : aux_sym_998 R (1 + t 0 + (1 + t 1))) {β : (Fin e → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ}
    {μ : aux_sym_3583 D.n ℂ →L[ℂ] (Fin e → ℂ)} (μβ : ∀ a, μ (β a) = a) (p : ∀ a, D.pm D.y₀ *ᵥ β a = β a)
    (k : ∀ i a, R * ‖a‖ < 1 → ∃ a', β a' = (t i).map ofReal *ᵥ β a ∧ ‖a'‖ ≤ R * ‖a‖) (a : Fin e → ℂ) :
    ∃ z : Fin 2 → Fin e → ℂ, z 0 + z 1 = a ∧ ∀ i, (t i).map ofReal *ᵥ β (z i) = β (z i) ∧ R * ‖z i‖ ≤ (2 + 2 * R) ^ (R + 5) * ‖a‖ := by
  have aux_sym_7579 : (0 : ℝ) ≤ R := R.cast_nonneg
  obtain ⟨τ, aux_sym_5336, aux_sym_5555⟩ : ∃ τ : Fin 2 → Module.End ℂ (Fin e → ℂ), (∀ i a, β (τ i a) = (t i).map ofReal *ᵥ β a) ∧
      ∀ i a, ‖τ i a‖ ≤ R * ‖a‖ := by
    let A := fun i => (LinearMap.toContinuousLinearMap ((t i).map ofReal).mulVecLin).comp β
    refine ⟨fun i => (μ.comp (A i)).toLinearMap, fun i a => sub_eq_zero.1 (norm_le_zero_iff.1 ((aux_decl_721 (β.comp (μ.comp (A i)) - A i) β
      (K := R) (M := 0) (fun a l => ?_) a).trans_eq (zero_mul _))), fun i => aux_decl_721 (μ.comp (A i)) (.id ℂ _) (K := R) fun a l => ?_⟩
    all_goals obtain ⟨a', (e : β a' = A i a), n⟩ := k i a l
    · simp [← e, μβ]
    · simpa [← e, μβ] using n
  have hT : ∀ w, β ((1 + τ 0 + (1 + τ 1)) w) = (1 + t 0 + (1 + t 1)).map ofReal *ᵥ β w := fun w => by
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add, aux_sym_5336, Matrix.map_add _ ofReal_add, add_mulVec,
      Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec]
  have z : ∀ w, β w = 0 → w = 0 := fun w e => by rw [← μβ w, e, map_zero]
  have i : ∀ w, (1 + τ 0 + (1 + τ 1)) w = 0 → w = 0 := fun w e => z w (by
    have q : (ad D.L ℝ D.y₀).map ofReal *ᵥ ((2 : ℂ)⁻¹ • (I • β w - D.aux_sym_905 D.y₀ *ᵥ β w)) = β w := by
      rw [← N.MatrixDetNs5.aux_eq_lem_5369, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_two, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec]
      exact p w
    rw [← q]
    exact aux_sym_8492 (aux_sym_1110 h) (by rw [q, ← hT, e, map_zero]))
  have n : ∀ i w, ‖w + τ i w‖ ≤ (1 + R) * ‖w‖ := fun i w => by linarith [norm_add_le w (τ i w), aux_sym_5555 i w]
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := am
  have b := aux_sym_10079 i (M := 2 + 2 * R) (by linarith) (fun w => (norm_add_le_of_le (n 0 w) (n 1 w)).trans_eq (by ring)) R (R + 1) P p1
    (by omega) aux_sym_838 (LinearMap.ext fun w => z _ (by
      rw [aux_sym_5461 β.map_add β.map_smul hT, aux_sym_2364, Matrix.map_zero _ ofReal_zero, zero_mulVec]))
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 i) a
  refine ⟨fun i => w + τ i w, rfl, fun i => ⟨?_, (mul_le_mul_of_nonneg_left ((n i w).trans (mul_le_mul_of_nonneg_left (b w)
    (by positivity))) aux_sym_7579).trans ?_⟩⟩
  · rw [map_add, aux_sym_5336, mulVec_add, mulVec_mulVec, show (t i).map ofReal * (t i).map ofReal = (t i * t i).map ofReal from
      (Matrix.map_mul (f := ofRealHom)).symm, (h.1 i).2.1, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec, add_comm]
  rw [show ∀ M x : ℝ, M ^ (R + 5) * x = M * (M * (M * (M * M ^ (R + 1)) * x)) from fun M x => by ring, Nat.cast_succ]
  exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)) (by positivity)
      (by positivity)) (by positivity) (by positivity)

theorem aux_lem_28118 (tr : aux_sym_10769) (aux_sym_3546 : aux_sym_8323) (gp : auxDef_144) (cn : auxDef_10560) (hn : auxDef_1838) {t : Fin 2 → aux_sym_5046 D.n ℝ} (h : aux_sym_10369 D t) {R : ℕ} (aux_sym_6833 : AuxStruct65 R D.n)
    (am : aux_sym_998 R (1 + t 0 + (1 + t 1))) {C : ℝ} (hC : (2 + 2 * R) ^ (R + 5) ≤ C) {ν : Seminorm ℝ (aux_sym_3583 D.n ℝ)}
    (hν : ∀ v, ν v ^ 2 = aux_sym_8639 D D.y₀ v) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : aux_sym_5458 (AuxNs233 gp D) D.X e d) (μ : aux_sym_3583 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = aux_sym_3129 D ∧ S.c = C ∧
      (∀ x z, S.q x z = √(aux_decl_452 D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) ∧
      (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ aux_sym_4831 D (t i)) ∧ (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.aux_sym_8435 f → S.aux_sym_4292 fun x => f x) ∧
      S.AuxNs165 (fun g x => aux_sym_10170 D g x) (fun x => aux_decl_156 D x) ∧ AuxNs4330 S C⁻¹ ((4 * (D.n + 1) * C ^ 9) ^ (D.n ^ 2 + 1)) := by
  obtain ⟨aux_sym_9861, nR, c, aux_sym_2847, c', h_step_6174, -, aux_sym_6833⟩ := aux_sym_6833
  obtain ⟨nu, cl⟩ := aux_sym_6833 D le_rfl
  have aux_sym_6736 : (4 : ℝ) ≤ R := by exact_mod_cast le_trans (by omega) aux_sym_9861
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 aux_sym_2847
  have aux_sym_11020 : 2 ^ c * (2 + 2 * R) ≤ C := le_trans (by
    rw [pow_succ]; gcongr; exact (pow_le_pow_left₀ two_pos.le (by linarith) c).trans (pow_le_pow_right₀ (by linarith) (by omega))) hC
  have v2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
  have aux_sym_8862 : 2 * 2 ^ c ≤ C := by nlinarith
  have aux_sym_2246 : R ≤ C := by nlinarith
  have C1 : 1 ≤ C := by linarith
  have up : ∀ {a x : ℝ}, a ≤ R * x → 0 ≤ x → a ≤ C * x := fun l z => l.trans (mul_le_mul_of_nonneg_right aux_sym_2246 z)
  have aux_sym_9054 : ∀ {x : ℝ}, C * √x < 1 → R * √x < 1 := (up le_rfl (Real.sqrt_nonneg _)).trans_lt
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := (gp D).2.2.2.2 _ (aux_sym_3129 D).2
  have cm : Continuous fun g : aux_sym_5046 D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨e, aux_sym_7311, -, β, χ₀, hχ⟩ := cl 1 D.y₀ ⟨aux_sym_5026 (1 : AuxNs233 gp D), mul_one _, one_mulVec _, (aux_sym_3129 D).2⟩
  choose d _ _ B h_step_36782 hψ using fun i => cl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_7565 hχ (C := R) (by linarith) (Nat.cast_le.2 h_step_6174)
  choose ψ p0 p1 p2 aux_sym_838 using fun i => aux_sym_7565 (hψ i) (C := R) (by linarith) (Nat.cast_le.2 h_step_6174)
  have aux_sym_3389 : ∀ {e}, (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have aux_sym_9404 : ∀ {e} {a : Fin e → ℂ}, R * ‖a‖ < 1 → a ∈ ball 0 1 := fun l => mem_ball_zero_iff.2
    ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans_lt l)
  have aux_sym_647 : ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(aux_decl_452 D D.y₀ (χ a)) ∧ √(aux_decl_452 D D.y₀ (χ a)) ≤ ‖a‖ := fun a m => by
    simpa only [x0, zero_sub, norm_neg, aux_sym_3129] using (x1 0 aux_sym_3389).2.2 a m
  have aux_sym_2364 : ∀ i, ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(aux_decl_452 D D.y₀ (ψ i a)) ∧ √(aux_decl_452 D D.y₀ (ψ i a)) ≤ ‖a‖ := fun i a m => by
    simpa only [p0, zero_sub, norm_neg, aux_sym_3129] using (p1 i 0 aux_sym_3389).2.2 a m
  have aux_sym_3929 : ∀ (x : D.X) r, √(aux_decl_452 D D.y₀ x) ≤ r → R * r < 1 → ∃ a, β a = D.co D.y₀ x ∧ ‖a‖ ≤ R * r ∧ √(aux_decl_452 D D.y₀ x) ≤ ‖a‖ := fun x r l l' => by
    have k := mul_le_mul_of_nonneg_left l R.cast_nonneg
    obtain ⟨a, m, rfl⟩ := aux_sym_9368 x ⟨x.2, one_mulVec _⟩ (k.trans_lt l')
    exact ⟨a, (x1 a m).2.1.symm, (aux_sym_647 a m).1.trans k, (aux_sym_647 a m).2⟩
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] aux_sym_3583 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 aux_sym_3389).1
    rw [aux_lem_12599 ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 aux_sym_3389).2.1.symm))] at this
    simpa [aux_decl_452, aux_sym_8639, s0.ne'] using this)
  obtain ⟨μ, μβ⟩ : ∃ μ : _ →L[ℂ] _, ∀ a, μ (β a) = a := ⟨LinearMap.toContinuousLinearMap μ₀, LinearMap.congr_fun hμ⟩
  have aux_sym_6050 : ∀ i b, R * ‖b‖ < 1 → ‖μ (B i b)‖ ≤ R * ‖b‖ ∧ ‖b‖ ≤ R * ‖μ (B i b)‖ := fun i b l => by
    obtain ⟨a, a1, a2, a3⟩ := aux_sym_3929 _ _ (aux_sym_2364 i b (aux_sym_9404 l)).2 l
    rw [← (p1 i b (aux_sym_9404 l)).2.1, ← a1, μβ]
    exact ⟨a2, (aux_sym_2364 i b (aux_sym_9404 l)).1.trans (mul_le_mul_of_nonneg_left a3 R.cast_nonneg)⟩
  have pβ := fun a => ((hχ.aux_sym_4391 (β a)).1 ⟨a, rfl⟩).1
  have aux_sym_6786 : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, μ (B 0 (b 0)) + μ (B 1 (b 1)) = a ∧ ∀ i, ‖b i‖ ≤ C * ‖a‖ := fun a => by
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := complex_norm_le_lem_98 h am μβ pβ (fun i a l => by
      have k := (tr D D _ (aux_sym_4077 (h.1 i).1)).2.2.1 D.y₀ (χ a)
      have k' := aux_eq_lem_15528 (h.1 i).1.1 D.y₀ (χ a - D.y₀)
      rw [(h.1 i).2.2.1, (x1 a (aux_sym_9404 l)).2.1] at k
      rw [mulVec_sub, (h.1 i).2.2.1] at k'
      exact (aux_sym_3929 ⟨_, (h.1 i).1.2 _ (χ a).2⟩ _ ((congrArg _ k').trans_le (aux_sym_647 a (aux_sym_9404 l)).2) l).imp fun _ o => ⟨o.1.trans k, o.2.1⟩) a
    choose b hb using fun i => ((hψ i).aux_sym_4391 (β (z i))).2 ⟨pβ _, (aux_sym_619 i).1⟩
    refine ⟨b, by rw [hb, hb, μβ, μβ, aux_sym_7014], fun i => (aux_decl_721 (.id ℂ _) (μ.comp (B i)) (fun b l => (aux_sym_6050 i b l).2) _).trans ?_⟩
    rw [ContinuousLinearMap.comp_apply, hb, μβ]
    exact (aux_sym_619 i).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg a))
  have aux_sym_4960 : ∀ x z : D.X, aux_decl_452 D x z = aux_decl_452 D z x := fun x z => ((aux_sym_3546 D _ x.2).2.2.1 _ z.2).2.2.1
  have aux_sym_8074 : ∀ (x z : D.X) r, √(aux_decl_452 D z x) ≤ r → ∀ v, aux_sym_8639 D x v ≤ (1 + r) ^ c * aux_sym_8639 D z v := fun x z r l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (aux_le_lem_9246 z v))
  have cmp := fun x z => aux_sym_8074 x z 1
  rw [one_add_one_eq_two] at cmp
  have hl : ∀ f, D.aux_sym_8435 f → ∀ (g : AuxNs233 gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    aux_sym_838 i _ (((tr D D _ (aux_sym_4077 (aux_sym_5026 g))).2.2.2.1 f).1 hf)
  have n0 := apply_nonneg ν
  have sl : ∀ {r} {a b}, 0 ≤ r → aux_sym_8639 D D.y₀ a ≤ r ^ 2 * aux_sym_8639 D D.y₀ b → ν a ≤ r * ν b := fun aux_sym_6612 l =>
    (abs_le_of_sq_le_sq' (by rwa [mul_pow, hν, hν]) (mul_nonneg aux_sym_6612 (n0 _))).2
  have is : ∀ {g}, g ∈ aux_sym_11009 D → g *ᵥ D.y₀ = D.y₀ → ∀ v, aux_sym_8639 D D.y₀ (g *ᵥ v) = aux_sym_8639 D D.y₀ v := fun m e v => by
    have := aux_eq_lem_15528 ((gp D).2.2.1 _ m).1.1 D.y₀ v
    rwa [e] at this
  have is' : ∀ κ : AuxNs233 gp D, κ • aux_sym_3129 D = aux_sym_3129 D → ∀ v, ν (κ.1 *ᵥ v) = ν v := fun κ e v =>
    (sq_eq_sq₀ (n0 _) (n0 _)).1 (by rw [hν, hν, is κ.2 (congrArg Subtype.val e)])
  refine ⟨e, d, {
    y := aux_sym_3129 D, q := fun x z => √(aux_decl_452 D x z), N := fun r => {u | ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v}, Λ := fun i => {x | x.1 ∈ aux_sym_4831 D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, aux_sym_6386 := fun x z => ?_, qs := fun x z => congrArg _ (aux_sym_4960 x z), aux_sym_2212 := fun g x z => ?_
    aux_sym_626 := fun x z w l => ?_, qc := ?_, cp := ?_, cn := ?_, nb := aux_decl_33 (aux_sym_3129 D).2 hν _
    tr := fun x => let ⟨v, _, e, _⟩ := aux_sym_3657 _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
    nm := fun _ _ l u hu v => (hu v).trans (mul_le_mul_of_nonneg_right l (n0 v)), aux_sym_8639 := fun r aux_sym_6612 u hu x l => ?_, aux_sym_551 := x0
    aux_sym_1569 := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], fun b hb => ((x1 a ha).2.2 b hb).imp_left (up · (Real.sqrt_nonneg _))⟩
    dist_fld_3 := fun x l => aux_sym_9368 x ⟨x.2, one_mulVec _⟩ (aux_sym_9054 l), aux_sym_2052 := p0
    aux_sym_1807 := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, (aux_sym_2364 i a ha).imp_left (up · (Real.sqrt_nonneg _))⟩
    dist_fld := fun i x m l => p2 i x m (aux_sym_9054 l)
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    aux_sym_625 := fun a => let ⟨b, e, _⟩ := aux_sym_6786 a; ⟨b 0, b 1, e⟩ }, μ, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, hl, ?_, aux_sym_6736.trans aux_sym_2246, (Nat.cast_le.2 (aux_sym_7311.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR))).trans aux_sym_2246,
    (mul_inv_cancel₀ (show C ≠ 0 by positivity)).ge, by positivity, fun v => by simp, fun r s aux_sym_6612 r1 s0 u hu v aux_sym_6589 w => ?_,
    fun s x s0 s1 l => ?_, fun r u hu κ e v => ?_, fun v ε aux_sym_6589 p hp => ?_, aux_sym_6786,
    fun i b => up (aux_decl_721 (μ.comp (B i)) (.id ℂ _) (fun b l => (aux_sym_6050 i b l).1) b) (norm_nonneg b)⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (aux_lt_lem_649 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [aux_decl_452, aux_sym_8639]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans (aux_eq_lem_15528 (aux_sym_5026 g).1 _ _))
  · have a : √(aux_decl_452 D x z) ^ 2 = aux_sym_8639 D x (z - x) := Real.sq_sqrt (aux_le_lem_9246 x _)
    have b : √(aux_decl_452 D z w) ^ 2 = aux_sym_8639 D z (w - z) := Real.sq_sqrt (aux_le_lem_9246 z _)
    have p := aux_sym_187 x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (aux_sym_4960 x z ▸ l) (w - z)
    refine aux_sym_6229 C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_8862 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(aux_decl_452 D x z) * √(aux_decl_452 D z w)) := by positivity
    rw [add_sq, a, b, aux_decl_452]
    linarith [aux_le_lem_9246 x (w - z - (z - x)), mul_le_mul_of_nonneg_right v2 (aux_le_lem_9246 x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ AuxNs233 gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert aux_sym_5336 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert aux_sym_5555 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · have k := pow_le_pow_left₀ (n0 _) (hu x) 2
    have p := aux_sym_187 D.y₀ (x - D.y₀) D.y₀
    have l' : aux_sym_8639 D D.y₀ (x - D.y₀) ≤ 1 := Real.sqrt_le_one.1 l
    have z : 0 ≤ aux_sym_8639 D D.y₀ (x - D.y₀ - D.y₀) := aux_le_lem_9246 (aux_sym_3129 D) _
    have o := (nu _ x.2 D.y₀ (aux_sym_3129 D).2).2.2.2.2.2.2.1
    rw [sub_add_cancel] at p
    rw [mul_pow, hν, hν, sub_mulVec, one_mulVec] at k
    refine aux_sym_6229 C1 aux_sym_6612 ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ 2 + 2 * (R : ℝ) by linarith) (sq_nonneg r))) (by positivity)).trans ?_))
    linarith [mul_le_mul_of_nonneg_right aux_sym_11020 (sq_nonneg r)]
  · have aux_sym_5270 : aux_sym_6806 D D.y₀ = 1 := by simp [aux_sym_6806, aux_sym_6847, AuxStruct54.e2, L.aux_eq_zero_lem_1359]
    obtain ⟨_, _, aux_sym_6713, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans           (congrArg (D.aux_sym_9256 · x.1) (Matrix.map_mul (f := ofRealHom))) ((aux_sym_2962.K.aux_sym_7843 cn (aux_sym_5026 g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(aux_sym_6713      _ x.2).1, (aux_sym_6713 _ x.2).2.1, ?_⟩, fun g => hl _ (mem_of_complex_lem_2 cn _).1, fun g => aux_sym_9616 _ (mem_of_complex_lem_2 cn _).1⟩
    · have := congrArg norm (((aux_sym_3546 D     _ x.2).2.2.1 _ x.2).2.2.2 _ (aux_sym_5026 g))
      rwa [norm_mul, norm_mul, norm_star,    mul_assoc, ← pow_two] at this
    · have := (nu _ x.2 D.y₀ (aux_sym_3129 D).2).2.2.1
      have z : 0 ≤ aux_decl_452 D D.y₀ x := aux_le_lem_9246 (aux_sym_3129 D) _
      have g1 : aux_decl_156 D D.y₀ = 1 :=        by rw [aux_sym_10665.aux_decl_156, aux_sym_5270, aux_eq_lem_13875 cn (y := D.y₀) (aux_sym_3129 D).2, norm_one]
      rw [aux_sym_7793, aux_sym_5270, g1, aux_eq_lem_13875 cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (aux_sym_6713 _ x.2).1.le)
      change _ ≤ Real.exp (C * √(aux_decl_452     D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by           positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (c1.trans aux_sym_2246) z)
  · rw [show (u * v).1 - 1 = (u.1 - 1) * (v.1 - 1) + (v.1 - 1) + (u.1 - 1) by rw [Submonoid.coe_mul]; noncomm_ring, add_mulVec,
      add_mulVec, ← mulVec_mulVec]
    refine ((map_add_le_add ν _ _).trans (add_le_add ((map_add_le_add ν _ _).trans (add_le_add ((hu _).trans
      ((mul_le_of_le_one_left (n0 _) r1).trans (aux_sym_6589 w))) (aux_sym_6589 w))) (hu w))).trans_eq (by ring)
  · obtain ⟨x, m⟩ := x
    obtain ⟨v, p, rfl, -⟩ := aux_sym_3657 _ m
    refine ⟨⟨_, (gp D).2.1 v⟩, fun w => sl (by positivity) ((norm_exp_le_lem_9 (aux_sym_3129 D).2 p ((gp D).2.2.1 _ ((gp D).2.1 v)).1.1 (fun w =>
      ⟨aux_sym_8074 ⟨_, m⟩ _ _ l w, aux_sym_8074 _ ⟨_, m⟩ _ (aux_sym_4960 _ _ ▸ l) w⟩) w).trans (mul_le_mul_of_nonneg_right ?_ (aux_le_lem_9246 (aux_sym_3129 D) w))), rfl⟩
    change _ ≤ (C * s) ^ 2
    linarith [aux_sym_10297 c (sq_nonneg s) (pow_le_one₀ s0 s1), sq_nonneg s, mul_le_mul_of_nonneg_right (aux_sym_8862.trans (le_self_pow₀ C1
      two_ne_zero)) (sq_nonneg s)]
  · rw [← is' κ e, ← is' κ e v, mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_assoc, mul_inv_cancel_left, Submonoid.coe_mul,
      mul_one, ← sub_one_mul, ← mulVec_mulVec]
    exact hu _
  · have ex := Subtype.val_injective.extend_apply v 0
    have := hn D.n (D.aux_sym_6532 D.y₀) _ (C ^ 9)⁻¹ ε (Function.extend Subtype.val v 0) (aux_sym_10665.P.aux_sym_283 (aux_sym_3129 D).2).2 aux_sym_5555
      (fun p m w => (is m.1 m.2 w).trans_le (by rw [one_pow, one_mul, aux_sym_8639])) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ C1))
      (fun p m q m' o => by
        rw [ex ⟨p, m.1⟩, ex ⟨q, m'.1⟩]
        refine aux_sym_6589 _ _ (Subtype.ext m'.2) (Subtype.ext m.2) fun w => ?_
        rw [← is' ⟨q, m'.1⟩ (Subtype.ext m'.2), mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_inv_cancel_left, mul_one]
        exact sl (by positivity) (o w)) p.1 ⟨p.2, congrArg Subtype.val hp⟩ (1 : AuxNs233 gp D).1 ⟨(1 : AuxNs233 gp D).2, one_mulVec _⟩
    rwa [ex, ex, div_inv_eq_mul] at this
end aux_sym_4729.AuxNs915
