import Proofs.MvPolynomial.MvpolyPolyMatrixEq71
import Proofs.Matrix.MatrixDetSubgroupEq4
import Proofs.Matrix.MatrixDetSubmoduleEq44
import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.Convex.ConvexMatrixDetIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix Filter Topology W.AuxNs3346 aux_sym_7188.A
open MvPolynomial (eval X aeval)
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5808 aux_sym_1179 aux_sym_2528 aux_lem_15994 aux_sym_9136 aux_sym_5591 aux_sym_6119)
open W (aux_sym_1372 aux_sym_4831 auxDef_194 Int aux_decl_190 aux_sym_8415)
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open aux_sym_7188 (aux_sym_283 aux_sym_1797)
open aux_sym_7188.K (AuxStruct245)
open H (aux_lt_lem_1105)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079 aux_decl_416)
variable {D : AuxStruct54} {g B M N p b k Y d : ℕ} {q : ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y : aux_sym_3583 D.n ℝ} {𝒥 f : aux_sym_3583 D.n ℝ → ℂ}
  {Γ : Subgroup (aux_sym_5527 D.n)} {γ : aux_sym_5527 D.n} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ}

def up (n : 0 < N) (c : aux_sym_6119 g M) : aux_sym_6119 g (M * N) := fun i => ⟨c i * N, Nat.mul_lt_mul_of_pos_right (c i).2 n⟩
theorem aux_eq_lem_15544 (n : 0 < N) (σ : aux_sym_3628 g) (c : aux_sym_6119 g M) : aux_sym_9136 (M * N) σ (up n c) = aux_sym_9136 M σ c := congrArg (aux_sym_9078.aux_sym_5344 σ) (funext fun i => by
  simp only [up, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n.ne'))
theorem aux_decl_478 {A κ κ' : Type} {S : Set A} {z : A → κ → ℂ} {j f : A → ℂ} (ε : κ' → κ) (n : ∀ y ∈ S, j y ≠ 0)
    (h : Int S Set.univ k f fun y i => j y * z y (ε i) ^ b) : Int S Set.univ (b * k) (fun y => f y / j y ^ k) z := by
  obtain ⟨P, p1, p2, aux_sym_838⟩ := h
  refine ⟨P.map (aeval fun i => X (ε i) ^ b : _ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map, mul_left_comm]
    exact (p2 m).1.aeval _ fun i => MvPolynomial.isHomogeneous_X_pow _ _
  refine mul_left_cancel₀ (pow_ne_zero (P.natDegree * k) (n y a)) (.trans ?_ ((aux_sym_838 y a).trans (mul_zero _).symm))
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m l => ?_
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (Finset.mem_range.1 l))
  have := n y a
  rw [show eval (fun i => j y * z y (ε i) ^ b) _ = _ * eval _ _ from W.AuxNs6544.aux_lem_30646 (RingHom.id ℂ) (p2 m).1 _ _, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_lem_122, e, Nat.add_sub_cancel, div_pow, mul_div_assoc', mul_div_assoc',
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ this))]
  simp only [map_pow, MvPolynomial.eval_X]
  ring
theorem aux_sym_2858 (aux_sym_5344 : aux_sym_4578 D 1 τ p b 𝒥) (j : ℕ) : aux_sym_4578 D 1 τ (p * j) (b * j) (𝒥 ^ j) :=
  ⟨⟨(aux_sym_7188.K.aux_decl_241 D).pow_mem aux_sym_5344.aux_sym_5811.1 j, aux_sym_5344.aux_sym_5811.2⟩, aux_sym_5344.aux_sym_2804.elim fun C a => ⟨C ^ j, pow_pos a.1 j, fun y m => by
    rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul, pow_mul, ← mul_pow, ← mul_pow, a.2 y m]⟩, fun γ a δ c e h y m => by
    rw [Pi.pow_apply, Pi.pow_apply, pow_mul, pow_mul, ← mul_pow, ← mul_pow, aux_sym_5344.eqv γ a δ c e h y m]⟩
variable (D τ p b 𝒥) in
def aux_sym_8306 (M : ℕ) (γ : aux_sym_5527 D.n) : Prop := ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ aux_sym_9136 M (τ (aux_sym_47 γ y)) = s • aux_sym_9136 M (τ y) ∧
  𝒥 (aux_sym_47 γ y) * s ^ (2 * b) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ p * 𝒥 y

variable (h : aux_sym_8690 D 1 r τ B q)
include h
theorem aux_lem_7318 (c : AuxStruct245 D β cd) (ho : ∀ i j, D.aux_sym_8435 (τ · i j)) (m : y ∈ D.X) : aux_sym_9078.AuxStruct121 ((fun v => τ (aux_sym_283 D β (cd y + v))) ''
    ((cd y + ·) ⁻¹' aux_sym_1797 D β)) (τ y) (aux_decl_190 D) ((cd y + ·) ⁻¹' aux_sym_1797 D β) fun v => τ (aux_sym_283 D β (cd y + v)) := by
  have m0 := aux_sym_773 (aux_sym_10665.P.aux_sym_4150 (D := D))
  obtain ⟨L, hL⟩ : ∃ L : (Fin (aux_decl_190 D) → ℂ) →ₗ[ℂ] aux_sym_3628 g, ∀ x ∈ D.X, (τ x - aux_sym_2528 (τ D.y₀)) * (1 + L (cd x)) = τ D.y₀ - aux_sym_2528 (τ D.y₀) :=
    ⟨Fintype.linearCombination ℂ fun i => (R.aux_sym_9299 r (β i) * aux_sym_1179 (τ D.y₀)).toRows₂, fun x a => by
      obtain ⟨V, v1, v2⟩ := R.aux_sym_8472 h (aux_sym_773 a) m0
      replace v1 := congrArg toRows₂ v1
      rw [show (aux_sym_1179 (τ x) * V).toRows₂ = V by rw [aux_sym_1179, fromRows_mul, toRows₂_fromRows, Matrix.one_mul], ← c.co x a] at v1
      rw [← v2, ← v1]
      congr 1
      ext i j
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
        toRows₂_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
      rfl⟩
  have op := c.op.preimage (continuous_const_add (cd y))
  have z0 : 0 ∈ (cd y + ·) ⁻¹' aux_sym_1797 D β := by simpa using (c.inv y m).1
  have e0 : aux_sym_283 D β (cd y + 0) = y := by rw [add_zero, (c.inv y m).2]
  have ln : ∀ v, ∀ᶠ t : ℂ in 𝓝 0, cd y + t • v ∈ aux_sym_1797 D β := fun v =>
    (show Continuous fun t : ℂ => cd y + t • v by fun_prop).continuousAt.eventually_mem (c.op.mem_nhds (by simpa using (c.inv y m).1))
  have u := fun x a => (R.det_ne_zero_lem_38 h (aux_sym_773 (y := x) a) m0).isUnit
  obtain ⟨L', l1⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v e => by
    obtain ⟨t, a, t0⟩ := (((ln v).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have k := hL _ (c.mem _ a).1
    rw [(c.mem _ a).2, map_add, map_smul, e, smul_zero, add_zero, ← hL y m] at k
    have := congrArg cd (R.inj h (aux_sym_773 (c.mem _ a).1) (aux_sym_773 m) (sub_left_injective (((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul
      (by rw [← det_mul, hL y m]; exact (u _ m0.1).ne_zero)).isUnit).mul_right_cancel k)))
    rw [(c.mem _ a).2, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left t0)
  have hd : DifferentiableOn ℂ (fun v i j => τ (aux_sym_283 D β (cd y + v)) i j) ((cd y + ·) ⁻¹' aux_sym_1797 D β) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.2 fun j => (c.aux_sym_5811.1 (ho i j)).comp (differentiableOn_id.const_add _) fun _ a => a
  refine ⟨op, c.aux_sym_3836.translate_preimage_right _, z0, congrArg τ e0, hd, rfl, ⟨fun σ => L' (aux_sym_9078.co (τ D.y₀) σ * (τ D.y₀ - aux_sym_2528 (τ D.y₀))) - cd y,
    ((L'.continuous_of_finiteDimensional.comp (continuous_id.matrix_mul continuous_const)).comp_continuousOn
      (aux_sym_9078.aux_lem_3374 g _ (aux_sym_1584 h m0.1)).2.2.2.2.2.1).sub continuousOn_const, fun v a => ?_⟩, (injective_iff_map_eq_zero _).2 fun v e => ?_⟩
  · have k := hL _ (c.mem _ a).1
    beta_reduce
    rw [aux_sym_9078.co, sub_mul, nonsing_inv_mul _ (u _ m0.1), ← k, nonsing_inv_mul_cancel_left _ _ (u _ (c.mem _ a).1), add_sub_cancel_left,
      (c.mem _ a).2, show L' (L _) = _ from LinearMap.congr_fun l1 _, LinearMap.id_apply, add_sub_cancel_left]
  have d1 := (hd.differentiableAt (op.mem_nhds z0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const v) (by simp)
  rw [one_smul, e] at d1
  have : (τ y - aux_sym_2528 (τ D.y₀)) * L v = 0 := Matrix.ext fun i j => by
    have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) l).sub_const
      (aux_sym_2528 (τ D.y₀) i l)).fun_mul (((hasDerivAt_id (0 : ℂ)).mul_const (L v l j)).const_add ((1 + L (cd y)) l j))
    have := d2.unique ((hasDerivAt_const (0 : ℂ) ((τ D.y₀ - aux_sym_2528 (τ D.y₀)) i j)).congr_of_eventuallyEq ((ln v).mono fun t a => by
      rw [← hL _ (c.mem _ a).1, (c.mem _ a).2, map_add, map_smul, ← add_assoc]
      rfl))
    simpa [mul_apply, (c.inv y m).2] using this
  exact (LinearMap.congr_fun l1 v).symm.trans ((congrArg L' (((isUnit_iff_isUnit_det _).2 (u y m)).mul_right_eq_zero.1 this)).trans
    (map_zero _))

variable (aux_sym_5344 : aux_sym_4578 D 1 τ p b 𝒥)
include aux_sym_5344
theorem aux_sym_5035 (m : y ∈ D.X) : 𝒥 y ≠ 0 := aux_sym_5344.aux_sym_2804.elim fun _ a => R.aux_sym_9316 h a.1 a.2 (aux_sym_773 m)
theorem aux_sym_8306.aux_sym_262 (v : aux_sym_8306 D p b τ 𝒥 M γ) (L : Γ ≤ D.aux_sym_5807 3) (a : γ ∈ Γ) (hf : aux_sym_4509 D Γ 1 (p * k) f) (m : y ∈ D.X) : ∃ s : ℂ, s ≠ 0 ∧
    aux_sym_9136 M (τ (aux_sym_47 γ y)) = s • aux_sym_9136 M (τ y) ∧ f (aux_sym_47 γ y) / 𝒥 (aux_sym_47 γ y) ^ k = s ^ (2 * b * k) * (f y / 𝒥 y ^ k) :=
  (v y m).imp fun s c => ⟨c.1, c.2.1, by
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (aux_sym_5035 h aux_sym_5344 (aux_sym_10665.P.aux_sym_9938 (aux_decl_416 (L a)) m))) (pow_ne_zero _ (aux_sym_5035 h aux_sym_5344 m)),
      (aux_iff_lem_1079.1 hf).2 γ a y m, mul_right_comm, pow_mul, ← mul_pow, ← c.2.2]
    ring⟩

theorem compact_le_of_norm_lem (bp : auxDef_6114) (pr : compactDef_4) (s : auxDef_194 D) (c : AuxStruct245 D β cd) (p0 : 0 < p) (L : AuxNs5727 D Γ Y)
    (aux_sym_8874 : ∀ k f, D.AuxStruct153 3 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖aux_sym_5955 D τ M b 𝒥 y‖ ^ k) (ρ : ℝ) :
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, aux_sym_344 M (τ y) ≤ ρ → ∃ y' ∈ K, ∃ γ ∈ Γ, y = aux_sym_47 γ y' := by
  obtain ⟨_, bp⟩ := bp D.n
  obtain ⟨w, n, aux_sym_6643, -, ζ, aux_sym_8407, aux_sym_6691⟩ := bp D _ le_rfl s (Int.natCast_natAbs _).ge 3 three_pos dvd_rfl
  obtain ⟨ξ, aux_sym_5404, aux_sym_9087⟩ : ∃ ξ : aux_sym_3583 D.n ℝ → Fin (n + 1) → ℂ, (∀ i, D.AuxStruct153 3 w (ξ · i)) ∧ ∀ y, ‖ζ y‖ ≤ ‖ξ y‖ := ⟨fun y => Fin.cons 0 (ζ y),
    Fin.forall_fin_succ.2 ⟨aux_sym_7188.K.sum_of_finset_lem_4 (ι := Unit) (F := 0) ∅ (by simp), aux_sym_8407⟩, fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => norm_le_pi_norm (Fin.cons 0 (ζ y) : Fin (n + 1) → ℂ) i.succ⟩
  choose C hC using fun i => aux_sym_8874 w _ (aux_sym_7188.K.aux_sym_7250 (aux_sym_5404 i) p)
  obtain ⟨C₀, c0, e⟩ := aux_sym_5344.aux_sym_2804
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (pr D 3 w _ ξ β 0 three_pos dvd_rfl aux_sym_5404 c.bs).2.2 (‖C‖ ^ 2 * (C₀ * |ρ| ^ b) ^ w + 1) aux_sym_6643 fun k f a =>
    (aux_sym_6691 k f a).elim fun A hA => ⟨|A|, fun y m => (hA y m).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (norm_nonneg _) (aux_sym_9087 y) k)
      (by positivity) (abs_nonneg A))⟩
  obtain ⟨S, -, hS⟩ := aux_lem_173 L
  refine ⟨⋃ δ ∈ (S : Set (aux_sym_5527 D.n)) ∩ (D.aux_sym_5807 3 : Set (aux_sym_5527 D.n)), aux_sym_47 δ '' K, Set.iUnion₂_subset fun δ a => Set.image_subset_iff.2 fun x m =>
    aux_sym_10665.P.aux_sym_9938 (aux_decl_416 a.2) (aux_sym_5336 m), (S.finite_toSet.inter_of_left _).isCompact_biUnion fun δ _ =>
      aux_sym_5555.image (continuous_const.matrix_mulVec continuous_id), fun y m l => ?_⟩
  obtain ⟨γ, g1, x, g2, rfl⟩ : y ∈ aux_sym_1032 (D.aux_sym_5807 3) K := by_contra fun o => by
    have aux_sym_9236 := aux_sym_3657 y ⟨m, o⟩
    have aux_sym_6589 := fun i => hC i y m
    generalize ξ y = v at aux_sym_9236 aux_sym_6589
    have aux_sym_7150 := aux_lem_612 v 1 p
    simp only [norm_one, one_mul] at aux_sym_7150
    have aux_sym_6713 := aux_lt_lem_1105 m
    have n0 := (aux_sym_1584 h m).2.det_pos
    have aux_sym_4183 : ‖v‖ ^ p ≤ ‖C‖ * (‖𝒥 y‖ * ‖aux_sym_9136 M (τ y)‖ ^ (2 * b)) ^ w := (aux_sym_7150.trans
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((aux_sym_6589 i).trans (mul_le_mul
        ((le_abs_self _).trans (norm_le_pi_norm C i)) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2
          fun j => by rw [aux_sym_5955, norm_mul, norm_pow]; gcongr; exact norm_le_pi_norm _ j) w) (by positivity) (norm_nonneg _)))))
    refine (lt_add_one _).not_ge (aux_sym_9236.trans ((le_self_pow₀ (le_trans (le_add_of_nonneg_left (by positivity)) aux_sym_9236)
      (mul_pos two_pos p0).ne').trans ?_))
    calc _ = (‖v‖ ^ p) ^ 2 * (aux_decl_156 D y ^ p) ^ w := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (‖C‖ * (‖𝒥 y‖ * ‖aux_sym_9136 M (τ y)‖ ^ (2 * b)) ^ w) ^ 2 * (aux_decl_156 D y ^ p) ^ w := by gcongr
      _ = ‖C‖ ^ 2 * (‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p * ‖aux_sym_9136 M (τ y)‖ ^ (4 * b)) ^ w := by ring
      _ = ‖C‖ ^ 2 * (C₀ * aux_sym_344 M (τ y) ^ b) ^ w := by rw [e y (aux_sym_773 m), aux_sym_344]; ring
      _ ≤ _ := by
        have : 0 ≤ aux_sym_344 M (τ y) := by rw [aux_sym_344]; positivity
        have := l.trans (le_abs_self ρ)
        gcongr
  obtain ⟨δ, d1, d2, d3⟩ := hS _ (inv_mem g1)
  exact ⟨_, Set.mem_biUnion ⟨d1, d2⟩ ⟨x, g2, rfl⟩, _, inv_mem d3, by rw [← aux_sym_10665.P.aux_sym_10662, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩

variable {𝒯 : _} (L' : aux_sym_9078.AuxNs5727 g (M * N) 𝒯) (n0 : 0 < N) (aux_sym_9404 : aux_sym_8984 g M b)
include L' n0 aux_sym_9404
theorem aux_lem_28199 (a : γ ∈ D.aux_sym_5807 3) {δ : aux_sym_9078.aux_sym_5458 g} (s : ∀ σ ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 (M * N) σ) (aux_sym_9136 (M * N) (aux_sym_9078.aux_sym_47 δ.1 σ))) (c : aux_sym_9078.AuxNs1940 3 δ.1 1)
    (e : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 1), τ (aux_sym_47 γ y) = aux_sym_9078.aux_sym_47 δ.1 (τ y)) : aux_sym_8306 D p b τ 𝒥 (M * N) γ := fun y m => by
  have aux_sym_9054 : ∀ σ (t : ℂ), aux_sym_9136 (M * N) (aux_sym_9078.aux_sym_47 δ.1 σ) = t • aux_sym_9136 (M * N) σ → aux_sym_9136 M (aux_sym_9078.aux_sym_47 δ.1 σ) = (t : ℂ) • aux_sym_9136 M σ := fun σ t e =>
    funext fun i => by simpa only [Pi.smul_apply, aux_eq_lem_15544] using congrFun e (up n0 i)
  refine (s _ (aux_sym_1584 h m)).imp fun t v => ⟨v.1, e y (aux_sym_773 m) ▸ v.2, ?_⟩
  rw [aux_sym_9404 δ t _ (aux_sym_1584 h m) (Subgroup.subset_closure fun σ o => (s σ o).imp fun t => And.imp_right (aux_sym_9054 σ t)) (aux_sym_9054 _ t v.2)]
  exact aux_sym_5344.eqv γ a δ c (by simp) e y (aux_sym_773 m)

theorem aux_lem_23367 (L : Γ ≤ D.aux_sym_5807 3) (aux_sym_9054 : d * 3 ∣ N) (sp : AuxNs163 D 1 τ (fun _ => Γ) D.X d) (m : x ∈ D.X) (m' : y ∈ D.X)
    (e : aux_sym_5591 (aux_sym_9136 (M * N) (τ x)) (aux_sym_9136 (M * N) (τ y))) : ∃ γ ∈ Γ, aux_sym_47 γ x = y ∧ aux_sym_8306 D p b τ 𝒥 (M * N) γ := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, aux_sym_10261⟩ := id L'
  obtain ⟨δ, d1, d2⟩ := aux_sym_10261.sep _ (aux_sym_1584 h m) _ (aux_sym_1584 h m') e
  obtain ⟨δ', c, a⟩ : ∃ δ' : aux_sym_9078.aux_sym_5458 g, aux_sym_9078.AuxNs1940 (2 * (M * N)) δ'.1 1 ∧ ∀ σ ∈ aux_sym_5808 g, aux_sym_9078.aux_sym_47 δ'.1 σ = aux_sym_9078.aux_sym_47 δ.1 σ := by
    refine (aux_sym_10261.aux_sym_6874 δ d1).elim (fun c => ⟨δ, c, fun _ _ => rfl⟩) fun c => ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun i j => ?_, fun σ o => ?_⟩
    · rw [← dvd_neg]
      convert c i j using 1
      simp [add_comm]
    obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := aux_lem_15994 g
    rw [l1, l1, ← (aux_sym_2187 (aux_sym_9078.complexDef_601 (aux_sym_9078.aux_sym_345 δ.1) σ)).2, ← ((aux_sym_3490 _ (aux_sym_1247 δ).1).2 σ o).2.2 _ (SymplecticGroup.neg_mem (one_mem _)), neg_one_mul]
    exact congrArg (aux_sym_9078.complexDef_601 · σ) (Matrix.ext fun _ _ => Int.cast_neg _)
  have c' : aux_sym_9078.AuxNs1940 (d * 3) δ'.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((aux_sym_9054.mul_left M).mul_left 2)).trans (c i j)
  obtain ⟨γ, g1, -, -, g2, aux_sym_8244⟩ := sp.2 3 three_pos dvd_rfl x m y m' δ' c' (d2.trans (a _ (aux_sym_1584 h m)).symm)
  exact ⟨γ, g1, g2, aux_lem_28199 h aux_sym_5344 L' n0 aux_sym_9404 (L g1) (fun σ o => a σ o ▸ ((aux_sym_9078.aux_lem_5356 g _ 𝒯 L').1 δ).1 d1 σ o)
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c' i j)) aux_sym_8244⟩

omit h aux_sym_5344 L' n0 aux_sym_9404
theorem exists_of_mvpoly_complex_lem_3 {κ : Type} {z : aux_sym_3583 D.n ℝ → κ → ℂ} (aux_sym_9439 : auxDef_10271) (s : auxDef_194 D) (ir : D.auxDef_5201 D.X) (L : AuxNs5727 D Γ Y) (aux_sym_3389 : 0 < b) (p0 : 0 < p)
    (hz : ∀ i, D.aux_sym_8435 (z · i)) (nz : z D.y₀ ≠ 0) (aux_sym_5035 : ∀ y ∈ D.X, 𝒥 y ≠ 0) (aux_sym_3644 : ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous (b * j) →
      aux_sym_4509 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P) : ∃ Δ, AuxNs6552 D.X 1 z (aux_decl_190 D) Δ := by
  obtain ⟨c, aux_sym_9439⟩ := aux_sym_9439 D s D.n
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nz
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_3389.ne'
  refine ⟨((aux_sym_9261 D.L ℤ).det.natAbs + 2) ^ c * Y * p ^ aux_decl_190 D, fun j n P u li => (aux_sym_9439 D 1 ((aux_sym_9261 D.L ℤ).det.natAbs) Γ Y _ n _ s le_rfl
    ⟨⟨1, one_pos, Int.natAbs_pos.2 ((Int.cast_ne_zero (α := ℝ)).1 (aux_ne_zero_lem_904 (D := D))), fun i j => by rw [one_apply]; split_ifs <;> simp⟩, by simp, by simp,
      fun y m => (aux_eq_lem_8227 y).symm ▸ m, (Int.natCast_natAbs _).ge, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ L
    (fun a => aux_sym_3644 j (X i ^ (b * j) * P a) (add_one_mul b j ▸ (MvPolynomial.isHomogeneous_X_pow i _).mul (u a)))
    (Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun y => ?_))).trans ?_⟩
  · have := (ir _ _ ((aux_sym_7188.K.aux_decl_241 D).pow_mem (hz i) (b * j)) (aux_sym_7188.K.eval_of_mvpoly_complex_lem_15 (RingHom.id ℂ) hz (∑ a, t a • P a)) fun y m =>
      mul_left_cancel₀ (pow_ne_zero j (aux_sym_5035 y m)) (by
        simpa [Finset.mul_sum, mul_left_comm] using congrFun e ⟨y, m⟩)).resolve_left (fun o => pow_ne_zero _ hi (o _ aux_sym_10665.P.aux_sym_4150)) y y.2
    simpa using this
  · rw [mul_assoc _ (p ^ _), ← mul_pow]
    gcongr
    rw [mul_add]
    omega

end aux_sym_6671.aux_sym_10278.U
