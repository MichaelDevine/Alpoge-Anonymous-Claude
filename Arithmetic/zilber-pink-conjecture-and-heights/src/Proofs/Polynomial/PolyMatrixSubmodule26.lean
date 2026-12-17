import Proofs.Polynomial.PolyComplexTendstoNeZero
import Proofs.Polynomial.PolyMatrixRingHomEqZero
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.B
open Matrix Complex Filter Topology Metric
open aux_sym_9078 (ex)
open aux_sym_6671.N (AuxNs120 complexDef_122 auxDef_11238 aux_sym_8136)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_eq_lem_10405)
open aux_sym_6671.aux_sym_10665.Y (aux_decl_80 mono of_complex_lem_42 aux_lem_12298 aux_eq_lem_1009)
variable {D : AuxStruct54}

def AuxNs5826 (g : aux_sym_5046 D.n ℂ) (C : ℝ) (c : ℕ) : Prop := ∀ y ∈ D.X,
  (∀ γ, auxDef_4889 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.aux_sym_9256 (g * aux_sym_364 D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
    (∀ φ ∈ s, ∃ γ, auxDef_4889 D.L D.y₀ γ ∧ (φ = fun x => D.aux_sym_9256 (g * aux_sym_364 D γ) x.1) ∧ ‖D.aux_sym_9256 (g * aux_sym_364 D γ) y‖ ≤ T) →
      (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
abbrev aux_sym_6119 (M : ℕ) (g : aux_sym_5046 D.n ℂ) : Type := {φ : D.X → ℂ // ∃ γ ∈ D.aux_sym_5807 M, φ = fun x => D.aux_sym_9256 (g * aux_sym_364 D γ) x.1}
theorem aux_lem_1546 (γ δ : aux_sym_5527 D.n) : aux_sym_364 D (γ * δ) = aux_sym_364 D γ * aux_sym_364 D δ := aux_sym_2281.B.aux_eq_lem_4990 γ δ
theorem aux_sym_5278 : aux_sym_364 D 1 = 1 := aux_sym_2281.B.aux_eq_lem_9070

theorem aux_sym_5695 (cn : auxDef_10560) (lv : F.aux_sym_3085) (aux_sym_10448 : complexDef_162) (M : ℕ) {g : aux_sym_5046 D.n ℂ} {C : ℝ} {c : ℕ} (h : AuxNs5826 g C c) :
    ∃ (ι : Type) (G : ι → aux_sym_5046 D.n ℂ) (i₁ : ι), (∀ y ∈ D.X, D.aux_sym_9256 (G i₁) y = D.aux_sym_9256 g y ∧ ∀ i, D.aux_sym_9256 (G i) y ≠ 0) ∧
      ∀ k, 2 * c + 2 ≤ k → D.AuxStruct153 M k (fun y => ∑' i, 1 / D.aux_sym_9256 (G i) y ^ k) ∧
        ∀ y ∈ D.X, Summable fun i => ‖1 / D.aux_sym_9256 (G i) y ^ k‖ := by
  choose γ hγ eγ using fun φ : aux_sym_6119 M g => φ.2
  have ia := fun δ (h : δ ∈ D.aux_sym_5807 M) => (((lv D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (aux_eq_lem_10405 (ia δ h)).1 y hy _ ((aux_eq_lem_10405 (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((aux_eq_lem_10405 (ia δ h)).2.2 y hy).1
  refine ⟨_, fun i => g * aux_sym_364 D (γ i), ⟨_, 1, one_mem _, rfl⟩, fun y hy => ⟨?_, fun i e => ?_⟩, fun k hk => ?_⟩
  · refine (ev _ y hy).trans ?_
    show D.aux_sym_9256 (g * aux_sym_364 D 1) y = _
    rw [aux_sym_5278, mul_one]
  · have := (h y hy).1 _ (ia _ (hγ i))
    rw [show D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y = 0 from e, norm_zero, mul_zero] at this
    exact absurd this (by norm_num)
  obtain ⟨s1, s2⟩ := aux_sym_10448 D _ (fun i => g * aux_sym_364 D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1
    one_pos).elim fun _ h => (h y rfl).1⟩
  obtain ⟨r, aux_sym_9299⟩ : ∃ r : ∀ δ ∈ D.aux_sym_5807 M, aux_sym_6119 M g → aux_sym_6119 M g, ∀ δ h i, ∀ x ∈ D.X,
      D.aux_sym_9256 (g * aux_sym_364 D (γ (r δ h i))) x = D.aux_sym_9256 (g * aux_sym_364 D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, aux_sym_9299 _ _ _ _ x.2, aux_lem_1546, ← mul_assoc, (co δ' h' _ x.2).2.1, aux_sym_9299 _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← aux_lem_1546, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.aux_sym_9256 (g * aux_sym_364 D (γ i)) (aux_sym_47 δ y) ^ k = D.aux_sym_9256 (aux_sym_364 D δ) y ^ k * ∑' i, 1 / D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, aux_sym_9299 _ _ _ _ hy, aux_lem_1546, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

theorem val (aux_sym_1524 : auxDef_11238) (cn : auxDef_10560) (lv : F.aux_sym_3085) (aux_sym_10448 : complexDef_162) (M : ℕ) {g : aux_sym_5046 D.n ℂ} {C : ℝ} {c : ℕ} (h : AuxNs5826 g C c)
    (a : D.AuxNs3719) (hg : ∀ z, D.aux_sym_68 D.y₀ * g * D.e2 (a.aux_sym_4347 z) = D.aux_sym_68 D.y₀ * g) {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) :
    ∃ k f l, 0 < k ∧ D.AuxStruct153 M k f ∧ l ≠ 0 ∧ ∀ y : ℝ → aux_sym_3583 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.aux_sym_1065 (a.aux_sym_4347 fun _ => I * t) x (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.aux_sym_9256 (D.e2 (a.aux_sym_4347 fun _ => I * t)) x ^ k) atTop (𝓝 l) := by
  obtain ⟨ι, G, i₁, h1, h2⟩ := aux_sym_5695 cn lv aux_sym_10448 M h
  choose p hp using fun i => aux_decl_80 a (G i) 1 x
  have hp : ∀ i ζ, (p i).eval ζ = D.aux_sym_9256 (G i * D.e2 (a.aux_sym_4347 fun _ => ζ)) x := fun i ζ => (hp i ζ).trans (by
    rw [show (ζ • 1 : Fin a.m → ℂ) = fun _ => ζ from funext fun _ => mul_one ζ])
  choose l hl using fun i => aux_decl_25 (p i)
  have co := fun z y t => (cn D).1 _ (of_complex_lem_42 aux_sym_1524 a z) x hx y t
  have ne : ∀ i (ζ : ℂ), 0 ≤ ζ.im → (p i).eval ζ ≠ 0 := fun i ζ hζ => by
    obtain ⟨y, t⟩ := a.pos (fun _ => ζ) (fun _ => hζ) x hx
    rw [hp, (co _ y t).2.1]
    exact mul_ne_zero ((h1 y t.1).2 i) (co _ y t).1
  have aux_sym_2926 : ∀ t : ℝ, 0 ≤ t → ∀ i, ‖((p i).eval (I * t))⁻¹‖ ≤ ‖D.aux_sym_9256 (G i) x‖⁻¹ := fun t ht i => by
    have := mono ((p i).comp (Polynomial.X * Polynomial.C (t : ℂ))) fun ζ hζ => by
      rw [Polynomial.eval_comp]
      exact ne i _ (by simpa using mul_nonneg ht hζ)
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, zero_mul] at this
    rw [hp i 0, show (a.aux_sym_4347 fun _ => 0) = 0 by simp [AuxStruct54.AuxNs3719.aux_sym_4347], aux_eq_lem_1009, mul_one] at this
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 ((h1 x hx).2 i)) this
  have nm : ∀ k i, ‖D.aux_sym_9256 (G i) x‖⁻¹ ^ k = ‖1 / D.aux_sym_9256 (G i) x ^ k‖ := fun k i => by
    rw [one_div, norm_inv, norm_pow, inv_pow]
  have l1 : l i₁ ≠ 0 := by
    rw [tendsto_nhds_unique (hl i₁) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      congrArg Inv.inv (show D.aux_sym_9256 g x = _ from ?_)))]
    · exact inv_ne_zero ((h1 x hx).1 ▸ (h1 x hx).2 i₁)
    · obtain ⟨y, t⟩ := a.pos (fun _ => I * t) (fun _ => by simpa using ht) x hx
      rw [hp, (co _ y t).2.1, (h1 y t.1).1, ← (co _ y t).2.1, AuxStruct54.aux_sym_9256, AuxStruct54.aux_sym_9256, ← mul_assoc (D.aux_sym_68 D.y₀), hg]
  obtain ⟨m, hm⟩ := aux_sym_9569 l (2 * c + 2) (Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto (hl i).norm ((eventually_ge_atTop 0).mono fun t ht => aux_sym_2926 t ht i))
      _).trans_eq (nm _ i)) ((h2 _ le_rfl).2 x hx)) l1
  obtain ⟨f1, f2⟩ := h2 (2 * c + 2 + m) (Nat.le_add_right _ _)
  refine ⟨_, _, _, by omega, f1, hm, fun y hy => (tendsto_tsum_of_dominated_convergence (f2 x hx)
    (fun i => (hl i).pow _) ((eventually_ge_atTop 0).mono fun t ht i => ?_)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => ?_)⟩
  · rw [norm_pow, ← nm]
    exact pow_le_pow_left₀ (norm_nonneg _) (aux_sym_2926 t ht i) _
  · refine Eq.trans (tsum_congr fun i => ?_) tsum_div_const
    rw [hp, (co _ _ (hy t ht)).2.1, inv_pow, mul_pow, div_div, one_div]

theorem aux_sym_1523 (M : ℕ) (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [ex, norm_exp, show 2 * (Real.pi : ℂ) * I * (z / (2 * M)) = ((Real.pi / M : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul]
  simp

theorem aux_sym_3679 (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) (cn : auxDef_10560) (aux_sym_6249 : aux_sym_4547) {M : ℕ} (M0 : 0 < M) (a : D.AuxNs3719) {x₀ : aux_sym_3583 D.n ℝ}
    (hx : x₀ ∈ D.X) {k f} {l : ℂ} (hf : D.AuxStruct153 M k f) (aux_sym_7933 : l ≠ 0)
    (h : ∀ y : ℝ → aux_sym_3583 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.aux_sym_1065 (a.aux_sym_4347 fun _ => I * t) x₀ (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.aux_sym_9256 (D.e2 (a.aux_sym_4347 fun _ => I * t)) x₀ ^ k) atTop (𝓝 l)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, R ≤ (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y →
      ‖l‖ / 2 * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ^ k ≤ ‖f y‖ := by
  obtain ⟨η, aux_sym_5940, O, aux_sym_9003, aux_sym_6212, -, H⟩ := aux_sym_6249 D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  obtain ⟨Θ, aux_sym_5420, e, -⟩ := H k f hf
  have aux_sym_2337 : D.co D.y₀ x₀ ∈ O := aux_sym_6212 ⟨_, rfl, rfl⟩
  have aux_sym_1771 := (aux_sym_5420 (0, D.co D.y₀ x₀) ⟨mem_ball_self (Real.exp_pos _), aux_sym_2337⟩).continuousAt
  have pM : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have aux_sym_7413 : Tendsto (fun t : ℝ => Real.exp (-(Real.pi / M * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pM)
  choose! y hy using fun (t : ℝ) (ht : 0 ≤ t) => a.pos (fun _ => I * t) (fun _ => by simpa using ht) x₀ hx
  have v : Θ (0, D.co D.y₀ x₀) = l := by
    refine tendsto_nhds_unique ((aux_sym_1771.tendsto.comp ((tendsto_pi_nhds.2 fun _ => ?_ :
      Tendsto (fun (t : ℝ) (_ : Fin a.m) => ex (I * t / (2 * M))) atTop (𝓝 0)).prodMk_nhds tendsto_const_nhds)).congr'
        ((eventually_ge_atTop 0).mono fun t ht => ?_)) (h y hy)
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (aux_sym_7413.congr fun t => by rw [aux_sym_1523]; simp)
    · exact eq_div_of_mul_eq (pow_ne_zero _ ((cn D).1 _ (of_complex_lem_42 aux_sym_1524 a _) x₀ hx _ (hy t ht)).1)
        (e x₀ hx aux_sym_2337 (fun _ => I * t) _ (fun _ => by simpa using (neg_lt_zero.2 aux_sym_5940).trans_le ht) (hy t ht))
  have := aux_sym_1771.norm.eventually (lt_mem_nhds (show ‖l‖ / 2 < ‖Θ (0, D.co D.y₀ x₀)‖ from v ▸ half_lt_self (norm_pos_iff.2 (v ▸ aux_sym_7933))))
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, AB⟩ := eventually_prod_iff.1 this
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨R, aux_sym_7579, hR⟩ := ((eventually_ge_atTop 0).and (aux_sym_7413.eventually (gt_mem_nhds aux_sym_6612))).exists
  refine ⟨R, aux_sym_7579, ?_⟩
  filter_upwards [(((ch D).1 _ aux_sym_4150).1 x₀ hx).eventually (hB.and (aux_sym_9003.mem_nhds aux_sym_2337)), self_mem_nhdsWithin] with x b hX z y hz t
  rw [← e x hX b.2 z y (fun j => (neg_lt_zero.2 aux_sym_5940).trans_le (aux_sym_7579.trans (hz j))) t, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (AB (hr ?_) b.1).le (by positivity)
  rw [dist_zero_right, pi_norm_lt_iff aux_sym_6612]
  exact fun j => (aux_sym_1523 M _).trans_lt
    ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz j) pM.le))).trans_lt hR)

theorem comp (aux_sym_1524 : auxDef_11238) (a : D.AuxNs3719) {z z' : Fin a.m → ℂ} {x x' y} (hx : x ∈ D.X) (t : D.aux_sym_1065 (a.aux_sym_4347 z') x x') :
    D.aux_sym_1065 (a.aux_sym_4347 z) x' y ↔ D.aux_sym_1065 (a.aux_sym_4347 (z + z')) x y := by
  have := aux_lem_12298 aux_sym_1524 hx (of_complex_lem_42 aux_sym_1524 a z') t (y' := y) (of_complex_lem_42 aux_sym_1524 a z)
  rwa [← (aux_sym_1524 D).2.1] at this

def shift (hc : IsClosed D.X) (aux_sym_1524 : auxDef_11238) (a : D.AuxNs3719) {R : ℝ} (aux_sym_7579 : 0 ≤ R) {K : Set (aux_sym_3583 D.n ℝ)} (hK : IsCompact K)
    (s : K ⊆ a.K) : D.AuxNs3719 where
  m := a.m
  N := a.N
  K := {y | ∃ x ∈ K, D.aux_sym_1065 (a.aux_sym_4347 fun _ => I * R) x y}
  aux_sym_1588 := ⟨by
    obtain ⟨B, hB⟩ := a.aux_sym_2926
    have c1 : Continuous (aux_sym_135 : aux_sym_3583 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
    have c2 : Continuous D.aux_sym_905 := (aux_sym_2281.B.aux_sym_5248 D.L ℂ).continuous_of_finiteDimensional.comp c1
    have aux_sym_10146 : Continuous D.aux_sym_68 := (((c2.const_smul I).add (c2.pow 2)).const_smul (2 : ℂ)⁻¹).neg.congr fun _ => rfl
    have aux_sym_10046 : Continuous fun p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => aux_sym_135 p.2 - D.e2 (a.aux_sym_4347 fun _ => I * R) *ᵥ aux_sym_135 p.1 :=
      (c1.comp continuous_snd).sub (continuous_const.matrix_mulVec (c1.comp continuous_fst))
    have := ((hK.prod (isCompact_closedBall (-∑ j, (R / 2) • fun i => (a.N j i : ℝ)) B)).inter_right
      ((hc.preimage continuous_snd).inter (isClosed_eq ((aux_sym_10146.comp continuous_snd).matrix_mulVec aux_sym_10046) aux_sym_10046))).image
        continuous_snd
    refine (congrArg IsCompact (Set.ext fun y => ⟨?_, ?_⟩)).mp this
    · rintro ⟨p, ⟨m, t⟩, rfl⟩
      exact ⟨p.1, m.1, t⟩
    · rintro ⟨x, hx, t⟩
      refine ⟨(x, y), ⟨⟨hx, ?_⟩, t⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hB (fun _ => R) (fun _ => aux_sym_7579) x (s hx) y t, fun _ ⟨_, _, t⟩ => t.1⟩
  ind := a.ind
  aux_sym_1126 := a.aux_sym_1126
  pos := a.pos
  aux_sym_2926 := by
    obtain ⟨B, hB⟩ := a.aux_sym_2926
    refine ⟨B + ‖∑ j, (R / 2) • fun i => (a.N j i : ℝ)‖, fun t ht x' ⟨x, hx, t1⟩ y t2 => ?_⟩
    have aux_sym_9222 := (comp aux_sym_1524 a (z := fun j => I * t j) (a.aux_sym_1588.2 (s hx)) t1).1 t2
    rw [show ((fun j => I * t j) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * (t j + R : ℝ) from funext fun j => by
      simp [mul_add]] at aux_sym_9222
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (norm_sub_le _ _)) (add_le_add
      (hB (fun j => t j + R) (fun j => add_nonneg (ht j) aux_sym_7579) x (s hx) y aux_sym_9222) le_rfl)
    simp only [add_div, add_smul, Finset.sum_add_distrib]
    abel

theorem aux_sym_7924 (hc : Lie.aux_sym_8163) (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) (lv : F.aux_sym_3085) (cn : auxDef_10560) (h_step_5116 : subalgebraComplexDef_3) (aux_sym_10448 : complexDef_162) (aux_sym_6249 : aux_sym_4547) (sq : eventuallyNhdsFilterDef)
    (aux_sym_8191 : complexEventuallyNhdsDef_4) (aux_sym_4235 : complexDef_537) : auxDef_6114 := by
  intro D M P c U y₁ M0 c0 hU
  refine (aux_sym_3670 {y | y ∈ D.aux_sym_179 U y₁ ∧ D.aux_sym_22 P c y} {a : D.AuxNs3719 | a.K ⊆ D.aux_sym_179 U y₁ ∧ (∀ j, aux_sym_7755 (a.N j) ∈ U) ∧
    ∃ k f, 0 < k ∧ D.AuxStruct153 M k f ∧ AuxNs1402 a k f} AuxStruct54.AuxNs3719.set fun 𝒰 hS => ?_).imp fun 𝒞 h =>
      ⟨h.2.1, fun y a b => h.2.2 y ⟨a, b⟩, h.1⟩
  obtain ⟨a, b, x₀, h, pb, hN, h_step_42480, aux_sym_4435, -, ev⟩ := sq D P c U y₁ 𝒰 c0 hU hS
  obtain ⟨g, C, c', g1, g2⟩ := aux_sym_4235 D b x₀ h pb
  have hx := pb.mem.1
  choose ρ hρ using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((pb.top _).1 (hN j).2)
  obtain ⟨k, f, l, aux_sym_5270, hf, aux_sym_7933, aux_sym_4070⟩ := val aux_sym_1524 cn lv aux_sym_10448 M g2 a (fun z => by
    refine (congrArg (D.aux_sym_68 D.y₀ * g * D.e2 ·) (funext fun q => ?_)).trans (g1 fun i => ∑ j, z j * ρ j i)
    have : ∀ j, (a.N j q : ℂ) = ∑ i, ρ j i * (b.N i q : ℂ) := fun j => by
      simpa [aux_sym_8218, aux_sym_7755] using congrArg ofReal (congrFun (hρ j) q).symm
    simp only [AuxStruct54.AuxNs3719.aux_sym_4347, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm) hx
  obtain ⟨R, aux_sym_7579, aux_sym_10648⟩ := aux_sym_3679 ch aux_sym_1524 cn aux_sym_6249 M0 a hx hf aux_sym_7933 aux_sym_4070
  have up := fun x hx => a.pos (fun _ => I * R) (fun _ => by simpa using aux_sym_7579) x hx
  have co := fun x hx y t => (cn D).1 _ (of_complex_lem_42 aux_sym_1524 a fun _ => I * R) x hx y t
  have aux_sym_3336 : 0 < ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 fun _ => I * R)) x₀‖ := (up x₀ hx).elim fun y t => norm_pos_iff.2 (co _ hx y t).1
  have aux_sym_4629 : ContinuousOn (D.aux_sym_9256 (D.e2 (a.aux_sym_4347 fun _ => I * R))) D.X := by
    obtain ⟨φ, p1, p2⟩ := ((h_step_5116 D).2.1 (D.e2 (a.aux_sym_4347 fun _ => I * R))).1
    exact (p1.continuousOn.comp ((ch D).1 _ aux_sym_4150).1 (Set.mapsTo_image _ _)).congr p2
  obtain ⟨r, aux_sym_6612, hr⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall D.X).mem_iff.1
    (aux_sym_10648.and ((aux_sym_4629 x₀ hx).norm.eventually (lt_mem_nhds (half_lt_self aux_sym_3336))))
  obtain ⟨-, -, -, -, ws, -⟩ := aux_sym_8191 D a U y₁ hU fun j => (hN j).1
  refine ⟨shift (hc _ _ _ D.mem).2.2.2.1 aux_sym_1524 a aux_sym_7579 (a.aux_sym_1588.1.inter_left (isClosed_closedBall (x := x₀) (ε := r)))
    Set.inter_subset_right, ⟨fun y ⟨x, m, t⟩ => ws _ x y (h_step_42480 m.2) t, fun j => (hN j).1, k, f, aux_sym_5270, hf, _,
      mul_pos (half_pos (norm_pos_iff.2 aux_sym_7933)) (pow_pos (half_pos aux_sym_3336) k), fun x' ⟨x, m, t⟩ (z : Fin a.m → ℂ) y
        (hz : ∀ j : Fin a.m, 0 ≤ (z j).im) (t' : D.aux_sym_1065 (a.aux_sym_4347 z) x' y) => (?_ : _ * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x'‖ ^ k ≤ _)⟩,
    mem_of_superset (ev R _ (closedBall_mem_nhds x₀ aux_sym_6612)) fun y ⟨x, m, t, ht, tr⟩ => ?_⟩
  · have hX := a.aux_sym_1588.2 m.2
    obtain ⟨n1, aux_sym_6544⟩ := hr ⟨m.1, hX⟩
    refine le_trans ?_ (n1 _ y (fun j => by simpa using hz j) ((comp aux_sym_1524 a (z := z) hX t).1 t'))
    rw [(aux_sym_1524 D).2.1 a z fun _ => I * R, (co x hX x' t).2.1 (D.e2 (a.aux_sym_4347 z)), norm_mul, mul_pow, mul_assoc, mul_comm (_ ^ k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos aux_sym_3336).le aux_sym_6544.le k)
      (pow_nonneg (norm_nonneg _) k)) (half_pos (norm_pos_iff.2 aux_sym_7933)).le
  · obtain ⟨x', t'⟩ := up x (a.aux_sym_1588.2 m.2)
    refine ⟨fun j => t j - R, fun j => sub_nonneg.2 (ht j), x', ⟨x, m, t'⟩,
      (comp aux_sym_1524 a (z := fun j => I * (t j - R : ℝ)) (a.aux_sym_1588.2 m.2) t').2 ?_⟩
    rwa [show ((fun j => I * (t j - R : ℝ)) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * t j from funext fun j => by
      simp [mul_sub]]

theorem aux_sym_807 (sq : eventuallyNhdsFilterDef) : auxDef_2420 := fun D P c c0 =>
  (aux_sym_3670 {y | D.aux_sym_22 P c y} Set.univ AuxStruct54.AuxNs3719.set fun 𝒰 hS => by
    obtain ⟨a, -, x₀, -, -, -, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0 ⟨aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
      (mem_of_superset hS fun y h => ⟨⟨h.1, L.aux_lem_29828⟩, h⟩)
    exact ⟨a, trivial, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩).imp
      fun _ h => h.2

end aux_sym_6671.aux_sym_10665.B
