import Proofs.MvPolynomial.MvpolyPolyMatrixLe27
import Proofs.MvPolynomial.MvpolyPolyIdealLe9
import Proofs.Matrix.MatrixComplexFilter16
import Proofs.Matrix.MatrixLinIndepLinearMapLe
import Proofs.Matrix.MatrixLinearMapRingHomEq14
import Proofs.Matrix.MatrixComplexFilter8

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open MvPolynomial hiding funext
open Matrix Complex Filter Topology Metric aux_sym_6671.Z.AuxNs34 aux_sym_6671.aux_sym_2962.K
open aux_sym_6671.L (aux_sym_7426 aux_lem_25823 aux_lem_31058 aux_lem_8125)
open aux_sym_6671.aux_sym_2902 (aux_sym_10111 aux_sym_3653)
open aux_sym_6671.aux_sym_10665 (auxDef_10560 aux_sym_4497)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_10662)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2962 (aux_sym_120)
open aux_sym_6671.W (AuxNs79)
open aux_sym_9078.F (aux_sym_4243 aux_sym_138 aux_sym_3151)
variable {D : AuxStruct54} {M w r Δ k : ℕ} {x y : aux_sym_3583 D.n ℝ} {V : aux_sym_5898 D.n} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {f F : aux_sym_3583 D.n ℝ → ℂ} {g : aux_sym_5046 D.n ℝ}
  {B : Set (aux_sym_3583 D.n ℝ)} {β β' γ : aux_sym_5527 D.n}

theorem aux_sym_6354 (h : D.AuxStruct27 B x) (g : γ ∈ D.aux_sym_5807 3) (b : β ∈ D.aux_sym_5807 3) (m : aux_sym_47 γ x ∈ aux_sym_47 β '' B) : aux_sym_47 β '' B = aux_sym_47 γ '' B := by
  obtain ⟨y, n, e⟩ := m
  rw [← mul_inv_cancel_left β γ, L.aux_sym_10662, h.2 _ (mul_mem (inv_mem b) g) (by rwa [aux_sym_10662, ← e, aux_sym_3653])]
theorem aux_lem_20798 : IsClosed (D.aux_sym_179 V y) := (aux_lem_25823 _ _ _ D.mem).2.2.2.1.inter
  ((aux_sym_4713 V).closed_of_finiteDimensional.preimage (continuous_sub_right y))
theorem aux_sym_1398 (E : AuxNs79 D 3 w z Δ) (m : y ∈ D.X) : z y ≠ 0 := fun e => (E.aux_sym_722 y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
theorem norm_le_lem_233 (E : AuxNs79 D 3 w z Δ) (M0 : 0 < M) (h : D.AuxStruct153 M (w * k) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k :=
  let ⟨_, a, b, c⟩ := E.int M k f M0 h
  (norm_eval_ne_zero_of_mvpoly_lem_4 a fun m => (b m).1).imp fun _ e => ⟨e.1, fun y m => e.2 _ _ (aux_sym_1398 E m) (c y m)⟩
theorem aux_decl_367 (aux_sym_3939 : aux_sym_6671.F.compactDef_3) (h : D.aux_sym_5787 V y) (ge : D.AuxStruct27 (D.aux_sym_179 V y) x) :
    ∀ᶠ x' in 𝓝 x, x' ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 V y) → x' ∈ D.aux_sym_179 V y := by
  have fin := ((aux_sym_3939 D V y h).1 _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right
    (aux_lem_25823 _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y => IsClosed Y ∧ x ∉ Y)
  filter_upwards [closedBall_mem_nhds x one_pos, (eventually_all_finite fin).2 fun Y m =>
    m.2.1.isOpen_compl.eventually_mem m.2.2] with _ a b ⟨γ, u, x', m, e⟩
  by_contra n
  obtain ⟨U, -, c⟩ := aux_sym_8248 u h
  refine b (aux_sym_47 γ '' D.aux_sym_179 V y) ⟨⟨⟨γ, (((aux_lem_8125 D 3).1 γ).1 u).1, rfl⟩, _, ⟨x', m, e.symm⟩, a, e ▸ aux_sym_3705 u m.1⟩,
    c ▸ aux_lem_20798, fun s => n ?_⟩ ⟨x', m, e.symm⟩
  exact ((aux_sym_6354 ge (one_mem _) u (by rwa [aux_sym_10665.P.aux_sym_324])).trans (L.aux_sym_324 _)).le ⟨x', m, e.symm⟩
theorem aux_sym_10420 (red : auxDef_12687) (aux_sym_7538 : aux_sym_6671.F.auxDef_3095) (aux_sym_6762 : aux_sym_6671.F.auxDef_1449) (aux_sym_5791 : aux_sym_6671.F.aux_sym_10759) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (h : D.aux_sym_5787 V y) :
    ∃ j, ∃ χ ∈ aux_sym_98 D (D.aux_sym_5807 3) j, (∃ x ∈ D.aux_sym_179 V y, χ x ≠ 0) ∧ ∀ x ∈ D.aux_sym_179 V y, χ x ≠ 0 → D.AuxStruct27 (D.aux_sym_179 V y) x := by
  obtain ⟨y₀, -, ge⟩ := aux_sym_6762 D V y _ h isOpen_univ ⟨y, trivial, aux_mem_lem_725 h.1⟩
  obtain ⟨c, PP, c0, red⟩ := red D
  have fin := (PP.finite_toSet.biUnion fun P _ => aux_sym_7538 D P c V y c0 h).subset
    (Set.sep_subset _ fun Y => ∃ β ∈ D.aux_sym_5807 3, Y = aux_sym_47 β '' D.aux_sym_179 V y)
  obtain ⟨j, χ, a, b, e⟩ := aux_lem_117 (aux_sym_8744 D (D.aux_sym_5807 3)) (y := y₀) (((fin.prod fin).subset (Set.sep_subset _ fun p => p.1 ≠ p.2 ∧
      (p.1 ∩ p.2).Nonempty)).image fun p => aux_sym_1032 (D.aux_sym_5807 3) (p.1 ∩ p.2)) (by
    rintro _ ⟨⟨_, _⟩, ⟨⟨⟨-, β, u, rfl⟩, -, β', u', rfl⟩, ne, x, m, m'⟩, rfl⟩
    have n : y₀ ∉ aux_sym_1032 (D.aux_sym_5807 3) (aux_sym_47 β '' D.aux_sym_179 V y ∩ aux_sym_47 β' '' D.aux_sym_179 V y) := fun ⟨γ, v, x', s, e⟩ => ne
      ((aux_sym_6354 ge (inv_mem v) u (by rw [e, aux_sym_3653]; exact s.1)).trans
        (aux_sym_6354 ge (inv_mem v) u' (by rw [e, aux_sym_3653]; exact s.2)).symm)
    obtain ⟨U, a, e⟩ := aux_sym_8248 u h
    obtain ⟨U', a', e'⟩ := aux_sym_8248 u' h
    dsimp only at m m' ⊢
    rw [e] at m
    rw [e'] at m'
    rw [e, e', ← aux_sym_122.aux_eq_lem_15017 m.2, ← aux_sym_122.aux_eq_lem_15017 m'.2, show D.aux_sym_179 U x ∩ D.aux_sym_179 U' x = D.aux_sym_179 (U ⊓ U') x from Set.ext fun s => by
      simp only [AuxStruct54.aux_sym_179, L.aux_eq_lem_7561, Set.mem_inter_iff, Set.mem_setOf_eq, Submodule.mem_inf]; tauto] at n ⊢
    exact aux_ne_zero_lem_1138 aux_sym_10261 al three_pos dvd_rfl (L.aux_lem_24833 ((aux_sym_5791 D _ _ a).1 x m).1 ((aux_sym_5791 D _ _ a').1 x m').1) ge.1.1 n)
  refine ⟨j, χ, a, ⟨y₀, ge.1, e⟩, fun x m n => ⟨m, fun γ u s => by_contra fun ne => n (b x ?_)⟩⟩
  obtain ⟨β, v, P, p, q⟩ := red x m.1
  have k : ∀ β' ∈ D.aux_sym_5807 3, aux_sym_47 β x ∈ aux_sym_47 β' '' D.aux_sym_179 V y → aux_sym_47 β' '' D.aux_sym_179 V y ∈ {Y ∈ ⋃ P ∈ (PP : Set (aux_sym_5527 D.n)),
      D.aux_sym_6206 (D.aux_sym_179 V y) {x | D.aux_sym_22 P c x} | ∃ β ∈ D.aux_sym_5807 3, Y = aux_sym_47 β '' D.aux_sym_179 V y} := fun β' v' t =>
    ⟨Set.mem_biUnion p ⟨⟨β', (((aux_lem_8125 D 3).1 β').1 v').1, rfl⟩, _, t, q⟩, β', v', rfl⟩
  have t : aux_sym_47 β x ∈ aux_sym_47 (β * γ⁻¹) '' D.aux_sym_179 V y := ⟨_, s, by rw [aux_sym_10662, aux_sym_3653]⟩
  refine ⟨_, ⟨(_, _), ⟨⟨k β v ⟨x, m, rfl⟩, k _ (mul_mem v (inv_mem u)) t⟩, fun e => ne ?_, _, ⟨x, m, rfl⟩, t⟩, rfl⟩,
    β⁻¹, inv_mem v, _, ⟨⟨x, m, rfl⟩, t⟩, (aux_sym_3653 β x).symm⟩
  have : aux_sym_47 (γ * β⁻¹) '' (aux_sym_47 β '' D.aux_sym_179 V y) = aux_sym_47 (γ * β⁻¹) '' (aux_sym_47 (β * γ⁻¹) '' D.aux_sym_179 V y) := congrArg _ e
  rwa [← L.aux_sym_10662, ← L.aux_sym_10662, inv_mul_cancel_right, show γ * β⁻¹ * (β * γ⁻¹) = 1 by group, L.aux_sym_324] at this

theorem norm_le_lem_292 (cn : auxDef_10560) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (c : AuxStruct68 D) (E : AuxNs79 D 3 w z Δ) (M0 : 0 < M) (a : D.AuxNs3719) (aux_sym_5026 : aux_sym_4497 D g)
    (fx : ∀ j, g *ᵥ aux_sym_8218 (aux_sym_7755 (a.N j)) = aux_sym_8218 (aux_sym_7755 (a.N j))) {k' f'} (aux_sym_5270 : 0 < k') (h' : D.AuxStruct153 M k' f') (lo : aux_sym_10665.AuxNs1402 a k' f')
    (h : D.AuxStruct153 M (w * k) f) : ∃ C : ℝ, ∀ x ∈ a.set, ‖aux_sym_120 D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k := by
  have aux_sym_1123 := a.aux_sym_1588.1.image (continuous_const.matrix_mulVec continuous_id : Continuous (g *ᵥ ·))
  have kX : (g *ᵥ ·) '' a.K ⊆ D.X := Set.image_subset_iff.2 fun x m => aux_sym_5026.2 x (a.aux_sym_1588.2 m)
  obtain ⟨η, aux_sym_5940, O, -, h_step_6741, -, ext⟩ := aux_sym_6249 D M a _ M0 aux_sym_1123 kX
  obtain ⟨Θ, aux_sym_5420, e, -⟩ := ext _ f h
  obtain ⟨C₁, h1⟩ := ((isCompact_closedBall 0 1).prod (aux_sym_1123.image_of_continuousOn (((L.aux_lem_6194 D).1 _ aux_sym_10665.P.aux_sym_4150).1.mono kX))
    ).exists_bound_of_continuousOn (aux_sym_5420.continuousOn.mono (Set.prod_mono (closedBall_subset_ball
      (Real.one_lt_exp_iff.2 (by positivity))) h_step_6741))
  obtain ⟨C₂, h2⟩ := a.aux_sym_1588.1.exists_bound_of_continuousOn (((aux_sym_10665.P.continuous_lem_21 c (aux_sym_10665.P.mem_of_complex_lem_2 cn (g.map ofReal)).1).mono
    a.aux_sym_1588.2).inv₀ fun x m => (aux_sym_7843 cn aux_sym_5026 (a.aux_sym_1588.2 m)).1)
  obtain ⟨C₃, aux_sym_10146, h3⟩ := norm_le_lem_233 E M0 (mul_comm k' w ▸ aux_sym_7250 h' w)
  obtain ⟨ε, ε0, lo⟩ := lo
  refine ⟨C₁ * (C₂ ^ (w * k) * (C₃ / ε ^ w + 1) ^ k), ?_⟩
  rintro x ⟨t, t0, x₀, m, tr⟩
  have m0 := a.aux_sym_1588.2 m
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  have aux_sym_8030 := aux_sym_10665.Y.of_complex_lem_42 L.aux_lem_11768 a fun j => I * t j
  have aG := Z.aux_sym_4567.aux_lem_24750 aux_sym_5026.1
  have cm : g.map ofReal * D.e2 (a.aux_sym_4347 fun j => I * t j) = D.e2 (a.aux_sym_4347 fun j => I * t j) * g.map ofReal := by
    have := Z.aux_sym_4567.eq_of_complex_lem_560 aG (mul_nonsing_inv _ aG.1) (a.aux_sym_4347 fun j => I * t j)
    rw [show g.map ofReal *ᵥ a.aux_sym_4347 (fun j => I * t j) = a.aux_sym_4347 fun j => I * t j by
      rw [AuxStruct54.AuxNs3719.aux_sym_4347, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, show (fun i => (a.N j i : ℂ)) = aux_sym_135 (aux_sym_8218 (aux_sym_7755 (a.N j))) from funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755],
        ← L.eq_of_matrix_lem_759, fx]] at this
    exact (nonsing_inv_mul_cancel_right _ _ aG.1).symm.trans (congrArg (· * _) ((mul_assoc _ _ _).trans this.symm))
  have t1 := (aux_sym_10665.Y.aux_lem_12298 L.aux_lem_11768 m0 aux_sym_8030 tr aG).1 (Z.aux_sym_4567.aux_lem_4067 aux_sym_5026 tr.1)
  have aux_sym_7167 := ((cn D).1 _ aux_sym_8030 _ m0 _ tr).2.1 (g.map ofReal)
  rw [cm] at t1 aux_sym_7167
  rw [(aux_sym_7843 cn aux_sym_5026 m0).2] at aux_sym_7167
  have e1 := e _ (aux_sym_5026.2 _ m0) (h_step_6741 ⟨_, ⟨x₀, m, rfl⟩, rfl⟩) _ _ (fun j => (neg_lt_zero.2 aux_sym_5940).trans_le (im j))
    ((aux_sym_10665.Y.aux_lem_12298 L.aux_lem_11768 m0 aG (Z.aux_sym_4567.aux_lem_4067 aux_sym_5026 m0) aux_sym_8030).2 t1)
  have aux_sym_8407 := h1 (fun j => aux_sym_9078.ex (I * t j / (2 * M)), D.co D.y₀ (g *ᵥ x₀)) ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (Z.aux_sym_9554.aux_lem_3669 M (t j)).trans_le (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by have := t0 j; positivity)))), _, ⟨x₀, m, rfl⟩, rfl⟩
  have aux_sym_5404 := (pow_le_pow_left₀ (by positivity) (lo x₀ m _ x im tr) w).trans ((norm_pow _ _).ge.trans (h3 x tr.1))
  have aux_sym_9087 : ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 fun j => I * t j)) x₀‖ ^ w ≤ (C₃ / ε ^ w + 1) * ‖z x‖ := by
    have p : 0 ≤ C₃ / ε ^ w := by positivity
    refine le_of_pow_le_pow_left₀ aux_sym_5270.ne' (by positivity) ?_
    rw [mul_pow, ← le_div_iff₀' (by positivity), pow_right_comm, mul_div_right_comm] at aux_sym_5404
    rw [mul_pow]
    exact aux_sym_5404.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left p) aux_sym_5270.ne')) (by positivity))
  unfold aux_sym_120
  rw [← e1, mul_div_assoc, ← div_pow, (div_eq_div_iff (aux_sym_7843 cn aux_sym_5026 tr.1).1 (aux_sym_7843 cn aux_sym_5026 m0).1).2 (aux_sym_7167.trans (mul_comm _ _)),
    div_eq_inv_mul, norm_mul, norm_pow, norm_mul, mul_pow, mul_assoc, mul_assoc, ← mul_pow (C₃ / ε ^ w + 1), pow_mul ‖D.aux_sym_9256 _ x₀‖]
  exact mul_le_mul aux_sym_8407 (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h2 x₀ m) _) (pow_le_pow_left₀ (by positivity) aux_sym_9087 k)
    (by positivity) (pow_nonneg ((norm_nonneg _).trans (h2 x₀ m)) _)) (by positivity) ((norm_nonneg _).trans aux_sym_8407)

def AuxNs236 (M w k : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (B : Set (aux_sym_3583 D.n ℝ)) (F : aux_sym_3583 D.n ℝ → ℂ) : Prop := F ∈ D.aux_sym_4913 ∧
  (∀ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ '' B = B → ∀ y ∈ D.X, F (aux_sym_47 γ y) = D.aux_sym_9256 (γ.1.map Int.cast) y ^ (w * k) * F y) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, D.AuxStruct27 B x → ‖F x‖ ≤ C * ‖z x‖ ^ k
theorem aux_sym_1319 (cn : auxDef_10560) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (aux_sym_1945 : aux_sym_10665.Y.auxDef_4987) (aux_sym_6786 : aux_sym_10665.complexEventuallyNhdsDef_4) (c : AuxStruct68 D) (E : AuxNs79 D 3 w z Δ) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M)
    (n : D.aux_sym_5787 V y) (aux_sym_5026 : aux_sym_4497 D g) (fx : ∀ v ∈ aux_sym_4713 V, g *ᵥ v = v)
    (cm : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_47 γ '' D.aux_sym_179 V y = D.aux_sym_179 V y → g * aux_sym_7426 ℝ γ = aux_sym_7426 ℝ γ * g) (h : D.AuxStruct153 M (w * k) f) :
    AuxNs236 M w k z (D.aux_sym_179 V y) (aux_sym_120 D g (w * k) f) := by
  have law := fun γ (u : γ ∈ D.aux_sym_5807 M) s x (m : x ∈ D.X) => aux_eq_lem_7745 cn aux_sym_5026 aux_sym_5026 u (cm γ (aux_sym_10111 aux_sym_7414 u) s) (h.2 γ u) m
  obtain ⟨𝒞, fin, aux_sym_5928, lo⟩ := aux_sym_1945 D M V y M0 n
  choose! C hC using fun a (m : a ∈ 𝒞) => show ∃ C : ℝ, ∀ x ∈ a.set, ‖aux_sym_120 D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k from
    let ⟨_, b, _, _, aux_sym_5270, h', l⟩ := lo a m; norm_le_lem_292 cn aux_sym_6249 c E M0 a aux_sym_5026 (fun j => fx _ (L.aux_sym_7515 (b j))) aux_sym_5270 h' l h
  obtain ⟨C₀, h0⟩ := (fin.image C).bddAbove
  refine ⟨aux_mem_lem_2018 cn aux_lem_25823 aux_lem_31058 c aux_sym_5026 h.1, law, max C₀ 0, le_max_right _ _, fun x ge => ?_⟩
  obtain ⟨γ, u, a, m, s⟩ := aux_sym_5928 x ge.1
  have b := (hC a m _ s).trans (mul_le_mul_of_nonneg_right ((h0 ⟨a, m, rfl⟩).trans (le_max_left _ 0)) (by positivity))
  obtain ⟨t, -, x₀, m0, tr⟩ := s
  obtain ⟨_, _, -, -, aux_sym_6786, -⟩ := aux_sym_6786 D a V y n (lo a m).2.1
  rw [law γ u (ge.2 γ (aux_sym_10111 aux_sym_7414 u) (aux_sym_6786 _ _ _ ((lo a m).1 m0) tr)) x ge.1.1, show z (aux_sym_47 γ x) = D.aux_sym_9256 (γ.1.map Int.cast) x ^ w • z x from
    funext fun i => (E.aux_sym_4243 i).2 γ (aux_sym_10111 aux_sym_7414 u) x ge.1.1, norm_mul, norm_smul, mul_pow, pow_mul, norm_pow, mul_left_comm] at b
  exact le_of_mul_le_mul_left b (pow_pos (norm_pos_iff.2 (pow_ne_zero _
    (aux_sym_10665.P.aux_sym_8275 cn (((aux_lem_8125 D M).1 γ).1 u).1 ge.1.1).1)) k)

theorem aux_lem_8280 (aux_sym_5355 : aux_sym_298.auxDef_229) (aux_sym_4565 : Z.AuxNs3713) (ry : Z.mvpolyIdealComplexDef_39) (ib : Z.mvpolyPolyIdealDef_3) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (aux_sym_3939 : aux_sym_6671.F.compactDef_3)
    (c : AuxStruct68 D) (E : AuxNs79 D 3 w z Δ) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (n : D.aux_sym_5787 V y) (ir : AuxNs4805 (aux_sym_98 D (D.aux_sym_5807 M)) (D.aux_sym_179 V y)) {j χ y₀}
    (c1 : χ ∈ aux_sym_98 D (D.aux_sym_5807 M) j) (aux_sym_3129 : y₀ ∈ D.aux_sym_179 V y) (c2 : χ y₀ ≠ 0) (aux_sym_10146 : ∀ x ∈ D.aux_sym_179 V y, χ x ≠ 0 → D.AuxStruct27 (D.aux_sym_179 V y) x)
    (h : AuxNs236 M w k z (D.aux_sym_179 V y) F) : ∃ j, ∃ H ∈ aux_sym_98 D (D.aux_sym_5807 M) j, ∃ G ∈ aux_sym_98 D (D.aux_sym_5807 M) (j + w * k), (∃ x ∈ D.aux_sym_179 V y, H x ≠ 0) ∧
      ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ x ∈ D.aux_sym_179 V y, H x ≠ 0 → G x = F x * H x ∧
        ∀ t : ℂ, P.eval₂ (eval (t • z x)) (t ^ k * F x) = 0 := by
  obtain ⟨_, θ, 𝒯, b⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 b
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.aux_sym_5355.2.1.ne'
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D c
  obtain ⟨hF, law, C, C0, aux_sym_2926⟩ := h
  have aux_sym_768 : D.aux_sym_179 V y ⊆ D.X := fun _ a => a.1
  have lc := fun x => aux_decl_367 (x := x) aux_sym_3939 n
  have aux_sym_8367 := (al D M _ θ 𝒯 M0 aux_sym_7414 b V y n).1
  generalize D.aux_sym_179 V y = B at *
  have aux_sym_8275 : ∀ i, (z · i) ∈ aux_sym_98 D (D.aux_sym_5807 M) w := fun i => aux_subset_lem_152 (aux_sym_10111 aux_sym_7414) (E.aux_sym_4243 i)
  have aux_sym_6746 := G.aux_sym_5355.2.2
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 (b.model.ne _ (aux_sym_768 aux_sym_3129))
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (aux_sym_1398 E (aux_sym_768 aux_sym_3129))
  obtain ⟨T, hT, aux_sym_6544⟩ := b.model.aux_sym_4076 _ (aux_sym_768 aux_sym_3129)
  obtain ⟨⟨pr, hz, -⟩, aux_sym_5555⟩ := ((aux_sym_5555 _ _ _ θ 𝒯 b.model).2 c₀).imp (fun a => a _ aux_sym_8367 ⟨y₀, aux_mem_lem_2483 aux_sym_3129, n0⟩) fun a =>
    (a (aux_sym_3151 θ c₀ (aux_sym_1032 (D.aux_sym_5807 M) B)) (vanishingIdeal_anti_mono (Set.image_mono fun x m => ⟨(aux_iff_lem_658.1 aux_sym_8367.1).1 m.1, m.2⟩))).1
  rw [hz] at aux_sym_5555
  have aux_sym_10578 : ∀ x ∈ B, θ x c₀ ≠ 0 → aux_sym_138 θ c₀ x ∈ zeroLocus ℂ (aux_sym_3151 θ c₀ (aux_sym_1032 (D.aux_sym_5807 M) B)) := fun x m a p q =>
    q _ ⟨x, ⟨aux_mem_lem_2483 m, a⟩, rfl⟩
  have toP : ∀ j, ∀ f ∈ aux_sym_98 D (D.aux_sym_5807 M) ((K + 1) * j), ∃ p : MvPolynomial _ ℂ, p.IsHomogeneous j ∧
      ∀ x ∈ D.X, eval (aux_sym_138 θ c₀ x) p = (θ x c₀)⁻¹ ^ j * f x := fun j f a =>
    (G.full j f a).imp fun p q => ⟨q.1, fun x m => by rw [aux_eq_lem_8349, aux_eq_lem_10476 q.1, q.2 x m]⟩
  obtain ⟨p, -, hp⟩ := toP j _ (mul_comm j (K + 1) ▸ aux_sym_9569 G.aux_sym_8744 c1 (K + 1))
  choose A a1 a2 using fun i => toP w _ (mul G.aux_sym_8744 (aux_sym_9569 G.aux_sym_8744 (aux_sym_8275 i₀) K) (aux_sym_8275 i) (by ring))
  obtain ⟨l, hl⟩ : ∃ l : aux_sym_3583 D.n ℝ → ℂ, ∀ x, l x = (θ x c₀)⁻¹ ^ w * z x i₀ ^ K := ⟨_, fun _ => rfl⟩
  replace a2 : ∀ x ∈ D.X, (fun i => eval (aux_sym_138 θ c₀ x) (A i)) = l x • z x := fun x m => funext fun i => by
    rw [a2 i x m, ← mul_assoc, ← hl]; rfl
  have aux_sym_8060 : ∀ u ∈ zeroLocus ℂ (aux_sym_3151 θ c₀ (aux_sym_1032 (D.aux_sym_5807 M) B)), eval u (p * ∏ i ∈ T, MvPolynomial.X i) ≠ 0 →
      ∃ x, D.AuxStruct27 B x ∧ θ x c₀ ≠ 0 ∧ aux_sym_138 θ c₀ x = u := fun u m a => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at a
    obtain ⟨_, ⟨γ, v, x, s, rfl⟩, e, rfl⟩ := aux_sym_5555 u m ⟨T, hT, a.2⟩
    have q := aux_lem_1605 b v (aux_sym_768 s)
    rw [aux_lem_28525 q, hp x (aux_sym_768 s)] at a
    exact ⟨x, aux_sym_10146 x s (ne_zero_pow K.succ_ne_zero (right_ne_zero_of_mul a.1)), (aux_lem_28682 q c₀).1 e, (aux_lem_28525 q).symm⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x, D.AuxStruct27 B x → θ x c₀ ≠ 0 → ∀ x' ∈ B, θ x' c₀ ≠ 0 → aux_sym_138 θ c₀ x' = aux_sym_138 θ c₀ x →
      Φ (aux_sym_138 θ c₀ x) = l x' ^ k * F x' := by
    choose! σ s1 s2 aux_sym_7098 using fun u (h : ∃ x, D.AuxStruct27 B x ∧ θ x c₀ ≠ 0 ∧ aux_sym_138 θ c₀ x = u) => h
    refine ⟨fun u => l (σ u) ^ k * F (σ u), fun x a a' x' m m' e => ?_⟩
    have t1 := s1 _ ⟨x, a, a', rfl⟩
    obtain ⟨γ, v, rfl⟩ := (b.sep _ (aux_sym_768 t1.1) _ (aux_sym_768 m)).1 (aux_sym_4935 (s2 _ ⟨x, a, a', rfl⟩) m'
      (congrFun (e.trans (aux_sym_7098 _ ⟨x, a, a', rfl⟩).symm)))
    beta_reduce
    generalize σ (aux_sym_138 θ c₀ x) = s at *
    have e1 : θ (aux_sym_47 γ s) c₀ = _ * θ s c₀ := (aux_sym_6746 c₀).2 γ v s (aux_sym_768 t1.1)
    have e2 : z (aux_sym_47 γ s) i₀ = _ * z s i₀ := (aux_sym_8275 i₀).2 γ v s (aux_sym_768 t1.1)
    have aux_sym_9461 := ne_zero_pow K.succ_ne_zero (left_ne_zero_of_mul (e1.symm.trans_ne m'))
    rw [law γ v (t1.2 γ (aux_sym_10111 aux_sym_7414 v) m) s (aux_sym_768 t1.1), ← mul_assoc, pow_mul, ← mul_pow, hl, hl, e1, e2]
    generalize D.aux_sym_9256 (γ.1.map Int.cast) s = J at aux_sym_9461
    congr 2
    rw [mul_inv, mul_pow, mul_pow, inv_pow (J ^ (K + 1)), pow_right_comm J (K + 1), pow_succ (J ^ w)]
    have := pow_ne_zero w aux_sym_9461
    generalize J ^ w = J' at this
    field_simp
  have aux_sym_6964 : ∀ x, D.AuxStruct27 B x → θ x c₀ ≠ 0 → ‖Φ (aux_sym_138 θ c₀ x)‖ ≤ C * ‖fun i => eval (aux_sym_138 θ c₀ x) (A i)‖ ^ k := fun x a a' => by
    rw [hΦ x a a' x a.1 a' rfl, a2 x (aux_sym_768 a.1), norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (aux_sym_2926 x a) (by positivity)
  obtain ⟨C', hC'⟩ := aux_sym_4590 a1
  obtain ⟨α, β, h_step_31829, hβ⟩ := ry _ _ (p * ∏ i ∈ T, MvPolynomial.X i) Φ (w * k) (C * C' ^ k) pr (fun q => by
      have : eval (aux_sym_138 θ c₀ y₀) (p * ∏ i ∈ T, MvPolynomial.X i) = 0 := aux_sym_10578 y₀ aux_sym_3129 n0 _ q
      simp only [map_mul, map_prod, eval_X, hp _ (aux_sym_768 aux_sym_3129)] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero n0)) (pow_ne_zero _ c2)) (Finset.prod_ne_zero_iff.2 fun i s =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 aux_sym_6544 i s) n0) this) fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := aux_sym_8060 u m a
    refine ⟨(aux_sym_6964 x s1 s2).trans (by
      rw [mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC' _) k) C0), ?_⟩
    obtain ⟨v, mv, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x (aux_sym_768 s1.1)).1, (c.bij.2 x (aux_sym_768 s1.1)).2.1⟩
    obtain ⟨ψ, p1, p2, aux_sym_838⟩ := aux_sym_4565 D M _ θ 𝒯 M0 aux_sym_7414 b c c₀ v mv s2
    have aux_sym_5420 := fun f (o : D.aux_sym_8435 f) => (aux_sym_5811 f).1 o v mv
    have t := p1.continuousAt.tendsto
    rw [p2.self_of_nhds] at t
    refine ⟨fun u => l (c.pt (ψ u)) ^ k * F (c.pt (ψ u)), AnalyticAt.comp_of_eq (g := fun v => l (c.pt v) ^ k * F (c.pt v))
      (by simp only [hl]; exact (((((aux_sym_5420 _ (aux_sym_6746 c₀).1.1).inv s2).pow w).mul ((aux_sym_5420 _ (aux_sym_8275 i₀).1.1).pow K)).pow k).mul (aux_sym_5420 _ hF.1))
      p1 p2.self_of_nhds, ?_⟩
    filter_upwards [aux_sym_838, (continuous_eval _).continuousAt.eventually_ne a, t.eventually (c.op.1.eventually_mem mv),
      t.eventually ((aux_sym_5420 _ (aux_sym_6746 c₀).1.1).continuousAt.eventually_ne s2),
      ((c.aux_sym_5420.1 v mv).continuousAt.tendsto.comp t).eventually (lc _ s1)] with u aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065 aux_sym_3922
    obtain ⟨x, r1, r2, rfl⟩ := aux_sym_8060 u aux_sym_3922 aux_sym_1492
    have e := aux_sym_1323 ⟨x, aux_sym_768 r1.1, r2, rfl⟩
    obtain ⟨γ, o, e'⟩ := (b.sep _ (aux_sym_768 r1.1) _ (c.bij.1 _ aux_sym_4257).1).1 (aux_sym_4935 r2 aux_sym_9620 (congrFun e))
    exact hΦ x r1 r2 _ (aux_sym_4065 ⟨γ, aux_sym_10111 aux_sym_7414 o, x, r1.1, e'⟩) aux_sym_9620 e
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_7285 (a := α) (k := k) ib pr h_step_31829 A C0 fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := aux_sym_8060 u m (hβ u m a).1
    exact (hβ _ m a).2 ▸ aux_sym_6964 x s1 s2
  obtain ⟨aux_sym_696, fa, aux_sym_8407, aux_sym_6691⟩ := aux_sym_6613 G.aux_sym_8744 aux_sym_6746 c₀ α
  obtain ⟨aux_sym_2733, fb, aux_sym_5404, aux_sym_9087⟩ := aux_sym_6613 G.aux_sym_8744 aux_sym_6746 c₀ β
  have hH := mul G.aux_sym_8744 (aux_sym_9569 G.aux_sym_8744 (aux_sym_6746 c₀) (aux_sym_696 + 1)) (aux_sym_9569 G.aux_sym_8744 (aux_sym_8275 i₀) (K * k + 1)) rfl
  refine ⟨_, _, mul G.aux_sym_8744 aux_sym_5404 hH rfl, _, mul G.aux_sym_8744 aux_sym_8407 (mul G.aux_sym_8744 (aux_sym_9569 G.aux_sym_8744 (aux_sym_6746 c₀) (aux_sym_2733 + 1 + w * k)) (aux_sym_8275 i₀) rfl) (by ring),
    by_contra fun s => (ir.2 _ _ _ aux_sym_5404 _ hH fun x m => by_contra fun e => s ⟨x, m, e⟩).elim (fun e => h_step_31829 ?_)
      fun e => mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ n1) (e y₀ aux_sym_3129), Q, aux_sym_1323, fun x m a => ?_⟩
  · rintro _ ⟨x, ⟨m, a⟩, rfl⟩
    exact (mul_eq_zero.1 ((aux_sym_9087 x a).symm.trans (aux_eq_zero_lem_156 aux_sym_5404 aux_sym_768 e x m))).resolve_left (pow_ne_zero _ a)
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := (mul_ne_zero_iff.1 a).imp_right mul_ne_zero_iff.1
  replace aux_sym_6212 := ne_zero_pow (Nat.succ_ne_zero _) aux_sym_6212
  replace aux_sym_2337 := ne_zero_pow (Nat.succ_ne_zero _) aux_sym_2337
  replace aux_sym_9003 := right_ne_zero_of_mul ((aux_sym_9087 x aux_sym_6212).symm.trans_ne aux_sym_9003)
  obtain ⟨aux_sym_6612, e⟩ := hβ _ (aux_sym_10578 x m aux_sym_6212) aux_sym_9003
  obtain ⟨x', r1, r2, aux_sym_1252⟩ := aux_sym_8060 _ (aux_sym_10578 x m aux_sym_6212) aux_sym_6612
  replace e := ((hΦ x' r1 r2 x m aux_sym_6212 aux_sym_1252.symm).symm.trans (congrArg Φ aux_sym_1252)).trans e
  have aux_sym_7933 : l x ≠ 0 := (hl x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero aux_sym_6212)) (pow_ne_zero _ aux_sym_2337))
  refine ⟨?_, fun t => ?_⟩
  · beta_reduce
    rw [aux_sym_6691 x aux_sym_6212, aux_sym_9087 x aux_sym_6212, ← (eq_div_iff aux_sym_9003).1 e, hl, mul_pow, ← pow_mul, ← pow_mul, inv_pow, pow_add _ _ (w * k)]
    have := pow_ne_zero (w * k) aux_sym_6212
    generalize θ x c₀ ^ (w * k) = s at this
    field_simp
    ring
  · have := aux_sym_1492 _ (aux_sym_10578 x m aux_sym_6212) aux_sym_9003 (t / l x)
    rwa [← e, a2 x (aux_sym_768 m), smul_smul, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ aux_sym_7933] at this

theorem aux_sym_8424 (cn : auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_5355 : aux_sym_298.auxDef_229) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (aux_sym_1945 : aux_sym_10665.Y.auxDef_4987) (aux_sym_6786 : aux_sym_10665.complexEventuallyNhdsDef_4) (red : auxDef_12687) (aux_sym_10261 : auxDef_369) (al : auxDef_9491)
    (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_5791 : aux_sym_6671.F.aux_sym_10759) (aux_sym_5655 : aux_sym_6671.F.AuxNs5713) (c2 : aux_sym_6671.F.aux_sym_2246) (aux_sym_7538 : aux_sym_6671.F.auxDef_3095) (aux_sym_3939 : aux_sym_6671.F.compactDef_3) (aux_sym_6762 : aux_sym_6671.F.auxDef_1449) (ex : aux_sym_2902.normExpDef_9) (aux_sym_5555 : aux_sym_9078.F.AuxNs452)
    (aux_sym_4565 : Z.AuxNs3713) (ry : Z.mvpolyIdealComplexDef_39) (ib : Z.mvpolyPolyIdealDef_3) (dg : auxDef_13858) (ind : auxDef_3543) : auxDef_6380 := by
  intro D w r z Δ M V y y₁ d E M0 aux_sym_7414 n m dl
  classical
  obtain ⟨c, -⟩ := ch D
  have z0 : ∀ Y ∈ aux_sym_4713 (D.aux_sym_5619 V), ∀ v ∈ aux_sym_4713 V, ad D.L ℝ Y *ᵥ v = 0 := fun Y a v b => by
    rw [L.aux_eq_lem_10312, L.aux_iff_lem_1689.1 a v b, neg_zero]
  have e0 : ∀ v ∈ aux_sym_4713 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v := fun v b => sub_eq_zero.1 (by
    rw [← sub_mulVec, ← L.aux_sym_6328, z0 _ m.2 v b])
  have n1 : D.aux_sym_5787 V y₁ := ⟨m.1, n.2.1, fun x a => by rw [e0 _ (L.aux_sym_7515 a)]; exact n.2.2 x a⟩
  have aux_sym_5270 : ∀ {y y₁}, D.aux_sym_5787 V y → (∀ v ∈ aux_sym_4713 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v) → aux_sym_4713 V ⊓ D.pp y ≤ aux_sym_4713 V ⊓ D.pp y₁ :=
    fun n e v a => ⟨a.1, neg_mem_iff.1 ⟨_, (e _ (L.aux_sym_10238 n.2.2 v a.1)).trans (L.aux_eq_lem_12914 n.1 a.2)⟩⟩
  have em : D.aux_sym_5355 V y = D.aux_sym_5355 V y₁ := by rw [AuxStruct54.aux_sym_5355, AuxStruct54.aux_sym_5355, (aux_sym_5270 n e0).antisymm (aux_sym_5270 n1 fun v b => (e0 v b).symm)]
  obtain ⟨Y, aux_sym_6754, aux_sym_10151⟩ := (ex D _ y₁ ((aux_sym_5791 D _ y (aux_sym_10256 D V y n).2.2.2.1).1 y₁ m).1 y).1 ⟨n.1, by
    rw [← neg_sub]; exact neg_mem m.2⟩
  have aux_sym_5026 : aux_sym_4497 D (NormedSpace.exp (ad D.L ℝ Y)) := L.exp_mem_lem_10 D Y
  have fx : ∀ v ∈ aux_sym_4713 V, NormedSpace.exp (ad D.L ℝ Y) *ᵥ v = v := fun v b => by
    rw [(N.MatrixComplexNs6.aux_lem_21744.1 _ _).1 0 v ((z0 Y aux_sym_6754 v b).trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  have cm : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_47 γ '' D.aux_sym_179 V y₁ = D.aux_sym_179 V y₁ →
      NormedSpace.exp (ad D.L ℝ Y) * aux_sym_7426 ℝ γ = aux_sym_7426 ℝ γ * NormedSpace.exp (ad D.L ℝ Y) := fun γ u s => by
    obtain ⟨V₀, le, t, e⟩ := (aux_sym_5655 D V y₁).1 n1
    have a := L.aux_eq_lem_13218 (((aux_lem_8125 D 3).1 γ).1 u).1 Y
    rw [show aux_sym_7426 ℝ γ *ᵥ Y = Y from (L.aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_7426 ℝ γ).mulVecLin .id)).2 (fun v b =>
      (congrArg (· *ᵥ aux_sym_8218 v) (aux_eq_lem_9447 γ)).symm.trans ((L.eq_of_matrix_lem_481 _ v).trans (congrArg aux_sym_8218 ((c2 D V₀ y₁ γ u t (by rwa [e])).2 v
        (L.aux_iff_lem_1823.2 fun x q => L.aux_iff_lem_1823.1 b x (le q)))))) aux_sym_6754] at a
    exact (Commute.exp_right a).symm
  generalize NormedSpace.exp (ad D.L ℝ Y) = g at aux_sym_10151 aux_sym_5026 fx cm
  have ir := (aux_sym_10256 D V y₁ n1).2.2.2.2.2.2.2.1
  have h_step_29216 : AuxNs4805 (aux_sym_98 D (D.aux_sym_5807 M)) _ := aux_lem_25487 ir ⟨_, aux_mem_lem_725 m.1⟩
  obtain ⟨j, χ, c1, ⟨y₀, aux_sym_3129, aux_sym_10146⟩, aux_sym_10046⟩ := aux_sym_10420 red aux_sym_7538 aux_sym_6762 aux_sym_5791 aux_sym_10261 al n1
  obtain ⟨δ, -, le, -, -, last⟩ := mvpoly_poly_ne_zero_lem_16 dg ind aux_sym_10256 E ⟨M0, aux_sym_7414, le_rfl, aux_sym_10111 aux_sym_7414⟩ n1 dl
  obtain ⟨-, -, -, aux_sym_6643, wd⟩ := E.pos
  refine fun k => aux_lem_11280 (aux_lem_8963 (aux_sym_8744 D _) (aux_lem_25487 (aux_sym_10256 D V y n).2.2.2.2.2.2.2.1 ⟨_, aux_mem_lem_725 n.1⟩) aux_sym_6643
    (m := δ * (k + 1) ^ D.aux_sym_5355 V y₁) fun f hf => ?_) subset_rfl subset_rfl (em ▸ Nat.mul_le_mul_right _ (le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))))
  have aux_sym_1319 := fun i => aux_sym_1319 cn aux_sym_6249 aux_sym_1945 aux_sym_6786 c E M0 aux_sym_7414 n1 aux_sym_5026 fx cm (hf i)
  choose j H h1 G h2 h3 P h4 h5 using fun i => aux_lem_8280 aux_sym_5355 aux_sym_4565 ry ib aux_sym_5555 aux_sym_10261 al aux_sym_3939 c E M0 aux_sym_7414 n1 h_step_29216 (aux_subset_lem_152 (aux_sym_10111 aux_sym_7414) c1) aux_sym_3129 aux_sym_10146 aux_sym_10046 (aux_sym_1319 i)
  have hH := aux_decl_100 (aux_sym_8744 D _) Finset.univ fun i _ => h1 i
  have H0 : ∀ s : Finset _, ¬ ∀ x ∈ D.aux_sym_179 V y₁, ∏ i ∈ s, H i x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun a => one_ne_zero (a y₀ aux_sym_3129)
    | insert i s b ih =>
      simp only [Finset.prod_insert b]
      exact fun a => (h_step_29216.2 _ _ _ (h1 i) _ (aux_decl_100 (aux_sym_8744 D _) s fun i _ => h1 i) a).elim
        (fun a => (h3 i).elim fun x q => q.2 (a x q.1)) ih
  have e1 : ∀ i, ∀ x ∈ D.aux_sym_179 V y₁, ∏ i, H i x ≠ 0 → G i x * ∏ l ∈ Finset.univ.erase i, H l x =
      aux_sym_120 D g (w * k) (f i) x * ∏ i, H i x := fun i x q a => by
    rw [(h5 i x q (Finset.prod_ne_zero_iff.1 a i (Finset.mem_univ _))).1, mul_assoc,
      Finset.mul_prod_erase _ (fun l => H l x) (Finset.mem_univ i)]
  obtain ⟨a, a0, ha⟩ := last k _ (fun i x => G i x * ∏ l ∈ Finset.univ.erase i, H l x) _ hH
    (by_contra fun s => H0 _ fun x q => by_contra fun e => s ⟨x, q, e⟩) fun i => ⟨mul (aux_sym_8744 D _) (h2 i)
      (aux_decl_100 (aux_sym_8744 D _) _ fun l _ => h1 l) (by rw [add_right_comm, Finset.add_sum_erase _ j (Finset.mem_univ i)]), P i, h4 i,
      fun x q t s => by
        beta_reduce
        rw [e1 i x q s, ← mul_assoc, mul_div_cancel_right₀ _ s]
        exact (h5 i x q (Finset.prod_ne_zero_iff.1 s i (Finset.mem_univ _))).2 t⟩
  have e2 := (ir _ _ (aux_sym_10665.P.aux_sym_5526 Finset.univ fun i => (aux_sym_10006 D).smul_mem (aux_sym_1319 i).1 (a i)).1 hH.1.1 fun x q =>
    (eq_or_ne (∏ i, H i x) 0).elim (mul_eq_zero_of_right _) fun s => (Finset.sum_mul _ _ _).trans
      ((Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (e1 i x q s).symm)).trans (ha x q))).resolve_right (H0 _)
  refine ⟨a, a0, fun x q => ?_⟩
  have u := aux_sym_5026.1.1
  have aux_sym_1323 := ((cn D).2.1 g aux_sym_5026).1.2 x q.1
  have aux_sym_7858 : g *ᵥ g⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have := e2 (g⁻¹ *ᵥ x) ⟨aux_sym_1323, by
    rw [mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (show g *ᵥ (g⁻¹ *ᵥ x - y₁) = g *ᵥ (x - y) by
      rw [fx _ q.2, mulVec_sub, aux_sym_7858, ← aux_sym_10151])]
    exact q.2⟩
  simp only [Pi.smul_apply, smul_eq_mul, aux_sym_120, aux_sym_7858, mul_div_assoc', ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (aux_sym_7843 cn aux_sym_5026 aux_sym_1323).1)

end aux_sym_6671.aux_sym_2639.aux_sym_8648
