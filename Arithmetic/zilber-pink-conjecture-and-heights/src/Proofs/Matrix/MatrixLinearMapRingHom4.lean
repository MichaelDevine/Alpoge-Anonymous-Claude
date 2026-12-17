import Proofs.Convex.ConvexMvpolyMatrix
import Proofs.Matrix.MatrixContinuousDistLe
import Proofs.Matrix.MatrixComplexNorm19

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P.M
open aux_sym_9078 Matrix Complex Filter Topology aux_sym_9078.aux_sym_5475.MatrixContinuousNs aux_sym_9078.aux_sym_5475.MatrixComplexNs
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103 aux_sym_10000 auxDef_2845 complexAnalyticDerivDef_4)
variable {g : ℕ}

abbrev aux_sym_3836 (u : Fin g → ℝ) : aux_sym_2711 g := fun i => u i
theorem norm_le_lem_170 (u : Fin g → ℝ) : ‖aux_sym_3836 u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using norm_le_pi_norm u i
theorem of_complex_norm_lem_27 {F : aux_sym_2711 g → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, ‖F (aux_sym_3836 u)‖ ≤ A * Real.exp (B * ‖u‖)) : AuxNs790 F :=
  ⟨A + B, fun u => (h u).trans (by gcongr <;> linarith)⟩
theorem norm_exp_le_of_complex_lem_32 {F : aux_sym_2711 g → ℂ} (h : AuxNs790 F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F (aux_sym_3836 u)‖ ≤ C * Real.exp (C * ‖u‖) :=
  let ⟨C, h⟩ := h; ⟨C, by simpa using (norm_nonneg _).trans (h 0), h⟩
theorem aux_le_lem_5930 (w : aux_sym_2711 g) (u : Fin g → ℝ) : ‖aux_sym_3836 u ⬝ᵥ w‖ ≤ g * ‖w‖ * ‖u‖ :=
  (norm_le_lem_264 _ _).trans (by rw [mul_assoc, mul_comm ‖w‖]; gcongr; exact norm_le_lem_170 u)
theorem of_complex_lem_737 (z : ℂ) : AuxNs790 fun _ : aux_sym_2711 g => z := of_complex_norm_lem_27 (norm_nonneg z) le_rfl fun u => by simp
theorem aux_lem_6956 (w : aux_sym_2711 g) : AuxNs790 fun u => u ⬝ᵥ w := of_complex_norm_lem_27 (B := g * ‖w‖) zero_le_one (by positivity) fun u =>
  (aux_le_lem_5930 w u).trans (by linarith [Real.add_one_le_exp (g * ‖w‖ * ‖u‖)])
theorem exp_of_complex_norm_lem {f : aux_sym_2711 g → ℂ} (w : aux_sym_2711 g) (h : ∀ u, ‖f u‖ ≤ ‖u ⬝ᵥ w‖) : AuxNs790 fun u => exp (f u) :=
  of_complex_norm_lem_27 (B := g * ‖w‖) zero_le_one (by positivity) fun u => by
    rw [one_mul]; exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h _).trans (aux_le_lem_5930 w u)))
theorem aux_sym_5575 {F F' : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (h' : AuxNs790 F') : AuxNs790 (F + F') := by
  obtain ⟨C, c, h⟩ := norm_exp_le_of_complex_lem_32 h
  obtain ⟨C', c', h'⟩ := norm_exp_le_of_complex_lem_32 h'
  refine of_complex_norm_lem_27 (A := C + C') (B := C + C') (by positivity) (by positivity) fun u => (norm_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add ((h u).trans (by gcongr; linarith)) ((h' u).trans (by gcongr; linarith))
theorem aux_lem_23421 {F F' : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (h' : AuxNs790 F') : AuxNs790 (F * F') := by
  obtain ⟨C, c, h⟩ := norm_exp_le_of_complex_lem_32 h
  obtain ⟨C', c', h'⟩ := norm_exp_le_of_complex_lem_32 h'
  refine of_complex_norm_lem_27 (A := C * C') (B := C + C') (by positivity) (by positivity) fun u => ?_
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
theorem of_complex_lem_53 {F : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (k : ℕ) : AuxNs790 fun u => F u ^ k := by
  induction k with
  | zero => simpa using of_complex_lem_737 1
  | succ k ih => simp only [pow_succ]; exact aux_lem_23421 ih h

theorem aux_sym_7356 {Λ : ℕ} (hΛ : 0 < Λ) (a : Fin g → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : Summable fun n : Fin g → ℤ =>
    Real.exp (C * ‖fun j => a j + Λ * n j‖ - ε * ‖fun j => a j + Λ * n j‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((prod_lem_80 (fun _ => (Real.exp_pos _).le) (exp_lem_19 one_pos) g).mul_left
      (Real.exp ((C + g) ^ 2 / (4 * ε) + g * ‖a‖)))
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set u : Fin g → ℝ := fun j => a j + Λ * n j
  have k : ∀ j, -(‖u‖ + ‖a‖) ≤ -(1 * |(n j : ℝ)|) := fun j => by
    have e : |(Λ : ℝ) * n j| ≤ |u j| + |a j| := by simpa [u] using abs_sub (u j) (a j)
    have := norm_le_pi_norm u j
    have := norm_le_pi_norm a j
    rw [abs_mul, Nat.abs_cast] at e
    simp only [Real.norm_eq_abs] at *
    nlinarith [abs_nonneg (n j : ℝ)]
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have q : (C + g) * ‖u‖ - ε * ‖u‖ ^ 2 ≤ (C + g) ^ 2 / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (C + g - 2 * ε * ‖u‖)]
  nlinarith

def aux_sym_274 (u : aux_sym_2711 g) : complexDef_360 g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Real.pi * I * (u ⬝ᵥ sym v *ᵥ u)
    map_add' := fun e e' => by simp only [aux_eq_lem_14727, add_mulVec, dotProduct_add, mul_add]
    map_smul' := fun c e => by simp only [eq_of_complex_lem_64, smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem aux_eq_lem_14665 (u : aux_sym_2711 g) (v : complexDef_360 g) : aux_sym_274 u v = Real.pi * I * (u ⬝ᵥ sym v *ᵥ u) := rfl
theorem norm_le_lem_129 (u : Fin g → ℝ) : ‖aux_sym_274 (aux_sym_3836 u)‖ ≤ Real.pi * (g ^ 2 * ‖u‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [aux_eq_lem_14665, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  calc _ ≤ g * ‖sym e *ᵥ aux_sym_3836 u‖ * ‖u‖ := aux_le_lem_5930 _ u
    _ ≤ g * (g * (‖e‖ * ‖u‖)) * ‖u‖ := by gcongr; exact (norm_le_of_complex_lem_108 _ _).trans (by gcongr; exact norm_le_lem_170 u)
    _ = _ := by ring

section
variable (Λ : ℕ) (a b : Fin g → ℝ)
abbrev aux_sym_10153 (n : Fin g → ℤ) : Fin g → ℝ := fun j => a j + Λ * n j
theorem exp_sum_of_complex_lem_2 (F : aux_sym_2711 g → ℂ) (v : complexDef_360 g) : aux_sym_10448 Λ a b F v =
    ∑' n, F (aux_sym_3836 (aux_sym_10153 Λ a n)) * ex (aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ aux_sym_3836 b) * exp (aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ a n)) v) := by
  refine tsum_congr fun n => ?_
  have : (fun j => (a j : ℂ) + Λ * n j) = aux_sym_3836 (aux_sym_10153 Λ a n) := by funext j; simp [aux_sym_3836, aux_sym_10153]
  simp only [this, ex, aux_eq_lem_14665, mul_assoc (F _), ← exp_add]
  congr 2; ring
variable {Λ} (hΛ : 0 < Λ)
include hΛ
theorem aux_sym_6532 {F : aux_sym_2711 g → ℂ} (hF : AuxNs790 F) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) : ∃ r > 0, Summable fun n =>
    ‖F (aux_sym_3836 (aux_sym_10153 Λ a n)) * ex (aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ aux_sym_3836 b)‖ * Real.exp ((aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ a n)) v).re + r * ‖aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ a n))‖) := by
  obtain ⟨m, hm, hY⟩ := norm_le_of_matrix_lem aux_sym_6589.2
  obtain ⟨C, c, hF⟩ := norm_exp_le_of_complex_lem_32 hF
  have p := Real.pi_pos
  refine ⟨m / (2 * (g ^ 2 + 1)), by positivity, Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((aux_sym_7356 hΛ a C (ε := Real.pi * m / 2) (by positivity)).mul_left C)⟩
  generalize hu : aux_sym_10153 Λ a n = u
  rw [show (fun j => a j + Λ * n j) = u from hu]
  have e1 : ‖ex (aux_sym_3836 u ⬝ᵥ aux_sym_3836 b)‖ = 1 := by rw [ex, norm_exp]; simp [dotProduct]
  have e2 : (aux_sym_274 (aux_sym_3836 u) v).re = -(Real.pi * (u ⬝ᵥ (sym v).map im *ᵥ u)) := by
    rw [aux_eq_lem_14665]; simp [dotProduct, mulVec]
  have aux_sym_7858 : m / (2 * (g ^ 2 + 1)) * ‖aux_sym_274 (aux_sym_3836 u)‖ ≤ Real.pi * m / 2 * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (norm_le_lem_129 u) hm.le, mul_nonneg (mul_pos p hm).le (sq_nonneg ‖u‖)]
  rw [norm_mul, e1, mul_one, e2, sub_eq_add_neg, Real.exp_add (C * _), ← mul_assoc]
  refine mul_le_mul (hF u) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hY u) p.le]
theorem exp_lem_14 {F : aux_sym_2711 g → ℂ} (hF : AuxNs790 F) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) : Summable fun n =>
    ‖F (aux_sym_3836 (aux_sym_10153 Λ a n)) * ex (aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ aux_sym_3836 b) * exp (aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ a n)) v)‖ := by
  obtain ⟨r, hr, h⟩ := aux_sym_6532 a b hΛ hF aux_sym_6589
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_exp]; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem aux_lem_9945 (h0 : complexAnalyticDerivDef_4) : AuxNs1027 (aux_sym_10448 Λ a b) where
  add F F' h h' v aux_sym_6589 := by
    simp only [exp_sum_of_complex_lem_2, Pi.add_apply, add_mul]
    exact (exp_lem_14 a b hΛ h aux_sym_6589).of_norm.tsum_add (exp_lem_14 a b hΛ h' aux_sym_6589).of_norm
  smul z F v := by simp only [exp_sum_of_complex_lem_2, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  aux_sym_5420 F h v aux_sym_6589 := by
    obtain ⟨r, hr, s⟩ := aux_sym_6532 a b hΛ h aux_sym_6589
    rw [funext (exp_sum_of_complex_lem_2 Λ a b F)]; exact (h0 _ _ _ _ v r hr s).1
  fld_388 F h v aux_sym_6589 Δ := by
    obtain ⟨r, hr, s⟩ := aux_sym_6532 a b hΛ h aux_sym_6589
    rw [funext (exp_sum_of_complex_lem_2 Λ a b F), ← ((h0 _ _ _ _ v r hr s).2 Δ).tsum_eq, exp_sum_of_complex_lem_2, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [aux_eq_lem_14665 _ Δ]; ring
  gen w k v aux_sym_6589 x := by
    let c := fun n => (aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ w) ^ k * ex (aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ aux_sym_3836 b) * exp (aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ a n)) v)
    let ℓ := fun n => ContinuousLinearMap.mul ℂ ℂ (aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ w)
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := h0 ℂ _ c ℓ x 1 one_pos ((exp_lem_14 a b hΛ (aux_lem_23421 (aux_lem_23421 (of_complex_lem_53 (aux_lem_6956 w) k) (exp_of_complex_norm_lem (x • w) fun _ => le_rfl))
      (exp_of_complex_norm_lem (f := fun u => (‖u ⬝ᵥ w‖ : ℝ)) w fun _ => by simp)) aux_sym_6589).congr fun n => by
        simp only [c, ℓ, Pi.mul_apply, norm_mul, norm_exp, Real.exp_add, ContinuousLinearMap.opNorm_mul_apply, one_mul,
          ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, ofReal_re, mul_comm x]
        ring)
    have e : (fun x : ℂ => aux_sym_10448 Λ a b (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v) = fun y => ∑' n, c n * exp (ℓ n y) := by
      funext y; rw [exp_sum_of_complex_lem_2]
      exact tsum_congr fun n => by
        simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm y]; ring
    rw [e]
    refine aux_sym_5336.differentiableAt.hasDerivAt.congr_deriv ?_
    rw [exp_sum_of_complex_lem_2, deriv, ← (aux_sym_5555 1).tsum_eq]
    exact tsum_congr fun n => by
      simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm x]; ring
end

theorem of_complex_lem_297 {μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (f : AuxNs1027 μ) (z : ℂ) : AuxNs1027 fun F v => z * μ F v where
  add F F' h h' v aux_sym_6589 := by rw [f.add F F' h h' v aux_sym_6589, mul_add]
  smul y F v := by rw [f.smul]; ring
  aux_sym_5420 F h v aux_sym_6589 := analyticAt_const.fun_mul (f.aux_sym_5420 F h v aux_sym_6589)
  fld_388 F h v aux_sym_6589 Δ := by
    rw [fderiv_const_mul (f.aux_sym_5420 F h v aux_sym_6589).differentiableAt, ContinuousLinearMap.smul_apply, f.fld_388 F h v aux_sym_6589, smul_eq_mul]; ring
  gen w k v aux_sym_6589 x := (f.gen w k v aux_sym_6589 x).const_mul z

theorem complex_sum_eq_lem_85 (M : ℕ) (c : aux_sym_6119 g M) (F : aux_sym_2711 g → ℂ) (v : complexDef_360 g) : aux_sym_3296 M c F v = ∑' n : Fin g → ℤ,
    F (fun j => n j - ((c (.inr j) : ℕ) : ℂ) / M) * auxDef_2845 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) n := by
  rw [aux_sym_3296, aux_sym_10448, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = fun j => (n j : ℂ) - ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; push_cast; ring
  simp only [this, auxDef_2845, ex]
  rw [mul_left_comm, ← exp_add]
  congr 2
  have : (fun j => ((c (.inr j) : ℕ) : ℂ) / M) ⬝ᵥ (fun j => ((c (.inl j) : ℕ) : ℂ) / M) =
      (∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / M ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; push_cast; ring

theorem continuous_lem_20 (i j : Fin g) : Continuous fun v : complexDef_360 g => aux_sym_6666 v i j := by
  simp only [aux_sym_6666, sym, of_apply]; split_ifs <;> fun_prop
theorem aux_eq_lem_5370 (i j : Fin g) (a b : ℝ) (x y : complexDef_360 g) : aux_sym_6666 (a • x + b • y) i j = a * aux_sym_6666 x i j + b * aux_sym_6666 y i j := by
  simp only [aux_sym_6666, sym, of_apply]; split_ifs <;> simp
theorem aux_lem_9372 (v : complexDef_360 g) (m : Fin g → ℝ) : m ⬝ᵥ (sym v).map im *ᵥ m = ∑ i, ∑ j, m i * m j * aux_sym_6666 v i j := by
  simp only [dotProduct, mulVec, map_apply, aux_sym_6666, Finset.mul_sum, mul_assoc, mul_comm (m _) (im _)]

theorem aux_lem_27816 (h0 : complexAnalyticDerivDef_4) : convexComplexExpDef := by
  intro g
  have n0 : (0 : ℝ) < aux_sym_6 g := by unfold aux_sym_6; positivity
  refine ⟨of_complex_lem_737, fun w => ⟨aux_lem_6956 w, exp_of_complex_norm_lem w fun _ => le_rfl⟩, fun F F' h h' => ⟨aux_sym_5575 h h', aux_lem_23421 h h'⟩, ?_, ?_, ?_,
    fun Λ a b h => aux_lem_9945 a b h h0, fun M c v => ⟨of_complex_lem_297 (aux_lem_9945 _ _ one_pos h0) _, ?_, fun j => complex_sum_eq_lem_85 M c _ v⟩⟩
  · rintro v ⟨h1, -, h3, -⟩
    refine ⟨aux_lem_21210 v, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
    · exact isHermitian_iff_isSymm.2 ((aux_lem_21210 v).map _)
    · refine (mul_pos_iff_of_pos_left n0).1 ?_
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
        mul_nonneg ((mul_pos_iff_of_pos_left n0).1 (zero_lt_one.trans (h1 i))).le (sq_nonneg _)) (h3 m hm)
  · have c := continuous_lem_20 (g := g)
    refine isOpen_iff_mem_nhds.2 fun v ⟨h1, h2, h3, h4⟩ => ?_
    have k : ∀ᶠ u in 𝓝 v, ∀ m ∈ Metric.sphere (0 : Fin g → ℝ) 1,
        ∑ i, aux_sym_6666 u i i * m i ^ 2 < aux_sym_6 g * ∑ i, ∑ j, m i * m j * aux_sym_6666 u i j :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun m hm =>
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
          rw [← aux_lem_9372]; exact h3 m (ne_zero_of_mem_unit_sphere ⟨m, hm⟩))
    filter_upwards [k, eventually_all.2 fun i => ContinuousAt.eventually_lt (f := fun _ => (1 : ℝ))
        (g := fun u => aux_sym_6 g * aux_sym_6666 u i i) (by fun_prop) (by fun_prop) (h1 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun u => |aux_sym_6666 u i j|)
        (g := fun u => aux_sym_6 g * aux_sym_6666 u i i) (by fun_prop) (by fun_prop) (h2 i j),
      eventually_all.2 fun p => ContinuousAt.eventually_lt (f := fun u : complexDef_360 g => |(u p).re|) (g := fun _ => (2 : ℝ))
        (Continuous.continuousAt (by fun_prop)) (by fun_prop) (h4 p)] with u k aux_sym_5336 aux_sym_5555 aux_sym_9236
    refine ⟨aux_sym_5336, aux_sym_5555, fun m hm => ?_, aux_sym_9236⟩
    have p := norm_pos_iff.2 hm
    have := k (‖m‖⁻¹ • m) (by simp [norm_smul, p.ne'])
    rw [← aux_lem_9372, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (aux_sym_6666 u _ _), ← Finset.mul_sum] at this
    exact lt_of_mul_lt_mul_left (a := ‖m‖⁻¹ ^ 2) (this.trans_eq (by ring)) (by positivity)
  · rintro x ⟨x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ y ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ a b ha hb hab
    have k : ∀ {p q p' q' : ℝ}, p < q → p' < q' → a * p + b * p' < a * q + b * q' := fun h h' => by
      rcases ha.eq_or_lt with rfl | h1
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have t : ∀ p p' : ℝ, |a * p + b * p'| ≤ a * |p| + b * |p'| := fun p p' => (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨fun i => ?_, fun i j => ?_, fun m hm => ?_, fun p => ?_⟩
    · have := k (x1 i) (aux_sym_2778 i); rw [aux_eq_lem_5370]; linarith
    · have := k (aux_sym_9368 i j) (y2 i j); rw [aux_eq_lem_5370, aux_eq_lem_5370]; linarith [t (aux_sym_6666 x i j) (aux_sym_6666 y i j)]
    · have := k (aux_sym_9616 m hm) (h_step_28263 m hm)
      simp only [aux_lem_9372, aux_eq_lem_5370, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum] at this ⊢
      exact this
    · have := k (aux_sym_647 p) (aux_sym_9215 p)
      simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
      linarith [t (x p).re (y p).re]
  · rw [complex_sum_eq_lem_85, aux_sym_9136, aux_sym_5344]
    refine tsum_congr fun n => ?_
    simp only [auxDef_2845, Pi.one_apply, one_mul, sub_eq_add_neg]
    congr 1
    push_cast
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end aux_sym_3620.P.M
