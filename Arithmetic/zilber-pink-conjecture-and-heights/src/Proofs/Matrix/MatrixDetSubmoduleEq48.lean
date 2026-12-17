import Proofs.Matrix.MatrixSubmoduleLinearMap74
import Proofs.General.AuxDefs62
import Proofs.MvPolynomial.MvpolySubgroupComplexIff

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs30
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S Set Filter Topology
open aux_sym_2832 (aux_sym_2758 aux_sym_267)

theorem complex_tendsto_eq_of_norm_lem {ι : Type} {z : ι → ℂ} (hz : Summable fun i => ‖z i‖) (b : ∀ i, ‖z i‖ ≤ 1) :
    (∀ j N, Summable fun i => z i ^ (j + 1) * ((1 + z i) / 2) ^ N) ∧ Tendsto (fun N => ∑' i, z i ^ (0 + 1) * ((1 + z i) / 2) ^ N)
      atTop (𝓝 (∑' i, ((if z i = 1 then 1 else 0 : ℝ) : ℂ))) := by
  have c : ∀ i, z i ≠ 1 → ‖(1 + z i) / 2‖ < 1 := fun i e => by
    have := norm_combo_lt_of_ne (norm_one (α := ℂ)).le (b i) e.symm one_half_pos one_half_pos (add_halves 1)
    rwa [show (1 + z i) / 2 = (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • z i by simp; ring]
  have k : ∀ j N i, ‖z i ^ (j + 1) * ((1 + z i) / 2) ^ N‖ ≤ ‖z i‖ := fun j N i => by
    rw [norm_mul, norm_pow, norm_pow, pow_succ', mul_assoc]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (b i)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) ?_))
    by_cases e : z i = 1
    · simp [e]
    · exact (c i e).le
  refine ⟨fun j N => hz.of_norm_bounded (k j N), tendsto_tsum_of_dominated_convergence hz (fun i => ?_) (.of_forall (k 0))⟩
  split_ifs with e
  · simp [e]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (c i e)).const_mul (z i)
theorem aux_le_lem_2559 {ι : Type} {z : ι → ℝ} (hz : Summable z) {r : ℝ} (h : 0 < r) : {i | r ≤ z i}.Finite :=
  Set.Finite.subset (hz.tendsto_cofinite_zero.eventually_lt_const h) fun i (u : r ≤ z i) (v : z i < r) => v.not_ge u
theorem aux_sym_3398 {ι κ : Type} {z : ι → ℂ} {z' : κ → ℂ} (hz : Summable fun i => ‖z i‖) (hz' : Summable fun i => ‖z' i‖)
    (h : ∀ j, ∑' i, z i ^ (j + 1) = ∑' i, z' i ^ (j + 1)) (i : ι) (hi : ∀ k, ‖z' k‖ < ‖z i‖) : z i = 0 := by_contra fun c => by
  obtain ⟨m, m1, aux_sym_1112⟩ := exists_max_image _ (fun i => ‖z i‖) (aux_le_lem_2559 hz (norm_pos_iff.2 c)) ⟨i, le_refl ‖z i‖⟩
  have p := (norm_pos_iff.2 c).trans_le m1
  have s : ∀ {ι : Type} {w : ι → ℂ}, (Summable fun i => ‖w i‖) → Summable fun i => ‖w i / z m‖ := fun u => by
    simpa only [norm_div] using u.div_const _
  have b : ∀ k, ‖z' k / z m‖ < 1 := fun k => by rw [norm_div, div_lt_one p]; exact (hi k).trans_le m1
  obtain ⟨a1, a2⟩ := complex_tendsto_eq_of_norm_lem (s hz) fun k => by
    rw [norm_div, div_le_one p]; exact (le_total ‖z i‖ ‖z k‖).elim (aux_sym_1112 k) fun u => u.trans m1
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := complex_tendsto_eq_of_norm_lem (s hz') fun k => (b k).le
  have e : ∀ N j, ∑' i, (z i / z m) ^ (j + 1) * ((1 + z i / z m) / 2) ^ N = ∑' i, (z' i / z m) ^ (j + 1) * ((1 + z' i / z m) / 2) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one, div_pow, tsum_div_const, h]
    | succ N ih =>
      intro j
      have r : ∀ x : ℂ, x ^ (j + 1) * ((1 + x) / 2) ^ (N + 1) = (x ^ (j + 1) * ((1 + x) / 2) ^ N + x ^ (j + 1 + 1) * ((1 + x) / 2) ^ N) / 2 :=
        fun x => by ring
      simp only [r, tsum_div_const, (a1 j N).tsum_add (a1 (j + 1) N), (aux_sym_8407 j N).tsum_add (aux_sym_8407 (j + 1) N), ih]
  have := tendsto_nhds_unique (a2.congr fun N => e N 0) aux_sym_6691
  rw [tsum_congr fun k => congrArg ofReal (if_neg fun q : z' k / z m = 1 => (b k).ne (by rw [q, norm_one])), ← ofReal_tsum, ← ofReal_tsum,
    tsum_zero, ofReal_inj] at this
  refine (Summable.tsum_pos ((s hz).of_nonneg_of_le (fun _ => by positivity) fun k => ?_) (fun _ => by positivity) m ?_).ne' this
  · split_ifs with q
    · rw [q, norm_one]
    · exact norm_nonneg _
  · rw [if_pos (div_self (norm_pos_iff.1 p))]; exact one_pos
theorem aux_sym_6291 {H : Type} [Group H] (Γ : Subgroup H) {T : Set H} (hT : T.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∀ ν : H, (∀ j : ℕ, ∃ t ∈ T, t⁻¹ * ν ^ j ∈ Γ) → ν ^ M ∈ Γ := by
  refine ⟨hT.toFinset.card.factorial, Nat.factorial_pos _, fun ν h => ?_⟩
  choose t t1 t2 using h
  obtain ⟨i, u, j, v, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hT.toFinset.card + 1))
    (t := hT.toFinset) (by simp) (f := t) fun j _ => hT.mem_toFinset.2 (t1 j)
  wlog l : i < j generalizing i j
  · exact this j v i u ne.symm e.symm (by omega)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) (show j - i ≤ hT.toFinset.card by have := Finset.mem_range.1 v; omega)
  rw [hc, pow_mul]
  refine pow_mem ?_ c
  have := mul_mem (inv_mem (t2 i)) (t2 j)
  rwa [e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← Nat.add_sub_cancel' l.le, pow_add, inv_mul_cancel_left] at this

variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ}
theorem aux_eq_lem_4171 (x y : ℂ) : aux_sym_2758 (x + y) = aux_sym_2758 x * aux_sym_2758 y := by rw [aux_sym_2758, mul_add, exp_add]; rfl
theorem aux_ne_zero_lem_412 (x : ℂ) : aux_sym_2758 x ≠ 0 := exp_ne_zero _
theorem norm_exp_eq_of_complex_lem_2 (x : ℂ) : ‖aux_sym_2758 x‖ = Real.exp (-(2 * Real.pi * x.im)) := by simp [aux_sym_2758, norm_exp]
theorem complex_eq_lem_79 (χ χ' : aux_sym_3583 n ℚ) : aux_decl_221 ℂ (χ + χ') = aux_decl_221 ℂ χ + aux_decl_221 ℂ χ' := funext fun _ => Rat.cast_add _ _
section
variable {R : Type} [Field R] [CharZero R] {s s' : aux_sym_3583 n R}
def aux_sym_344 (D : aux_sym_2482 n) (s : aux_sym_3583 n R) : aux_sym_5046 n R := 1 + ad D.L R s
theorem aux_sym_4811 (h : s ∈ G D R 2) (v : aux_sym_3583 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← aux_decl_456 (D := D) v, mulVec_add, mulVec_add, aux_sym_2068 h (aux_sym_341 v), aux_sym_6960 h (aux_sym_1112 v), add_zero, add_zero]; exact aux_lem_12509 h (aux_lem_419 v)
theorem aux_eq_zero_lem_1307 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, aux_sym_6960 h (aux_sym_4811 h' v), zero_mulVec]
theorem aux_lem_7907 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : aux_sym_344 D s * aux_sym_344 D s' = aux_sym_344 D (s + s') := by
  simp only [aux_sym_344, aux_sym_5935, mul_add, add_mul, aux_eq_zero_lem_1307 h h', one_mul, mul_one, add_zero, add_assoc]
theorem aux_eq_lem_10280 : aux_sym_344 D (0 : aux_sym_3583 n R) = 1 := by rw [aux_sym_344, aux_eq_zero_lem_1359, add_zero]
theorem aux_eq_lem_8006 (h : s ∈ G D R 2) : aux_sym_344 D s * aux_sym_344 D (-s) = 1 := by rw [aux_lem_7907 h (neg_mem h), add_neg_cancel, aux_eq_lem_10280]
theorem det_ne_zero_lem_20 (h : s ∈ G D R 2) : (aux_sym_344 D s).det ≠ 0 := (isUnit_det_of_right_inverse (aux_eq_lem_8006 h)).ne_zero
theorem aux_lem_6554 (h : s ∈ G D R 2) : aux_sym_10576 D.L (aux_sym_344 D s) := fun x => by
  rw [aux_sym_344, add_mulVec, one_mulVec, aux_sym_5935, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), aux_eq_zero_lem_1307 (aux_sym_4811 h x) h, aux_eq_lem_5927]
  noncomm_ring
end
theorem aux_eq_lem_698 (a b : aux_sym_5046 n ℝ) : aux_sym_267 (a * b) = aux_sym_267 a * aux_sym_267 b := Matrix.map_mul (f := ofRealHom)
theorem aux_eq_lem_3313 : aux_sym_267 (1 : aux_sym_5046 n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem aux_eq_lem_14031 (s : aux_sym_3583 n ℝ) : aux_sym_267 (aux_sym_344 D s) = aux_sym_344 D (aux_sym_135 s) := by
  rw [aux_sym_344, aux_sym_344, complex_eq_lem_106, ← aux_eq_lem_3313]; exact Matrix.map_add _ ofReal_add _ _
theorem complex_eq_lem_336 (γ : aux_sym_5527 n) : aux_sym_267 (aux_sym_7426 ℝ γ) = aux_sym_7426 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem aux_lem_30934 (x : aux_sym_3583 n ℂ) : x = aux_sym_135 (re ∘ x) + I • aux_sym_135 (im ∘ x) := funext fun i => by simp [aux_sym_135, mul_comm I]
theorem aux_lem_10617 {m : ℕ} {L : MatrixSumStruct m} {a : aux_sym_5046 m ℝ} (h : aux_sym_10576 L a) : aux_sym_10576 L (aux_sym_267 a) := fun x => by
  have e : ∀ u, aux_sym_267 a * ad L ℂ (aux_sym_135 u) = ad L ℂ (aux_sym_267 a *ᵥ aux_sym_135 u) * aux_sym_267 a := fun u => by
    rw [aux_sym_267, ← eq_of_matrix_lem_759, complex_eq_lem_106, complex_eq_lem_106]; exact (aux_eq_lem_698 _ _).symm.trans ((congrArg aux_sym_267 (h u)).trans (aux_eq_lem_698 _ _))
  rw [aux_lem_30934 x, mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_5935, aux_sym_8511, aux_sym_8511, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem complex_mem_lem_14 {k : ℕ} {v : aux_sym_3583 n ℝ} (h : v ∈ G D ℝ k) : aux_sym_135 v ∈ G D ℂ k := aux_sym_5801 ofRealHom h
variable {a b : aux_sym_5046 n ℝ} {s : aux_sym_3583 n ℂ} {B B₀ : aux_sym_2504 D μ₀} {g : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ}
theorem eq_of_complex_lem_881 (h : auxDef_4889 D μ₀ a) (u : s ∈ G D ℂ 2) : aux_sym_267 a *ᵥ s = s := by
  rw [← (aux_sym_8228 u).2.2, mulVec_mulVec, ← aux_eq_lem_9379 ofRealHom]
  exact congrArg (· *ᵥ s) ((aux_eq_lem_698 _ _).symm.trans (congrArg aux_sym_267 (aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, h.2.2.1 _ (aux_sym_1112 v)])))
theorem eq_of_complex_lem_772 (h : auxDef_4889 D μ₀ a) (u : s ∈ G D ℂ 2) : aux_sym_267 a * aux_sym_344 D s = aux_sym_344 D s * aux_sym_267 a := by
  rw [aux_sym_344, mul_add, add_mul, aux_lem_10617 h.2.1, eq_of_complex_lem_881 h u, mul_one, one_mul]
theorem det_ne_zero_lem_56 (h : auxDef_4889 D μ₀ a) : (aux_sym_267 a).det ≠ 0 := (ofRealHom.map_det a).symm.trans_ne (ofReal_ne_zero.2 h.1)
theorem aux_mem_lem_2098 (h : auxDef_4889 D μ₀ a) (u : μ ∈ aux_sym_94 D μ₀) : aux_sym_267 a *ᵥ μ ∈ aux_sym_94 D μ₀ := h.2.2.2.le ⟨μ, u, rfl⟩
def aux_sym_192 (h : aux_sym_5046 n ℂ) (B : aux_sym_2504 D μ₀) : aux_sym_2504 D μ₀ := (hᵀ * of B :)
def aux_sym_9945 (B : aux_sym_2504 D μ₀) (g : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ) : aux_sym_2504 D μ₀ := (of B * g :)
def auxDef_241 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) : Set (aux_sym_2504 D μ₀) := {B | ∃ μ, AuxNs564 D μ₀ μ B}
def aux_decl_53 (a : aux_sym_5046 n ℝ) : ℝ := 1 + ∑ i, ∑ j, |a i j|
theorem aux_lem_29333 (h h' : aux_sym_5046 n ℂ) : aux_sym_192 h' (aux_sym_192 h B) = aux_sym_192 (h * h') B :=
  show h'ᵀ * (hᵀ * of B) = (h * h')ᵀ * of B by rw [transpose_mul, Matrix.mul_assoc]
theorem aux_sym_1759 : aux_sym_192 1 B = B := show (1 : aux_sym_5046 n ℂ)ᵀ * of B = of B by rw [transpose_one, Matrix.one_mul]
theorem eq_of_complex_lem_928 (h : aux_sym_5046 n ℂ) : aux_sym_192 h (aux_sym_9945 B g) = aux_sym_9945 (aux_sym_192 h B) g := (Matrix.mul_assoc hᵀ (of B) g).symm
theorem of_det_complex_lem {h : aux_sym_5046 n ℂ} (m : aux_sym_10576 D.L h) (d : h.det ≠ 0) (u : μ ∈ aux_sym_94 D μ₀) (f : AuxNs564 D μ₀ (h *ᵥ μ) B) : AuxNs564 D μ₀ μ (aux_sym_192 h B) :=
  ⟨u, show _ * (hᵀ * of B) = -(hᵀ * of B) by
    rw [← Matrix.mul_assoc, ← transpose_mul, m, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg],
    (rank_mul_eq_right_of_isUnit_det hᵀ (of B) (by rw [det_transpose]; exact d.isUnit)).trans f.2.2⟩
theorem of_det_lem_17 (d : g.det ≠ 0) (f : AuxNs564 D μ₀ μ B) : AuxNs564 D μ₀ μ (aux_sym_9945 B g) :=
  ⟨f.1, show _ * (of B * g) = -(of B * g) by rw [← Matrix.mul_assoc, f.2.1, Matrix.neg_mul],
    (rank_mul_eq_left_of_isUnit_det g (of B) d.isUnit).trans f.2.2⟩
theorem aux_lem_13783 (h : auxDef_4889 D μ₀ a) (f : AuxNs564 D μ₀ μ B) : ∃ μ', μ = aux_sym_267 a *ᵥ μ' ∧ AuxNs564 D μ₀ μ' (aux_sym_192 (aux_sym_267 a) B) := by
  obtain ⟨μ', u, rfl⟩ := h.2.2.2.ge f.1
  exact ⟨μ', rfl, of_det_complex_lem (aux_lem_10617 h.2.1) (det_ne_zero_lem_56 h) u f⟩
theorem aux_mem_lem_1343 (h : auxDef_4889 D μ₀ a) (f : B ∈ auxDef_241 D μ₀) : aux_sym_192 (aux_sym_267 a) B ∈ auxDef_241 D μ₀ := let ⟨_, f⟩ := f; (aux_lem_13783 h f).imp fun _ u => u.2
theorem aux_lem_11905 (B : aux_sym_2504 D μ₀) (i j) : AnalyticAt ℂ (fun x : aux_sym_2504 D μ₀ => x i j) B :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := B)) i) j
theorem analytic_of_complex_lem_5 (h : aux_sym_5046 n ℂ) (B : aux_sym_2504 D μ₀) : AnalyticAt ℂ (aux_sym_192 h) B := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
  show AnalyticAt ℂ (fun x : aux_sym_2504 D μ₀ => ∑ k, h k i * x k j) B from Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (aux_lem_11905 B k j)
theorem aux_le_lem_4498 (a : aux_sym_5046 n ℝ) : 1 ≤ aux_decl_53 a := le_add_of_nonneg_right (by positivity)
theorem aux_sym_7684 (a : aux_sym_5046 n ℝ) (i j) : |a i j| ≤ aux_decl_53 a := by
  have := (Finset.single_le_sum (f := fun j => |a i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |a i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [aux_decl_53]; linarith
theorem aux_sym_10792 (a b : aux_sym_5046 n ℝ) : aux_decl_53 (a * b) ≤ aux_decl_53 a * aux_decl_53 b := by
  have : ∑ i, ∑ j, |(a * b) i j| ≤ (∑ i, ∑ k, |a i k|) * ∑ k, ∑ j, |b k j| := by
    simp only [Finset.sum_mul, mul_apply]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ∑ j, |b k j|) (fun _ _ => by positivity) (Finset.mem_univ k))
      (abs_nonneg _)
  have p := aux_le_lem_4498 a
  have q := aux_le_lem_4498 b
  simp only [aux_decl_53] at *
  nlinarith

structure aux_sym_4509 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (k : ℕ) (χ : aux_sym_3583 n ℚ) (f : aux_sym_2504 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f (auxDef_241 D μ₀)
  wt : ∀ B ∈ auxDef_241 D μ₀, ∀ g, g.det ≠ 0 → f (aux_sym_9945 B g) * g.det ^ k = f B
  index : ∀ s ∈ G D ℂ 2, ∀ B ∈ auxDef_241 D μ₀, f (aux_sym_192 (aux_sym_344 D s) B) = aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s) * f B
variable {k k' : ℕ} {χ χ' : aux_sym_3583 n ℚ} {f f' : aux_sym_2504 D μ₀ → ℂ} {Γ : Subgroup (aux_sym_5527 n)}
theorem aux_lem_11445 (h : MatrixDetComplexStruct D μ₀ k χ f) : aux_sym_4509 D μ₀ k χ f := ⟨h.holo, fun B ⟨μ, u⟩ => h.wt μ B u, fun s v B ⟨μ, u⟩ => h.index s v μ B u⟩
theorem aux_lem_31840 (h : AuxNs2025 D μ₀ Γ k χ f) : MatrixDetComplexStruct D μ₀ k χ f :=
  ⟨h.holo, h.wt, h.index, fun μ B u => (h.bdd μ B u).imp fun _ v => ⟨0, fun a w => by simpa using v a w⟩⟩
theorem aux_sym_4509.c (z : ℂ) : aux_sym_4509 D μ₀ 0 0 fun _ => z := ⟨analyticOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [aux_decl_221, aux_sym_2758, dotProduct]⟩
theorem aux_sym_4509.mul (h : aux_sym_4509 D μ₀ k χ f) (h' : aux_sym_4509 D μ₀ k' χ' f') : aux_sym_4509 D μ₀ (k + k') (χ + χ') (f * f') :=
  ⟨h.holo.mul h'.holo, fun B u g v => by rw [Pi.mul_apply, Pi.mul_apply, ← h.wt B u g v, ← h'.wt B u g v]; ring, fun s v B u => by
    rw [Pi.mul_apply, Pi.mul_apply, h.index s v B u, h'.index s v B u, complex_eq_lem_79, add_dotProduct, aux_eq_lem_4171]; ring⟩
theorem of_complex_lem_735 (h : AuxNs2025 D μ₀ Γ k χ f) (h' : AuxNs2025 D μ₀ Γ k χ f') (c c' : ℂ) : AuxNs2025 D μ₀ Γ k χ (c • f + c' • f') := by
  refine ⟨(analyticOn_const.mul h.holo).add (analyticOn_const.mul h'.holo), fun μ B u g v => ?_, fun γ v μ B u => ?_, fun s v μ B u => ?_,
    fun μ B u => ?_⟩
  · show (c * f _ + c' * f' _) * _ = c * f B + c' * f' B
    rw [← h.wt μ B u g v, ← h'.wt μ B u g v]; ring
  · exact congrArg₂ (c * · + c' * ·) (h.inv γ v μ B u) (h'.inv γ v μ B u)
  · show c * f _ + c' * f' _ = _ * (c * f B + c' * f' B)
    rw [h.index s v μ B u, h'.index s v μ B u]; ring
  · obtain ⟨C, p⟩ := h.bdd μ B u
    obtain ⟨C', p'⟩ := h'.bdd μ B u
    refine ⟨‖c‖ * C + ‖c'‖ * C', fun a w => (norm_add_le (c * f _) (c' * f' _)).trans ?_⟩
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (p a w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (p' a w) (norm_nonneg _))
def aux_sym_9214 (D : aux_sym_2482 n) (χ χ' : aux_sym_3583 n ℚ) : Prop := ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x
theorem complex_mem_lem_27 (u : s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (forall_mem_image.2 fun _ v => aux_sym_5801 (Rat.castHom ℂ) (D.low v)) u
theorem aux_sym_8557 (χ x : aux_sym_3583 n ℚ) : aux_decl_221 ℂ χ ⬝ᵥ aux_decl_221 ℂ x = ((χ ⬝ᵥ x : ℚ) : ℂ) := by simp [aux_decl_221, dotProduct]
theorem aux_sym_9214.c (h : aux_sym_9214 D χ χ') (u : s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ))) : aux_decl_221 ℂ χ ⬝ᵥ s = aux_decl_221 ℂ χ' ⬝ᵥ s :=
  LinearMap.eqOn_span' (f := dotProductBilin ℂ ℂ (aux_decl_221 ℂ χ)) (g := dotProductBilin ℂ ℂ (aux_decl_221 ℂ χ'))
    (forall_mem_image.2 fun x v => (aux_sym_8557 χ x).trans ((congrArg _ (h x v)).trans (aux_sym_8557 χ' x).symm)) u
def AuxNs54 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (Γ : Subgroup (aux_sym_5527 n)) (k : ℕ) (χ : aux_sym_3583 n ℚ) : Submodule ℂ (aux_sym_2504 D μ₀ → ℂ) :=
  Submodule.span ℂ {F | ∃ χ', AuxNs2025 D μ₀ Γ k χ' F ∧ aux_sym_9214 D χ' χ}
structure AuxStruct232 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) : Prop where
  grp : ∀ a b, auxDef_4889 D μ₀ a → auxDef_4889 D μ₀ b → auxDef_4889 D μ₀ (a * b) ∧ auxDef_4889 D μ₀ a⁻¹
  complex_fld_18 : ∀ μ ∈ aux_sym_94 D μ₀, ∀ s ∈ G D ℂ 2, aux_sym_344 D s *ᵥ μ ∈ aux_sym_94 D μ₀
  ex : ∀ μ ∈ aux_sym_94 D μ₀, ∃ B, AuxNs564 D μ₀ μ B
  two : ∀ μ B B', AuxNs564 D μ₀ μ B → AuxNs564 D μ₀ μ B' → ∃ g, g.det ≠ 0 ∧ B' = aux_sym_9945 B g
variable (c : AuxStruct232 D μ₀)
include c
theorem AuxStruct232.of_complex_lem_632 (u : s ∈ G D ℂ 2) (f : AuxNs564 D μ₀ μ B) : AuxNs564 D μ₀ (aux_sym_344 D (-s) *ᵥ μ) (aux_sym_192 (aux_sym_344 D s) B) :=
  of_det_complex_lem (aux_lem_6554 u) (det_ne_zero_lem_20 u) (c.complex_fld_18 μ f.1 _ (neg_mem u)) (by rwa [mulVec_mulVec, aux_eq_lem_8006 u, one_mulVec])
theorem AuxStruct232.aux_decl_416 {s : aux_sym_3583 n ℝ} (u : s ∈ G D ℝ 2) : auxDef_4889 D μ₀ (aux_sym_344 D s) := by
  refine ⟨det_ne_zero_lem_20 u, aux_lem_6554 u, fun t v => by rw [aux_sym_344, add_mulVec, one_mulVec, aux_sym_6960 u v, add_zero], ?_⟩
  rw [show (aux_sym_344 D s).map ofReal = _ from aux_eq_lem_14031 s]
  exact Subset.antisymm (image_subset_iff.2 fun μ m => c.complex_fld_18 μ m _ (complex_mem_lem_14 u)) fun μ m =>
    ⟨_, c.complex_fld_18 μ m _ (neg_mem (complex_mem_lem_14 u)), by simp only [mulVec_mulVec, aux_eq_lem_8006 (complex_mem_lem_14 u), one_mulVec]⟩
theorem AuxStruct232.aux_sym_4531 {F} (h : F ∈ AuxNs54 D μ₀ Γ k χ) : ∃ Φ ∈ aux_sym_4531 D μ₀ Γ, ∀ μ B, AuxNs564 D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (aux_sym_3583 n ℚ)) (f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ), (∀ χ' ∈ s, AuxNs2025 D μ₀ Γ k χ' (f χ') ∧ aux_sym_9214 D χ' χ) ∧
      F = ∑ χ' ∈ s, f χ' := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨by simpa using of_complex_lem_735 (p χ u).1 (p χ u).1 z 0, (p χ u).2⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
        simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      · exact ⟨by simpa using of_complex_lem_735 (p χ v).1 (p' χ v').1 1 1, (p χ v).2⟩
      · exact p χ v
      · exact p' χ v'
      · exact ((Finset.mem_union.1 u).elim v v').elim
  have q : ∀ μ B, AuxNs564 D μ₀ μ B → ((if ∀ B, AuxNs564 D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := c.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).1.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, s, f, fun χ u => ⟨(p χ u).1, fun χ' u' x v => ((p χ u).2 x v).trans ((p χ' u').2 x v).symm⟩, q⟩,
    fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
theorem AuxStruct232.aux_decl_443 (A : AuxNs326 D μ₀ Γ) {W} (h : aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) W) : aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W := by
  obtain ⟨T, t, rfl⟩ := h
  refine Subset.antisymm ?_ fun μ u => ⟨μ, u, 1, one_mem _, 0, zero_mem _, by
    rw [show (1 : aux_sym_5527 n).1.map _ = _ from aux_eq_lem_9070, aux_eq_zero_lem_1359, add_zero, one_mul, one_mulVec]⟩
  rintro _ ⟨μ, u, γ, v, s, w, rfl⟩
  have a : auxDef_4889 D μ₀ (aux_sym_7426 ℝ γ) := A.1 γ v
  have m := c.complex_fld_18 μ u.1 s (complex_mem_lem_27 w)
  have m' := aux_mem_lem_2098 a m
  rw [← mulVec_mulVec, show γ.1.map _ = _ from (complex_eq_lem_336 γ).symm]
  refine ⟨m', fun F y => ?_⟩
  obtain ⟨k, σ, f, p, q⟩ := t y
  obtain ⟨B, z⟩ := c.ex _ m'
  have aux_sym_7014 := of_det_complex_lem (aux_lem_10617 a.2.1) (det_ne_zero_lem_56 a) m z
  have := (q μ _ (of_det_complex_lem (aux_lem_6554 (complex_mem_lem_27 w)) (det_ne_zero_lem_20 (complex_mem_lem_27 w)) u.1 aux_sym_7014)).1 (u.2 F y)
  refine (q _ B z).2 ?_
  obtain rfl | ⟨χ₁, o⟩ := σ.eq_empty_or_nonempty
  · rfl
  rw [Finset.sum_congr rfl (g := fun χ => aux_sym_2758 (aux_decl_221 ℂ χ₁ ⬝ᵥ s) * f χ B) fun χ o' => by
    rw [(aux_lem_11445 (aux_lem_31840 (p χ o').1)).index s (complex_mem_lem_27 w) _ ⟨_, aux_sym_7014⟩, aux_sym_9214.c ((p χ o').2 χ₁ o) w, complex_eq_lem_336]
    exact congrArg _ ((p χ o').1.inv γ v _ B z), ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (aux_ne_zero_lem_412 _)
omit c in
theorem of_complex_lem_121 (h : ∀ s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ)), aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s) = aux_sym_2758 (aux_decl_221 ℂ χ' ⬝ᵥ s)) : aux_sym_9214 D χ χ' :=
  fun x w => by_contra fun ne => by
    have d : ((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ) ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne ne)
    have := h ((2 * (((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ)))⁻¹ • aux_decl_221 ℂ x) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, w, rfl⟩))
    rw [dotProduct_smul, dotProduct_smul, aux_sym_8557, aux_sym_8557, aux_sym_2758, aux_sym_2758, ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ← mul_sub,
      ← smul_sub, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ d, show 2 * Real.pi * I * 2⁻¹ = Real.pi * I by ring, exp_pi_mul_I] at this
    norm_num at this
theorem AuxStruct232.split {W : Set (aux_sym_3583 n ℂ)} (w : W ⊆ aux_sym_94 D μ₀) (e : aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W) {σ : Finset (aux_sym_3583 n ℚ)} {f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ}
    (p : ∀ χ ∈ σ, AuxNs2025 D μ₀ Γ k χ (f χ)) (y : AuxNs564 D μ₀ μ B) (aux_sym_6691 : ∑ χ ∈ σ, f χ B ≠ 0)
    (aux_sym_5404 : ∀ μ ∈ W, ∀ B, AuxNs564 D μ₀ μ B → ∑ χ ∈ σ, f χ B = 0) : ∃ Φ ∈ AuxNs1671.aux_sym_4531 D μ₀ Γ, Φ μ ≠ 0 ∧ ∀ μ ∈ W, Φ μ = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : aux_sym_3583 n ℚ → Multiplicative (aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ))) →* ℂ, ∀ χ s, ψ χ s = aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s.toAdd.1), by simp [aux_sym_2758]⟩, fun s t => by simp [aux_eq_lem_4171]⟩, fun _ _ => rfl⟩
  have aux_sym_10448 := fun φ : aux_sym_3583 n ℚ → ℂ => Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ) φ
  rw [← aux_sym_10448] at aux_sym_6691
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6691
  obtain ⟨χ₁, -, rfl⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, a1, a2⟩ := c.aux_sym_4531 (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = ψ χ₁, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, of_complex_lem_121 fun s u => (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by
      rw [(Finset.mem_filter.1 v).2, hψ]; rfl)⟩)
  refine ⟨Φ, a1, mt (a2 μ B y).1 (by rwa [Finset.sum_apply]), fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' (w u')
  rw [a2 μ' B' y', Finset.sum_apply]
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B') (funext fun s => ?_) _ o
  have := aux_sym_5404 _ (e.le ⟨μ', u', 1, one_mem _, _, neg_mem s.toAdd.2, by
    rw [show (1 : aux_sym_5527 n).1.map _ = _ from aux_eq_lem_9070, one_mul, aux_sym_344]⟩) _ (c.of_complex_lem_632 (complex_mem_lem_27 s.toAdd.2) y')
  rw [← aux_sym_10448] at this
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ v => ?_
  rw [← (Finset.mem_filter.1 v).2, mul_comm, hψ]
  exact ((p χ (Finset.mem_filter.1 v).1).index _ (complex_mem_lem_27 s.toAdd.2) _ _ y').symm
theorem AuxStruct232.aux_lem_15976 (A : AuxNs326 D μ₀ Γ) (W) : aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) W ↔
    aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) W ∧ aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, c.aux_decl_443 A h⟩, fun ⟨h, e⟩ => AuxNs383.aux_sym_5238.aux_sym_9434.2 ⟨(AuxNs383.aux_sym_5238.aux_sym_9434.1 h).1, fun μ u z => ?_⟩⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩, fun _ _ x v => by
      rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, aux_sym_6691, aux_sym_5404⟩ := (AuxNs383.aux_sym_5238.aux_sym_9434.1 h).2 μ u z
  obtain ⟨B, y⟩ := c.ex μ u
  exact c.split (k := k) (σ := σ) (f := f) (AuxNs383.aux_sym_5238.aux_sym_9434.1 h).1 e (fun χ o => ⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩) y
    (mt (q μ B y).2 aux_sym_6691) fun μ v B y => (q μ B y).1 (aux_sym_5404 μ v)
end AuxNs1671.AuxNs30
