import Proofs.Convex.ConvexIntegralMatrix
import Proofs.Derivation.DerivationMvpolyMatrix93
import Proofs.Matrix.MatrixSubgroupComplex13
import Proofs.Matrix.MatrixDetSubalgebra2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval)

section
variable {X : Type} {ν : X → ℝ} {a b n : ℕ} {φ ψ : X → ℂ} {A B : X → aux_sym_5046 n ℂ}
def AuxNs3493 (ν : X → ℝ) (a : ℕ) (φ : X → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * (1 + |ν x|) ^ a
theorem AuxNs3493.const (z : ℂ) : AuxNs3493 ν a fun _ => z :=
  ⟨‖z‖, norm_nonneg z, fun _ => le_mul_of_one_le_right (norm_nonneg z) (one_le_pow₀ (by simp))⟩
theorem AuxNs3493.add : AuxNs3493 ν a φ → AuxNs3493 ν a ψ → AuxNs3493 ν a fun x => φ x + ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C + C', add_nonneg p p', fun x => (norm_add_le_of_le (h x) (h' x)).trans_eq (add_mul _ _ _).symm⟩
theorem AuxNs3493.mul : AuxNs3493 ν a φ → AuxNs3493 ν b ψ → AuxNs3493 ν (a + b) fun x => φ x * ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C * C', mul_nonneg p p', fun x => (norm_mul_le_of_le (h x) (h' x)).trans_eq (by ring)⟩
theorem AuxNs3493.aux_sym_39 {ι : Type} {f : ι → X → ℂ} (h : ∀ i, AuxNs3493 ν a (f i)) (s : Finset ι) : AuxNs3493 ν a fun x => ∑ i ∈ s, f i x :=
  Finset.sum_fn s f ▸ Finset.sum_induction f _ (fun _ _ => AuxNs3493.add) (AuxNs3493.const 0) fun i _ => h i
theorem AuxNs3493.aux_decl_100 {ι : Type} {f : ι → X → ℂ} (h : ∀ i, AuxNs3493 ν a (f i)) (s : Finset ι) : AuxNs3493 ν (s.card * a) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact AuxNs3493.const 1
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, mul_comm (f i _)]
                        exact ih.mul (h i)
def aux_sym_6624 (ν : X → ℝ) (a : ℕ) (A : X → aux_sym_5046 n ℂ) : Prop := ∀ i j, AuxNs3493 ν a fun x => A x i j
theorem aux_sym_6624.const (M : aux_sym_5046 n ℂ) : aux_sym_6624 ν a fun _ => M := fun _ _ => AuxNs3493.const _
theorem aux_sym_6624.add (h : aux_sym_6624 ν a A) (k : aux_sym_6624 ν a B) : aux_sym_6624 ν a fun x => A x + B x := fun i j => (h i j).add (k i j)
theorem aux_sym_6624.mul (h : aux_sym_6624 ν a A) (k : aux_sym_6624 ν b B) : aux_sym_6624 ν (a + b) fun x => A x * B x :=
  fun i j => AuxNs3493.aux_sym_39 (fun l => (h i l).mul (k l j)) _
theorem aux_sym_6624.smul (h : aux_sym_6624 ν a A) (b : ℕ) (z : ℂ) : aux_sym_6624 ν (b + a) fun x => z • A x := fun i j => (AuxNs3493.const z).mul (h i j)
theorem aux_sym_6624.det (h : aux_sym_6624 ν a A) : AuxNs3493 ν (0 + n * a) fun x => (A x).det := by
  simp only [det_apply']
  exact AuxNs3493.aux_sym_39 (fun σ => (AuxNs3493.const _).mul (by simpa using AuxNs3493.aux_decl_100 (fun i => h (σ i) i) Finset.univ)) _
variable {D : AuxStruct54} {v : X → aux_sym_3583 D.n ℂ} (h : ∀ i, AuxNs3493 ν a fun x => v x i)
include h
theorem aux_sym_6624.ad : aux_sym_6624 ν a fun x => ad D.L ℂ (v x) := fun p q => by
  simp only [aux_sym_6671.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact AuxNs3493.aux_sym_39 (fun i => (h i).mul (AuxNs3493.const (a := 0) _)) _
theorem aux_sym_6624.e2 : aux_sym_6624 ν (a + a) fun x => D.e2 (v x) := by
  have := ((aux_sym_6624.const 1).add ((aux_sym_6624.ad h).smul a 1)).add (zero_add (a + a) ▸ ((aux_sym_6624.ad h).mul (aux_sym_6624.ad h)).smul 0 2⁻¹)
  simp only [one_smul, ← sq] at this
  exact this
end

def auxDef_11178 : Prop := ∀ (D : AuxStruct54) (a : D.AuxNs3719), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, auxDef_4889 D.L D.y₀ γ → aux_sym_47 γ y ∈ a.set →
  ‖aux_sym_47 γ y‖ ≤ C * (1 + ‖y‖)
theorem aux_le_lem_4 {g g' : ℝ} {j : ℂ} (a : 0 < g) (b : g ≤ 1) (c : g' ≤ 1) (e : g' * ‖j‖ ^ 2 = g) : g ≤ ‖j‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖j‖]) (norm_nonneg j) |>.2
variable {D : AuxStruct54} {M k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ}
theorem aux_sym_3032 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, 1 ≤ aux_decl_156 D y * (C * (1 + ‖y‖) ^ (D.n * 2)) := by
  have o : aux_sym_6624 (fun y : aux_sym_3583 D.n ℝ => ‖y‖) 1 D.aux_sym_905 := aux_sym_6624.ad fun i => ⟨1, zero_le_one, fun y => by
    simpa [aux_sym_135] using (norm_le_pi_norm y i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have a : aux_sym_6624 (fun y : aux_sym_3583 D.n ℝ => ‖y‖) 2 D.aux_sym_68 := by
    have := (((o.smul 1 I).add (o.mul o)).smul 0 2⁻¹).smul 0 (-1)
    simp only [neg_smul, one_smul, ← sq] at this
    exact this
  obtain ⟨C, p, h⟩ := ((((aux_sym_6624.const (a := 0) (D.aux_sym_68 D.y₀)).mul a).mul (aux_sym_6624.const (a := 0) (D.aux_sym_68 D.y₀))).add
    (aux_sym_6624.const (1 - D.aux_sym_68 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero] at h
  exact ⟨C, p, fun y m => (det_norm_eq_lem_6 ch aux_sym_1524 m).ge.trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))⟩
theorem norm_le_lem_140 (cn : auxDef_10560) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, ∀ x ∈ D.X, ‖D.aux_sym_9256 (D.e2 Z) x‖ ≤ C * (1 + ‖Z‖) ^ (D.n * 2) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  have a : aux_sym_6624 (fun q : aux_sym_3583 D.n ℂ × D.X => ‖q.1‖) (1 + 1) fun q => D.e2 q.1 := aux_sym_6624.e2 fun i => ⟨1, zero_le_one, fun q => by
    simpa using (norm_le_pi_norm q.1 i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have b : aux_sym_6624 (fun q : aux_sym_3583 D.n ℂ × D.X => ‖q.1‖) (0 + 0) fun q => D.e2 (D.co D.y₀ q.2) := aux_sym_6624.e2 fun i => ⟨|C₀|, abs_nonneg _,
    fun q => (norm_le_pi_norm _ i).trans ((c0 _ q.2.2).2.2.2.2.trans (by simpa using le_abs_self C₀))⟩
  obtain ⟨C, p, h⟩ := (((((aux_sym_6624.const (a := 0) (D.aux_sym_68 D.y₀)).mul a).mul b).mul (aux_sym_6624.const (a := 0) (D.aux_sym_68 D.y₀))).add
    (aux_sym_6624.const (1 - D.aux_sym_68 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero, Nat.reduceAdd] at h
  exact ⟨C, p, fun Z x m => h (Z, ⟨x, m⟩)⟩
theorem aux_le_lem_8998 (ch : N.aux_sym_8136) (cn : auxDef_10560) (aux_sym_6249 : aux_sym_4547) (p : 0 < M) (h : D.AuxStruct153 M k f) (a : D.AuxNs3719) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ a.set, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (D.n * 2 * k) := by
  obtain ⟨η, aux_sym_5940, O, -, o', -, H⟩ := aux_sym_6249 D M a a.K p a.aux_sym_1588.1 a.aux_sym_1588.2
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.aux_sym_1588.1.image_of_continuousOn (((ch D).1 _ aux_sym_4150).1.mono a.aux_sym_1588.2))
    ).exists_bound_of_continuousOn (a1.continuousOn.mono (Set.prod_mono (AuxNs317.aux_sym_60 p aux_sym_5940) o'))
  obtain ⟨B, hB⟩ := a.aux_sym_2926
  obtain ⟨C₂, p₂, g2⟩ := norm_le_lem_140 (D := D) cn
  refine ⟨|C| * (C₂ * (2 * |B| + 2) ^ (D.n * 2)) ^ k, by positivity, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.aux_sym_4347 fun j => I * t j‖ ≤ 2 * (|B| + ‖y‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
    have aux_sym_8407 := (norm_le_pi_norm _ l).trans ((congrArg norm (add_sub_cancel_left y _).symm).trans_le
      (norm_sub_le_of_le (hB t t0 x hx _ tr) le_rfl))
    rw [show (a.aux_sym_4347 fun j => I * t j) l = 2 * I * ((∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) l : ℝ) by
      simp only [AuxStruct54.AuxNs3719.aux_sym_4347, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_two]
    linarith [le_abs_self B]
  have n1 := (hC (_, D.co D.y₀ x) ⟨AuxNs317.aux_lem_15541 p z, x, hx, rfl⟩).trans (le_abs_self C)
  have aux_sym_6544 := (g2 _ x (a.aux_sym_1588.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.aux_sym_4347 fun j => I * t j‖ ≤ (2 * |B| + 2) * (1 + ‖y‖) by nlinarith [abs_nonneg B, norm_nonneg y]) _) p₂)
  rw [← a2 x (a.aux_sym_1588.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 aux_sym_5940).trans_le (z j)) tr, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) aux_sym_6544 k) (by positivity) (abs_nonneg C)).trans_eq ?_
  generalize 2 * |B| + 2 = u, 1 + ‖y‖ = v
  ring
theorem aux_sym_6938 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (cn : auxDef_10560) (aux_sym_6249 : aux_sym_4547) (aux_sym_3836 : AuxNs317.auxDef_7998) (aux_sym_4960 : auxDef_11178) (p : 0 < M) (d : 3 ∣ M) (h : D.AuxStruct153 M k f) :
    ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (4 * D.n * k) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₁, p₁, g1⟩ := aux_sym_3032 (D := D) ch aux_sym_1524
  obtain ⟨𝒞, f1, f2, -⟩ := aux_sym_3836 D M p d
  choose C C0 hC using aux_le_lem_8998 ch cn aux_sym_6249 p h
  choose S hS using aux_sym_4960 D
  obtain ⟨C', hC'⟩ := (f1.image fun a => C a * (1 + S a) ^ (D.n * 2 * k)).bddAbove
  refine ⟨C' * C₁ ^ k, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  have g := aux_sym_298.aux_sym_9507.aux_lem_7335 i
  have b : ‖f (aux_sym_47 γ y)‖ ≤ C' * (1 + ‖y‖) ^ (D.n * 2 * k) := (hC a _ q).trans (le_trans (by
    beta_reduce
    rw [mul_assoc (C a), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hS a y m γ g q, aux_sym_95 y]) _) (C0 a))
      (mul_le_mul_of_nonneg_right (hC' ⟨a, ha, rfl⟩) (by positivity)))
  have aux_sym_1654 := (g1 y m).trans (mul_le_mul_of_nonneg_right (aux_le_lem_4 (c0 y m).1 (c0 y m).2.1 (c0 _ (aux_sym_9938 g m)).2.1 (aux_sym_8275 cn g m).2.2)
    (by positivity))
  rw [h.2 γ i y m, norm_mul, norm_pow, ← aux_sym_364] at b
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ aux_sym_1654 (n := k))).trans ?_
  rw [mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

variable (c : AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224)
theorem aux_eq_lem_3546 (h : D.aux_sym_8435 f) (hy : y ∈ D.X) (w : Fin c.N → ℂ) : aux_decl_266 D (c.B *ᵥ w) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) w := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (((aux_sym_8271 c).1 h).differentiableAt (c.op.1.mem_nhds m)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • w) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← aux_sym_298.aux_sym_3719.aux_lem_31147 c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
variable (y) in
def aux_sym_165 : Set (Fin c.N → ℂ) := (c.cd y + ·) ⁻¹' c.Ω
variable (y) in
def aux_sym_4565 (f : aux_sym_3583 D.n ℝ → ℂ) (z : Fin c.N → ℂ) : ℂ := f (c.pt (c.cd y + z))
variable (y) in
def aux_sym_8265 (G : (Fin c.N → ℂ) → ℂ) (x : aux_sym_3583 D.n ℝ) : ℂ := G (c.cd x - c.cd y)
theorem convex_mem_lem_3 (hy : y ∈ D.X) : IsOpen (aux_sym_165 y c) ∧ Convex ℝ (aux_sym_165 y c) ∧ Bornology.IsBounded (aux_sym_165 y c) ∧ 0 ∈ aux_sym_165 y c :=
  ⟨c.op.1.preimage (by fun_prop), c.op.2.1.translate_preimage_right _,
    (isometry_add_left _).antilipschitz.isBounded_preimage c.op.2.2.1, show c.cd y + 0 ∈ c.Ω by rw [add_zero]; exact (c.bij.2 y hy).1⟩
theorem aux_eq_lem_10926 {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) : c.cd x - c.cd y ∈ aux_sym_165 y c ∧ aux_sym_4565 y c f (c.cd x - c.cd y) = f x := by
  rw [aux_sym_165, aux_sym_4565, Set.mem_preimage, add_sub_cancel, (c.bij.2 x hx).2.1]; exact ⟨(c.bij.2 x hx).1, rfl⟩
theorem eq_of_complex_lem_288 {G : (Fin c.N → ℂ) → ℂ} {z} (h : z ∈ aux_sym_165 y c) : aux_sym_4565 y c (aux_sym_8265 y c G) z = G z := by
  rw [aux_sym_4565, aux_sym_8265, (c.bij.1 _ h).2, add_sub_cancel_left]
theorem aux_lem_6283 (f : aux_sym_3583 D.n ℝ → ℂ) : fderiv ℂ (aux_sym_4565 y c f) 0 = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) :=
  (fderiv_comp_add_left (f := fun v => f (c.pt v)) (c.cd y)).trans (by rw [add_zero])
theorem complex_deriv_lem_163 (h : D.aux_sym_8435 f) : DifferentiableOn ℂ (aux_sym_4565 y c f) (aux_sym_165 y c) := ((aux_sym_8271 c).1 h).comp (by fun_prop) fun _ h => h
theorem of_complex_deriv_lem_2 {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (aux_sym_165 y c)) : D.aux_sym_8435 (aux_sym_8265 y c G) := (aux_sym_8271 c).2
  ((h.comp (f := (· - c.cd y)) (by fun_prop) fun v m => show c.cd y + (v - c.cd y) ∈ c.Ω by rwa [add_sub_cancel]).congr
    fun v m => by rw [aux_sym_8265, (c.bij.1 v m).2]; rfl)
theorem aux_sym_9451 (aux_sym_1403 : aux_sym_298.auxDef_229) (hy : y ∈ D.X) {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (aux_sym_165 y c)) : AnalyticAt ℂ G 0 := by
  obtain ⟨-, -, -, -, m⟩ := aux_sym_1403 D c
  exact (((m _).1 (of_complex_deriv_lem_2 c h) _ (convex_mem_lem_3 c hy).2.2.2).comp (f := (c.cd y + ·)) (analyticAt_const.add analyticAt_id)).congr
    (((convex_mem_lem_3 c hy).1.eventually_mem (convex_mem_lem_3 c hy).2.2.2).mono fun _ => eq_of_complex_lem_288 c)
include hc ce
theorem of_norm_lem_43 (hy : y ∈ D.X) (h : D.aux_sym_8435 f) {C : ℝ} {a : ℕ} (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖x‖) ^ a) : AuxStruct114 (aux_sym_165 y c) a (aux_sym_4565 y c f) := by
  obtain ⟨C₁, C0, h1⟩ := aux_sym_298.aux_sym_3719.up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, aux_sym_7579, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  obtain ⟨S, hS⟩ := (convex_mem_lem_3 c hy).2.2.1.isCompact_closure.exists_bound_of_continuousOn (continuous_infDist_pt (aux_sym_165 y c)ᶜ).continuousOn
  refine ⟨complex_deriv_lem_163 c h, |C| * (S + C₁ * (R + S)) ^ a, fun z m => ?_⟩
  have s1 := (le_abs_self _).trans (hS z (subset_closure m))
  have s0 : 0 ≤ infDist z (aux_sym_165 y c)ᶜ := infDist_nonneg
  have s2 := ball_infDist_subset_compl (x := z) (s := (aux_sym_165 y c)ᶜ)
  generalize infDist z (aux_sym_165 y c)ᶜ = r at *
  refine (mul_le_mul_of_nonneg_right ((b _ (c.bij.1 _ m).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add s1 ?_) a) (abs_nonneg C)
  rcases s0.eq_or_lt with rfl | p
  · rw [mul_zero]; positivity
  have q : 0 < R + S := by linarith
  have := h1 _ (aux_sym_298.aux_sym_3719.aux_sym_165 c hc ce m).1 (r / (R + S)) (by positivity) ((div_le_one q).2 (by linarith)) (by
    rw [← map_smul, ← mulVec_smul, add_smul, one_smul, add_assoc]
    refine (aux_sym_298.aux_sym_3719.aux_sym_165 c hc ce (not_not.1 (s2 ?_))).1
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ q]
    exact mul_lt_mul_of_pos_left ((hR _ m).trans_lt (by linarith)) p)
  rwa [(aux_sym_298.aux_sym_3719.aux_sym_165 c hc ce m).2, ← div_le_iff₀ q, mul_comm, ← div_mul_eq_mul_div]
omit hc ce in
theorem aux_lem_20123 (hy : y ∈ D.X) (aux_sym_3555 : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω) {G} {a : ℕ}
    (h : AuxStruct114 (aux_sym_165 y c) a G) : ∃ C : ℝ, ∀ x ∈ D.X, ‖aux_sym_8265 y c G x‖ ≤ C * (1 + ‖x‖) ^ a := by
  obtain ⟨g, C, hC⟩ := h
  rcases (aux_sym_165 y c)ᶜ.eq_empty_or_nonempty with e | e
  · obtain ⟨S, hS⟩ := (isCompact_of_isClosed_isBounded (isOpen_compl_iff.1 (e ▸ isOpen_empty))
      (convex_mem_lem_3 c hy).2.2.1).exists_bound_of_continuousOn g.continuousOn
    exact ⟨|S|, fun x m => ((hS _ (aux_eq_lem_10926 c (f := 0) m).1).trans (le_abs_self S)).trans
      (le_mul_of_one_le_right (abs_nonneg S) (one_le_pow₀ (aux_sym_95 x)))⟩
  obtain ⟨δ, δ0, -, hδ⟩ := aux_sym_3555
  refine ⟨C / δ ^ a, fun x m => ?_⟩
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((le_infDist e (r := δ / (1 + ‖x‖))).2 fun u q => not_lt.1
    fun l => q (hδ _ (c.bij.2 x m).1 (by
      rwa [(c.bij.2 x m).2.1, mem_ball', dist_eq_norm, ← sub_sub, ← dist_eq_norm]))) a) (norm_nonneg _)).trans
        (hC _ (aux_eq_lem_10926 c (f := 0) m).1)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

end aux_sym_6671.aux_sym_10278.J
