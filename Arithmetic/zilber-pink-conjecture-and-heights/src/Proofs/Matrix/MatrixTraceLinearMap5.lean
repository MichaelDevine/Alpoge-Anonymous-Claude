import Proofs.Matrix.MatrixDetLinearMap29
import Proofs.Matrix.MatrixDetSubmoduleEq48
import Proofs.Matrix.MatrixDetLinearMap24
import Proofs.MvPolynomial.MvpolyMatrixDet236
import Proofs.Measure.MeasureIntegrableIntegralEq82
import Proofs.Matrix.MatrixDetLinearMap13

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31.aux_sym_2428
open Matrix Complex aux_sym_6671 AuxNs1671.AuxNs30
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_822 aux_sym_9136)
open aux_sym_9078.aux_sym_5475 (sym aux_sym_1184)
open aux_sym_2832 (aux_sym_10858 aux_sym_241 aux_sym_8656 AuxNs4330 aux_sym_7858 aux_sym_267 aux_sym_358 aux_sym_4028 aux_sym_9323 aux_sym_161 aux_sym_3063 aux_sym_317)
open aux_sym_2832.aux_sym_220 (aux_sym_4396 aux_sym_10315 AuxNs3239 aux_sym_255 aux_sym_6144)
variable {n g r M k : ℕ} {𝔲 : aux_sym_2832.Sub r} {D : aux_sym_2482 n} {ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} {T : aux_sym_3628 (g + r)} {μ₀ μ s : aux_sym_3583 n ℂ}
  {m m' : AuxNs4330 r ℚ} {f : aux_sym_3628 (g + r) → ℂ}

def aux_sym_3382 (𝔲 : aux_sym_2832.Sub r) (m₀ : AuxNs4330 r ℚ) (d : ℕ) : Set (AuxNs4330 r ℚ) := {m | m.IsSymm ∧ ∀ S ∈ 𝔲, (m * S).trace = d * (m₀ * S).trace}
theorem aux_lem_19733 : AuxNs3239 (aux_sym_3382 𝔲 m) := ⟨⟨isSymm_zero, fun S _ => by simp⟩, fun i j a h b h' => ⟨h.1.add h'.1, fun S s => by
  rw [Matrix.add_mul, trace_add, h.2 S s, h'.2 S s, Nat.cast_add, add_mul]⟩⟩
def aux_sym_9982 (β : aux_sym_3063 g r M →₀ ℕ) : AuxNs4330 r ℚ := ∑ k ∈ β.support, β k • aux_sym_255 k.1
theorem trace_sum_eq_lem_9 (β : aux_sym_3063 g r M →₀ ℕ) (S : AuxNs4330 r ℚ) :
    (aux_sym_9982 β * S).trace = (β.sum fun k e => (e : ℚ) * (aux_sym_317 k.1 ⬝ᵥ S *ᵥ aux_sym_317 k.1)) / 2 := by
  rw [aux_sym_9982, Matrix.sum_mul, trace_sum, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, nsmul_eq_mul, mul_div_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div, aux_sym_255, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem aux_sym_179 (a : AuxStruct182) {c 𝒯} (G : aux_sym_2832.aux_sym_8606 g M c 𝒯) (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) (h : f ∈ 𝒟.aux_sym_4243) : ∃ k m d, f ∈ aux_sym_10315 g M k (aux_sym_3382 𝔲 m d) := by
  obtain ⟨d, P, hP, -, rfl⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i, aux_sym_2832.sumDef_207 𝔲 (𝒟.α i) β :=
    (isEmpty_or_nonempty (Fin 𝒟.n)).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => 𝒟.hom i j⟩
  refine ⟨_, aux_sym_9982 β, _, aux_sym_2832.aux_sym_220.eval_mem_of_mvpoly_complex_lem aux_lem_19733 (d := 1) (k := β.degree) (x := 𝒟.θ) (fun i => aux_sym_4396.aux_sym_179 (μ := aux_sym_9982 (𝒟.α i)) ?_
    ⟨Finset.sum_induction _ Matrix.IsSymm (fun _ _ a b => a.add b) isSymm_zero fun k _ =>
      (Matrix.IsSymm.ext fun i j => by simp [aux_sym_255, mul_comm] : (aux_sym_255 k.1).IsSymm).smul _,
      fun S s => by rw [trace_sum_eq_lem_9, trace_sum_eq_lem_9, (hβ i).2 S s, Nat.cast_one, one_mul]⟩) hP⟩
  have := aux_sym_4396.aux_decl_100 (𝒟.α i).support fun k => (aux_sym_2832.aux_sym_220.aux_lem_5727 ⟨a.G.f.fld_1768, a.G.f.fld_1605, a.l.aux_sym_1008, a.l.fld_164, a.l.fld_558, a.l.aux_sym_8447⟩ a.b.hB1 G
    (a.b.aux_sym_9596 g r M c 𝒯 G) k).pow (𝒟.α i k)
  simp only [mul_one] at this
  rw [← (hβ i).1, show (fun T => 𝒟.θ T i) = ∏ k ∈ (𝒟.α i).support, (fun T => aux_sym_2832.co M T k) ^ 𝒟.α i k from
    funext fun T => by rw [Finset.prod_apply]; rfl]
  exact this

def aux_sym_6682 {R : Type} (X : AuxNs196 (g + r) R) : AuxNs4330 r R := X.submatrix (fun i => aux_sym_7858 g r (.inr (.inl i))) fun j => aux_sym_7858 g r (.inr (.inr j))
theorem aux_eq_lem_11288 {R : Type} [Field R] {c : R} {a : AuxNs196 g R} {v : aux_sym_8656 g r R} {S : AuxNs4330 r R} : aux_sym_6682 (aux_sym_241 c a v S) = S := by
  ext; simp [aux_sym_6682, aux_sym_241, aux_sym_2832.aux_sym_7739]
def aux_sym_78 (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ) (m : AuxNs4330 r ℚ) : aux_sym_3583 n ℚ := fun i => -(m * aux_sym_6682 (ρ (Pi.single i 1))).trace
theorem aux_decl_262 (K : Type) [Field K] [CharZero K] (s : aux_sym_3583 n K) :
    aux_decl_221 K (aux_sym_78 ρ m) ⬝ᵥ s = -(m.map (Rat.cast : ℚ → K) * aux_sym_6682 (aux_sym_332 ρ K s)).trace := by
  rw [aux_sym_332, Fintype.linearCombination_apply, show aux_sym_6682 (∑ i, s i • (ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) =
    ∑ i, s i • aux_sym_6682 ((ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) by ext; simp [aux_sym_6682, Matrix.sum_apply], Matrix.mul_sum, trace_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_neg, mul_comm]
  congr 1
  simp [aux_decl_221, aux_sym_78, Matrix.trace, Matrix.mul_apply, aux_sym_6682]
theorem trace_eq_lem_51 (x : aux_sym_3583 n ℚ) : aux_sym_78 ρ m ⬝ᵥ x = -(m * aux_sym_6682 (ρ x)).trace := by
  rw [show ρ x = aux_sym_332 ρ ℚ x from ((congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).trans
    (Fintype.linearCombination_apply _ _ _).symm]
  exact aux_decl_262 ℚ x
section
variable (a : AuxStruct182) (aux_sym_10091 : aux_sym_8415) (pb : aux_sym_5800 𝔲 D ρ)
include aux_sym_10091 pb
theorem aux_eq_lem_3566 (h : m.IsSymm) (h' : m'.IsSymm) (e : aux_sym_78 ρ m = aux_sym_78 ρ m') : m = m' :=
  aux_sym_2832.aux_sym_220.aux_eq_lem_4235 h h' (MonoidHom.ext fun S => by
    obtain ⟨s, u⟩ := ((aux_sym_10091 n g r 𝔲 D ρ pb ℂ).2.1 _).2 ⟨0, 0, 0, _, by simp [aux_sym_2941], isSymm_add_transpose_self S.toAdd, rfl⟩
    have := (aux_decl_262 ℂ s).symm.trans ((congrArg (aux_decl_221 ℂ · ⬝ᵥ s) e).trans (aux_decl_262 ℂ s))
    rw [u, aux_eq_lem_11288, neg_inj] at this
    exact congrArg aux_sym_2832.aux_sym_2758 this)
include a
theorem complex_lem_286 (h : aux_sym_6738 ρ T μ) (u : s ∈ aux_sym_8744 D.L D.w ℂ 2) :
    (aux_sym_6682 (aux_sym_332 ρ ℂ s)).IsSymm ∧ aux_sym_6738 ρ (T + aux_sym_161 g (aux_sym_6682 (aux_sym_332 ρ ℂ s))) (aux_sym_344 D s *ᵥ μ) := by
  obtain ⟨-, aux_sym_6691, aux_sym_5404, -, -, aux_sym_4226⟩ := aux_sym_10091 n g r 𝔲 D ρ pb ℂ
  have m1 := (a.l.aux_sym_1008 g r).1 ℂ
  obtain ⟨S, e⟩ := (aux_sym_4226 s).1 u
  obtain ⟨c, x, v, S', -, aux_sym_4960, e'⟩ := (aux_sym_6691 _).1 ⟨s, e⟩
  obtain rfl : S = S' := ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e').2.2.2
  have aux_sym_755 := (a.l.aux_sym_8447 g r T h.1).2.2.1
  obtain ⟨c', x', v', S'', sp, -, e''⟩ := (aux_sym_6691 _).1 ⟨(2 * I) • μ, (map_smul _ _ _).trans (h.2.symm.trans aux_sym_755)⟩
  rw [← ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e'').2.1] at sp
  obtain ⟨-, s1, -, s2⟩ := (a.l.fld_558 g r).1 T h.1
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, -⟩ := (a.l.fld_558 g r).2.1 (aux_sym_358 T) h.1.2 (aux_sym_4028 T) _ (s1.add aux_sym_4960)
  have q : (2 * I) • aux_sym_332 ρ ℂ (aux_sym_344 D s *ᵥ μ) = aux_sym_2832.aux_sym_8744 T + (aux_sym_241 0 0 0 S * aux_sym_2832.aux_sym_8744 T - aux_sym_2832.aux_sym_8744 T * aux_sym_241 0 0 0 S) := by
    rw [aux_sym_344, add_mulVec, one_mulVec, map_add, aux_sym_5404, e, h.2, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  rw [e, aux_eq_lem_11288, s2]
  refine ⟨aux_sym_4960, p1, ?_⟩
  rw [q, (a.l.aux_sym_8447 g r _ p1).2.2.1, p2, aux_sym_838, aux_sym_2364, aux_sym_755, (m1 _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [aux_sym_2941]) sp, ← one_smul ℂ (aux_sym_241 0 _ _ _),
    (m1 _ _ _ _ _ _ _ _ _).1, show ∀ w : aux_sym_8656 g r ℂ, aux_sym_2832.aux_sym_6869 0 w = 0 from fun w => by simp [aux_sym_2832.aux_sym_6869]]
  congr 1
  · simp
  · simp
  · simp
  · module
theorem aux_lem_26175 (aux_sym_1545 : auxDef_6409) {t : aux_sym_2504 D μ₀ → Fin (g + r) → Fin (g + r) → ℂ} (aux_sym_4960 : ∀ F, (Matrix.of (t F)).IsSymm)
    (pt : ∀ μ, μ ∈ aux_sym_94 D μ₀ ↔ ∃ T, aux_sym_6738 ρ T μ) (ht : ∀ T μ, aux_sym_6738 ρ T μ → ∀ F, AuxNs564 D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F)
    (tr : ∀ a, auxDef_4889 D μ₀ a → ∀ T μ T', aux_sym_6738 ρ T μ → aux_sym_6738 ρ T' (a.map ofReal *ᵥ μ) → (aux_sym_9323 T').map im = (aux_sym_9323 T).map im)
    (aux_sym_1524 : ∀ μ ∈ aux_sym_94 D μ₀, ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N)
    (w : aux_sym_4396 M k m f) : MatrixDetComplexStruct D μ₀ 0 (aux_sym_78 ρ m) fun F => f (Matrix.of (t F)) := by
  refine ⟨fun F ⟨μ, h⟩ => ?_, fun μ F h b d => ?_, fun s u μ F h => ?_, fun μ F h => ?_⟩ <;> obtain ⟨T, hT⟩ := (pt μ).1 h.1 <;>
    obtain ⟨e, aux_sym_5420⟩ := ht T μ hT F h
  · have A : AnalyticAt ℂ (fun v => f (sym v)) (aux_sym_1184 T) := aux_sym_2832.aux_sym_5475.Q.complex_lem_373 _ _ (a.aux_sym_4537 g r).1 (w.aux_sym_5811.comp (f := fun v i j => sym v i j)
      (fun v _ => (AnalyticAt.pi fun i => AnalyticAt.pi fun j => aux_sym_9078.aux_sym_5475.complex_analytic_lem_51 analyticAt_id i j).differentiableAt.differentiableWithinAt)
      fun v h => h) _ (show sym (aux_sym_1184 T) ∈ aux_sym_10858 g r by rw [aux_sym_9078.aux_sym_5475.aux_eq_lem_13595 hT.1.1]; exact hT.1)
    have := A.comp_of_eq' (f := fun F => aux_sym_1184 (Matrix.of (t F)))
      (AnalyticAt.pi fun p => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 aux_sym_5420 p.1.1) p.1.2) (congrArg aux_sym_1184 e)
    simp only [fun F => aux_sym_9078.aux_sym_5475.aux_eq_lem_13595 (aux_sym_4960 F)] at this
    exact this.analyticWithinAt
  · rw [pow_zero, mul_one, e]
    exact congrArg f (ht T μ hT _ (of_det_lem_17 d h)).1
  · obtain ⟨s1, v⟩ := complex_lem_286 a aux_sym_10091 pb hT (neg_mem (show s ∈ S.G D ℂ 2 from u))
    refine (congrArg f (ht _ _ v _ (of_det_complex_lem (aux_lem_6554 u) (det_ne_zero_lem_20 u) ((pt _).2 ⟨_, v⟩)
      (by rwa [mulVec_mulVec, aux_eq_lem_8006 u, one_mulVec]))).1).trans ?_
    rw [e, w.idx T hT.1 _ s1, aux_sym_6144, ← neg_neg (Matrix.trace _), ← aux_decl_262, dotProduct_neg, neg_neg]
  choose μ' e1 f1 using fun b : {b // auxDef_4889 D μ₀ b} => aux_lem_13783 b.2 h
  choose T' h' using fun b => (pt _).1 (f1 b).1
  let z := fun b : {b // auxDef_4889 D μ₀ b} => b.1.map ofReal *ᵥ μ
  have aux_sym_7635 : ∀ i j, (fun b => b.1⁻¹ i j) ∈ S.aux_sym_5800 z := fun i j => (aux_sym_1524 μ h.1).imp fun _ q => q.imp fun _ q b =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (q b.1 b.2 i j)
  have aux_sym_4725 : ∀ i j, (fun b => |aux_sym_822 (aux_sym_358 (T' b)) i j|) ∈ S.aux_sym_5800 z := fun i j => (S.sum_mem_lem_26 z fun p => S.sum_mem_lem_26 z fun q => mul_mem (aux_sym_7635 p q)
      (S.aux_mem_lem_2433 z (2 * I * μ q * ρ (Pi.single p 1) (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inl j))).re)).imp fun _ q => q.imp fun _ q b => by
    have e2 : μ' b = aux_sym_267 b.1⁻¹ *ᵥ μ := by
      conv_rhs => rw [e1 b, mulVec_mulVec, ← aux_eq_lem_698, nonsing_inv_mul _ b.2.1.isUnit, AuxNs30.aux_eq_lem_3313, one_mulVec]
    have h_step_25258 : (aux_sym_822 (aux_sym_358 (T' b)) i j : ℂ) = ∑ p, ∑ q, (b.1⁻¹ p q : ℝ) *
        (2 * I * μ q * ρ (Pi.single p 1) (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inl j))) := by
      have := congrFun (congrFun ((a.l.aux_sym_8447 g r _ (h' b).1).2.2.1.symm.trans (h' b).2) (aux_sym_7858 g r (.inl i))) (aux_sym_7858 g r (.inl j))
      rw [e2] at this
      refine Eq.trans (by simp [aux_sym_241, aux_sym_2832.aux_sym_7739, aux_sym_267]) (this.trans ?_)
      simp only [Matrix.smul_apply, aux_sym_332, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, aux_sym_267, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    replace h_step_25258 := congrArg re h_step_25258
    simp only [ofReal_re, re_sum, re_ofReal_mul] at h_step_25258
    rw [abs_abs, h_step_25258]
    exact q b
  obtain ⟨C₁, N₁, n1⟩ := aux_sym_1545 g M
  obtain ⟨C₂, -, aux_sym_6544⟩ := w.aux_sym_2926
  obtain ⟨C, N, q⟩ := mul_mem (mul_mem (S.aux_mem_lem_2433 z C₂) (pow_mem (S.aux_mem_lem_2022 z (f := fun b => ‖aux_sym_9136 M (aux_sym_358 (T' b))‖) (mul_mem (S.aux_mem_lem_2433 z C₁)
    (pow_mem (add_mem (one_mem _) (S.sum_mem_lem_26 z fun i => S.sum_mem_lem_26 z (aux_sym_4725 i))) N₁)) fun b => (abs_norm _).trans_le (n1 _ (h' b).1.2)) k))
    (S.aux_mem_lem_2433 z ‖aux_sym_6144 m (aux_sym_9323 T)‖)
  refine ⟨|C| * (1 + ‖μ‖) ^ N, N, fun b hb => ?_⟩
  have := aux_sym_6544 _ (h' ⟨b, hb⟩).1
  rw [aux_sym_2832.aux_sym_220.trace_norm_eq_lem, ← tr b hb _ _ T (h' ⟨b, hb⟩) (by have := e1 ⟨b, hb⟩; rw [this] at hT; exact hT), ← aux_sym_2832.aux_sym_220.trace_norm_eq_lem] at this
  refine (congrArg (‖f ·‖) (ht _ _ (h' ⟨b, hb⟩) _ (f1 _)).1).trans_le (this.trans ((le_abs_self _).trans ((q ⟨b, hb⟩).trans ?_)))
  rw [mul_assoc, ← mul_pow]
  have aux_sym_3129 : 0 ≤ ∑ i, ∑ j, |b i j| := by positivity
  have aux_sym_2778 : ‖z ⟨b, hb⟩‖ ≤ (∑ i, ∑ j, |b i j|) * ‖μ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_sum_le_of_le _ fun j _ => (norm_mul _ _).trans_le (mul_le_mul (Complex.norm_real _).le (norm_le_pi_norm μ j)
      (norm_nonneg _) (abs_nonneg (b i j)))).trans ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |b i j|) (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)))
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg μ]) N) (by positivity) (abs_nonneg C)
end

theorem aux_decl_363 (a : AuxStruct182) (aux_sym_10091 : aux_sym_8415) (aux_sym_8060 : auxDef_2992) (aux_sym_3069 : auxDef_13247) (aux_sym_7649 : auxDef_12162) (aux_sym_1545 : auxDef_6409) (aut : auxDef_11238) : aux_sym_2246 := by
  intro n g r 𝔲 D ρ T₀ μ₀ pb h₀ M c 𝒯 Γ G _ 𝒟 f hf
  classical
  obtain ⟨p0, pt⟩ := aux_sym_8060 n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨-, B, t, -, aux_sym_4960, ht⟩ := aux_sym_7649 n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨k, m, d, w⟩ := aux_sym_179 a G 𝒟 hf
  obtain ⟨u, aux_sym_8840, q, rfl⟩ := aux_sym_2832.aux_sym_220.complex_sum_eq_lem_11 w
  have inj : Set.InjOn (aux_sym_78 ρ) u.support := fun x b y b' => aux_eq_lem_3566 aux_sym_10091 pb (q x b).1 (q y b').1
  have li := inj.leftInvOn_invFunOn
  choose! P hP using fun μ => (pt μ).1
  have un : ∀ T μ, aux_sym_6738 ρ T μ → P μ = T := fun T μ h =>
    ((ht _ μ (hP μ ((pt μ).2 ⟨T, h⟩))).2.1 _ (ht T μ h).1).1.symm.trans ((ht T μ h).2.1 _ (ht T μ h).1).1
  refine ⟨fun μ => (∑ x ∈ u.support, u x) (P μ), ⟨0, u.support.image (aux_sym_78 ρ),
    fun χ F => u (Function.invFunOn (aux_sym_78 ρ) u.support χ) (Matrix.of (t F)), Finset.forall_mem_image.2 fun x b => ⟨?_,
      Finset.forall_mem_image.2 fun y b' v aux_sym_6589 => ?_⟩, fun μ F h => ?_⟩, fun T μ h => congrArg _ (un T μ h)⟩
  · beta_reduce
    rw [li b]
    exact aux_lem_26175 a aux_sym_10091 pb aux_sym_1545 aux_sym_4960 pt (fun T μ h => (ht T μ h).2.1) (aux_sym_3069 n g r 𝔲 D ρ T₀ μ₀ pb h₀).2.2
      (fun μ h => ((aut n D μ₀ p0).2.1 μ h).2.2) (aux_sym_8840 x)
  · obtain ⟨S, hS, e⟩ := ((a.l.aux_sym_1008 g r).2.2.1 𝔲 _).1 ((pb.u.2 v).1 aux_sym_6589)
    rw [trace_eq_lem_51, trace_eq_lem_51, e, aux_eq_lem_11288, (q x b).2 S hS, (q y b').2 S hS]
  · beta_reduce
    rw [Finset.sum_image inj, Finset.sum_apply, ((ht _ μ (hP μ h.1)).2.1 F h).1]
    exact Eq.congr_left (Finset.sum_congr rfl fun x b => by rw [li b])

end AuxNs1671.AuxNs31.aux_sym_2428
