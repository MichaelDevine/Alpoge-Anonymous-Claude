import Proofs.MvPolynomial.MvpolyMatrixDetEq80
import Proofs.MvPolynomial.MvpolyPolyMatrixEq72

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.G
open Matrix Complex MvPolynomial Filter Topology Metric aux_sym_6671 aux_sym_6671.aux_sym_779 aux_sym_6671.aux_sym_8411 AuxNs1671.A AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_6975 aux_sym_1179 aux_sym_6188 mvpolyComplexDistDef_12)
open aux_sym_9078.aux_sym_5475 (sym)
open aux_sym_2281.AuxNs3645 (aux_sym_10665)

theorem aux_sym_5442 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) {D : AuxStruct54} {y : ℂ → aux_sym_3583 D.n ℝ} {Q : ℂ → aux_sym_5046 D.n ℂ} (ar : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.X)
    (cl : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_6671.G.AuxNs3155 D (y t) (Q t)) (j) : ∃ p q : MvPolynomial _ ℂ, eval (aux_sym_6188 Q 0) p ≠ 0 ∧
      ∀ t ∈ ball (0 : ℂ) 1, eval (aux_sym_6188 Q t) p * D.co D.y₀ (y t) j = eval (aux_sym_6188 Q t) q := by
  have h0 := aux_mem_lem_687 D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar t ht)
  let T : aux_sym_5046 D.n ℂ → aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 D.n ℂ × aux_sym_3583 D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.aux_sym_68 D.y₀ * A) ∘ₗ aux_sym_5248 D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.aux_sym_68 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v aux_sym_6589 => ?_
    rw [← (complex_eq_lem_584 (aux_lem_4386 h0 (k 0 z0).1) aux_sym_6589).1, ← aux_eq_lem_10497 ((aux_sym_110 aux_sym_1524 h0 (k 0 z0).1 (k 0 z0).2.1).1 v aux_sym_6589), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.aux_sym_68 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => mvpoly_complex_eq_of_linear_map_lem (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.aux_sym_68 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => mvpoly_complex_eq_of_linear_map_lem (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.aux_sym_68 D.y₀ - D.pm D.y₀)) 0
  have aux_sym_8077 : ∀ t, (eval (aux_sym_6188 Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine ⟨(Matrix.of M).det, ((Matrix.of M).adjugate *ᵥ r) j, ?_, fun t ht => ?_⟩
  · rw [RingHom.map_det, aux_sym_8077, hS, LinearMap.toMatrix'_id, det_one]
    exact one_ne_zero
  · have w := aux_lem_4386 h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.aux_sym_68 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := complex_eq_lem_584 w ((aux_sym_110 aux_sym_1524 h0 (k t ht).1 (k t ht).2.1).2 _ (of_complex_lem_604 (ar t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (aux_eq_lem_2314 h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (aux_sym_6188 Q t) ∘ r = (eval (aux_sym_6188 Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [aux_sym_8077, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have aux_sym_7858 := (eval (aux_sym_6188 Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at aux_sym_7858
    exact aux_sym_7858.symm

def aux_sym_231 (G : ℕ) : Matrix (Fin G) (aux_sym_6975 G) ℂ := fromCols 1 0
theorem aux_eq_lem_7968 {G : ℕ} (S T : aux_sym_3628 G) : aux_sym_231 G * fromRows S T = S := by simp [aux_sym_231, fromCols_mul_fromRows]
theorem aux_eq_lem_13924 {G : ℕ} (S T : aux_sym_3628 G) : lo G * fromRows S T = T := by simp [lo, fromCols_mul_fromRows]
section
variable {N N' : Type} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
theorem eq_zero_of_matrix_complex_lem_32 {p : Matrix N N ℂ} {p' : Matrix N' N' ℂ} {Q} (h : AuxNs3155 (fromBlocks p 0 0 p') (fromBlocks 1 0 0 0) Q) :
    ((1 - p) * Q.toBlocks₁₁ = 0 ∧ ∃ u, Q.toBlocks₁₁ * u = p) ∧ (1 - p') * Q.toBlocks₂₂ = 0 ∧ ∃ u, Q.toBlocks₂₂ * u = p' := by
  obtain ⟨⟨h1, u, h2⟩, h3⟩ := h
  rw [← fromBlocks_toBlocks Q] at h1 h2 h3
  rw [← fromBlocks_toBlocks u] at h2
  rw [aux_lem_479, ← fromBlocks_zero] at h1
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] at h1 h2 h3
  simp only [h3.2.1, ← h3.2.2.1, Matrix.zero_mul, add_zero, zero_add] at h2
  exact ⟨⟨h1.1, _, h2.1⟩, h1.2.2.2, _, h2.2.2.2⟩
omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem eq_of_matrix_complex_lem_187 {m : ℕ} (q : _ → Matrix N N ℂ) (q' : _ → Matrix N' N' ℂ) (z : Fin m → ℂ) :
    aux_sym_10135 (fun a => fromBlocks (q a) 0 0 (q' a)) z = fromBlocks (aux_sym_10135 q z) 0 0 (aux_sym_10135 q' z) := by
  ext (i | i) (k | k) <;> simp [aux_sym_10135, Matrix.sum_apply]
end
variable {g r L M : ℕ} {B : AuxNs6218 g}
def aux_sym_861 (x : B.P r) : Matrix (aux_sym_6975 (g + r) ⊕ Fin B.D.n) (aux_sym_6975 (g + r) ⊕ Fin B.D.n) ℂ := fromBlocks (aux_sym_1179 x.1 * lo (g + r)) 0 0 (B.D.aux_sym_68 x.2)

theorem of_complex_dist_lem_9 (a : AuxStruct182) (x : AuxStruct44) {z : ℂ → B.P r} {Q} {n : ℕ} (m : ∀ t ∈ ball (0 : ℂ) 1, (z t).2 ∈ B.D.X) (aux_sym_5811 : aux_sym_9078.aux_sym_8435 fun t => aux_decl_368 (z t))
    (ho : aux_sym_9078.aux_sym_8435 (aux_sym_6188 Q)) (cl : ∀ t ∈ ball (0 : ℂ) 1, AuxNs3155 (aux_sym_861 (z t)) (fromBlocks 1 0 0 0) (Q t)) (rk : mvpolyComplexDistDef_12 n (aux_sym_6188 Q)) :
    mvpolyComplexDistDef_12 n fun t => aux_decl_368 (z t) := by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices ∀ j, ∃ p q : MvPolynomial _ ℂ, eval (aux_sym_6188 Q 0) p ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, eval (aux_sym_6188 Q t) p * aux_decl_368 (z t) j = eval (aux_sym_6188 Q t) q from
    (a.G.f.fld_1842 _ _ n _ _ ho aux_sym_5811 rk).2 fun j => (this j).elim fun p ⟨q, h1, h2⟩ => ⟨.C p * .X - .C q, ⟨0, z0, fun e => h1 (by
      simpa [Polynomial.coeff_C] using congrArg (·.coeff 1) e)⟩, fun t u => by simp [h2 t u]⟩
  rintro (j | j)
  · obtain ⟨u, hu⟩ := (eq_zero_of_matrix_complex_lem_32 (cl 0 z0)).1.2
    let K := MvPolynomial ((aux_sym_6975 (g + r) ⊕ Fin B.D.n) × (aux_sym_6975 (g + r) ⊕ Fin B.D.n)) ℂ
    let P := fun A : Matrix (Fin (g + r)) (aux_sym_6975 (g + r)) ℂ => A.map (C : ℂ → K) *
      (of fun i k => MvPolynomial.X (.inl i, .inl k) : aux_sym_9078.AuxNs196 (g + r) K) * (u * aux_sym_1179 (0 : aux_sym_3628 (g + r))).map (C : ℂ → K)
    have e : ∀ t A, (eval (aux_sym_6188 Q t)).mapMatrix (P A) = A * (Q t).toBlocks₁₁ * (u * aux_sym_1179 (0 : aux_sym_3628 (g + r))) := fun t A => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      congr 1
      exacts [congrArg₂ _ (Matrix.ext fun _ _ => eval_C _) (Matrix.ext fun _ _ => eval_X _), Matrix.ext fun _ _ => eval_C _]
    refine ⟨(P (lo (g + r))).det, (P (aux_sym_231 (g + r)) * (P (lo (g + r))).adjugate) j.1 j.2, ?_, fun t ht => ?_⟩
    · rw [RingHom.map_det, e, Matrix.mul_assoc, ← Matrix.mul_assoc _ u, hu, Matrix.mul_assoc, aux_eq_lem_12175, eq_of_matrix_complex_lem_16, det_one]
      exact one_ne_zero
    · have c := (eq_zero_of_matrix_complex_lem_32 (cl t ht)).1.1
      rw [sub_mul, one_mul, sub_eq_zero] at c
      have c' : (eval (aux_sym_6188 Q t)).mapMatrix (P (aux_sym_231 (g + r))) = (z t).1 * (eval (aux_sym_6188 Q t)).mapMatrix (P (lo (g + r))) := by
        rw [e, e, ← Matrix.mul_assoc (z t).1, ← Matrix.mul_assoc (z t).1]
        conv_lhs => rw [c, ← Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_231 (g + r)), ← Matrix.mul_assoc (aux_sym_231 (g + r)), aux_sym_1179, aux_eq_lem_7968, Matrix.mul_assoc]
      refine Eq.symm (congrFun (congrFun (show (eval (aux_sym_6188 Q t)).mapMatrix _ = eval (aux_sym_6188 Q t) (P (lo (g + r))).det • (z t).1 from ?_) j.1) j.2)
      rw [map_mul, c', RingHom.map_adjugate, mul_assoc, mul_adjugate, RingHom.map_det, mul_smul_comm, mul_one]
  · obtain ⟨p, q, h⟩ := aux_sym_5442 x.ch x.aut (Q := fun t => (Q t).toBlocks₂₂) m (fun t u => (eq_zero_of_matrix_complex_lem_32 (cl t u)).2) j
    exact ⟨rename (Prod.map .inr .inr) p, rename (Prod.map .inr .inr) q, by simp only [eval_rename]; exact h⟩

theorem aux_sym_3953 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1247 : convexMvpolyDetDef) (G : AuxNs4042 B r L M) {l : B.L r} {y} (aux_sym_9307 : aux_sym_5787 l y) :
    ∃ (q : _ → aux_sym_298.AuxNs196 G.aux_sym_3431 ℂ) (η : aux_sym_298.complexDef_360 G.aux_sym_3431 → Fin (aux_sym_5355 l y) → ℂ) (R : aux_sym_298.complexDef_360 G.aux_sym_3431 → aux_sym_298.AuxNs196 G.aux_sym_3431 ℂ),
      (∀ w, fromBlocks 1 0 0 0 * aux_sym_10135 q w = aux_sym_10135 q w * fromBlocks 1 0 0 0) ∧ (∀ z ∈ B.X r, ∀ w, (1 - aux_sym_861 z) * aux_sym_10135 q w = 0 → z ∈ aux_sym_179 l y) ∧
      ∀ v ∈ G.aux_sym_3431.X, G.aux_sym_283 v ∈ aux_sym_179 l y → (AnalyticAt ℂ η v ∧ aux_sym_10665 R v) ∧ (1 - aux_sym_861 (G.aux_sym_283 v)) * aux_sym_10135 q (η v) = 0 ∧
        aux_sym_10135 q (η v) * R v * aux_sym_861 (G.aux_sym_283 v) = aux_sym_861 (G.aux_sym_283 v) := by
  obtain ⟨⟨Ω, Φ, op, -, m0, e0, im, aux_sym_5420, aux_sym_8220, Ξ, b, h⟩, -⟩ := aux_sym_1247 g r B l y aux_sym_9307
  generalize aux_sym_5355 l y = m at *
  have aux_sym_7779 : aux_sym_179 l y ⊆ B.X r := fun z u => ⟨u.1.1, ((B.aux_sym_10405.2.1 _ _).1 u.2.1).2⟩
  have aux_sym_4298 := aux_sym_7779 (im.le ⟨0, m0, e0⟩)
  have o := aux_sym_4298.2
  have aux_sym_5884 := (a.l.aux_sym_8447 g r _ aux_sym_4298.1).1.isUnit
  generalize aux_sym_2832.aux_sym_7649 y.1 = F at h aux_sym_5884
  let Λ₀ := (Fintype.linearCombination ℂ (M := Fin (g + r) → Fin (g + r) → ℂ) Ξ).prod (Fintype.linearCombination ℂ b)
  replace h : ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔ (∃ k : aux_sym_3628 (g + r), k.det ≠ 0 ∧ aux_sym_1179 z.1 * k = F * fromRows (1 : aux_sym_3628 (g + r)) (of (Λ₀ w).1)) ∧
    B.D.co y.2 z.2 = (Λ₀ w).2 := h
  obtain ⟨Λ, hΛ⟩ := Λ₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e => aux_sym_8220 0 m0
    ((HasDerivAt.unique ((aux_sym_5420 0 m0).differentiableAt.hasFDerivAt.hasLineDerivAt w) ((hasDerivAt_const _ (aux_decl_368 y)).congr_of_eventuallyEq
      (.of_forall fun t => congrArg aux_decl_368 ((h _ y aux_sym_4298).2 (by
        simpa only [map_add, map_smul, e, smul_zero, add_zero] using (h 0 y aux_sym_4298).1 ⟨m0, e0⟩)).2))).trans (map_zero _).symm))
  have pm : ∀ w, B.D.pm y.2 *ᵥ (Λ₀ w).2 = (Λ₀ w).2 := fun w => by
    obtain ⟨t, t1, t0⟩ := (((((continuous_id.smul continuous_const).tendsto' (0 : ℂ) _ (zero_smul _ w)).eventually (op.mem_nhds m0)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    replace t1 : t • w ∈ Ω := t1
    have u := aux_sym_7779 (im.le ⟨_, t1, rfl⟩)
    have := (((x.ch B.D).1 _ o).2 _ u.2).1
    rw [((h _ _ u).1 ⟨t1, rfl⟩).2, map_smul, Prod.smul_snd, mulVec_smul] at this
    exact smul_right_injective _ t0 this
  obtain ⟨q, eq⟩ : ∃ q, ∀ w, aux_sym_10135 q w = fromBlocks (F * fromRows (1 : aux_sym_3628 (g + r)) (of (Λ₀ w).1) * lo (g + r)) 0 0 (B.D.e2 (Λ₀ w).2 * B.D.aux_sym_68 y.2) :=
    ⟨_, fun w => (eq_of_matrix_complex_lem_187 (fun a => a.2.elim (a.1.elim (F * fromRows (1 : aux_sym_3628 (g + r)) (0 : aux_sym_3628 (g + r)) * lo (g + r)) fun i => F * fromRows (0 : aux_sym_3628 (g + r)) (Ξ i) * lo (g + r)) fun _ => 0)
      (fun a => a.1.elim (a.2.elim (B.D.aux_sym_68 y.2) fun _ => 0) fun i => a.2.elim (ad B.D.L ℂ (b i) * B.D.aux_sym_68 y.2) fun j =>
        (2 : ℂ)⁻¹ • (ad B.D.L ℂ (b i) * ad B.D.L ℂ (b j) * B.D.aux_sym_68 y.2)) w).trans (by
      rw [show of (Λ₀ w).1 = ∑ i, w i • Ξ i from rfl, show fromRows (1 : aux_sym_3628 (g + r)) (∑ i, w i • Ξ i) =
        fromRows 1 0 + ∑ i, w i • fromRows 0 (Ξ i) by ext (i | i) k <;> simp [Matrix.sum_apply],
        show (Λ₀ w).2 = ∑ i, w i • b i from rfl, AuxStruct54.e2, aux_sym_6671.L.sum_eq_of_finset_lem_161, sq, Finset.sum_mul_sum]
      simp only [aux_sym_10135, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
        Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, aux_sym_8511, smul_mul_smul_comm, add_mul, Finset.sum_mul, Finset.smul_sum,
        add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add, mul_comm (w _) (w _)])⟩
  let A := fun v : aux_sym_298.complexDef_360 G.aux_sym_3431 => F⁻¹ * aux_sym_1179 (G.aux_sym_283 v).1
  refine ⟨q, fun v => Λ (of.symm (lo (g + r) * A v * (aux_sym_231 (g + r) * A v)⁻¹), B.D.co y.2 (G.aux_sym_283 v).2), fun v => fromBlocks (aux_sym_1179 (0 : aux_sym_3628 (g + r)) * (aux_sym_231 (g + r) * A v) * lo (g + r)) 0 0
    (B.D.e2 (-B.D.co y.2 (G.aux_sym_283 v).2)), fun w => by rw [eq, aux_sym_7797, aux_sym_7797, one_mul, mul_one, zero_mul, mul_zero],
    fun z hz w e => im.le ⟨w, (h w z hz).2 ?_⟩, fun v aux_sym_6589 u => ?_⟩
  · rw [eq, aux_sym_861, aux_lem_479, aux_sym_7797, ← fromBlocks_zero, fromBlocks_inj, sub_mul, one_mul, sub_eq_zero] at e
    obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hz.2
    have e1 := congrArg (· * aux_sym_1179 (0 : aux_sym_3628 (g + r))) e.1.symm
    simp only [Matrix.mul_assoc, aux_eq_lem_12175, Matrix.mul_one] at e1
    refine ⟨⟨_, (isUnit_det_of_left_inverse (B := aux_sym_231 (g + r) * (F⁻¹ * aux_sym_1179 z.1)) ?_).ne_zero, e1⟩, neg_add_eq_zero.1 ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ aux_sym_5884, aux_eq_lem_7968]
    have p2 : B.D.pm y.2 *ᵥ (-B.D.co y.2 z.2 + (Λ₀ w).2) = -B.D.co y.2 z.2 + (Λ₀ w).2 := by rw [mulVec_add, mulVec_neg, p, pm]
    refine inj o p2 fun v aux_sym_6589 => ?_
    have k := (aux_sym_110 x.aut o p t).2 _ (of_complex_lem_604 hz.2 e.2.2.2 v)
    rw [← mulVec_mulVec, aux_eq_lem_10497 aux_sym_6589, mulVec_mulVec, ← aux_eq_lem_10759 o (aux_lem_4386 o p).aux_sym_191 (aux_lem_4386 o (pm w))] at k
    rw [← (complex_eq_lem_584 (aux_lem_4386 o p2) aux_sym_6589).2, sub_mulVec, sub_mulVec, one_mulVec, aux_eq_lem_10497 k, k.pm rfl, sub_self, sub_zero]
  obtain ⟨w, hw⟩ := im.ge u
  obtain ⟨⟨k, -, e1⟩, e2⟩ := (h w _ (aux_sym_7779 u)).1 hw
  have aux_sym_7858 : A v * k = fromRows (1 : aux_sym_3628 (g + r)) (of (Λ₀ w).1) := by rw [Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ aux_sym_5884]
  have aux_sym_755 : aux_sym_231 (g + r) * A v * k = 1 := by rw [Matrix.mul_assoc, aux_sym_7858, aux_eq_lem_7968]
  have aux_sym_5130 : aux_sym_10665 A v := (aux_sym_10665.const _).mul fun i k => i.rec (fun i => aux_sym_9078.aux_sym_5475.complex_analytic_lem_51 (complex_analytic_lem_27 _ v) i k) fun _ => analyticAt_const
  have ac : AnalyticAt ℂ (fun v => B.D.co y.2 (G.aux_sym_283 v).2) v := of_complex_lem_155 _ (aux_lem_11905 x.ch x.aut x.aux_sym_1032 G.c o aux_sym_6589.2)
  have hy := (aux_sym_7779 u).2
  obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hy
  refine ⟨⟨((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp ((((aux_sym_10665.const (lo (g + r))).mul aux_sym_5130).mul (((aux_sym_10665.const _).mul aux_sym_5130).aux_decl_130
    (isUnit_det_of_right_inverse aux_sym_755).ne_zero)).aux_decl_151.prod ac), ?_⟩, ?_⟩
  · rintro (i | i) (k | k)
    exacts [((aux_sym_10665.const _).mul ((aux_sym_10665.const _).mul aux_sym_5130)).mul (aux_sym_10665.const _) i k, analyticAt_const, analyticAt_const, of_complex_lem_518 ac.neg i k]
  beta_reduce
  rw [inv_eq_right_inv aux_sym_755, Matrix.mul_assoc (lo (g + r)), aux_sym_7858, aux_eq_lem_13924, show Λ (of.symm (of (Λ₀ w).1), _) = w from (congrArg (fun s => Λ (_, s)) e2).trans
    (LinearMap.congr_fun hΛ w), eq, ← e1, ← e2, aux_sym_861, aux_lem_479, aux_sym_7797, aux_sym_7797, aux_sym_7797, ← fromBlocks_zero, fromBlocks_inj, fromBlocks_inj]
  refine ⟨⟨by simp only [sub_mul, one_mul, Matrix.mul_assoc, eq_of_matrix_complex_lem_16, sub_self], rfl, rfl, ext_iff_mulVec.2 fun u => ?_⟩, ?_, rfl, rfl,
    ext_iff_mulVec.2 fun u => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, aux_eq_lem_10497 ((aux_sym_110 x.aut o p t).1 _ (of_complex_lem_594 o u)), sub_self, zero_mulVec]
  · generalize aux_sym_231 (g + r) * A v = k' at aux_sym_755
    simp only [Matrix.mul_assoc, eq_of_matrix_complex_lem_16]
    rw [← Matrix.mul_assoc k, mul_eq_one_comm.1 aux_sym_755, Matrix.one_mul]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10497 ((aux_sym_110 x.aut o p t).2 _ (of_complex_lem_594 hy u)), mulVec_mulVec,
      (aux_eq_lem_2314 o (aux_lem_4386 o p)).2, one_mulVec]
end AuxNs1671.G
