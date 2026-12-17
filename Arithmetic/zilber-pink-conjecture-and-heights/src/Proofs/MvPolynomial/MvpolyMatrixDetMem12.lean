import Proofs.MvPolynomial.MvpolyPolyMatrix227
import Proofs.MvPolynomial.MvpolyPolyMatrixMem13
import Proofs.MvPolynomial.MvpolyMatrixDetLe45
import Proofs.Matrix.MatrixDetSubalgebra2
import Proofs.Matrix.MatrixTraceSubmodule19
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixDetLinearMap13
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs1875
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475 Kronecker aux_sym_6671.aux_sym_298 aux_sym_6671.aux_sym_298.aux_sym_2706 aux_sym_6671.L NormedSpace
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621)
theorem aux_sym_1089 {p : Type} [Fintype p] {W : Submodule ℝ (p → ℝ)} {M : Matrix p p ℝ} (h : ∀ w ∈ W, M *ᵥ w ∈ W) {u : ℝ → p → ℝ}
    (d : ∀ t, HasDerivAt u (M *ᵥ u t) t) (m : u 0 ∈ W) : u 1 ∈ W := by
  obtain ⟨π, p1, p2⟩ : ∃ π : (p → ℝ) →ₗ[ℝ] p → ℝ, (∀ w ∈ W, π w = 0) ∧ ∀ w, w - π w ∈ W := by
    obtain ⟨g, e⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    exact ⟨LinearMap.id - W.subtype ∘ₗ g, fun w m => sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e ⟨w, m⟩)).symm,
      fun w => by simp⟩
  have d' := fun t => (LinearMap.toContinuousLinearMap π).hasFDerivAt.comp_hasDerivAt t (d t)
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := 1)
    (K := ‖LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)‖) (fun t _ => (d' t).continuousAt.continuousWithinAt)
    (fun t _ => (d' t).hasDerivWithinAt) (p1 _ m) (fun t _ => by
      have := p1 _ (h _ (p2 (u t)))
      rw [mulVec_sub, map_sub, sub_eq_zero] at this
      exact (congrArg norm this).trans_le ((LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)).le_opNorm _)) 1
      (Set.right_mem_Icc.2 zero_le_one)
  simpa only [show π (u 1) = 0 from this, sub_zero] using p2 (u 1)
theorem aux_sym_4640 {p q : Type} [Fintype p] [Fintype q] (A : Matrix p p ℝ) (B : Matrix q q ℝ) (v : p → ℝ) (w : q → ℝ) (z : p × q) :
    ((A ⊗ₖ B) *ᵥ fun y => v y.1 * w y.2) z = (A *ᵥ v) z.1 * (B *ᵥ w) z.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, kroneckerMap_apply, mul_mul_mul_comm]
section
variable {g : AuxStruct92} {n : ℕ} (R₀ : MatrixComplexStruct g (Fin n))
def aux_sym_8586 (S : Submodule ℂ (aux_sym_3583 n ℝ → ℂ)) : Prop := ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : MatrixComplexStruct g p)
  (v : aux_sym_3583 n ℝ → p → ℝ), S ≤ Submodule.span ℂ (Set.range fun i x => (v x i : ℂ)) ∧ ∀ x i,
    (∀ γ, v (aux_sym_3459 (R₀.ρ γ) *ᵥ x) i = (aux_sym_3459 (R.ρ γ) *ᵥ v x) i) ∧ DifferentiableAt ℝ (v · i) x ∧
      ∀ w, fderiv ℝ (v · i) x (R₀.K w *ᵥ x) = (R.K w *ᵥ v x) i
variable {R₀}
theorem aux_sym_8586.mul {S S'} (h : aux_sym_8586 R₀ S) (h' : aux_sym_8586 R₀ S') : aux_sym_8586 R₀ (S * S') := by
  obtain ⟨p, _, _, R, v, a, b⟩ := h
  obtain ⟨q, _, _, R', v', a', b'⟩ := h'
  refine ⟨p × q, inferInstance, inferInstance, aux_sym_2441 R R', fun x y => v x y.1 * v' x y.2, (mul_le_mul' a a').trans ?_,
    fun x i => ⟨fun γ => ?_, (b x _).2.1.mul (b' x _).2.1, fun w => ?_⟩⟩
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), funext fun x => ofReal_mul _ _⟩
  · rw [show aux_sym_3459 ((aux_sym_2441 R R').ρ γ) = _ from eq_of_matrix_lem_279 _ _, aux_sym_4640, ← (b x _).1, ← (b' x _).1]
  · rw [show (aux_sym_2441 R R').K w = _ + _ from rfl, add_mulVec, Pi.add_apply, aux_sym_4640, aux_sym_4640, one_mulVec, one_mulVec,
      fderiv_fun_mul (b x _).2.1 (b' x _).2.1, ← (b x _).2.2, ← (b' x _).2.2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
variable (R₀) in
def aux_sym_299 : Subalgebra ℂ (aux_sym_3583 n ℝ → ℂ) where
  carrier := {F | ∃ S, aux_sym_8586 R₀ S ∧ 1 ∈ S ∧ F ∈ S}
  mul_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : aux_sym_3583 n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b',
    Submodule.mul_mem_mul c c'⟩
  add_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : aux_sym_3583 n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b', by
    simpa only [mul_one, one_mul] using add_mem (Submodule.mul_mem_mul c b') (Submodule.mul_mem_mul b c')⟩
  algebraMap_mem' t := ⟨1, ⟨Unit, inferInstance, inferInstance, triv g Unit, fun _ _ => 1,
    Submodule.one_le.2 (Submodule.subset_span ⟨(), rfl⟩), fun x i => ⟨fun γ => by
      rw [show aux_sym_3459 ((triv g Unit).ρ γ) = 1 from matrix_eq_lem_192, one_mulVec], differentiableAt_const _, fun w => by
        rw [show (triv g Unit).K w = 0 from rfl]; simp⟩⟩, Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem t⟩
theorem aux_sym_363 (u1 : aux_sym_4540) (aux_sym_8753 : aux_sym_9513) {L : MatrixSumStruct n} {y : aux_sym_3583 n ℝ} (hy : y ∈ aux_sym_8060 L) (a : ∀ γ, aux_sym_10576 L (aux_sym_3459 (R₀.ρ γ)))
    (b : ∀ w, ∃ z, R₀.K w = ad L ℝ z) : aux_sym_9621 (aux_sym_299 R₀) aux_sym_135 := fun i => by
  obtain ⟨R, r1, r2⟩ : ∃ R : MatrixComplexStruct g (Fin n × Fin n), (∀ γ, aux_sym_3459 (R.ρ γ) = aux_sym_3459 (R₀.ρ γ) ⊗ₖ (aux_sym_3459 (R₀.ρ γ⁻¹))ᵀ) ∧
      ∀ v, R.K v = R₀.K v ⊗ₖ (1 : aux_sym_5046 n ℝ)ᵀ + (1 : aux_sym_5046 n ℝ) ⊗ₖ (-R₀.K v)ᵀ :=
    ⟨aux_sym_2441 R₀ (aux_decl_343 u1 aux_sym_8753 R₀), fun γ => eq_of_matrix_lem_279 (R₀.ρ γ) (R₀.ρ γ⁻¹)ᵀ, fun v => by rw [transpose_one]; rfl⟩
  have t0 : ∀ z, (ad L ℝ z).trace = 0 := fun z => aux_sym_8482 (by
    have u := (det_ne_zero_lem_7 (R := ℝ) hy).isUnit
    have := congrArg (fun M => (M * (aux_sym_9261 L ℝ)⁻¹).trace) (aux_eq_lem_351 (L := L) z)
    simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
    rwa [trace_mul_cycle, nonsing_inv_mul _ u, one_mul] at this)
  have k : ∀ A : aux_sym_5046 n ℝ, (fun x => ((A * (ad L ℝ x + 1)).trace : ℂ)) ∈ Submodule.span ℂ
      (Set.range fun (j : Fin n × Fin n) x => ((ad L ℝ x + 1) j.1 j.2 : ℂ)) := fun A => by
    convert sum_mem (t := Finset.univ) fun j _ => sum_mem (t := Finset.univ) fun l _ =>
      Submodule.smul_mem _ (A j l : ℂ) (Submodule.subset_span (Set.mem_range_self (l, j))) using 1
    funext x
    simp only [trace, diag, mul_apply, ofReal_sum, ofReal_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨_, ⟨_, inferInstance, inferInstance, R, fun x j => (ad L ℝ x + 1) j.1 j.2, le_rfl, fun x j => ?_⟩, ?_, ?_⟩
  · have d := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ j.1 j.2 ∘ₗ aux_sym_5248 L ℝ)).hasFDerivAt (x := x) |>.add_const
      ((1 : aux_sym_5046 n ℝ) j.1 j.2)
    refine ⟨fun γ => ?_, d.differentiableAt, fun w => (DFunLike.congr_fun d.fderiv _).trans ?_⟩
    · have e : aux_sym_3459 (R₀.ρ γ) * aux_sym_3459 (R₀.ρ γ⁻¹) = 1 := by rw [← aux_eq_lem_7753, ← map_mul, mul_inv_cancel, map_one, matrix_eq_lem_192]
      rw [r1, eq_of_matrix_lem_402, mul_add, add_mul, mul_one, e,            ← (a γ).aux_eq_lem_13733 e]
    · obtain ⟨z, e⟩ := b w
      rw [r2, add_mulVec, Pi.add_apply, eq_of_matrix_lem_402, eq_of_matrix_lem_402, ← Matrix.add_apply, e]
      exact congrFun (congrFun ((aux_eq_lem_5927 z x).trans (by noncomm_ring)) _) _
  · convert k ((n : ℝ)⁻¹ • 1) using 1
    funext x
    rw [smul_mul_assoc, one_mul, trace_smul, trace_add, t0, trace_one, Fintype.card_fin, zero_add, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.pos.ne')]
    rfl
  · convert k (ad L ℝ (Pi.single i 1 ᵥ* (aux_sym_9261 L ℝ)⁻¹)) using 1
    funext x
    rw [mul_add, mul_one, trace_add, t0, add_zero, ← trace_eq_lem_82, dotProduct_mulVec, vecMul_vecMul,
      nonsing_inv_mul _ (det_ne_zero_lem_7 hy).isUnit, vecMul_one, single_one_dotProduct]
    rfl
theorem aux_sym_1289 (key : aux_sym_4376) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 g d e)} {Γ : Subgroup (aux_sym_5458 g)}
    (hc : MvpolySubgroupComplexStruct6 h S Γ) (hS : IsConnected S) {F} (hF : F ∈ aux_sym_299 R₀) {x} (z : ∀ γ ∈ Γ, F (aux_sym_3459 (R₀.ρ γ) *ᵥ x) = 0) {A : aux_sym_5046 n ℝ}
    (m : A ∈ Submodule.span ℝ {A | ∃ q ∈ S, ∃ q' ∈ S, A = R₀.K q.2.1 - R₀.K q'.2.1}) :
    ∀ γ ∈ Γ, F (aux_sym_3459 (R₀.ρ γ) *ᵥ exp A *ᵥ x) = 0 := fun γ hγ => by
  obtain ⟨_, ⟨p, _, _, R, v, a, b⟩, -, hF⟩ := hF
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (a hF)
  obtain ⟨M, m1, aux_sym_1112⟩ : ∃ M ∈ Submodule.span ℝ ((fun γ => aux_sym_3459 (R.ρ γ)) '' Γ), ∀ x i,
      fderiv ℝ (v · i) x (A *ᵥ x) = (M *ᵥ v x) i := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨q, hq, q', hq', rfl⟩ := m
      exact ⟨_, aux_sym_4183 key hc hS R hq hq', fun x i => by simp only [sub_mulVec, map_sub, (b x i).2.2, Pi.sub_apply]⟩
    | zero => exact ⟨0, zero_mem _, fun x i => by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨⟨M, a, b⟩, M', a', b'⟩ := And.intro p q
      exact ⟨_, add_mem a a', fun x i => by simp only [add_mulVec, map_add, b, b', Pi.add_apply]⟩
    | smul t _ _ p =>
      obtain ⟨M, a, b⟩ := p
      exact ⟨_, Submodule.smul_mem _ t a, fun x i => by simp only [smul_mulVec, map_smul, b, Pi.smul_apply]⟩
  let l : (p → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ c
  have e : ∀ γ x, (∑ i, c i • fun x => (v x i : ℂ)) (aux_sym_3459 (R₀.ρ γ) *ᵥ x) = l (aux_sym_3459 (R.ρ γ) *ᵥ v x) := fun γ x => by
    simp only [l, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, real_smul, mul_comm,
      fun i => (b x i).1]
  have aux_sym_5687 : ∀ w, w ∈ ⨅ γ ∈ Γ, LinearMap.ker (l ∘ₗ (aux_sym_3459 (R.ρ γ)).mulVecLin) ↔ ∀ γ ∈ Γ, l (aux_sym_3459 (R.ρ γ) *ᵥ w) = 0 := fun w => by
    simp only [Submodule.mem_iInf]
    rfl
  have aux_sym_4684 : ∀ t, HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ x) (A *ᵥ exp (t • A) *ᵥ x) t := fun t => by
    rw [mulVec_mulVec, (((Commute.refl A).smul_right t).exp_right).eq, ← mulVec_mulVec]
    exact hasDerivAt_pi.2 fun j => by simpa only [single_one_dotProduct] using aux_sym_10665.G.exp_lem_50 A (Pi.single j 1) x t
  have := (aux_sym_5687 _).1 (aux_sym_1089 (M := M) (u := fun t => v (exp (t • A) *ᵥ x)) (fun w hw => Submodule.span_le
    (p := Submodule.comap ((mulVecBilin ℝ ℝ).flip w) _) |>.2 (by
      rintro _ ⟨δ, hδ, rfl⟩
      refine (aux_sym_5687 _).2 fun γ hγ => Eq.trans (congrArg l ?_) ((aux_sym_5687 _).1 hw _ (mul_mem hγ hδ))
      rw [map_mul, aux_eq_lem_7753]
      exact mulVec_mulVec _ _ _) m1) (fun t => hasDerivAt_pi.2 fun i =>
        ((b _ i).2.1.hasFDerivAt.comp_hasDerivAt t (aux_sym_4684 t)).congr_deriv (aux_sym_1112 _ i))
    ((aux_sym_5687 _).2 fun γ hγ => by rw [← e, zero_smul, NormedSpace.exp_zero, one_mulVec, z γ hγ])) γ hγ
  rwa [one_smul, ← e] at this
end
variable {D : AuxStruct54}
theorem aux_sym_373 (ch : N.aux_sym_8136) {𝓡 : Subalgebra ℂ (aux_sym_3583 D.n ℝ → ℂ)} (h : aux_sym_9621 𝓡 aux_sym_135) (P : MvPolynomial (Fin D.n) ℂ) :
    ∃ F ∈ 𝓡, ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0 ↔ F x = 0 := by
  have a : aux_sym_5904 𝓡 D.pm := by
    have := aux_sym_5904.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) fun i j => sub_mem (aux_sym_5904.smul (𝓡.algebraMap_mem I) h.ad i j) (h.ad.mul h.ad i j)
    simp only [← sq] at this
    exact this
  have b : AuxNs1096 𝓡 fun x => D.pm x * D.pm D.y₀ + (1 - D.pm x) * (1 - D.pm D.y₀) := (a.mul (.const _)).add
    (aux_sym_5904.mul (fun i j => sub_mem (aux_sym_5904.const 1 i j) (a i j)) (.const _))
  suffices k : ∃ F ∈ 𝓡, ∃ G ∈ 𝓡, ∀ x ∈ D.X, G x ≠ 0 ∧ MvPolynomial.eval (D.co D.y₀ x) P * G x = F x from
    k.imp fun F ⟨m, _, _, k⟩ => ⟨m, fun x hx => by rw [← (k x hx).2, mul_eq_zero, or_iff_left (k x hx).1]⟩
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨_, 𝓡.algebraMap_mem c, 1, one_mem _, fun x _ => by simp⟩
  | add p q i j =>
    obtain ⟨⟨F, f, G, g, i⟩, F', f', G', g', j⟩ := And.intro i j
    exact ⟨_, add_mem (mul_mem f g') (mul_mem f' g), _, mul_mem g g', fun x m => ⟨mul_ne_zero (i x m).1 (j x m).1, by
      simp only [map_add, Pi.add_apply, Pi.mul_apply, ← (i x m).2, ← (j x m).2]
      ring⟩⟩
  | mul_X p k i =>
    obtain ⟨F, f, G, g, i⟩ := i
    refine ⟨_, mul_mem f (𝓡.smul_mem (aux_sym_5904.aux_sym_192 b.aux_decl_76 (a.aux_sym_192 fun i => 𝓡.algebraMap_mem (aux_sym_135 D.y₀ i)) k) I), _, mul_mem g b.det,
      fun x m => ?_⟩
    have n := (((ch D).1 _ aux_sym_9507.aux_mem_lem_1004).2 x m).2.2.1
    refine ⟨mul_ne_zero (i x m).1 n, ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, (i x m).2, AuxStruct54.co, Matrix.inv_def,
      Ring.inverse_eq_inv', smul_mulVec, smul_comm, Pi.smul_apply, smul_eq_mul, mul_comm _⁻¹]
    exact congrArg _ (inv_mul_cancel_right₀ n _)
theorem exp_eq_lem_28 (aux_sym_5791 : F.aux_sym_10759) {U y x} (h : D.aux_sym_5787 U y) (m : x ∈ D.aux_sym_179 U y) :
    ∃ z ∈ aux_sym_4713 U, x = exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ y := by
  have h0 := aux_sym_10142 h.1
  have k : ∀ y, D.aux_sym_5787 U y → ∀ v ∈ aux_sym_4713 U, aux_sym_2332 D.L y *ᵥ v ∈ aux_sym_4713 U := fun y h v m => by
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem m (Submodule.smul_mem _ _ (aux_sym_10238 h.2.2 _ (aux_sym_10238 h.2.2 _ m)))
  have h' := ((aux_sym_5791 D U y h).1 x m).1
  obtain ⟨Y, p, rfl⟩ := aux_sym_2962.AuxNs2770.aux_sym_5331 h.1 m.1
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h0) (p.sym h0)
  obtain ⟨d⟩ := aux_nonempty_lem_25 (aux_lem_13689 h0) (c.sym (aux_sym_2962.AuxNs2770.aux_sym_2758 1))
  have e := aux_sym_2962.AuxNs2770.aux_sym_3431 h0 p c 1
  rw [one_smul] at e
  have := d.aux_sym_472 (U := aux_sym_4713 U) (fun v m => by
    have := k _ h _ (k _ h' v m)
    rwa [mulVec_mulVec, e, ← mul_assoc, aux_eq_lem_5418 h0.1, one_mul] at this)
    ((fun a => a / (Real.exp a - 1)) ∘ fun t => Real.log t / -2) _ m.2
  rw [show aux_sym_2962.AuxNs2770.aux_decl_218 D.L y Y - y = (c.F Real.exp - 1) *ᵥ y by rw [sub_mulVec, one_mulVec, ← (aux_eq_lem_10596 c).1]; rfl,
    mulVec_mulVec, c.ext' (M := _ * _) (N := ad D.L ℝ Y) fun a _ v aux_sym_6589 => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, c.aux_sym_387 aux_sym_6589, mulVec_sub, mulVec_smul, d.aux_sym_387 (c.aux_sym_387 aux_sym_6589 _), aux_sym_6589, smul_smul,
        ← sub_smul, Function.comp_apply, aux_sym_2962.AuxNs2770.aux_sym_2758, Real.log_exp, mul_one, mul_div_cancel_left₀ _ (by norm_num),
        ← sub_one_mul]
      obtain rfl | n := eq_or_ne a 0
      · simp
      · rw [mul_div_cancel₀ _ (sub_ne_zero.2 (mt (Real.exp_eq_one_iff a).1 n))]] at this
  exact ⟨_, this, by rw [aux_eq_lem_10312 Y, mulVec_neg, aux_eq_lem_12914 h.1 ((aux_iff_lem_1958 h0).2 p), neg_neg]; rfl⟩
end aux_sym_6671.H.AuxNs1875
