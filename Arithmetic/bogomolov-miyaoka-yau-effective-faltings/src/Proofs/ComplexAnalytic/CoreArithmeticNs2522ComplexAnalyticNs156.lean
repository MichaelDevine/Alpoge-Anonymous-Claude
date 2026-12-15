import Proofs.TorusFourier.CoreArithmeticNs2522DetNeZero
import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g c : ℕ}

structure ComplexAnalyticNs156 (Ω : Matrix (Fin g) (Fin g) ℂ) (e : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42
    (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, matrixDef_640 Ω (e a) = N *ᵥ matrixDef_640 Ω a
  adjoint : ∀ a b, wittSubspaceDef_82 (e a) b = wittSubspaceDef_82 a (e b)
  idempotent : ∀ a, e (e a) = e a

structure MatrixLinearNs2426 (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ)
    (T : MatrixStruct42 (Fin c) →ₗ[ℝ] MatrixStruct42 (Fin g)) :
    Prop where
  absDef_314 : ComplexAnalyticNs12 Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, matrixDef_640 Ω (T a) = A *ᵥ matrixDef_640 Ω' a
  form : ∀ a b, wittSubspaceDef_82 (T a) (T b) = wittSubspaceDef_82 a b
  integral : ∀ a l, T a = wittSubspaceDef_170 l → ∃ l', a = wittSubspaceDef_170 l'

def coreArithmeticDef_724 (g : ℕ) : AddSubgroup (MatrixStruct42 (Fin g)) :=
  (AddMonoidHom.mk' wittSubspaceDef_170 core_arithmetic_lt_lem_298).range

def coreArithmeticDef_1518 (Λ : AddSubgroup (MatrixStruct42 (Fin g))) : AddSubgroup (MatrixStruct42 (Fin g)) where
  carrier := {b | TorusFourierNs6 Λ b}
  add_mem' := TorusFourierNs6.add
  zero_mem' _ _ := ⟨0, by simp [wittSubspaceDef_82]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [core_arithmetic_eq_lem_17940, e, Int.cast_neg]⟩

def IsMatrixIffPred18 : Prop :=
  ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (MatrixStruct42 (Fin g)))
  (S : Set (MatrixStruct42 (Fin g) → ℂ)), ComplexAnalyticNs12 Ω → Even N → N ≠ 0 →
    (∀ F ∈ S, AbelianHeightsNs520 N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, ComplexAnalyticNs156 Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (wittSubspaceDef_174 g N ^ 2).factorial • (x - e x) = (N : ℝ) • wittSubspaceDef_170 l

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Filter Topology

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)} {T : MatrixStruct42 (Fin c) →ₗ[ℝ] MatrixStruct42
    (Fin g)} {Λ : AddSubgroup (MatrixStruct42 (Fin g))}

theorem ComplexAnalyticNs154.complex_analytic_eq_zero_lem_4 {k : ℝ} {F : MatrixStruct42 (Fin g) → ℂ} (hF : ComplexAnalyticNs112 Ω k F)
    {v w : MatrixStruct42 (Fin g)}
    (hw : matrixDef_640 Ω w = Complex.I • matrixDef_640 Ω v) (zero : ∀ t : ℝ, F (t • v) = 0) (t : ℝ) :
      F (t • w) = 0 := by
  obtain ⟨f, hf, h⟩ := hF
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun z : ℂ => f (z • matrixDef_640 Ω v)) Set.univ := fun z _ =>
    (hf.comp (differentiable_id.smul_const _)).analyticAt z
  have real : ∀ s : ℝ, f ((s : ℂ) • matrixDef_640 Ω v) = 0 := fun s => by
    have := zero s
    rw [h, matrix_linear_eq_lem_10492] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have lim : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (f := fun s : ℝ => (s : ℂ))
      fun s hs => by simpa using hs
  have all := matrix_linear_eq_lem_6810.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    (lim.frequently (Frequently.of_forall real))
  rw [h, matrix_linear_eq_lem_10492, hw, smul_smul, congrFun all (t * Complex.I), mul_zero]

private theorem complex_analytic_eq_lem_330 (a : MatrixStruct42 (Fin g)) (i : Fin g) :
    (matrixDef_640 Ω a i).re = (Ω.map Complex.re *ᵥ a.1 + a.2) i := by
  simp [matrixDef_640, matrixDef_856, mulVec, dotProduct]

private theorem complex_analytic_eq_lem_180 (a : MatrixStruct42 (Fin g)) (i : Fin g) :
    (matrixDef_640 Ω a i).im = (Ω.map Complex.im *ᵥ a.1) i := by
  simp [matrixDef_640, matrixDef_856, mulVec, dotProduct]

private theorem complex_analytic_eq_lem_844 {a b : MatrixStruct42 (Fin g)}
    (h : matrixDef_640 Ω b = Complex.I • matrixDef_640 Ω a) :
    Ω.map Complex.re *ᵥ b.1 + b.2 = -(Ω.map Complex.im *ᵥ a.1) ∧
      Ω.map Complex.im *ᵥ b.1 = Ω.map Complex.re *ᵥ a.1 + a.2 :=
  ⟨funext fun i => by rw [← complex_analytic_eq_lem_330, h, Pi.neg_apply, ← complex_analytic_eq_lem_180]; simp,
    funext fun i => by rw [← complex_analytic_eq_lem_180, h, ← complex_analytic_eq_lem_330]; simp⟩

private theorem complex_analytic_eq_lem_354 (h : ComplexAnalyticNs12 Ω) {a b x y : MatrixStruct42
    (Fin g)} (hb : matrixDef_640 Ω b = Complex.I • matrixDef_640 Ω a)
    (hy : matrixDef_640 Ω y = Complex.I • matrixDef_640 Ω x) :
    wittSubspaceDef_82 b x = b.1 ⬝ᵥ Ω.map Complex.im *ᵥ y.1 + x.1 ⬝ᵥ Ω.map Complex.im *ᵥ a.1 := by
  have s : (Ω.map Complex.re *ᵥ b.1) ⬝ᵥ x.1 = b.1 ⬝ᵥ Ω.map Complex.re *ᵥ x.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq]
  rw [wittSubspaceDef_82, (complex_analytic_eq_lem_844 hy).2, eq_sub_of_add_eq' (complex_analytic_eq_lem_844 hb).1,
    sub_dotProduct, neg_dotProduct, s,
    dotProduct_add, dotProduct_comm x.1]
  ring

private theorem complex_analytic_eq_lem_940 (h : ComplexAnalyticNs12 Ω) {a b x y : MatrixStruct42
    (Fin g)} (hb : matrixDef_640 Ω b = Complex.I • matrixDef_640 Ω a)
    (hy : matrixDef_640 Ω y = Complex.I • matrixDef_640 Ω x) :
      wittSubspaceDef_82 b x = wittSubspaceDef_82 y a := by
  have s : ∀ u v : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ v = v ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq, dotProduct_comm]
  rw [complex_analytic_eq_lem_354 h hb hy, complex_analytic_eq_lem_354 h hy hb, s b.1,
    s x.1]

private theorem complex_analytic_eq_zero_lem_22 (h : ComplexAnalyticNs12 Ω) {a b : MatrixStruct42 (Fin g)}
    (hb : matrixDef_640 Ω b = Complex.I • matrixDef_640 Ω a)
    (zero : wittSubspaceDef_82 b a = 0) : a = 0 := by
  have nonneg : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u => h.2.posSemidef.dotProduct_mulVec_nonneg u
  have eq : ∀ u : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ u ≤ 0 → u = 0 := fun u hu =>
    by_contra fun coeff_ne_zero_of_val_lem => (h.2.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem).not_ge hu
  rw [complex_analytic_eq_lem_354 h hb hb] at zero
  have h₁ := eq a.1 (by linarith [nonneg b.1])
  have h₂ := eq b.1 (by linarith [nonneg a.1])
  have h₃ := (complex_analytic_eq_lem_844 hb).2
  rw [h₁, h₂, mulVec_zero, mulVec_zero, zero_add] at h₃
  exact Prod.ext h₁ h₃.symm

private def complexAnalyticDef_120 (g : ℕ) : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g)) :=
  LinearMap.mk₂ ℝ wittSubspaceDef_82 matrix_linear_eq_lem_12140 matrix_linear_eq_lem_7970
    matrix_linear_eq_lem_11398 matrix_linear_eq_lem_5358

private theorem submodule_iff_lem_94 (a b : MatrixStruct42 (Fin g)) : complexAnalyticDef_120 g a b = wittSubspaceDef_82 a b := rfl

theorem complex_analytic_iff_of_submodule_lem (h : ComplexAnalyticNs12 Ω) (W : Submodule ℝ (MatrixStruct42 (Fin g)))
    (hW : ∀ v ∈ W, ∀ w, matrixDef_640 Ω w = Complex.I • matrixDef_640 Ω v → w ∈ W) :
      ∃ e, ComplexAnalyticNs156 Ω e ∧ ∀ x, e x = x ↔ x ∈ W := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have matrix_eq_zero_lem_168 : ∀ a, matrixDef_640 Ω (P.symm (Complex.I • P a)) = Complex.I • matrixDef_640 Ω a :=
    fun a => by
    rw [← hP, P.apply_symm_apply]
  have refl : (complexAnalyticDef_120 g).IsRefl := fun a b hab => by
    rw [submodule_iff_lem_94] at hab ⊢
    rw [matrix_linear_eq_lem_2926, hab, neg_zero]
  have hc : IsCompl W ((complexAnalyticDef_120 g).orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx =>
        Subtype.ext (complex_analytic_eq_zero_lem_22 h (matrix_eq_zero_lem_168 x) (hx ⟨_, hW x x.2 _ (matrix_eq_zero_lem_168 x)⟩)))
  have schemes_curves_eq_lem_248 :
    ∀ y ∈ (complexAnalyticDef_120 g).orthogonal W, P.symm (Complex.I • P y) ∈ (complexAnalyticDef_120 g).orthogonal W :=
    fun y hy w hw => by
      rw [submodule_iff_lem_94, matrix_linear_eq_lem_2926, complex_analytic_eq_lem_940 h (matrix_eq_zero_lem_168 y) (matrix_eq_zero_lem_168 w),
        neg_eq_zero]
      exact hy _ (hW w hw _ (matrix_eq_zero_lem_168 w))
  obtain ⟨e, left, right⟩ : ∃ e : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g), (∀ x ∈ W, e x = x) ∧
      ∀ x ∈ (complexAnalyticDef_120 g).orthogonal W, e x = 0 :=
    ⟨W.projection _ hc, fun x => Submodule.projection_apply_of_mem_left hc,
      fun x => Submodule.projection_apply_of_mem_right hc⟩
  have split : ∀ x, ∃ u ∈ W, ∃ v ∈ (complexAnalyticDef_120 g).orthogonal W, u + v = x := fun x =>
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  have mem : ∀ x, e x ∈ W := fun x => by
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := split x
    rwa [map_add, left u hu, right v core_arithmetic_eq_lem_15176, add_zero]
  have comm : ∀ z, P (e (P.symm (Complex.I • z))) = Complex.I • P (e (P.symm z)) := fun z => by
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := split x
    rw [P.symm_apply_apply, map_add, smul_add, map_add, map_add, map_add e, left u hu, right v core_arithmetic_eq_lem_15176,
      left _ (hW u hu _ (matrix_eq_zero_lem_168 u)), right _ (schemes_curves_eq_lem_248 v core_arithmetic_eq_lem_15176), add_zero, add_zero, P.apply_symm_apply]
  let L : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    { toFun := fun z => P (e (P.symm z))
      map_add' := fun _ _ => by simp
      map_smul' := fun c z => by
        have parts : ∀ z : Fin g → ℂ, c • z = c.re • z + c.im • Complex.I • z := fun z => by
          conv_lhs => rw [← c.re_add_im, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [RingHom.id_apply, parts, parts, ← comm]
        simp }
  refine ⟨e, ⟨⟨LinearMap.toMatrix' L, fun a => ?_⟩, fun a b => ?_, fun a => left _ (mem a)⟩,
    fun x => ⟨fun hx => hx ▸ mem x, left x⟩⟩
  · rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [L]
  · obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := split a
    obtain ⟨u', hu', v', hv', rfl⟩ := split b
    rw [map_add, map_add, left u hu, right v core_arithmetic_eq_lem_15176, left u' hu', right v' hv', add_zero, add_zero,
      matrix_linear_eq_lem_12140,
      matrix_linear_eq_lem_11398, matrix_linear_eq_lem_2926 u' v,
        show wittSubspaceDef_82 u v' = 0 from hv' u hu, show wittSubspaceDef_82 u' v = 0 from core_arithmetic_eq_lem_15176 u' hu',
      neg_zero]

theorem ComplexAnalyticNs156.complex_analytic_eq_lem_8 (h : ComplexAnalyticNs156 Ω e) : ComplexAnalyticNs156 Ω (LinearMap.id - e) := by
  obtain ⟨A, hA⟩ := h.linear
  refine ⟨⟨1 - A, fun a => ?_⟩, fun a b => ?_, fun a => by simp [h.idempotent]⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_add_neg, matrix_linear_eq_lem_7166, matrix_linear_eq_lem_2030, hA,
      sub_mulVec,
      one_mulVec, sub_eq_add_neg]
  · have := h.adjoint a b
    rw [← submodule_iff_lem_94, ← submodule_iff_lem_94] at this ⊢
    simp [this]

private theorem complex_analytic_eq_lem_916 (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    wittSubspaceDef_170 (l - l') = wittSubspaceDef_170 l - wittSubspaceDef_170 l' := by
  ext <;> simp [wittSubspaceDef_170]

private theorem complex_analytic_exists_lem_26 (w : MatrixStruct42 (Fin g)) {U : Set (MatrixStruct42 (Fin g))}
    (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ l, n • w - wittSubspaceDef_170 l ∈ U := by
  let F : ℕ → (Fin g → ℤ) × (Fin g → ℤ) := fun n => (fun i => ⌊(n • w).1 i⌋, fun i => ⌊(n • w).2 i⌋)
  have IsMvpolyPolyCardExistsPred10 : ∀ n, n • w - wittSubspaceDef_170 (F n) ∈ Metric.closedBall (0 : MatrixStruct42 (Fin g)) 1 :=
    fun n => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le,
      fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le⟩
  obtain ⟨x, -, φ, hφ, lim⟩ := (isCompact_closedBall (0 : MatrixStruct42 (Fin g)) 1).tendsto_subseq IsMvpolyPolyCardExistsPred10
  have := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  rw [sub_self] at this
  obtain ⟨k, hk⟩ := (this.eventually_mem hU).exists
  have lt : φ k < φ (k + 1) := hφ k.lt_succ_self
  refine ⟨φ (k + 1) - φ k, Nat.sub_ne_zero_of_lt lt, F (φ (k + 1)) - F (φ k), ?_⟩
  convert hk using 1
  rw [complex_analytic_eq_lem_916, sub_nsmul _ lt.le]
  simp only [Function.comp_apply]
  abel

theorem ComplexAnalyticNs156.mvpoly_poly_ne_zero_lem_194 (h : ComplexAnalyticNs156 Ω e)
    (discrete : ∀ K, IsCompact K →
      {y ∈ K | ∃ l, y = wittSubspaceDef_170 l - e (wittSubspaceDef_170 l)}.Finite) :
    ∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (wittSubspaceDef_170 l) = wittSubspaceDef_170 l' := by
  classical
  obtain ⟨U, hU, fixed⟩ : ∃ U ∈ 𝓝 (0 : MatrixStruct42 (Fin g)), ∀ w, e w = w → ∀ l,
    w - wittSubspaceDef_170 l ∈ U → e (wittSubspaceDef_170 l) = wittSubspaceDef_170 l := by
    have fin := (discrete _ (isCompact_closedBall (0 : MatrixStruct42 (Fin g)) 1)).subset
      (Set.sdiff_subset (t := {0}))
    have cont : Continuous fun x => e x - x := e.continuous_of_finiteDimensional.sub continuous_id
    refine ⟨_, cont.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero, sub_zero] using inter_mem (Metric.closedBall_mem_nhds
        (0 : MatrixStruct42 (Fin g)) one_pos)
        (fin.isClosed.isOpen_compl.mem_nhds fun k => k.2 rfl)), fun w hw l hl => ?_⟩
    rw [Set.mem_preimage, map_sub, hw, sub_sub_sub_cancel_left] at hl
    by_contra coeff_ne_zero_of_val_lem
    exact hl.2 ⟨⟨hl.1, l, rfl⟩, fun k => coeff_ne_zero_of_val_lem (sub_eq_zero.1 k).symm⟩
  have span : ∀ y, e y ∈ Submodule.span ℝ {x | e x = x ∧ ∃ l, x = wittSubspaceDef_170 l} := fun y => by
    refine (Submodule.closed_of_finiteDimensional _).closure_subset
      (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn, l, hl, hl'⟩ :=
      complex_analytic_exists_lem_26 (e y) (inter_mem hU (Metric.ball_mem_nhds 0 hε))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨(n : ℝ)⁻¹ • wittSubspaceDef_170 l, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fixed _ (by rw [map_nsmul, h.idempotent]) l hl, l, rfl⟩), ?_⟩
    rw [mem_ball_zero_iff] at hl'
    rw [dist_eq_norm, ← inv_smul_smul₀ (zero_lt_one.trans_le hn').ne' (e y), ← smul_sub, norm_smul,
      Nat.cast_smul_eq_nsmul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using inv_le_one_of_one_le₀ hn')).trans_lt hl'
  obtain ⟨b, hb, hs, li⟩ := exists_linearIndependent ℝ {x | e x = x ∧ ∃ l, x = wittSubspaceDef_170 l}
  have small : ∀ᶠ x in 𝓝 (0 : MatrixStruct42 (Fin g)), ∀ w ∈ b, |complexAnalyticDef_120 g w x| < 1 :=
    (eventually_all_finite li.setFinite).2 fun w _ =>
      (complexAnalyticDef_120 g w).continuous_of_finiteDimensional.abs.continuousAt.eventually_lt
        continuousAt_const (by simp)
  have artin_galois_eq_lem_548 : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (wittSubspaceDef_170 l) = wittSubspaceDef_170 l' := fun l => by
    obtain ⟨n, hn, l', hl, hl'⟩ := complex_analytic_exists_lem_26 (e (wittSubspaceDef_170 l)) (inter_mem hU small)
    refine ⟨n, hn, l', sub_eq_zero.1 ?_⟩
    have fix : e (n • e (wittSubspaceDef_170 l)) = n • e (wittSubspaceDef_170 l) := by
      rw [map_nsmul, h.idempotent]
    have fix' : e (n • e (wittSubspaceDef_170 l) - wittSubspaceDef_170 l') = n • e
      (wittSubspaceDef_170 l) - wittSubspaceDef_170 l' := by rw [map_sub, fix, fixed _ fix l' hl]
    have zero : ∀ w ∈ Submodule.span ℝ b,
      complexAnalyticDef_120 g w (n • e (wittSubspaceDef_170 l) - wittSubspaceDef_170 l') = 0 := fun w hw => by
      refine Submodule.span_le
        (p := LinearMap.ker ((complexAnalyticDef_120 g).flip (n • e (wittSubspaceDef_170 l) - wittSubspaceDef_170 l'))).2
        (fun w hw => ?_) hw
      obtain ⟨hw₁, k, rfl⟩ := hb hw
      have lt := hl' _ hw
      change complexAnalyticDef_120 g (wittSubspaceDef_170 k) (n • e (wittSubspaceDef_170 l) - wittSubspaceDef_170 l') = 0
      rw [map_sub, map_nsmul, submodule_iff_lem_94, submodule_iff_lem_94, ← h.adjoint, hw₁,
        core_arithmetic_eq_lem_18276, core_arithmetic_eq_lem_18276,
        nsmul_eq_mul] at lt ⊢
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast lt)
    generalize n • e (wittSubspaceDef_170 l) - wittSubspaceDef_170 l' = x at fix' zero
    have key := zero _ (hs ▸ span (x.2, -x.1))
    rw [submodule_iff_lem_94, h.adjoint, fix', wittSubspaceDef_82, neg_dotProduct, sub_neg_eq_add] at key
    have p : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ u := fun u => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
      (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
  choose n hn m hm using artin_galois_eq_lem_548
  obtain ⟨s, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ s, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (s : Set _))
    using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by
      rw [hk, mul_nsmul, hm, core_arithmetic_eq_zero_lem_986, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [core_arithmetic_eq_zero_lem_726]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [core_arithmetic_lt_lem_298, core_arithmetic_lt_lem_298, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_zero_lem_986, map_smul, smul_comm, hk]⟩

end CoreArithmeticNs2522

end
