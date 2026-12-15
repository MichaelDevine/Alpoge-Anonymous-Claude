import Proofs.WittSubspace.WittSubspaceNs612LogLe1510Part2
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2

noncomputable section
namespace Arithmetic2.Variants.CoreArithmeticNs3806
namespace MatrixLinearNs1376
open NumberField Module Arithmetic2.AllDegreesForm Arithmetic2.WittSubspaceNs70
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {μ : Type} [Fintype μ]

def mvpolyPolyDerivDef_2 : (μ → 𝓞 F) →+ EuclideanSpace ℂ (μ × (F →+* ℂ)) where
  toFun x := WithLp.toLp 2 fun p => p.2 (x p.1 : F)
  map_zero' := by ext p; simp
  map_add' x y := by ext p; simp

omit [Fintype μ] in
theorem euclid_eq_lem_10 (x : μ → 𝓞 F) (p : μ × (F →+* ℂ)) : (mvpolyPolyDerivDef_2 x).ofLp p = p.2 (x p.1 : F) := rfl

def IsSubmoduleInjLePred (m : μ → F) : EuclideanSpace ℂ (μ × (F →+* ℂ)) :=
  WithLp.toLp 2 fun p => conj (p.2 (m p.1))

theorem matrix_linear_eq_of_sum_lem_50 (z : F) : ∑ σ : F →+* ℂ, σ z = ((Algebra.trace ℚ F z : ℚ) : ℂ) := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) ℂ (x := z)
  rw [← eq_ratCast (algebraMap ℚ ℂ), h]
  exact ((RingHom.equivRatAlgHom F ℂ).sum_comp (fun τ => τ z)).symm ▸ rfl

theorem matrix_linear_prop_of_sum_lem_62 (a x : μ → 𝓞 F) :
    ⟪mvpolyPolyDerivDef_2 a, mvpolyPolyDerivDef_2 x⟫_ℂ = ∑ p : μ × (F →+* ℂ), conj (p.2 (a p.1 : F)) * p.2 (x p.1 : F) := by
  simp [PiLp.inner_apply, euclid_eq_lem_10, mul_comm]

theorem matrix_linear_eq_lem_3726 (a x : μ → 𝓞 F) : conj ⟪mvpolyPolyDerivDef_2 a, mvpolyPolyDerivDef_2 x⟫_ℂ = ⟪mvpolyPolyDerivDef_2 a, mvpolyPolyDerivDef_2 x⟫_ℂ := by
  rw [matrix_linear_prop_of_sum_lem_62, map_sum]
  let e : μ × (F →+* ℂ) ≃ μ × (F →+* ℂ) :=
    Equiv.prodCongr (Equiv.refl μ) (Function.Involutive.toPerm ComplexEmbedding.conjugate fun σ =>
        star_star σ)
  refine Fintype.sum_equiv e _ _ fun p => ?_
  show conj (conj (p.2 (a p.1 : F)) * p.2 (x p.1 : F)) =
    conj ((ComplexEmbedding.conjugate p.2) (a p.1 : F)) * (ComplexEmbedding.conjugate p.2)
        (x p.1 : F)
  rw [ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.conjugate_coe_eq, map_mul,
      Complex.conj_conj]

theorem sum_eq_lem_2210 (m : μ → F) (x : μ → 𝓞 F) :
    ⟪IsSubmoduleInjLePred m, mvpolyPolyDerivDef_2 x⟫_ℂ = ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℂ) := by
  simp only [PiLp.inner_apply, IsSubmoduleInjLePred, euclid_eq_lem_10, RCLike.inner_apply, Complex.conj_conj,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← matrix_linear_eq_of_sum_lem_50]
  simp [mul_comm]

variable [DecidableEq μ]

theorem matrix_linear_prop_of_euclid_sum_lem (v : EuclideanSpace ℂ (μ × (F →+* ℂ))) (b : μ) (a : 𝓞 F) :
    ⟪v, mvpolyPolyDerivDef_2 (Pi.single b a)⟫_ℂ = ∑ τ : F →+* ℂ, conj (v.ofLp (b, τ)) * τ (a : F) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp [euclid_eq_lem_10, mul_comm]
  · intro b' _ hb
    simp [euclid_eq_lem_10, hb]
  · simp

theorem matrix_linear_eq_zero_of_euclid_lem (v : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (h : ∀ x : μ → 𝓞 F, ⟪v, mvpolyPolyDerivDef_2 x⟫_ℂ = 0) : v = 0 := by
  classical
  ext ⟨b, σ⟩
  let g : ((F →+* ℂ) → ℂ) →ₗ[ℂ] ℂ := ∑ τ, conj (v.ofLp (b, τ)) • LinearMap.proj τ
  have hg : g = 0 := (canonicalEmbedding.latticeBasis F).ext fun i => by
    have := h (Pi.single b (RingOfIntegers.basis F i))
    rw [matrix_linear_prop_of_euclid_sum_lem] at this
    simpa [g, integralBasis_apply] using this
  have := congrArg (fun f => f (Pi.single σ 1)) hg
  simpa [g, Pi.single_apply] using this

def submodule_eq_lem_8 (y : μ → 𝓞 F) (w : ℕ) : Submodule ℤ (μ → 𝓞 F) where
  carrier := {x | ∃ (t : 𝓞 F) (v : μ → 𝓞 F), x = t • y + (w : 𝓞 F) • v}
  add_mem' := by
    rintro _ _ ⟨t, v, rfl⟩ ⟨t', v', rfl⟩
    exact ⟨t + t', v + v', by rw [add_smul, smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨t, v, rfl⟩
    exact ⟨c • t, c • v, by rw [smul_add, smul_assoc, smul_comm c (w : 𝓞 F) v]⟩

def linIndepDef : Basis ((_ : μ) × Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ (μ → 𝓞 F) :=
  Pi.basis fun _ => RingOfIntegers.basis F

theorem lin_indep_sum_eq_zero_lem_2 : LinearIndependent ℝ fun j =>
    mvpolyPolyDerivDef_2 (linIndepDef (F := F) (μ := μ) j) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨b, i⟩
  have hb : ∑ i, ((g ⟨b, i⟩ : ℝ) : ℂ) • canonicalEmbedding.latticeBasis F i = 0 := by
    funext σ
    have := congrArg (fun z : EuclideanSpace ℂ (μ × (F →+* ℂ)) => z.ofLp (b, σ)) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, euclid_eq_lem_10,
        linIndepDef,
      Pi.basis_apply, Fintype.sum_sigma, PiLp.zero_apply] at this
    rw [Finset.sum_eq_single b] at this
    · simpa [integralBasis_apply, Complex.real_smul] using this
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp
  have := (Fintype.linearIndependent_iff.mp
      (canonicalEmbedding.latticeBasis F).linearIndependent) _ hb i
  exact_mod_cast this

theorem lin_indep_eq_lem_14 {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : Basis ι ℤ (μ → 𝓞 F)) :
    LinearIndependent ℝ fun i => mvpolyPolyDerivDef_2 (β i) := by
  classical
  set s := linIndepDef (F := F) (μ := μ)
  have hP : ∀ i, mvpolyPolyDerivDef_2 (β i) = ∑ j, ((s.repr (β i) j : ℤ) : ℝ) • mvpolyPolyDerivDef_2 (s j) := by
    intro i
    conv_lhs => rw [← s.sum_repr (β i)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  simp_rw [hP, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h0 := Fintype.linearIndependent_iff.mp lin_indep_sum_eq_zero_lem_2 _ hg
  have hQP : ∀ i, ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * (s.repr (β i) j : ℝ) = if i₀ =
      i then 1 else 0 := by
    intro i
    have := congrFun (congrFun (Basis.toMatrix_mul_toMatrix_flip β s) i₀) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Basis.toMatrix_apply] at this
    exact_mod_cast this
  calc g i₀ = ∑ i, g i * (if i₀ = i then 1 else 0) := by simp
    _ = ∑ i, g i * ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * (s.repr (β i) j : ℝ) := by simp_rw [hQP]
    _ = ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * ∑ i, g i * (s.repr (β i) j : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h0]

theorem finrank_lin_indep_card_exists_lem (y : μ → 𝓞 F) (w : ℕ) : ∃ (k : ℕ) (bN : Basis (Fin k) ℤ (submodule_eq_lem_8 y w)),
    LinearIndependent ℝ (fun i => mvpolyPolyDerivDef_2 (bN i : μ → 𝓞 F)) ∧ k ≤ Fintype.card μ * finrank ℚ F := by
  classical
  obtain ⟨k, snf⟩ := Submodule.smithNormalForm (linIndepDef (F := F) (μ := μ)) (submodule_eq_lem_8 y w)
  refine ⟨k, snf.bN, ?_, ?_⟩
  · have ha : ∀ i, snf.a i ≠ 0 := fun i h => snf.bN.ne_zero i (by
      rw [← Submodule.coe_eq_zero, snf.snf i, h, zero_smul])
    have hM := (lin_indep_eq_lem_14 snf.bM).comp snf.f snf.f.injective
    have := hM.units_smul fun i => Units.mk0 ((snf.a i : ℝ)) (by exact_mod_cast ha i)
    convert this using 1
    funext i
    rw [snf.snf i, map_zsmul]
    show _ = (Units.mk0 ((snf.a i : ℝ)) _ : ℝˣ) • mvpolyPolyDerivDef_2 (snf.bM (snf.f i))
    rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]
  · have h := Fintype.card_le_of_embedding snf.f
    simp only [Fintype.card_fin, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
        smul_eq_mul] at h
    rwa [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank] at h

omit [Fintype μ] [DecidableEq μ] in
theorem submodule_eq_lem_294 (y : μ → 𝓞 F) (w : ℕ) {k : ℕ} (bN : Basis (Fin k) ℤ (submodule_eq_lem_8 y w)) :
    Submodule.span ℤ (Set.range fun i => mvpolyPolyDerivDef_2 (bN i : μ → 𝓞 F)) =
        (submodule_eq_lem_8 y w).map mvpolyPolyDerivDef_2.toIntLinearMap := by
  have : (Set.range fun i => mvpolyPolyDerivDef_2 (bN i : μ → 𝓞 F)) =
      mvpolyPolyDerivDef_2.toIntLinearMap '' ((submodule_eq_lem_8 y w).subtype '' Set.range bN) := by
    rw [← Set.range_comp, ← Set.range_comp]; rfl
  rw [this, Submodule.span_image, Submodule.span_image, bN.span_eq, Submodule.map_top,
      Submodule.range_subtype]

theorem exp_norm_le_lem_32 (x : 𝓞 F) (σ : F →+* ℂ) : ‖σ (x : F)‖ ≤ Real.exp (logHeightFinrankDef_2 x) := by
  rw [logHeightFinrankDef_2, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (norm_embedding_le_house _ σ).trans (le_max_right _ _)

theorem log_le_of_inf_place_lem_8 (x : 𝓞 F) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ σ : F →+* ℂ, ‖σ (x : F)‖ ≤ Real.exp T) : logHeightFinrankDef_2 x ≤ T := by
  have hh : house (x : F) ≤ Real.exp T := (canonicalEmbedding.norm_le_iff _ _).mpr h
  rw [logHeightFinrankDef_2, ← Real.log_exp T]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hT) hh)

omit [DecidableEq μ] in
theorem euclid_submodule_mem_lem (u v : EuclideanSpace ℂ (μ × (F →+* ℂ))) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => ClosedSubmodule.inner_real_eq_re_inner _ _

omit [DecidableEq μ] in
theorem matrix_linear_prop_of_euclid_submodule_lem_2 {z : EuclideanSpace ℂ (μ × (F →+* ℂ))}
    (hz : z ∈ Submodule.span ℝ (Set.range (mvpolyPolyDerivDef_2 (F := F) (μ := μ)))) (x : μ → 𝓞 F) :
    conj ⟪z, mvpolyPolyDerivDef_2 x⟫_ℂ = ⟪z, mvpolyPolyDerivDef_2 x⟫_ℂ := by
  induction hz using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact matrix_linear_eq_lem_3726 a x
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [inner_add_left, map_add, h1, h2]
  | smul r _ _ h => rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r, inner_smul_left, map_mul, h]; simp

theorem matrix_linear_prop_of_euclid_submodule_lem (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) (z : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (hz : z ∈ Submodule.span ℝ (Set.range (mvpolyPolyDerivDef_2 (F := F) (μ := μ))))
    (h_sum_hyp_218 : ∀ x ∈ submodule_eq_lem_8 y w, ∃ q : ℤ, ⟪z, mvpolyPolyDerivDef_2 x⟫_ℝ = q) :
    ∃ m : μ → F, z = IsSubmoduleInjLePred m ∧ (∀ b (a : 𝓞 F), ∃ q : ℤ,
        Algebra.trace ℚ F ((w : F) * m b * a) = q) ∧
      ∀ t : 𝓞 F, ∃ q : ℤ, Algebra.trace ℚ F ((∑ b, m b * y b) * t) = q := by
  classical
  set h_eq_hyp_2602 := RingOfIntegers.basis F
  set D := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F)
  have hmem : ∀ b i, (w : 𝓞 F) • (Pi.single b (h_eq_hyp_2602 i) : μ → 𝓞 F) ∈ submodule_eq_lem_8 y w :=
    fun b i => ⟨0, Pi.single b (h_eq_hyp_2602 i), by simp⟩
  choose q hq using fun b i => h_sum_hyp_218 _ (hmem b i)
  set m : μ → F := fun b => ∑ i, ((q b i : ℚ) / w) • D i
  have hbasis : ∀ b i, ((Algebra.trace ℚ F (m b * h_eq_hyp_2602 i) : ℚ) : ℝ) = ⟪z,
      mvpolyPolyDerivDef_2 (Pi.single b (h_eq_hyp_2602 i))⟫_ℝ := by
    intro b i
    have h1 := hq b i
    rw [Nat.cast_smul_eq_nsmul (𝓞 F), map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        real_inner_smul_right] at h1
    have h2 : Algebra.trace ℚ F (m b * h_eq_hyp_2602 i) = (q b i : ℚ) / w := by
      have hB : ((h_eq_hyp_2602 i : 𝓞 F) : F) = integralBasis F i := by rw [integralBasis_apply]
      rw [hB, Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul, ← Algebra.traceForm_apply, D,
          LinearMap.BilinForm.apply_dualBasis_left,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h2]
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    push_cast
    rw [← h1]
    field_simp
  let L1 : (μ → 𝓞 F) →+ ℝ := AddMonoidHom.mk' (fun x => ⟪z, mvpolyPolyDerivDef_2 x⟫_ℝ) fun a c => by
    rw [map_add, inner_add_right]
  let L2 : (μ → 𝓞 F) →+ ℝ := AddMonoidHom.mk'
      (fun x => ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℝ))
    fun a c => by simp [mul_add, Finset.sum_add_distrib]
  have hL : L1.toIntLinearMap = L2.toIntLinearMap := linIndepDef.ext fun j => by
    obtain ⟨b, i⟩ := j
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, L1, L2, linIndepDef,
        Pi.basis_apply]
    rw [← hbasis b i, Finset.sum_eq_single b]
    · simp [h_eq_hyp_2602]
    · intro b' _ hb'
      simp [hb']
    · simp
  have core_arithmetic_eq_lem_7230 : ∀ x : μ → 𝓞 F, ⟪z, mvpolyPolyDerivDef_2 x⟫_ℝ = ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℝ) :=
    fun x => LinearMap.congr_fun hL x
  refine ⟨m, ?_, ?_, ?_⟩
  · refine sub_eq_zero.mp (matrix_linear_eq_zero_of_euclid_lem _ fun x => ?_)
    rw [inner_sub_left, sum_eq_lem_2210]
    apply Complex.ext
    · rw [Complex.sub_re, ← euclid_submodule_mem_lem, core_arithmetic_eq_lem_7230 x, Complex.re_sum]
      simp
    · rw [Complex.sub_im, (Complex.conj_eq_iff_im.mp (matrix_linear_prop_of_euclid_submodule_lem_2 hz x)), Complex.im_sum]
      simp
  · intro b a
    obtain ⟨q', hq'⟩ := h_sum_hyp_218 _ (⟨0, Pi.single b a, by simp⟩ :
        (w : 𝓞 F) • Pi.single b a ∈ submodule_eq_lem_8 y w)
    refine ⟨q', ?_⟩
    rw [core_arithmetic_eq_lem_7230, Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)] at hq'
    have e : (w : F) * m b * a = m b * (((w : 𝓞 F) • Pi.single b a : μ → 𝓞 F) b : 𝓞 F) := by
      simp; ring
    rw [e]
    exact_mod_cast hq'
  · intro t
    obtain ⟨q', hq'⟩ := h_sum_hyp_218 _ (⟨t, 0, by simp⟩ : t • y ∈ submodule_eq_lem_8 y w)
    refine ⟨q', ?_⟩
    rw [core_arithmetic_eq_lem_7230] at hq'
    have : ((Algebra.trace ℚ F ((∑ b, m b * y b) * t) : ℚ) : ℝ) = ((q' : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, ← hq', Finset.sum_mul, map_sum]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [show ((t • y) b : F) = (t : F) * y b by simp]; ring_nf
    exact_mod_cast this

theorem norm_le_lem_248 (δ : 𝓞 F) (prop_fld_1244 : δ ≠ 0) (hδ : logHeightFinrankDef_2 δ ≤ 3 * finrankLogDef_14 F)
    (h_step_hyp_60002 : ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F,
        (x' : F) = δ * x)
    (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) {L Y : ℝ} (hL : 0 ≤ L) (hY : ∀ i, logHeightFinrankDef_2 (y i) ≤ Y)
    (hwk : (Fintype.card μ : ℝ) * Real.exp (L + Y) < w)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0)
    (z : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (hz : z ∈ Submodule.span ℝ (Set.range (mvpolyPolyDerivDef_2 (F := F) (μ := μ))))
    (h_sum_hyp_218 : ∀ x ∈ submodule_eq_lem_8 y w, ∃ q : ℤ, ⟪z, mvpolyPolyDerivDef_2 x⟫_ℝ = q) (h_step_hyp_21172 : z ≠ 0) :
    1 ≤ w * Real.exp (3 * finrankLogDef_14 F - L) * ‖z‖ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, rfl, hM, hN⟩ := matrix_linear_prop_of_euclid_submodule_lem y hw z hz h_sum_hyp_218
  set r := ‖IsSubmoduleInjLePred m‖
  have hm : ∀ b (σ : F →+* ℂ), ‖σ (m b)‖ ≤ r := fun b σ =>
    calc ‖σ (m b)‖ = ‖(IsSubmoduleInjLePred m).ofLp (b, σ)‖ := by simp [IsSubmoduleInjLePred]
      _ ≤ r := PiLp.norm_apply_le _ _
  set e := Real.exp (3 * finrankLogDef_14 F)
  have h_step_hyp_11260 : ∀ σ : F →+* ℂ, ‖σ (δ : F)‖ ≤ e :=
      fun σ => (exp_norm_le_lem_32 δ σ).trans (Real.exp_le_exp.mpr hδ)
  have h_lt_hyp_888 : (0 : ℝ) < w := by exact_mod_cast hw
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hr : 0 ≤ r := norm_nonneg _
  have h_step_hyp_4992 : w * e * r < Real.exp L := by
    have h1 : Real.exp (3 * finrankLogDef_14 F - L) = e / Real.exp L := Real.exp_sub _ _
    rw [h1] at hlt
    have h2 : (w : ℝ) * e * r = w * (e / Real.exp L) * r * Real.exp L := by field_simp
    rw [h2]
    nlinarith [Real.exp_pos L]
  choose c hc using fun b => h_step_hyp_60002 _ (hM b)
  obtain ⟨n, hn⟩ := h_step_hyp_60002 _ hN
  have h_norm_le_hyp_6 : ∀ σ : F →+* ℂ, ‖σ (n : F)‖ ≤ e * (Fintype.card μ * (r * Real.exp Y)) := fun σ => by
    rw [hn, map_mul, norm_mul, map_sum]
    refine mul_le_mul (h_step_hyp_11260 σ) ((norm_sum_le _ _).trans ?_) (norm_nonneg _) he
    calc ∑ b, ‖σ (m b * y b)‖ ≤ ∑ _b : μ, r * Real.exp Y := Finset.sum_le_sum fun b _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (hm b σ) ((exp_norm_le_lem_32 (y b) σ).trans (Real.exp_le_exp.mpr (hY b)))
              (norm_nonneg _) hr
      _ = Fintype.card μ * (r * Real.exp Y) := by simp [Finset.sum_const, Finset.card_univ]
  have h_step_hyp_47216 : e * (Fintype.card μ * (r * Real.exp Y)) < 1 := by
    have hk : (0 : ℝ) ≤ Fintype.card μ := Nat.cast_nonneg _
    have h3 : w * (e * (Fintype.card μ * (r * Real.exp Y))) ≤
        Fintype.card μ * Real.exp (L + Y) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_hyp_4992.le (Real.exp_pos Y).le) hk
      nlinarith
    by_contra h4
    rw [not_lt] at h4
    nlinarith
  have core_arithmetic_le_lem_1142 : n = 0 := by
    by_contra h
    have h1 := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe n)
      (fun h' => h ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mp h'))
    have h2 : house (n : F) ≤ e * (Fintype.card μ * (r * Real.exp Y)) :=
      (canonicalEmbedding.norm_le_iff _ _).mpr h_norm_le_hyp_6
    linarith
  have hc0 : c = 0 := by
    refine hrel c (fun b => log_le_of_inf_place_lem_8 (c b) hL fun σ => ?_) ?_
    · rw [hc, map_mul, map_mul, norm_mul, norm_mul, map_natCast, Complex.norm_natCast]
      calc ‖σ (δ : F)‖ * (w * ‖σ (m b)‖) ≤ e * (w * r) :=
            mul_le_mul (h_step_hyp_11260 σ) (mul_le_mul_of_nonneg_left (hm b σ) h_lt_hyp_888.le) (by positivity) he
        _ ≤ Real.exp L := by nlinarith
    · have : ((∑ b, c b * y b : 𝓞 F) : F) = 0 := by
        push_cast
        simp_rw [hc]
        calc ∑ b, (δ : F) * (w * m b) * y b = w * ((δ : F) * ∑ b, m b * y b) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := by rw [← hn, core_arithmetic_le_lem_1142]; simp
      exact_mod_cast this
  have hm0 : m = 0 := funext fun b => by
    have h := hc b
    rw [hc0] at h
    have prop_fld_1140 : (δ : F) ≠ 0 := by exact_mod_cast prop_fld_1244
    have hw' : (w : F) ≠ 0 := by exact_mod_cast hw.ne'
    have h2 : (δ : F) * ((w : F) * m b) = 0 := by rw [← h]; simp
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 prop_fld_1140
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hw'
    exact h4
  apply h_step_hyp_21172
  rw [hm0]
  ext p
  simp [IsSubmoduleInjLePred]

theorem lin_indep_prop_of_matrix_lem_2 [Nonempty μ] (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) {ρ : ℝ} (hρ : 0 < ρ)
    (h_sum_hyp_218 : ∀ z ∈ Submodule.span ℝ (Set.range (mvpolyPolyDerivDef_2 (F := F) (μ := μ))), z ≠ 0 →
      (∀ x ∈ submodule_eq_lem_8 y w, ∃ q : ℤ, ⟪z, mvpolyPolyDerivDef_2 x⟫_ℝ = q) → 1 ≤ ρ * ‖z‖) :
    ∃ x : μ → μ → 𝓞 F, (∀ b, x b ∈ submodule_eq_lem_8 y w) ∧ (Matrix.of x).det ≠ 0 ∧ ∀ b i (σ : F →+* ℂ),
      ‖σ (x b i : F)‖ ≤ (2 * Fintype.card μ + 1) *
          ((Fintype.card μ * finrank ℚ F : ℕ) ^ 2 * ρ) := by
  classical
  set n := Fintype.card μ * finrank ℚ F
  have hk : 1 ≤ Fintype.card μ := Fintype.card_pos
  have hn : 1 ≤ n := Nat.mul_le_mul hk Module.finrank_pos
  obtain ⟨k, bN, hind, matrix_linear_eq_lem_14132⟩ := finrank_lin_indep_card_exists_lem y w
  set bv : Fin k → EuclideanSpace ℂ (μ × (F →+* ℂ)) := fun i => mvpolyPolyDerivDef_2 (bN i : μ → 𝓞 F)
  have h_mem_hyp_2074 := submodule_eq_lem_294 y w bN
  have h_submodule_mem_hyp_4 : ∀ x ∈ submodule_eq_lem_8 y w, mvpolyPolyDerivDef_2 x ∈ Submodule.span ℤ (Set.range bv) := fun x hx => by
    rw [h_mem_hyp_2074]; exact ⟨x, hx, rfl⟩
  have hcov := norm_exists_of_lin_indep_lem bv hind ρ fun z hz h_step_hyp_21172 h_diff_hyp_86 =>
    h_sum_hyp_218 z (Submodule.span_mono (Set.range_subset_iff.mpr fun i =>
        Set.mem_range_self (bN i : μ → 𝓞 F)) hz) h_step_hyp_21172
      fun x hx => h_diff_hyp_86 _ (h_submodule_mem_hyp_4 x hx)
  set R : ℝ := (n : ℝ) ^ 2 * ρ
  have hR : 0 < R := by positivity
  have h_le_hyp_14672 : (k : ℝ) * √k * ρ / 2 ≤ R := by
    have h2 : (k : ℝ) ≤ n := by exact_mod_cast matrix_linear_eq_lem_14132
    have h1 : √(k : ℝ) ≤ n := by
      rw [show (n : ℝ) = √((n : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    have : (k : ℝ) * √k ≤ n * n := mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by positivity)
    simp only [R]; nlinarith
  set T : ℝ := 2 * Fintype.card μ * R
  have hX : ∀ b : μ, T • mvpolyPolyDerivDef_2 (Pi.single b (1 : 𝓞 F)) ∈ Submodule.span ℝ (Set.range bv) :=
      fun b => by
    have h1 : mvpolyPolyDerivDef_2 ((w : 𝓞 F) • Pi.single b (1 : 𝓞 F)) ∈ Submodule.span ℝ (Set.range bv) :=
      Submodule.span_le_restrictScalars ℤ ℝ _ (h_submodule_mem_hyp_4 _ ⟨0, Pi.single b 1, by simp⟩)
    have h2 : mvpolyPolyDerivDef_2 ((w : 𝓞 F) • Pi.single b (1 : 𝓞 F)) =
        (w : ℝ) • mvpolyPolyDerivDef_2 (Pi.single b (1 : 𝓞 F)) := by
      rw [Nat.cast_smul_eq_nsmul (𝓞 F), map_nsmul, Nat.cast_smul_eq_nsmul ℝ]
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    have := Submodule.smul_mem _ (T / w) h1
    rwa [h2, smul_smul, div_mul_cancel₀ _ hw'] at this
  choose u hu hdist using fun b => hcov _ (hX b)
  have hu' : ∀ b, ∃ x ∈ submodule_eq_lem_8 y w, mvpolyPolyDerivDef_2 x = u b := fun b => by
    have := hu b; rw [h_mem_hyp_2074] at this; exact this
  choose x hx hxu using hu'
  have h_step_hyp_46074 : ∀ b i (σ : F →+* ℂ), ‖σ (x b i : F) - (if i = b then (T : ℂ) else 0)‖ ≤ R := by
    intro b i σ
    have h1 := PiLp.norm_apply_le (T • mvpolyPolyDerivDef_2 (Pi.single b (1 : 𝓞 F)) - u b) (i, σ)
    have hd := hdist b
    rw [← hxu b] at h1 hd
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) (h1.trans (hd.trans h_le_hyp_14672))
    congr 1
    by_cases h : i = b
    · subst h; simp [euclid_eq_lem_10, Complex.real_smul]
    · simp [euclid_eq_lem_10, h]
  refine ⟨x, hx, ?_, fun b i σ => ?_⟩
  · intro diff_det_eq_of_matrix_lem_6
    obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    set ψ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
    have h0 : ((Matrix.of x).map ψ).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, diff_det_eq_of_matrix_lem_6, map_zero]
    refine det_ne_zero_of_sum_row_lt_diag (fun b => ?_) h0
    have hdiag : T - R ≤ ‖((Matrix.of x).map ψ) b b‖ := by
      have h1 := h_step_hyp_46074 b b σ
      simp only [ite_true] at h1
      have h2 := norm_sub_norm_le (T : ℂ) (σ (x b b : F))
      rw [norm_sub_rev] at h2
      have hT : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [Matrix.map_apply, Matrix.of_apply, ψ, RingHom.coe_comp, Function.comp_apply]
      linarith
    have hoff : ∑ j ∈ Finset.univ.erase b, ‖((Matrix.of x).map ψ) b j‖ ≤
        ((Finset.univ.erase b).card : ℝ) * R := by
      calc _ ≤ ∑ _j ∈ Finset.univ.erase b, R := Finset.sum_le_sum fun j hj => by
            have h1 := h_step_hyp_46074 b j σ
            simp only [Finset.ne_of_mem_erase hj, ite_false, sub_zero] at h1
            simpa [ψ] using h1
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase b).card : ℝ) + 1 = Fintype.card μ := by
      exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ b)
    have : ((Finset.univ.erase b).card : ℝ) * R < T - R := by simp only [T]; nlinarith
    linarith
  · have h1 := h_step_hyp_46074 b i σ
    have h2 := norm_sub_norm_le (σ (x b i : F)) (if i = b then (T : ℂ) else 0)
    have h3 : ‖(if i = b then (T : ℂ) else 0)‖ ≤ T := by
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp; positivity
    have : (2 * Fintype.card μ + 1 : ℝ) * R = T + R := by simp only [T]; ring
    rw [this]
    linarith

theorem finrank_log_le_lem_30 : 0 ≤ Real.log (finrank ℚ F) ∧ 0 ≤ discrFinrankLogDef_4 F ∧
    1 + Real.log (finrank ℚ F) ≤ finrankLogDef_14 F := by
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have hr : 0 ≤ discrFinrankLogDef_4 F := by
    unfold discrFinrankLogDef_4
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  refine ⟨ha, hr, ?_⟩
  unfold finrankLogDef_14
  nlinarith

theorem exp_le_lem_576 : finrankExpDef_4 F ≤ Real.exp (3 * finrankLogDef_14 F) := by
  obtain ⟨ha, hr, _⟩ := finrank_log_le_lem_30 (F := F)
  have hd : (finrank ℚ F : ℝ) = Real.exp (Real.log (finrank ℚ F)) :=
    (Real.exp_log (by exact_mod_cast Module.finrank_pos)).symm
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc finrankExpDef_4 F = 2 * Real.exp (2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
        rw [finrankExpDef_4, Real.exp_add, show 2 * Real.log (finrank ℚ F) = Real.log (finrank ℚ F) +
          Real.log (finrank ℚ F) by ring, Real.exp_add, ← hd]; ring
    _ ≤ Real.exp 1 * Real.exp (2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by gcongr
    _ ≤ Real.exp (3 * finrankLogDef_14 F) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        unfold finrankLogDef_14
        nlinarith

theorem finrank_exp_le_lem_4 (k : ℕ) :
    (2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * Real.exp (3 * finrankLogDef_14 F) ≤
      Real.exp (20 * (k + 1) * finrankLogDef_14 F) := by
  obtain ⟨ha, hr, he⟩ := finrank_log_le_lem_30 (F := F)
  have h1 : (2 * k + 1 : ℝ) ≤ Real.exp (2 * k) := by linarith [Real.add_one_le_exp (2 * (k : ℝ))]
  have h2 : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have h3 : (finrank ℚ F : ℝ) ≤ Real.exp (finrankLogDef_14 F) := by
    rw [← Real.exp_log (show (0 : ℝ) < finrank ℚ F by exact_mod_cast Module.finrank_pos)]
    exact Real.exp_le_exp.mpr (by linarith)
  have h4 : ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * k + 2 * finrankLogDef_14 F) := by
    rw [show 2 * (k : ℝ) + 2 * finrankLogDef_14 F =
        (k + finrankLogDef_14 F) + (k + finrankLogDef_14 F) by ring, Real.exp_add,
      Real.exp_add, sq]
    push_cast
    have := mul_le_mul h2 h3 (Nat.cast_nonneg _) (Real.exp_pos _).le
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ _)]
  calc (2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * Real.exp (3 * finrankLogDef_14 F)
      ≤ Real.exp (2 * k) * Real.exp (2 * k + 2 * finrankLogDef_14 F) * Real.exp
          (3 * finrankLogDef_14 F) := by gcongr
    _ = Real.exp (4 * k + 5 * finrankLogDef_14 F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (20 * (k + 1) * finrankLogDef_14 F) := Real.exp_le_exp.mpr (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)

end MatrixLinearNs1376

open MatrixLinearNs1376 NumberField Module Arithmetic2.AllDegreesForm Arithmetic2.WittSubspaceNs70 in
theorem abs_eq_lem_1184 : MatrixLinearNs1376 := by
  intro artin_galois_eq_lem_3870 hsr μ _ _ F _ _ y w L Y hL hY hw hrel
  classical
  rcases isEmpty_or_nonempty μ with hμ | hμ
  · exact ⟨0, 0, by simp, fun b => isEmptyElim b⟩
  obtain ⟨δ, prop_fld_1244, hδ, h_step_hyp_60002⟩ := artin_galois_eq_lem_3870 F
  obtain ⟨-, -, hfe⟩ := finrank_log_le_lem_30 (F := F)
  have h_le_hyp_2604 : 1 ≤ finrankLogDef_14 F := le_trans (by linarith [(finrank_log_le_lem_30 (F := F)).1]) hfe
  set k := Fintype.card μ
  set K : ℝ := 20 * (k + 1) * finrankLogDef_14 F
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK : 20 ≤ K := by simp only [K]; nlinarith
  have h_mem_hyp_2608 : 0 ≤ Y := (Real.log_nonneg (le_max_left _ _)).trans (hY (Classical.arbitrary μ))
  have h_lt_hyp_888 : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; nlinarith
  have h_step_hyp_28538 : (0 : ℝ) < w := by exact_mod_cast h_lt_hyp_888
  have h_exp_hyp_116 : Real.exp (L + Y + K) ≤ w := by
    rw [← Real.exp_log h_step_hyp_28538]; exact Real.exp_le_exp.mpr hw
  have h_le_hyp_13050 : Real.exp K ≤ w := (Real.exp_le_exp.mpr (by linarith)).trans h_exp_hyp_116
  have h_le_hyp_5788 : (k : ℝ) * Real.exp (L + Y) < w := by
    have : (k : ℝ) < Real.exp K := by
      linarith [Real.add_one_le_exp (k : ℝ),
          Real.exp_le_exp.mpr (show (k : ℝ) ≤ K by simp only [K]; nlinarith)]
    calc (k : ℝ) * Real.exp (L + Y) < Real.exp K * Real.exp (L + Y) :=
          mul_lt_mul_of_pos_right this (Real.exp_pos _)
      _ = Real.exp (L + Y + K) := by rw [← Real.exp_add]; ring_nf
      _ ≤ w := h_exp_hyp_116
  set ρ := (w : ℝ) * Real.exp (3 * finrankLogDef_14 F - L)
  have hρ : 0 < ρ := by positivity
  obtain ⟨x, hx, diff_det_eq_of_matrix_lem_6, h_step_hyp_43982⟩ := lin_indep_prop_of_matrix_lem_2 y h_lt_hyp_888 hρ fun z hz h_step_hyp_21172 h_diff_hyp_86 =>
    norm_le_lem_248 δ prop_fld_1244 hδ h_step_hyp_60002 y h_lt_hyp_888 hL hY h_le_hyp_5788 hrel z hz h_diff_hyp_86 h_step_hyp_21172
  set B := (2 * (k : ℝ) + 1) * (((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * ρ)
  have hB : B ≤ w * Real.exp (K - L) := by
    have h := finrank_exp_le_lem_4 (F := F) k
    have : B = w * Real.exp (- L) * ((2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 *
        Real.exp (3 * finrankLogDef_14 F)) := by
      simp only [B, ρ, sub_eq_add_neg, Real.exp_add]; ring
    rw [this, sub_eq_add_neg, Real.exp_add]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ w * Real.exp (-L))
    linarith
  have hcR := exp_le_lem_576 (F := F)
  have h_le_hyp_1030 : 0 ≤ finrankExpDef_4 F := by unfold finrankExpDef_4; positivity
  have h_le_hyp_11388 : Real.exp (3 * finrankLogDef_14 F) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (by simp only [K]; nlinarith)
  choose t v hxv using hx
  choose c hc using fun b => hsr F (t b) (w : 𝓞 F) (by exact_mod_cast h_lt_hyp_888.ne')
  have artin_galois_le_lem_3434 : ∀ b i, (t b - c b * w) * y i + (w : 𝓞 F) * (v b i + c b * y i) = x b i := by
    intro b i; rw [hxv b]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hww : Real.exp (2 * Real.log w) = w * w := by rw [two_mul, Real.exp_add, Real.exp_log h_step_hyp_28538]
  have ht : ∀ b (σ : F →+* ℂ), ‖σ ((t b - c b * w : 𝓞 F) : F)‖ ≤ finrankExpDef_4 F * w := fun b σ => by
    have h := hc b (InfinitePlace.mk σ)
    rw [InfinitePlace.apply, InfinitePlace.apply] at h
    simpa using h
  refine ⟨fun b => t b - c b * w, fun b i => v b i + c b * y i, ?_, fun b i => ⟨?_, ?_, ?_⟩⟩
  · have hM : (Matrix.of fun b i => (t b - c b * (w : 𝓞 F)) * y i + (w : 𝓞 F) *
        (v b i + c b * y i)) =
        Matrix.of x := Matrix.ext fun b i => artin_galois_le_lem_3434 b i
    exact hM ▸ diff_det_eq_of_matrix_lem_6
  · rw [artin_galois_le_lem_3434]
    refine log_le_of_inf_place_lem_8 _ (by linarith) fun σ => (h_step_hyp_43982 b i σ).trans ?_
    rw [show Real.log w - L + K = Real.log w + (K - L) by ring, Real.exp_add, Real.exp_log h_step_hyp_28538]
    exact hB
  · refine log_le_of_inf_place_lem_8 _ (by linarith) fun σ => (ht b σ).trans ?_
    rw [hww]
    exact mul_le_mul_of_nonneg_right (hcR.trans (h_le_hyp_11388.trans h_le_hyp_13050)) h_step_hyp_28538.le
  · refine log_le_of_inf_place_lem_8 _ (by linarith) fun σ => ?_
    rw [hww]
    have core_arithmetic_eq_lem_15176 : (w : F) * ((v b i + c b * y i : 𝓞 F) : F) =
        (x b i : F) - ((t b - c b * w : 𝓞 F) : F) * y i := by
      rw [← artin_galois_le_lem_3434 b i]; push_cast; ring
    have h1 : (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ ≤ B + finrankExpDef_4 F * w * Real.exp Y :=
      calc (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ =
            ‖σ ((w : F) * ((v b i + c b * y i : 𝓞 F) : F))‖ := by
            rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
        _ = ‖σ (x b i : F) - σ ((t b - c b * w : 𝓞 F) : F) * σ (y i : F)‖ := by
          rw [core_arithmetic_eq_lem_15176, map_sub, map_mul]
        _ ≤ ‖σ (x b i : F)‖ + ‖σ ((t b - c b * w : 𝓞 F) : F)‖ * ‖σ (y i : F)‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ B + finrankExpDef_4 F * w * Real.exp Y :=
            add_le_add (h_step_hyp_43982 b i σ) (mul_le_mul (ht b σ)
              ((exp_norm_le_lem_32 (y i) σ).trans (Real.exp_le_exp.mpr (hY i))) (norm_nonneg _)
                  (mul_nonneg h_le_hyp_1030 h_step_hyp_28538.le))
    have hKL : Real.exp (K - L) ≤ w := (Real.exp_le_exp.mpr (by linarith)).trans h_le_hyp_13050
    have h_exp_le_hyp_126 : finrankExpDef_4 F * Real.exp Y ≤ w := by
      calc finrankExpDef_4 F * Real.exp Y ≤ Real.exp K * Real.exp (L + Y) :=
            mul_le_mul (hcR.trans h_le_hyp_11388) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (Real.exp_pos _).le
        _ = Real.exp (L + Y + K) := by rw [← Real.exp_add]; ring_nf
        _ ≤ w := h_exp_hyp_116
    have h2 : (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ ≤ w * (2 * w) := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 h_step_hyp_28538
    have core_arithmetic_exists_lem_718 : (2 : ℝ) ≤ w := by linarith [Real.add_one_le_exp K]
    nlinarith

end Arithmetic2.Variants.CoreArithmeticNs3806
