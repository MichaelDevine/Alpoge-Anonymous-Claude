import Proofs.Matrix.MatrixSubmoduleLinearMap16
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module
open Complex Filter Topology
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {x y b : aux_sym_3583 D.n ℝ}

theorem eq_zero_of_submodule_lem_9 {n : ℕ} {L : MatrixSumStruct n} {R : Type} [Field R] (V : Submodule R (aux_sym_3583 n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ aux_sym_9261 L R *ᵥ x = 0) → w = 0) (z : aux_sym_3583 n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ aux_sym_9261 L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (aux_sym_9261 L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (aux_sym_9261 L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem aux_eq_zero_lem_1310 (h : D.aux_sym_5787 U y) : ∀ w ∈ aux_sym_4713 U, (∀ x ∈ aux_sym_4713 U, w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun aux_sym_6643 => (aux_lt_lem_592 h.1 aux_sym_6643).ne
    (k _ (add_mem a ((aux_sym_4713 U).smul_mem _ (aux_sym_10238 h.2.2 _ (aux_sym_10238 h.2.2 w a)))))
theorem aux_eq_zero_lem_1400 {w : aux_sym_3583 D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) : ∀ x ∈ aux_sym_4713 U, aux_sym_8218 w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((aux_lem_31391 (W := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℝ) (aux_sym_8218 w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [aux_sym_8218, aux_sym_9261, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem eq_zero_of_submodule_ring_hom_lem {n : ℕ} {K : Type} [Field K] (ι : ℤ →+* K) (v : aux_sym_5046 n ℤ) (N : K) (V : Submodule K (aux_sym_3583 n K))
    (κ : aux_sym_5046 n K) (h : ∀ i, (fun j => ι (v j i)) ∈ V ∧ ∀ x ∈ V, (N • Pi.single i (1 : K) - fun j => ι (v j i)) ⬝ᵥ κ *ᵥ x = 0)
    (z : aux_sym_3583 n K) : v.map ι *ᵥ z ∈ V ∧ ∀ x ∈ V, (N • z - v.map ι *ᵥ z) ⬝ᵥ κ *ᵥ x = 0 := by
  have e : v.map ι *ᵥ z = ∑ i, z i • fun j => ι (v j i) := funext fun j => by simp [mulVec, dotProduct, mul_comm]
  refine ⟨e ▸ sum_mem fun i _ => V.smul_mem _ (h i).1, fun x a => ?_⟩
  rw [e, congrArg (N • ·) (pi_eq_sum_univ' z), Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, (h i).2 x a, smul_zero]
theorem aux_eq_lem_6205 {n : ℕ} (i : Fin n) : aux_sym_7755 (Pi.single i 1) = Pi.single i 1 :=
  funext fun j => by simp [aux_sym_7755, Pi.single_apply]
theorem aux_lem_31429 {N : ℕ} (aux_sym_3759 : 0 < N) (v : Fin D.n → aux_sym_3583 D.n ℤ)
    (h : ∀ i, aux_sym_7755 (v i) ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • Pi.single i (1 : ℚ) - aux_sym_7755 (v i)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) :
    D.AuxNs244 U N (of v)ᵀ :=
  ⟨aux_sym_3759, fun a => (congrArg (fun b => b ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • aux_sym_7755 a - b) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) (funext fun i =>
    (Int.castRingHom ℚ).map_mulVec _ a i)).mpr (eq_zero_of_submodule_ring_hom_lem (Int.castRingHom ℚ) (of v)ᵀ N U _ h (aux_sym_7755 a))⟩
theorem aux_exists_lem_403 (h : D.aux_sym_5787 U y) : ∃ N v, D.AuxNs244 U N v := by
  choose b aux_sym_8407 aux_sym_6691 using fun i => eq_zero_of_submodule_lem_9 U (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (aux_eq_zero_lem_1310 h _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 k)) j)) (Pi.single i 1)
  obtain ⟨N, aux_sym_3759, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, (b i j).den ∣ N := ⟨∏ p : Fin D.n × Fin D.n, (b p.1 p.2).den,
    Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))⟩
  choose c hc using hN
  refine ⟨N, _, aux_lem_31429 aux_sym_3759 (fun i j => c i j * (b i j).num) fun i => ?_⟩
  rw [show (aux_sym_7755 fun j => c i j * (b i j).num) = (N : ℚ) • b i from funext fun j => by
    rw [hc i j]; simp [aux_sym_7755, mul_comm, ← mul_assoc], ← smul_sub]
  exact ⟨U.smul_mem _ (aux_sym_8407 i), fun x a => by rw [smul_dotProduct, aux_sym_6691 i x a, smul_zero]⟩
theorem aux_eq_lem_16336 (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.aux_sym_68 y * D.aux_sym_68 y = D.aux_sym_68 y := by
  rw [aux_eq_lem_16556, aux_eq_lem_15987]
  exact aux_sym_4638 (aux_lem_30361 (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])
theorem complex_iff_lem_2 (aux_sym_1524 : N.auxDef_11238) (h : D.aux_sym_5787 U y) {N v} (p : D.AuxNs244 U N v) (a : x ∈ D.X) :
    D.AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) x ↔ D.aux_sym_5787 U x := by
  have k := eq_zero_of_submodule_ring_hom_lem (Int.castRingHom ℝ) v N (aux_sym_4713 U) (aux_sym_9261 D.L ℝ) fun i => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single i 1)
    exact ⟨(congrArg (· ∈ aux_sym_4713 U) (funext fun j => by simp [aux_sym_8218, aux_sym_7755])).mp (aux_sym_7515 p1), fun z c => (congrArg (· ⬝ᵥ _)
      (funext fun j => by simp [aux_sym_8218, aux_sym_7755, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])).trans (aux_eq_zero_lem_1400 p2 z c)⟩
  rw [show v.map (Int.cast : ℤ → ℂ) = (v.map (Int.castRingHom ℝ)).map ofReal from
    Matrix.ext fun i j => (ofReal_intCast _).symm]
  generalize v.map (Int.castRingHom ℝ) = w at k
  refine ⟨fun c => ⟨a, h.2.1, fun z m => ?_⟩, fun c => ?_⟩
  · rw [← (aux_sym_4713 U).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0), ← mulVec_smul, sub_eq_zero.1 (aux_eq_zero_lem_1310 h _
      (sub_mem ((aux_sym_4713 U).smul_mem _ (aux_sym_7515 m)) (k _).1) (k _).2), mulVec_mulVec, ← ((aux_sym_1524 D).2.2 x a).2.2.1 w c,
      ← mulVec_mulVec]
    exact (k _).1
  have e : w * ad D.L ℝ x = ad D.L ℝ x * w := ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (aux_eq_zero_lem_1310 h _ (sub_mem (k _).1 (aux_sym_10238 c.2.2 _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ ((N : ℝ) • ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_smul,
      ← mulVec_sub, aux_eq_lem_8861, (k z).2 _ (aux_sym_10238 c.2.2 u m), neg_zero, sub_zero]
  have e1 : Commute (w.map ofReal) (D.aux_sym_905 x) := by
    rw [AuxStruct54.aux_sym_905, complex_eq_lem_106]
    exact Commute.map e ofRealHom.mapMatrix
  have c1 : Commute _ (D.pm x) := ((e1.smul_right I).sub_right (e1.pow_right 2)).smul_right _
  have c2 : Commute _ (D.aux_sym_68 x) := (((e1.smul_right I).add_right (e1.pow_right 2)).smul_right _).neg_right
  exact ⟨by rw [← c1.eq, mul_assoc, mul_sub, mul_one, (aux_eq_lem_16336 a).1, sub_self, mul_zero], by
    rw [mul_assoc, c2.eq, ← mul_assoc, sub_mul, one_mul, (aux_eq_lem_16336 a).2, sub_self, zero_mul]⟩
theorem aux_iff_lem_661 (h : D.aux_sym_5787 U y) : Lie.aux_sym_6817 D.L y b ∈ aux_sym_13 U ↔ b ∈ aux_sym_4713 U := by
  have c : ∀ z ∈ aux_sym_4713 U, aux_sym_135 z ∈ aux_sym_13 U := fun z a => aux_lem_3956.2 fun φ =>
    aux_lem_33201.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)
  exact ⟨fun a => aux_lem_33201.2 fun φ => (congrArg (· ∈ U) (funext fun i => congrArg φ (aux_eq_lem_12278 b i))).mp
    (aux_lem_3956.1 a (φ ∘ₗ reLm.restrictScalars ℚ)), fun a => add_mem (c b a) ((aux_sym_13 U).smul_mem I (c _ (aux_sym_10238 h.2.2 b a)))⟩
theorem finrank_complex_eq_lem_5 (h : D.aux_sym_5787 U y) : finrank ℂ (D.slice U y) = D.aux_sym_5355 U y := by
  have e : (aux_sym_4713 U ⊓ D.pp y).map (linearMapComplexDef_46 D y) = (D.slice U y).restrictScalars ℝ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b a => ⟨(aux_iff_lem_661 h).2 a.1, _, aux_eq_lem_2934 h.1 a.2⟩) ?_
    rintro ξ ⟨a, η, c⟩
    have k : D.aux_sym_905 y *ᵥ ξ = -I • ξ := by
      rw [← c, mulVecLin_apply, mulVec_mulVec, ← smul_mulVec, AuxStruct54.pm, mul_smul_comm, mul_sub, ← pow_succ', AuxStruct54.aux_sym_905,
        complex_eq_lem_155 (connectedComponentIn_subset _ _ h.1), mul_smul_comm, ← pow_two]
      congr 1
      match_scalars <;> ring_nf
      simp
      norm_num
    obtain ⟨u, v, rfl⟩ : ∃ u v, ξ = aux_sym_135 u + I • aux_sym_135 v :=
      ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => Complex.ext (by simp [aux_sym_135]) (by simp [aux_sym_135])⟩
    rw [aux_eq_lem_9350] at k
    obtain rfl : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [aux_sym_135] using congrArg re (congrFun k i)
    exact ⟨u, ⟨(aux_iff_lem_661 h).1 a, -(ad D.L ℝ y *ᵥ u), funext fun i => by
      simpa [aux_sym_135, mulVec_neg, neg_eq_iff_eq_neg, -mulVec_mulVec] using congrArg im (congrFun k i)⟩, rfl⟩
  have := (Submodule.equivMapOfInjective (linearMapComplexDef_46 D y) aux_injective_lem_319 (aux_sym_4713 U ⊓ D.pp y)).finrank_eq
  rw [e, finrank_eq_lem_40 h] at this
  exact (Nat.eq_of_mul_eq_mul_left two_pos (this.trans (finrank_real_of_complex (D.slice U y)))).symm

section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {L : MatrixSumStruct n} {t : ℂ}
theorem complex_analytic_of_det_lem {A B : ℂ → aux_sym_5046 n ℂ} (a : AnalyticAt ℂ A t) (b : AnalyticAt ℂ B t) (h : (A t).det ≠ 0) (v : aux_sym_3583 n ℂ) :
    AnalyticAt ℂ (fun s => ((A s)⁻¹ * B s) *ᵥ v) t := by
  obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det _).2 h.isUnit
  simp only [nonsing_inv_eq_ringInverse]
  exact ((LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap).toContinuousLinearMap.analyticAt _).comp
    (((analyticAt_inverse u).comp_of_eq a e.symm).mul b)
theorem complex_analytic_of_det_lem_3 (P : aux_sym_5046 n ℂ) (y₀ y b₀ b₁ : aux_sym_3583 n ℂ) {c : ℂ → aux_sym_3583 n ℂ} {p : ℂ → aux_sym_5046 n ℂ}
    (hc : c = fun s => ((1 - ad L ℂ (b₀ + s • b₁))⁻¹ * (1 + ad L ℂ (b₀ + s • b₁))) *ᵥ y)
    (hp : p = fun s => (2 : ℂ)⁻¹ • (I • ad L ℂ (c s) - ad L ℂ (c s) ^ 2)) (h : (1 - ad L ℂ (b₀ + t • b₁)).det ≠ 0)
    (h' : (p t * P + (1 - p t) * (1 - P)).det ≠ 0) :
    AnalyticAt ℂ (fun s => I • ((p s * P + (1 - p s) * (1 - P))⁻¹ *ᵥ p s *ᵥ y₀)) t := by
  have a : ∀ {c : ℂ → aux_sym_3583 n ℂ}, AnalyticAt ℂ c t → AnalyticAt ℂ (fun s => ad L ℂ (c s)) t := fun h =>
    ((aux_sym_5248 L ℂ).toContinuousLinearMap.analyticAt _).comp h
  have a1 := a (c := fun s => b₀ + s • b₁) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have a2 := a (c := c) (hc ▸ complex_analytic_of_det_lem (analyticAt_const.sub a1) (analyticAt_const.add a1) h y)
  have a3 : AnalyticAt ℂ p t := hp ▸ ((a2.const_smul (c := I)).sub (a2.pow 2)).const_smul (c := (2 : ℂ)⁻¹)
  simp only [mulVec_mulVec]
  exact (complex_analytic_of_det_lem ((a3.mul analyticAt_const).add ((analyticAt_const.sub a3).mul analyticAt_const)) a3 h'
    y₀).const_smul (c := I)
end

theorem det_complex_ne_zero_lem_2 (m : b ∈ Lie.aux_decl_65 D.L y) : (1 - ad D.L ℂ (aux_sym_135 b)).det ≠ 0 ∧
    ((1 - ad D.L ℂ (aux_sym_135 b))⁻¹ * (1 + ad D.L ℂ (aux_sym_135 b))) *ᵥ aux_sym_135 y = aux_sym_135 (Lie.AuxNs3026 D.L y b) := by
  have u := m.2.det_pos.ne'
  rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, det_mul, det_mul] at u
  have e0 : ad D.L ℂ (aux_sym_135 b) = ofRealHom.mapMatrix (ad D.L ℝ b) := complex_eq_lem_106 b
  have e1 := congrArg ofRealHom.mapMatrix (mul_nonsing_inv _ (right_ne_zero_of_mul (right_ne_zero_of_mul u)).isUnit)
  rw [map_mul, map_sub, map_one, ← e0] at e1
  refine ⟨det_ne_zero_of_right_inverse e1, ?_⟩
  rw [inv_eq_right_inv e1, e0, ← map_one ofRealHom.mapMatrix, ← map_add, ← map_mul]
  exact (eq_of_matrix_lem_759 _ _).symm
theorem analytic_of_complex_deriv_lem {n : ℕ} {φ : aux_sym_3583 n ℂ → ℂ} {S} {r : ℂ → aux_sym_3583 n ℂ} {t : ℝ} (f : DifferentiableOn ℂ φ S) (a : AnalyticAt ℂ r t)
    (v : ∀ᶠ s in 𝓝 (t : ℂ), r s ∈ S) : AnalyticAt ℝ (fun t : ℝ => φ (r t)) t :=
  (((f.comp (s := {s | r s ∈ S ∧ AnalyticAt ℂ r s}) (fun _ h => h.2.differentiableAt.differentiableWithinAt)
    fun _ h => h.1).analyticAt (v.and a.eventually_analyticAt)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)
theorem complex_analytic_eq_lem_19 (ch : N.aux_sym_8136) {f} (hf : D.aux_sym_8435 f) {b₀ b₁ : aux_sym_3583 D.n ℝ} : ∃ g : ℝ → ℂ, ∀ t, b₀ + t • b₁ ∈ Lie.aux_decl_65 D.L y →
    Lie.AuxNs3026 D.L y (b₀ + t • b₁) ∈ D.X → AnalyticAt ℝ g t ∧ g t = f (Lie.AuxNs3026 D.L y (b₀ + t • b₁)) := by
  obtain ⟨φ, f1, f2⟩ := hf
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨c, hc⟩ : ∃ c : ℂ → aux_sym_3583 D.n ℂ, c = fun s =>
    ((1 - ad D.L ℂ (aux_sym_135 b₀ + s • aux_sym_135 b₁))⁻¹ * (1 + ad D.L ℂ (aux_sym_135 b₀ + s • aux_sym_135 b₁))) *ᵥ aux_sym_135 y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ → aux_sym_5046 D.n ℂ, p = fun s => (2 : ℂ)⁻¹ • (I • ad D.L ℂ (c s) - ad D.L ℂ (c s) ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → aux_sym_3583 D.n ℂ, r = fun s =>
    I • ((p s * D.pm D.y₀ + (1 - p s) * (1 - D.pm D.y₀))⁻¹ *ᵥ p s *ᵥ aux_sym_135 D.y₀) := ⟨_, rfl⟩
  refine ⟨fun t => φ (D.pm D.y₀ *ᵥ r t), fun t m x => ?_⟩
  obtain ⟨aux_sym_5336, -, aux_sym_5555, aux_sym_3657⟩ := ((ch D).1 _ aux_sym_3129).2 _ x
  obtain ⟨e0, e1⟩ := det_complex_ne_zero_lem_2 m
  rw [show aux_sym_135 (b₀ + t • b₁) = aux_sym_135 b₀ + (t : ℂ) • aux_sym_135 b₁ from funext fun i => by simp [aux_sym_135]] at e0 e1
  generalize Lie.AuxNs3026 D.L y (b₀ + t • b₁) = z at *
  have e2 : p t = D.pm z := by simp only [hp, hc, e1, AuxStruct54.pm, AuxStruct54.aux_sym_905]
  have aux_sym_7858 : D.pm D.y₀ *ᵥ r t = D.co D.y₀ z := by rw [← aux_sym_5336, hr, AuxStruct54.co, ← e2]
  have a := complex_analytic_of_det_lem_3 _ (aux_sym_135 D.y₀) _ _ _ hc hp e0 (by rwa [e2])
  rw [← hr] at a
  replace a : AnalyticAt ℂ (fun s => D.pm D.y₀ *ᵥ r s) t :=
    ((D.pm D.y₀).mulVecLin.toContinuousLinearMap.analyticAt _).comp a
  rw [← aux_sym_7858] at aux_sym_3657
  exact ⟨analytic_of_complex_deriv_lem f1 a ((tendsto_nhdsWithin_iff.2 ⟨a.continuousAt.tendsto, .of_forall fun s => by
    rw [Set.mem_setOf, mulVec_mulVec, (aux_eq_lem_16336 aux_sym_3129).1]⟩).eventually_mem (aux_sym_3657 _ self_mem_nhdsWithin)), by rw [f2 _ x, ← aux_sym_7858]⟩

theorem aux_lem_15211 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) : F.aux_sym_3740 := by
  intro D U y h
  obtain ⟨aux_sym_5336, aux_sym_3657, -, -, -, -, aux_sym_5555⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h.1)
  obtain ⟨c1, c2, aux_sym_10146⟩ := co D y h.1
  replace aux_sym_5555 := fun b a => (aux_sym_5555 b a).2.2 _ (aux_lem_13239 h.2.1) (aux_sym_10238 h.2.2)
  have d : ∀ N v, D.AuxNs244 U N v → D.AuxNs313 U N := fun N v p => ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  refine ⟨(aux_exists_lem_403 h).imp fun N p => p.elim (d N), fun N => ⟨fun p => ?_, fun p => p.elim (d N)⟩,
    (eq_zero_of_submodule_lem_9 _ (aux_eq_zero_lem_1310 h) y).imp fun a p => ⟨p.1, aux_iff_lem_1689.2 fun x m => aux_eq_zero_lem_1310 h _ ?_ fun z c => ?_⟩, aux_lem_3184 h, aux_lem_32166 h.1,
    fun x a => ?_, finrank_complex_eq_lem_5 h, fun f f' a a' e => by_contra fun k => ?_, fun N v p x => complex_iff_lem_2 aux_sym_1524 h p⟩
  · choose v aux_sym_6589 using fun i => p.2 (Pi.single i 1)
    exact ⟨_, aux_lem_31429 p.1 v (by simpa only [aux_eq_lem_6205] using aux_sym_6589)⟩
  · rw [mulVec_sub, aux_eq_lem_10312]
    exact sub_mem (neg_mem (aux_sym_10238 h.2.2 x m)) (aux_lem_13239 h.2.1 x m a p.1)
  · exact (aux_eq_lem_8861 _ _ _).trans (neg_eq_zero.2 (p.2 _ (aux_lem_13239 h.2.1 x m z c)))
  · obtain ⟨b, aux_sym_8407, rfl⟩ := aux_sym_5336.surjOn (c1.ge a)
    rw [(aux_sym_10146 b aux_sym_8407).1]
    exact ⟨fun m => ⟨(aux_iff_lem_661 h).2 ((aux_sym_5555 b aux_sym_8407).1 m.2), _, aux_eq_lem_2934 h.1 (c2.le aux_sym_8407.1)⟩, fun m => ⟨a, (aux_sym_5555 b aux_sym_8407).2 ((aux_iff_lem_661 h).1 m.1)⟩⟩
  push Not at k
  obtain ⟨⟨x, x1, aux_sym_9368⟩, z, aux_sym_7014, aux_sym_619⟩ := k
  obtain ⟨u, u1, rfl⟩ := aux_sym_5336.surjOn (c1.ge x1.1)
  obtain ⟨v, v1, rfl⟩ := aux_sym_5336.surjOn (c1.ge aux_sym_7014.1)
  obtain ⟨g, g1⟩ := complex_analytic_eq_lem_19 (y := y) (b₀ := u) (b₁ := v - u) ch a
  obtain ⟨g', g2⟩ := complex_analytic_eq_lem_19 (y := y) (b₀ := u) (b₁ := v - u) ch a'
  have m := fun t (i : t ∈ Set.Icc (0 : ℝ) 1) => aux_sym_3657.add_smul_sub_mem u1 v1 i
  replace g1 := fun t i => g1 t (m t i) (c1.le (aux_sym_5336.mapsTo (m t i)))
  replace g2 := fun t i => g2 t (m t i) (c1.le (aux_sym_5336.mapsTo (m t i)))
  refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun t i => (g1 t i).1) (fun t i => (g2 t i).1) (fun t i => ?_)
    isPreconnected_Icc).elim (fun k => aux_sym_9368 ?_) fun k => aux_sym_619 ?_
  · rw [(g1 t i).2, (g2 t i).2]
    exact e _ ⟨c1.le (aux_sym_5336.mapsTo (m t i)), (aux_sym_5555 _ (m t i)).2 (add_mem ((aux_sym_5555 u u1).1 x1.2)
      ((aux_sym_4713 U).smul_mem t (sub_mem ((aux_sym_5555 v v1).1 aux_sym_7014.2) ((aux_sym_5555 u u1).1 x1.2))))⟩
  · simpa using (g1 0 (by simp)).2.symm.trans (k 0 (by simp))
  · simpa using (g2 1 (by simp)).2.symm.trans (k 1 (by simp))

end aux_sym_6671.L
