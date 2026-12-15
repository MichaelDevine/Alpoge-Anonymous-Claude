import Proofs.MatrixLinear.TMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem count_2 {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
    (h : ∀ d p q, Φ d p → Φ d q → p = q) : ∃ S : Finset α, S.card ≤ (2 * P + 1) ^ Fintype.card ι ∧
      ∀ d p, (∀ i, |(d i : ℝ)| ≤ P) → Φ d p → p ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-P : ℤ) P).image fun d => Classical.epsilon (Φ d),
    Finset.card_image_le.trans (le_of_eq ?_), fun d p h1 h2 => Finset.mem_image.2 ⟨d,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 i)),
      h d _ _ (Classical.epsilon_spec ⟨p, h2⟩) h2⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem cen (h1 : coefficientNorm) (h3 : ArtinGaloisNs1838) (h4 : ConvexMeasureNs386) (d1 : IsArtinGaloisMemPred32) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.ArtinGaloisNs2428) (artin_galois_eq_lem_4184 : MatrixLinearNs628) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → CombinatoricsGraphNs10 c τ → ArtinGaloisNs1668 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), ArtinGaloisNs1668 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, PolynomialRingsNs660 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ matrixLinearDef_666 𝔷) ∧ SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := artin_galois_eq_lem_4184 g c hc
  obtain ⟨b, Z⟩ := matrix_linear_ne_zero_lem_38 (artinGaloisDef_1040 g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, witt_subspace_eq_lem_2272, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_mem_lem_616⟩ := witt_subspace_eq_lem_2272 (matrix_linear_le_lem_32 𝔫)
  have n' : ArtinGaloisNs1668 (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (submodule_eq_lem_226 h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (matrix_linear_iff_lem_1258 hA.1), (matrix_linear_mem_lem_616 _).2 fun B hB => by
      have k := (matrix_linear_mem_lem_616 _).1 (matrix_linear_iff_lem_1258 hA.2)
      linear_combination (norm := noncomm_ring) artinGaloisDef_132 τ * k B hB - k B hB * artinGaloisDef_132 τ -
        matrix_linear_eq_lem_8956 k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * combinatoricsGraphDef_32 _ + combinatoricsGraphDef_32 _ * A = 0
      rw [← zero_sub, matrix_linear_eq_lem_9496, abs_lt_lem_476, show combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PolynomialRingsNs660]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (matrix_linear_mem_lem_1776 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have core_arithmetic_le_lem_5742 : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((matrix_linear_mem_lem_1776 B).1 hB.2 A hA).symm, fun Y core_arithmetic_le_lem_1694 y2 => (submodule_eq_lem_226 h4 _ _).ge
    ⟨(s2 Y).2 core_arithmetic_le_lem_1694, (matrix_linear_mem_lem_616 Y).2 y2⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans (up core_arithmetic_le_lem_5742 (by positivity) (up core_arithmetic_le_lem_5742 (by positivity)
      (up core_arithmetic_le_lem_5742 (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem tensor_liouville_le_lem_108 (h3 : ArtinGaloisNs1838) (h5 : MatrixLinearNs992) {𝔩 h_step_hyp_27536 : Lie g} {τ τ' N v} (h : ArtinGaloisNs1668 𝔩 τ) (h' : ArtinGaloisNs1668 h_step_hyp_27536 τ')
    (p : MatrixLinearNs80 𝔩 N v) (p' : MatrixLinearNs80 h_step_hyp_27536 N v) : 𝔩 ≤ h_step_hyp_27536 := fun A hA => (((h3 g).2.2 h_step_hyp_27536).2.1 A).1
  (((matrixLinearDef_666 h_step_hyp_27536).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (matrix_linear_iff_lem_1258 hA) ▸ ((h5 g h_step_hyp_27536 τ' h').2.2.2.2.2 N v p').1 _))

theorem matrix_linear_mem_lem_2134 {γ : IsMultiplicativeSpectrumPoint g} {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) {Y} (hY : Y ∈ matrixLinearDef_666 𝔩) :
    matrixMatrixDef_80 γ.1 * Y * matrixMatrixDef_80 γ⁻¹.1 ∈ matrixLinearDef_666 h_step_hyp_27536 :=
  submodule_iff_lem_198 (P := (matrixLinearDef_666 h_step_hyp_27536).comap (LinearMap.mulRight ℝ (matrixMatrixDef_80 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 γ.1)))
    (fun A hA => by
      have := matrix_linear_iff_lem_1258 ((h A).1 hA)
      rwa [← matrix_mem_lem_264, matrix_eq_lem_766, matrix_eq_lem_766, core_arithmetic_eq_lem_9436, core_arithmetic_eq_lem_9436] at this) hY

theorem matrix_linear_prop_lem_784 (h2 : ArtinGaloisNs94) {γ : IsMultiplicativeSpectrumPoint g} {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) {t τ} (hτ : τ ∈ absDef_314 g)
    (p : MatrixLinearNs946 𝔩 t τ) : MatrixLinearNs946 h_step_hyp_27536 (γ.1 * t * γ⁻¹.1) (arithmeticAction γ.1 τ) := by
  have core_arithmetic_le_lem_4728 : combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = 1 := by rw [← matrix_eq_lem_772, core_arithmetic_eq_lem_44, matrix_eq_lem_1702]
  have core_arithmetic_le_lem_2850 := mul_eq_one_comm.1 core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_3670 := matrix_mem_lem_2 γ
  simp only [CoreArithmeticNs3204, ← matrix_mem_lem_264] at h
  rw [MatrixLinearNs946, matrix_eq_lem_772, matrix_eq_lem_772, matrix_linear_eq_lem_13876 h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1 := ⟨combinatoricsGraphDef_32 γ⁻¹.1 * A' * combinatoricsGraphDef_32 γ.1, by
    rw [mul_assoc, mul_assoc, core_arithmetic_le_lem_2850, mul_one, ← mul_assoc, core_arithmetic_le_lem_2850, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, core_arithmetic_le_lem_4728, one_mul, show ∀ x, x * combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = x from fun x => by
      rw [mul_assoc, core_arithmetic_le_lem_4728, mul_one]] using congrArg (fun x => combinatoricsGraphDef_32 γ⁻¹.1 * x * combinatoricsGraphDef_32 γ.1) e)
  rw [matrix_eq_lem_766, matrix_eq_lem_766, core_arithmetic_eq_lem_9436, core_arithmetic_eq_lem_9436]
  linear_combination (norm := noncomm_ring) matrixMatrixDef_80 γ.1 * (this + artinGaloisDef_132 τ * core_arithmetic_le_lem_3670 * toR A - toR A * core_arithmetic_le_lem_3670 * artinGaloisDef_132 τ) *
    matrixMatrixDef_80 γ⁻¹.1

theorem IsTensorLiouvilleLtPred (h1 : coefficientNorm) (h5 : MatrixLinearNs992) (h_step_hyp_48100 : PolynomialRingsNs1912) {𝔫 𝔷 : Lie g} {τ D v} (h : CoreArithmeticNs236 𝔫 τ) (hz : ArtinGaloisNs1668 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, PolynomialRingsNs660 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ matrixLinearDef_666 𝔷) (p : MatrixLinearNs80 𝔷 D v) :
    (D : ℝ) • artinGaloisDef_132 τ - matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) (artinGaloisDef_132 τ) ∈ matrixLinearDef_666 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ : (∀ Y, matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Y ∈ matrixLinearDef_666 𝔷) ∧ (∀ Y ∈ matrixLinearDef_666 𝔷, matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Y * Z).trace = (Y * matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Z).trace) ∧ _ := q D v p
  have m := hm (artinGaloisDef_132 τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := matrix_linear_eq_lem_11096 h.1.2.1 a1
    rw [PolynomialRingsNs660, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (matrix_linear_iff_lem_1258 hB)).1
  have k : ∀ Z ∈ matrixLinearDef_666 𝔷, (A * Z).trace = 0 := fun Z IsConvexMeasureExistsPred82 => matrix_linear_eq_zero_lem_1620 (fun B hB => by
    rw [trace_mul_comm]
    refine matrix_linear_eq_zero_lem_1620 (fun C hC => ?_) a1
    rw [← matrix_eq_lem_766, matrix_linear_mem_lem_1104, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((h_step_hyp_48100 g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← matrix_linear_eq_lem_5754, hc a ha B hB, sub_self, zero_mul, trace_zero]) IsConvexMeasureExistsPred82
  have := q0 _ (sub_mem (witt_subspace_eq_lem_336 (artinGaloisDef_132 τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z IsConvexMeasureExistsPred82 => by
    rw [sub_mul, trace_sub, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_182 Z IsConvexMeasureExistsPred82, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z IsConvexMeasureExistsPred82, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem matrix_linear_le_lem_2088 (h1 : coefficientNorm) (h2 : ArtinGaloisNs94) (h3 : ArtinGaloisNs1838) (h4 : ConvexMeasureNs386) (h5 : MatrixLinearNs992) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_48100 : PolynomialRingsNs1912) (h12 : PolynomialRingsNs2336)
    (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (witt_subspace_le_lem_560 : MatrixLinearNs1934) (artin_galois_le_lem_820 : IsAbsExistsPred70) (d1 : IsArtinGaloisMemPred32) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.ArtinGaloisNs2428) (artin_galois_eq_lem_4184 : MatrixLinearNs628) (ta : IsArtinGaloisExistsPred314) (tb : IsArtinGaloisExistsPred344) : PolynomialRingsNs1402 :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := cen (g := g) h1 h3 h4 d1 matrix_linear_ne_zero_lem_38 artin_galois_eq_lem_4184 hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨ArtinGaloisNs674, H2⟩ := artin_galois_le_lem_820 g c hc
  obtain ⟨c', hc', w⟩ := witt_subspace_eq_lem_3180 g c hc
  obtain ⟨MatrixLinearNs1582, MatrixLinearNs1458⟩ := witt_subspace_le_lem_560 (artinGaloisDef_1040 g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 ArtinGaloisNs674) (max MatrixLinearNs1582 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × artinGaloisDef_1040 g × artinGaloisDef_1040 g ⊕ (artinGaloisDef_1040 g × artinGaloisDef_1040 g) × artinGaloisDef_1040 g × artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g × artinGaloisDef_1040 g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, CoreArithmeticNs2740⟩ := count_2 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : ArtinGaloisNs1088 g) =>
    ∃ 𝔩, ArtinGaloisNs1668 𝔩 p ∧ MatrixLinearNs80 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      MatrixLinearNs946 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • artinGaloisDef_132 p - matrix_linear_exists_lem_20 (matrixMatrixDef_80 (of fun i j => d (some (.inl (i, j))))) (artinGaloisDef_132 τ) ∈ matrixLinearDef_666 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ ⟨h_step_hyp_27536, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -, polynomial_rings_eq_lem_2634⟩
    obtain rfl := le_antisymm (tensor_liouville_le_lem_108 h3 h5 p1 witt_subspace_eq_lem_336 p2 core_arithmetic_exists_lem_182) (tensor_liouville_le_lem_108 h3 h5 witt_subspace_eq_lem_336 p1 core_arithmetic_exists_lem_182 p2)
    refine tb g 𝔩 _ q p witt_subspace_eq_lem_336 ⟨p1.1, ((matrixLinearDef_666 𝔩).smul_mem_iff matrix_linear_le_lem_512).1 ?_⟩ matrix_linear_ne_zero_lem_334 core_arithmetic_ne_zero_lem_70
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem core_arithmetic_iff_lem_736 polynomial_rings_eq_lem_2634)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have MatrixLinearNs766 : (0 : ℝ) ≤ X := X.cast_nonneg
  have IsPolynomialRingsExistsPred146 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, matrix_linear_mem_lem_1776, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942, h_norm_hyp_106⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, coreArithmeticDef_584⟩ := ((h5 g 𝔷 τ matrix_linear_mem_lem_1776).2.2.2.1 D).1 h_step_hyp_15942
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, val_lt_lem_128⟩ := a1 𝔫
  obtain ⟨-, a3, polynomial_rings_le_lem_1128⟩ := a2 _ _ val_lt_lem_128
  have n' := (polynomial_rings_le_lem_1128 τ' hw.1).1 ((h_eq_hyp_32 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := matrix_linear_prop_lem_784 h2 val_lt_lem_128 hw.1 p
  refine CoreArithmeticNs2740 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, polynomial_rings_eq_lem_4406⟩, p', by simpa using h_step_hyp_15942.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := h_norm_hyp_106.trans (pow_le_pow_right₀ x1 a.le_succ)
    have matrix_linear_eq_lem_9940 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans matrix_linear_eq_lem_9940)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 hw r' coreArithmeticDef_584 j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← matrix_linear_eq_lem_474, ← matrix_linear_eq_lem_12602, matrix_linear_eq_lem_8856] at this
    · exact fin (mvpoly_poly_eq_lem_1986 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ MatrixLinearNs766 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := matrix_linear_eq_lem_11096 n'.2.1 (matrix_linear_iff_lem_1258 p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [core_arithmetic_eq_lem_9436] at s s'
      have e : (matrixMatrixDef_80 (γ.1 * t * γ⁻¹.1))ᵀ * matrixMatrixDef_250 (arithmeticAction γ.1 τ') =
          -(matrixMatrixDef_250 (arithmeticAction γ.1 τ') * matrixMatrixDef_80 (γ.1 * t * γ⁻¹.1)) := by
        rw [matrixMatrixDef_250]
        linear_combination (norm := noncomm_ring) -(s * artinGaloisDef_132 (arithmeticAction γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (MatrixLinearNs1458 _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans matrix_linear_eq_lem_9940))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (matrixMatrixDef_250 _), nonsing_inv_mul_cancel_left _ _ u,
          ← matrix_eq_lem_2440, trace_neg, ← core_arithmetic_eq_lem_9436, matrix_linear_mem_lem_1104, matrix_linear_eq_lem_4956, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, core_arithmetic_eq_lem_44, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, core_arithmetic_eq_lem_44, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (matrixMatrixDef_250 _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - matrix_linear_exists_lem_20 (matrixMatrixDef_80 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [matrix_eq_lem_2440, matrix_linear_eq_lem_12602, show matrixMatrixDef_80 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (matrixMatrixDef_80 γ.1)
      (matrixMatrixDef_80 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, matrix_linear_eq_lem_474, transpose_transpose,
      matrix_linear_eq_lem_13876 h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine matrix_linear_mem_lem_2134 val_lt_lem_128 ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (IsTensorLiouvilleLtPred h1 h5 h_step_hyp_48100 h matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 polynomialRingsDef_754 coreArithmeticDef_584)

theorem matrix_linear_exists_lem_1482 (h4 : ConvexMeasureNs386) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_13094 : ArtinGaloisNs2432) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.ArtinGaloisNs2428) (artin_galois_eq_lem_4184 : MatrixLinearNs628) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, CombinatoricsGraphNs10 c τ₁ → ArtinGaloisNs1668 𝔫 τ → 𝔫 ≤ submoduleDef_14 τ → τ₁ ∈ submoduleAbsDef 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X →
      CoreArithmeticNs2664 τ₁ N₁ → ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := artin_galois_eq_lem_4184 g c hc
  obtain ⟨b, Z⟩ := matrix_linear_ne_zero_lem_38 (artinGaloisDef_1040 g)
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  have n1 := ((h_eq_hyp_32 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : ConvexMeasureNs1540 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [PolynomialRingsNs660, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (artinGaloisDef_132 τ₁) (artinGaloisDef_132 τ) ▸ sub_mem
      (submodule_iff_lem_134 (h_step_hyp_27536 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((submodule_eq_lem_226 h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (submodule_iff_lem_134 (h_step_hyp_27536 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have MatrixLinearNs766 : (0 : ℝ) ≤ X := X.cast_nonneg
  have MatrixLinearNs996 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have core_arithmetic_le_lem_5742 : 2 ≤ x := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have tensorLiouvilleDef_130 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have mvpolyPolyDef_182 : ∀ {U : Set (AbelianHeightsNs14 g ℚ)} {y : ℝ} {e a a' : ℕ}, MatrixLinearNs790.ConvexMeasurePermNs U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → MatrixLinearNs790.ConvexMeasurePermNs U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => mvpolyPolyDef_182 (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) MatrixLinearNs766
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := mvpolyPolyDef_182 ((H 𝔨 τ₁ ((h_step_hyp_13094 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') MatrixLinearNs996
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have witt_subspace_eq_lem_2272 := mvpolyPolyDef_182 ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (tensorLiouvilleDef_130 _)
    (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have witt_subspace_eq_lem_3180 := mvpolyPolyDef_182 ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert witt_subspace_eq_lem_2272 using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (tensorLiouvilleDef_130 _) (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H 𝔥 τ ((h_step_hyp_13094 g τ).2.1 𝔥 ad).1).2 _ (tensorLiouvilleDef_130 _)
    ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) witt_subspace_eq_lem_3180).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, mvpoly_poly_eq_lem_1986⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (artinGaloisDef_132 τ₁) (artinGaloisDef_132 τ) ▸ add_mem
      (submodule_iff_lem_134 hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ polynomial_rings_eq_lem_4406.trans (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl κ)

theorem matrix_linear_prop_lem_1706 (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504) (h2 : ArtinGaloisNs94) (h4 : ConvexMeasureNs386) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_13094 : ArtinGaloisNs2432) (h12 : PolynomialRingsNs2336) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.ArtinGaloisNs2428) (artin_galois_eq_lem_10278 : ArtinGaloisNs678)
    (artin_galois_eq_lem_4184 : MatrixLinearNs628) : MatrixLinearNs2380 := fun g => by
  obtain ⟨c, hc, R⟩ := matrix_linear_exists_lem_470 g
  obtain ⟨κ, H⟩ := matrix_linear_exists_lem_1482 (g := g) h4 h_eq_hyp_32 h_step_hyp_13094 matrix_linear_ne_zero_lem_38 artin_galois_eq_lem_4184 hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, val_lt_lem_128⟩ := a1 𝔫
  obtain ⟨-, a3, polynomial_rings_le_lem_1128⟩ := a2 _ _ val_lt_lem_128
  obtain ⟨polynomial_rings_le_lem_1056, -, -, polynomial_rings_exists_lem_148, -⟩ := polynomial_rings_le_lem_1128 τ n.1
  have u : IsUnit (combinatoricsGraphDef_32 γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := H 𝔩 _ _ X N₁ r (polynomial_rings_le_lem_1056 n) (fun A hA => by
    have e : combinatoricsGraphDef_32 γ.1 * ((combinatoricsGraphDef_32 γ.1)⁻¹ * (A * combinatoricsGraphDef_32 γ.1)) * (combinatoricsGraphDef_32 γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((val_lt_lem_128 _).2 (e.symm ▸ hA)))) (polynomial_rings_exists_lem_148.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((artin_galois_eq_lem_10278 g γ τ₁).1 N₁ x)
  have := (artin_galois_eq_lem_10278 g γ⁻¹ _).1 N mvpoly_poly_eq_lem_1986
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← matrix_eq_lem_772, core_arithmetic_eq_lem_44, matrix_eq_lem_1702,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, polynomial_rings_eq_lem_4406⟩

end MatrixLinearNs2372.MatrixLinearNs1854.T
