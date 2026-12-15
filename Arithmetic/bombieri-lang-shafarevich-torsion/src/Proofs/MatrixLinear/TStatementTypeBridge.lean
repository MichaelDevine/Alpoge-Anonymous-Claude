import Proofs.MatrixLinear.TCount2

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem statement_type_bridge (h1 : coefficientNorm) (h5 : MatrixLinearNs992) (h_eq_hyp_32 : MatrixLinearNs2856) {𝔩 𝔫 : Lie g} {τ} (h : 𝔩 ≤ 𝔫) (n : ArtinGaloisNs1668 𝔩 τ) (n' : ArtinGaloisNs1668 𝔫 τ)
    (hw : submoduleAbsDef 𝔩 τ = submoduleAbsDef 𝔫 τ) {A} (hA : A ∈ 𝔫) : ∃ B ∈ 𝔩, artinGaloisDef_132 τ * toR (A - B) = toR (A - B) * artinGaloisDef_132 τ := by
  obtain ⟨-, q0, ⟨N, hN, d⟩, -⟩ := h5 g 𝔩 τ n
  obtain ⟨m, A', hm, e⟩ := tensorLiouvilleDef_6 A
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := d A'
  have s := mul_ne_zero (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hN.ne') hm
  have polynomial_rings_eq_lem_3516 : ((N : ℚ) * m)⁻¹ • combinatoricsGraphDef_32 B ∈ 𝔩 := 𝔩.toSubmodule.smul_mem _ mvpoly_poly_eq_lem_1986
  have mvpolyPolyDef_950 := ((h1 g).1 τ n.1).1
  refine ⟨_, polynomial_rings_eq_lem_3516, (sub_eq_zero.1 (q0 _ (sub_mem_comm_iff.1 (((h_eq_hyp_32 g 𝔫 τ n').2.2.2.1 𝔩 n).1.1 hw.ge
    ⟨matrix_linear_mem_lem_1070 n' (matrix_linear_iff_lem_1258 (sub_mem hA (h polynomial_rings_eq_lem_3516))), ?_⟩)) fun Z IsConvexMeasureExistsPred82 => ?_)).symm⟩
  · generalize toR _ = C
    change artinGaloisDef_132 τ * (artinGaloisDef_132 τ * C - C * artinGaloisDef_132 τ) + (artinGaloisDef_132 τ * C - C * artinGaloisDef_132 τ) * artinGaloisDef_132 τ = 0
    linear_combination (norm := noncomm_ring) mvpolyPolyDef_950 * C - C * mvpolyPolyDef_950
  · rw [matrix_linear_eq_lem_5754]
    refine matrix_linear_eq_zero_lem_1620 (fun Y hY => ?_) (matrix_linear_mem_lem_1070 n IsConvexMeasureExistsPred82)
    rw [← matrix_eq_lem_766, matrix_linear_mem_lem_1104, Rat.cast_eq_zero, ← smul_eq_zero_iff_right s, ← trace_smul,
      ← smul_mul_assoc, smul_sub, smul_inv_smul₀ s, mul_smul, ← e, polynomial_rings_eq_lem_4406 Y hY]

theorem matrix_linear_eq_lem_1962 (h4 : ConvexMeasureNs386) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {C A} (hC : artinGaloisDef_132 τ * toR C = toR C * artinGaloisDef_132 τ)
    (hA : A ∈ submoduleDef_14 τ) : A * C = C * A := by
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (h4 g).2.2.2.1 {C}
  exact (matrix_linear_mem_lem_1776 A).1 (((h4 g).2.2.2.2 τ h).2 𝔷 ((matrix_linear_ne_zero_lem_38 _).2 fun B hB => hB ▸ hC) hA) C rfl

theorem matrix_linear_eq_lem_266 (h1 : coefficientNorm) (h_step_hyp_16030 : ArtinGaloisNs1838) (h4 : ConvexMeasureNs386) (h5 : MatrixLinearNs992) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_48100 : PolynomialRingsNs1912) (h_step_hyp_13094 : ArtinGaloisNs2432) : CombinatoricsGraphNs1000 :=
    fun g τ hτ => by
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (h4 g).2.2.2.2 τ hτ
  have n := ((h_step_hyp_13094 g τ).2.1 _ m1).1
  have mvpolyPolyDef_950 := ((h1 g).1 τ hτ).1
  refine ⟨(h5 g _ τ n).2.2.1.imp fun N d => ⟨_, ⟨m1, fun A a B b => (submoduleDef_14 τ).lie_mem a b⟩, d⟩,
    fun 𝔥 ⟨a1, a2⟩ => ?_, ((h_step_hyp_48100 g _ τ).1 n).imp fun 𝔩 h => ⟨h.2.1, h.1, h.2.2.1⟩,
    fun 𝔩 h A => statement_type_bridge h1 h5 h_eq_hyp_32 h.2.1 h.1.1 n h.2.2, fun 𝔫 p hm n' => ?_⟩
  · rw [sd, finrankDef_12, finrankDef_12, show matrixLinearDef_666 𝔥 ⊓ norm_sum_le_lem τ = matrixLinearDef_666 (submoduleDef_14 τ) ⊓ norm_sum_le_lem τ from le_antisymm (fun Y hY => ⟨?_, hY.2⟩)
      (inf_le_inf_right _ (submodule_iff_lem_134 (log_sum_prod_exists_lem 𝔥 a1.2.2)))]
    have k : artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 (submoduleDef_14 τ) := submodule_iff_lem_198 (P := (matrixLinearDef_666 (submoduleDef_14 τ)).comap (LinearMap.mulRight ℝ Y -
      LinearMap.mulLeft ℝ Y)) (fun A hA => submodule_iff_lem_198 (P := (matrixLinearDef_666 (submoduleDef_14 τ)).comap (LinearMap.mulLeft ℝ (toR A) -
        LinearMap.mulRight ℝ (toR A))) (fun B hB => by
          have := matrix_linear_iff_lem_1258 (a2 A hA B hB)
          rwa [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766] at this) hY.1) a1.2.2
    have ha : artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 := hY.2
    have := matrix_linear_mem_lem_1070 n k
    rw [show artinGaloisDef_132 τ * (artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ) - (artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ) * artinGaloisDef_132 τ = -(4 • Y) by
      linear_combination (norm := noncomm_ring) 3 • (mvpolyPolyDef_950 * Y) + Y * mvpolyPolyDef_950 - 2 • (artinGaloisDef_132 τ * ha), neg_mem_iff,
      ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact ((matrixLinearDef_666 _).smul_mem_iff (by simp)).1 this
  · obtain ⟨𝔩, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := (h_step_hyp_48100 g 𝔫 τ).1 n'
    refine le_antisymm l1 (fun A hA => (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ (p hA)) ▸ sqrtNormIntegralDef
    rintro _ ⟨A, hA, A', hA', rfl⟩
    obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := statement_type_bridge h1 h5 h_eq_hyp_32 l1 sqrtNormIntegralDef.1 n' core_arithmetic_le_lem_1308 hA'
    rw [show A * A' - A' * A = A * B - B * A by
      linear_combination (norm := noncomm_ring) matrix_linear_eq_lem_1962 h4 hτ polynomial_rings_eq_lem_4406 (hm hA)]
    exact (𝔩.mem_normalizer_iff A).1 (core_arithmetic_le_lem_2090 hA) B mvpoly_poly_eq_lem_1986

theorem matrix_linear_eq_lem_11610 (h4 : ConvexMeasureNs386) (h_step_hyp_13094 : ArtinGaloisNs2432) (d1 : IsArtinGaloisMemPred32) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.ArtinGaloisNs2428) (artin_galois_eq_lem_4184 : MatrixLinearNs628) (matrix_linear_eq_lem_266 : CombinatoricsGraphNs1000) : MatrixLinearNs2260 := fun g c hc => by
  obtain ⟨κ, H⟩ := artin_galois_eq_lem_4184 g c hc
  obtain ⟨b, Z⟩ := matrix_linear_ne_zero_lem_38 (artinGaloisDef_1040 g)
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, fun 𝔩 τ N X r h d hX matrix_linear_le_lem_2338 => ?_⟩
  obtain ⟨𝔢, e1, -⟩ := witt_subspace_eq_lem_2272 (matrix_linear_le_lem_32 (submoduleDef_14 τ))
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, -⟩ := witt_subspace_eq_lem_2272 (matrix_linear_le_lem_32 𝔢)
  obtain ⟨m1, -⟩ := witt_subspace_eq_lem_3180 τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ artinGaloisDef_132 τ * toR A = toR A * artinGaloisDef_132 τ := fun A => (e1 A).trans
    ⟨fun h => (matrix_linear_eq_lem_8956 (fun B hB => by rw [← matrix_eq_lem_766, h B hB, matrix_eq_lem_766]) m1.2.2).symm,
      fun h B hB => (matrix_linear_eq_lem_1962 h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (matrix_linear_mem_lem_1776 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : ConvexMeasureNs1540 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), submodule_iff_lem_134 (h_step_hyp_27536 := 𝔥) (fun A hA => by
      obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (matrix_linear_eq_lem_266 g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 mvpoly_poly_eq_lem_1986)
      exact Submodule.mem_sup.2 ⟨B, mvpoly_poly_eq_lem_1986, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 polynomial_rings_eq_lem_4406, (matrix_linear_mem_lem_1776 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have MatrixLinearNs766 := N.cast_nonneg.trans hX
  have core_arithmetic_le_lem_5742 : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have tensorLiouvilleDef_130 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have mvpolyPolyDef_182 : ∀ {U : Set (AbelianHeightsNs14 g ℚ)} {y : ℝ} {a a' : ℕ}, MatrixLinearNs790.ConvexMeasurePermNs U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → MatrixLinearNs790.ConvexMeasurePermNs U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace matrix_linear_le_lem_2338 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔢) X := by
    convert matrix_linear_le_lem_2338 using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -artinGaloisDef_132 τ * toR A = toR A * -artinGaloisDef_132 τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔷) ((X + 2) ^ b) := by
    convert ((Z X MatrixLinearNs766).2.2 𝔢.toSubmodule ⊥ matrix_linear_le_lem_2338 fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (matrix_linear_mem_lem_1776 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔰) ((X + 2) ^ b) := by
    convert (Z X MatrixLinearNs766).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * combinatoricsGraphDef_32 _ + combinatoricsGraphDef_32 _ * A = 0
    rw [← zero_sub, matrix_linear_eq_lem_9496, abs_lt_lem_476, show combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PolynomialRingsNs660]
  have matrix_linear_le_lem_2088 := mvpolyPolyDef_182 ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (mvpolyPolyDef_182 (a := 1) matrix_linear_le_lem_2338 MatrixLinearNs766 (by linarith)
    (Nat.le_add_left 1 b)) (mvpolyPolyDef_182 t1 (tensorLiouvilleDef_130 _) le_rfl b.le_succ)).2.1 (by positivity) (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl b)
    (Nat.le_add_right _ b)
  have matrix_linear_lt_lem_352 := mvpolyPolyDef_182 ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (mvpolyPolyDef_182 t2 (tensorLiouvilleDef_130 _) le_rfl
    (Nat.le_add_left b _)) matrix_linear_le_lem_2088).2.1 (by positivity) (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H 𝔥 τ ((h_step_hyp_13094 g τ).2.1 𝔥 ad).1).2 _ (tensorLiouvilleDef_130 _) ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (mvpolyPolyDef_182 ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) matrix_linear_lt_lem_352).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, mvpoly_poly_eq_lem_1986⟩, polynomial_rings_eq_lem_4406.trans (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl κ)⟩

theorem shift (d1 : IsArtinGaloisMemPred32) {M : ℕ} (hM : 0 < M) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (a : artinGaloisDef_1040 g → ℤ) :
    ∃ (c : MatrixLinearNs1568 g M) (ζ : ℂ), ζ ^ (8 * M ^ 2) = 1 ∧ (mvpolyPolyDef_720 τ fun i => (a i : ℚ) / M) = ζ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c := by
  obtain ⟨t1, t2⟩ := (d1 g).2 τ h
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have MatrixLinearNs328 : (0 : ℤ) < M := Int.natCast_pos.2 hM
  obtain ⟨c, m, hc⟩ : ∃ (c : MatrixLinearNs1568 g M) (m : artinGaloisDef_1040 g → ℤ), ∀ i, ((c i : ℕ) : ℤ) = a i + M * m i :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ MatrixLinearNs328.ne')).2 (Int.emod_lt_of_pos _ MatrixLinearNs328)⟩,
      fun i => -(a i / M), fun i => by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ MatrixLinearNs328.ne'), Int.emod_def]; ring⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, MatrixLinearNs790.artinGaloisDef_26 (-J (Fin g) ℤ) (MatrixLinearNs790.artinGaloisDef_98 m) (fun i => ((a i : ℚ) / M : ℚ)) = z / M :=
    ⟨m ⬝ᵥ (-J (Fin g) ℤ) *ᵥ a, by
      simp only [MatrixLinearNs790.artinGaloisDef_26, MatrixLinearNs790.artinGaloisDef_98, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
        mul_div_assoc, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]⟩
  have e1 : MatrixLinearNs790.complexAnalyticDef_42 (z / M / 2) ^ (8 * M ^ 2) = 1 := by
    rw [MatrixLinearNs790.complexAnalyticDef_42, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (4 * M * z)]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    congr 1
    push_cast
    field_simp
    ring
  have e2 : MatrixLinearNs790.SchemesCurvesNs116 (-J (Fin g) ℤ) (MatrixLinearNs790.artinGaloisDef_98 m) (IsArtinGaloisLePred46 τ) (fun i => ((a i : ℚ) / M : ℚ)) =
      MatrixLinearNs790.complexAnalyticDef_42 (z / M / 2) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c := by
    rw [MatrixLinearNs790.SchemesCurvesNs116, hz, matrix_linear_eq_zero_of_mvpoly_poly_lem_124, ← t2]
    congr 2
    ext i
    have : ((c i : ℕ) : ℝ) = a i + M * m i := by exact_mod_cast hc i
    simp [MatrixLinearNs790.artinGaloisDef_98, this, add_div, M0]
  rw [← t2]
  obtain p | p := t1.convex_measure_exists_lem_240 m <;> rw [p] at e2
  · exact ⟨c, _, e1, e2⟩
  · exact ⟨c, -_, (Even.neg_pow ⟨4 * M ^ 2, by ring⟩ _).trans e1, by rw [neg_mul, ← e2, Pi.neg_apply, neg_neg]⟩

theorem matrix_linear_lt_lem_352 (h2 : ArtinGaloisNs94) (d1 : IsArtinGaloisMemPred32) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) : PolynomialRingsNs736 := fun g M c 𝒯 b hM => by
  classical
  have SchemesCurvesNs582 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (MatrixLinearNs1568 g M → MatrixLinearNs1568 g M)) ×ˢ
    Fintype.piFinset fun _ : MatrixLinearNs1568 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := f1 k (MatrixLinearNs1568 g M × MatrixLinearNs1568 g M) (fun p => artin_galois_eq_lem_56 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_ne_zero_hyp_520, v⟩ := m.val
      obtain ⟨π, ζ, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := matrix_linear_ne_zero_lem_38 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff SchemesCurvesNs582.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 core_arithmetic_le_lem_5742 using fun c : MatrixLinearNs1568 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ / s * (ξ c / ζ (f c) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using matrix_linear_mem_lem_1776 (f c)
        rw [core_arithmetic_le_lem_5742] at this
        rw [s2, show σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticAction γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset SchemesCurvesNs582 _).2 (by rw [div_pow, x1, matrix_linear_mem_lem_1776, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [artin_galois_eq_lem_56, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_ne_zero_hyp_520 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => polynomial_rings_le_lem_1128 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end MatrixLinearNs2372.MatrixLinearNs1854.T
