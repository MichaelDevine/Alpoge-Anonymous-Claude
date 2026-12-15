import Mathlib
import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2

set_option autoImplicit false

namespace OptimalSubvarieties.CombinatoricsGraphNs258

variable {κ : Type}

private theorem convex_measure_eq_lem_1828 (x : κ → ℂ) : MatrixLinearNs2372.ConvexMeasureNs1122 x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem artin_galois_eq_lem_9188 {a b y z : κ → ℂ} (hy : MatrixLinearNs2372.ConvexMeasureNs1122 a y) (hz : MatrixLinearNs2372.ConvexMeasureNs1122 b z)
    (hyz : MatrixLinearNs2372.ConvexMeasureNs1122 y z) : MatrixLinearNs2372.ConvexMeasureNs1122 a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem artin_galois_eq_lem_7224 {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : MatrixLinearNs2372.F.PolynomialRingsDegreesNs E d x)
    (hp : MatrixLinearNs2372.ConvexMeasureNs1122 x y) : MatrixLinearNs2372.F.PolynomialRingsDegreesNs E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem witt_subspace_mem_lem_538 {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : MatrixLinearNs2372.F.PolynomialRingsDegreesNs E d x)
    (h_le_hyp_12744 : d ≤ D) : MatrixLinearNs2372.F.PolynomialRingsDegreesNs E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans h_le_hyp_12744, hx⟩

private theorem combinatorics_graph_le_lem_2940 (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
    (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ (1 / (2 * (k : ℝ) + 2)) → d ≤ D := by
  refine ⟨⌈max C 1 ^ (2 * k + 2) * (c + 1)⌉₊, fun d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | core_arithmetic_exists_lem_828
  · exact Nat.zero_le _
  set T : ℝ := ((c * d ^ k + 1 : ℕ) : ℝ) with h_step_hyp_60652
  set y : ℝ := T ^ (1 / (2 * (k : ℝ) + 2)) with h_step_hyp_12596
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hT _
  have hyT : y ^ (2 * k + 2) = T := by
    rw [h_step_hyp_12596, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have : 1 / (2 * (k : ℝ) + 2) * ((2 * k + 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_exists_lem_828
  have hM : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (d : ℝ) ≤ max C 1 * y := hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
  have h2 : (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := by
    rw [← hyT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ core_arithmetic_eq_lem_3242
  have h_le_hyp_6890 : T ≤ ((c : ℝ) + 1) * (d : ℝ) ^ k := by
    rw [h_step_hyp_60652]
    push_cast
    nlinarith
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤
      (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h_le_hyp_6890 (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ core_arithmetic_eq_lem_3242 (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem combinatorics_graph_subset_lem_10 {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : MatrixLinearNs2372.F.Closed2 X (MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred32 θ K) V) : MatrixLinearNs2372.F.Closed2 X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

theorem combinatorics_graph_eq_lem_5828 : MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.F.MatrixLinearNs1854 → OptimalSubvarieties.AbsStruct22 := by
  classical
  intro h_step_hyp_326 h_eq_hyp_1636 A κ _ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS hO E hE hζ V hV c k
  obtain ⟨h_step_hyp_45646, h_le_hyp_10942⟩ := combinatorics_graph_subset_lem_10 hV
  obtain ⟨C, hC⟩ := hO V h_step_hyp_45646 (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := combinatorics_graph_le_lem_2940 C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl, hcx⟩
  have hpX := h_le_hyp_10942 hpV
  obtain ⟨d, σ, h_val_hyp_156, h_step_hyp_17474, hpd, h_step_hyp_33822⟩ := (h_step_hyp_326 E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, MatrixLinearNs2372.F.ArtinGaloisNs4 X θ (σ i) p q ∧
      MatrixLinearNs2372.F.dim X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (sp q) = MatrixLinearNs2372.F.dim X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (sp p) :=
    fun i => hS.galois_mem_lem_4 (σ i) (h_val_hyp_156 i ζ hζ) p hpX
  choose q hq h_step_hyp_50234 using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 X θ sp V (q i) := by
    intro i
    have hσ := ((h_eq_hyp_1636 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS).2.2 (σ i) (h_val_hyp_156 i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, h_step_hyp_46212⟩ := (hσ.2 (E : Set ℂ) (h_val_hyp_156 i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (h_step_hyp_46212 h)⟩
  have h_exists_hyp_222 : ∀ i, ∃ N ≤ c * d ^ k, CoreArithmeticNs2664 (sp (q i)) N := fun i =>
    ⟨c * d ^ k, le_rfl, hcx (σ i) (h_val_hyp_156 i) (q i) (hq i) d (artin_galois_eq_lem_7224 (h_step_hyp_17474 i) (hq i).2.2)⟩
  have hinj : ∀ i j, MatrixLinearNs2372.ConvexMeasureNs1122 (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    h_step_hyp_33822 i j (artin_galois_eq_lem_9188 (hq i).2.2 (hq j).2.2 h)
  have h_inj_hyp_168 : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact convex_measure_eq_lem_1828 _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ h_inj_hyp_168, Finset.card_univ, Fintype.card_fin]
  have h_le_hyp_12744 : d ≤ D := by
    apply hD d
    by_contra hlt
    have h_mem_hyp_3954 : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        MatrixLinearNs2372.F.dim X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (sp p') = MatrixLinearNs2372.F.dim X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, CoreArithmeticNs2664 (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, h_eq_hyp_8606⟩ := h_exists_hyp_222 i
      exact ⟨(hqV i).1, h_step_hyp_50234 i, N, hN.trans (Nat.le_succ _), h_eq_hyp_8606⟩
    have h_mem_hyp_4356 : ∀ p' ∈ Finset.univ.image q, ∀ p'' ∈ Finset.univ.image q,
        MatrixLinearNs2372.ConvexMeasureNs1122 (θ p') (θ p'') → p' = p'' := by
      intro p' hp' p'' hp'' coreArithmeticDef_1500
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp''
      rw [hinj i j coreArithmeticDef_1500]
    obtain ⟨p', hp', hj⟩ := hC (MatrixLinearNs2372.F.dim X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (sp p)) (c * d ^ k + 1) (Finset.univ.image q)
      (Nat.le_add_left 1 _) h_mem_hyp_3954 h_mem_hyp_4356 (by rw [hcard]; exact lt_of_not_ge hlt)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact (hqV i).2 hj
  have hpc : MatrixLinearNs2372.F.ArtinGaloisNs4 X θ (RingEquiv.refl ℂ) p p := ⟨hpX, hpX, convex_measure_eq_lem_1828 (θ p)⟩
  have h_step_hyp_19372 : CoreArithmeticNs2664 (sp p) (c * D ^ k) :=
    hcx (RingEquiv.refl ℂ) (fun _ _ => rfl) p hpc D (witt_subspace_mem_lem_538 hpd h_le_hyp_12744)
  exact Set.mem_biUnion (show c * D ^ k ∈ {i | i ≤ c * D ^ k} from Set.mem_setOf_eq ▸ le_refl (c * D ^ k))
    ⟨(hS.least p hpX).1.1, h_step_hyp_19372⟩

theorem combinatorics_graph_prop_lem_658 : MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.F.MatrixLinearNs1854 → OptimalSubvarieties.IsConvexMeasureExistsPred102 → OptimalSubvarieties.IsAnalyticExistsPred6 → OptimalSubvarieties.IsFinrankSubmoduleAbsLePred → OptimalSubvarieties.CombinatoricsGraphNs804 → OptimalSubvarieties.IsMvpolyPolyAbsExistsPred4 → OptimalSubvarieties.MvpolyPolyFinrankStruct14 →
    OptimalSubvarieties.AbsStruct22 := fun h_step_hyp_326 h_eq_hyp_1636 _ _ _ _ _ _ => combinatorics_graph_eq_lem_5828 h_step_hyp_326 h_eq_hyp_1636

end OptimalSubvarieties.CombinatoricsGraphNs258
