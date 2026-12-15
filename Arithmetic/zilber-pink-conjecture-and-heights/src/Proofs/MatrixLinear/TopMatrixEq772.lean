import Proofs.CoreArithmetic.CoreArithmeticNs2082Eq8

set_option autoImplicit false
namespace CoreArithmeticNs192.Top
open Matrix CoreArithmeticNs192.ConvexMeasureNs1588 Set
open MatrixLinearNs2372 hiding Closed2 Subvariety chains_2 dim defect Optimal IsAbsEqPred30 AtypFinite forms WittSubspaceNs904 IsForm ComplexAnalyticNs154
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g} {j : G → ArtinGaloisNs1088 g → ℂ} {w : ℕ}

open CoreArithmeticNs192.CoreArithmeticNs2082

theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := by
  simpa [combinatoricsGraphDef_32] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem polynomial_rings_mem_lem_82 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  rw [(hL2 g).1, show combinatoricsGraphDef_32 ((1 : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) = 1 by simp [combinatoricsGraphDef_32]]
  exact ((hL2 g).2.2.1 τ).1

theorem polynomial_rings_mem_lem_578 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).1

theorem polynomial_rings_eq_lem_878 (hL2 : ArtinGaloisNs94) (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, matrix_eq_lem_772]
  exact ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ (mvpoly_poly_submodule_exists_lem_6 δ).1

theorem polynomial_rings_eq_lem_4328 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (-γ.1) τ = arithmeticAction γ.1 τ := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, h1, hα⟩ := hL2 g
  have hm : (-1 : AbelianHeightsNs14 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : combinatoricsGraphDef_32 (-γ.1) = -1 * combinatoricsGraphDef_32 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem matrix_det_ne_zero_lem (γ : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

theorem matrix_linear_eq_lem_4446 (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction (γ⁻¹).1 (arithmeticAction γ.1 τ) = τ := by
  rw [← polynomial_rings_eq_lem_878 sqrtNormIntegralDef _ _ h, inv_mul_cancel, polynomial_rings_mem_lem_82 sqrtNormIntegralDef]

structure SchemesCurvesNs450 : Prop where
  l1 : coefficientNorm
  sqrtNormIntegralDef : ArtinGaloisNs94
  core_arithmetic_le_lem_2090 : ConvexMeasureNs386
  val_fld_5530 : ArtinGaloisNs2432
  complex_analytic_eq_lem_634 : PolynomialRingsNs2336
  a2 : MatrixLinearNs2
  matrix_linear_le_lem_842 : IsCompactExistsPred
  alg : IsMatrixLinearEqZeroPred42
  t0 : IsAbsIffPred14
  n1 : F.WittSubspaceWeightNs10
  polynomial_rings_not_lem_24 : F.ArtinGaloisNs32
  q : F.AbsStruct64
  zp : ∀ g, ConvexMeasureNs412 fun M => ∃ 𝒯, ConvexMeasureCellNs8 g M 𝒯 ∧ F.ArtinGaloisStruct628 (absDef_314 g) (artinGaloisDef_872 M) ∧
    F.IsAbsExistsPred300 (absDef_314 g) (artinGaloisDef_872 M) (MatrixLinearNs2372.WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M)) ∧ MatrixLinearNs2372.IsAbsEqPred30 (artinGaloisDef_872 M) (artin_galois_exists_of_submodule_lem g M)

theorem prime_val_lt_lem_2 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (del : MatrixLinearNs1080) (d : SchemesCurvesNs262 𝔥 a j w) :
    ConvexMeasureNs412 fun M => ∀ 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∃ G₀, AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯 := by
  obtain ⟨τ₀, h₀⟩ := d.ne
  obtain ⟨M₀, m0, hd⟩ := del g 𝔥 τ₀ (val_eq_lem_8 l1 d h₀)
  obtain ⟨G₀, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := d.arith
  refine ⟨M₀ * N, Nat.mul_pos m0 convexMeasureDef_106, fun M _ hM 𝒯 l => ⟨G₀, d, l, n1, polynomial_rings_not_lem_24, polynomial_rings_le_lem_1608, fun δ hδ τ h h' => ?_⟩⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := l
  obtain ⟨t, t1, t2⟩ : ∃ t : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 (2 * M) t.1 1 ∧ ∀ σ ∈ absDef_314 g, arithmeticAction t.1 σ = arithmeticAction δ.1 σ ∧
      (den t.1 σ).det ^ 2 = (den δ.1 σ).det ^ 2 := by
    rcases hB.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ hδ with u | u
    · exact ⟨δ, u, fun _ _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun p q => ?_, fun σ v => ⟨polynomial_rings_eq_lem_4328 sqrtNormIntegralDef δ v, ?_⟩⟩
    · have e : (-δ.1 - 1) p q = -((δ.1 - -1) p q) := by
        simp only [Matrix.sub_apply, Matrix.neg_apply]
        ring
      exact e.symm ▸ dvd_neg.2 (u p q)
    · show (den (-δ.1) σ).det ^ 2 = _
      rw [matrix_det_ne_zero_lem, det_neg, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have val_iff_lem_160 : ∀ n : ℕ, n ∣ M₀ * N → TensorLiouvilleNs68 n t.1 1 := fun n u p q =>
    (Int.natCast_dvd_natCast.2 ((u.trans hM).mul_left 2)).trans (t1 p q)
  obtain ⟨γ, u, v⟩ := polynomial_rings_le_lem_1756 t (val_iff_lem_160 N (dvd_mul_left _ _)) (hd t (val_iff_lem_160 M₀ (dvd_mul_right _ _)) τ h ((t2 τ h.1).1.symm ▸ h'))
  exact ⟨γ, u, fun σ x => ⟨(v σ x).1.trans (t2 σ x.1).1, by
    rw [(v σ x).2, ← pow_mul, mul_comm w, pow_mul, (t2 σ x.1).2, ← pow_mul]⟩⟩

theorem abs_exists_lem_198 (d : SchemesCurvesNs262 𝔥 a j w) {Λ : Subgroup G} (artin_galois_mem_lem_526 : Λ.FiniteIndex) {W : Set (ArtinGaloisNs1088 g)} (h : W ⊆ IsAbsExistsPred6 𝔥)
    (hW : ∀ s ∈ Λ, ∀ τ ∈ W, a s τ ∈ W) (Γ : Subgroup G) : {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite := by
  refine (finite_range fun q : G ⧸ Λ => a q.out '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  refine ⟨(γ : G ⧸ Λ), ?_⟩
  simp only [hs]
  exact Subset.antisymm (fun _ ⟨τ, u, e⟩ => ⟨_, hW s s.2 τ u, (core_arithmetic_eq_lem_12912 d γ s (h u)).symm.trans e⟩) fun _ ⟨τ, u, e⟩ =>
    ⟨_, hW _ (Λ.inv_mem s.2) τ u, (core_arithmetic_eq_lem_12912 d _ _ (h u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩

theorem core_arithmetic_eq_lem_5028 (d : SchemesCurvesNs262 𝔥 a j w) (Γ : Subgroup G) {W : Set (ArtinGaloisNs1088 g)} (h : W ⊆ IsAbsExistsPred6 𝔥) :
    IsAbsExistsPred10 a ⊤ (IsAbsExistsPred10 a Γ W) = IsAbsExistsPred10 a ⊤ W :=
  Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, τ, u, e⟩, e'⟩ => ⟨γ * δ, trivial, τ, u, by rw [core_arithmetic_eq_lem_12912 d _ _ (h u), ← e, e']⟩)
    fun _ ⟨γ, _, τ, u, e⟩ => ⟨γ, trivial, τ, ⟨1, Γ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩

theorem artin_galois_eq_lem_3634 {𝔨 h_step_hyp_25170 : Lie g} (h : 𝔨 ≤ h_step_hyp_25170) : IsAbsExistsPred6 𝔨 ⊆ IsAbsExistsPred6 h_step_hyp_25170 := fun _ ⟨u, Y, v, x⟩ =>
  ⟨u, Y, Submodule.span_mono (image_mono h) v, x⟩

theorem matrix_linear_prop_lem_2282 (o : SchemesCurvesNs450) : IsMatrixLinearEqPred862 := by
  intro del matrix_linear_eq_lem_692 norm_integral_eq_of_measurable_lem cl dom res g 𝔥 G _ a j w d τ hτ Y hY
  have sqrtNormIntegralDef := o.sqrtNormIntegralDef
  obtain ⟨M, m0, hM⟩ := (o.zp g).core_arithmetic_eq_lem_264 (prime_val_lt_lem_2 o.l1 sqrtNormIntegralDef del d)
  obtain ⟨⟨𝒯, l, hN, hS, hO⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨-, matrix_linear_prop_lem_2132, -, -, mv, inv, -⟩ := o.a2 g M 𝒯 l
  obtain ⟨norm_sum_eq_lem_28, coreArithmeticDef_430, -⟩ := (o.val_fld_5530 g τ).2.1 𝔥 (val_eq_lem_8 o.l1 d hτ)
  obtain ⟨Λ, artin_galois_mem_lem_526, hΛ, -⟩ := matrix_linear_eq_lem_692 g 𝔥 G a j w G₀ M 𝒯 st
  replace cl := cl g 𝔥 G a j w G₀ M 𝒯 st
  have alg := (o.alg g M 𝒯 l).1
  have matrix_linear_le_lem_1054 : ∀ E : Set (ArtinGaloisNs1088 g), E ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) E := fun E x u => ⟨1, one_mem _, x, u, (polynomial_rings_mem_lem_82 sqrtNormIntegralDef x).symm⟩
  have om : ∀ E ⊆ IsAbsExistsPred6 𝔥, abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) E ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥) := fun E h _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, h v, e⟩
  have h_step_hyp_2702 : abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥) ⊆ absDef_314 g := fun _ ⟨s, _, x, v, e⟩ => e ▸ polynomial_rings_mem_lem_578 sqrtNormIntegralDef s v.1
  obtain ⟨r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864⟩ := res _ (absDef_314 g) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥)) (IsAbsExistsPred6 𝔥) (artinGaloisDef_872 M) _ hN hS
    ⟨𝔥, d.ne, rfl⟩ (matrix_linear_le_lem_1054 _) fun Z Z' z z' u v x hx => by
      obtain ⟨s, s1, y, core_arithmetic_le_lem_1694, rfl⟩ := u hx
      exact (inv Z' z').subset ⟨s, s1, y, v ⟨(inv Z z).subset ⟨s⁻¹, inv_mem s1, _, hx, (matrix_linear_eq_lem_4446 sqrtNormIntegralDef s core_arithmetic_le_lem_1694.1).symm⟩, core_arithmetic_le_lem_1694⟩, rfl⟩
  have ci : ∀ W, Closed2 (IsAbsExistsPred6 𝔥) (artinGaloisDef_872 M) W ↔ ∃ Z, MatrixLinearNs2372.Closed2 (artinGaloisDef_872 M) Z ∧ W = Z ∩ IsAbsExistsPred6 𝔥 := fun W =>
    ⟨fun ⟨T, t, e⟩ => ⟨_, ⟨T, t, rfl⟩, e.trans (Set.ext fun x => ⟨fun u => ⟨⟨u.1.1, u.2⟩, u.1⟩, fun u => ⟨u.2, u.1.2⟩⟩)⟩,
      fun ⟨Z, ⟨T, t, e⟩, e'⟩ => ⟨T, t, e'.trans (Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩,
        fun u => ⟨e.superset ⟨u.1.1, u.2⟩, u.1⟩⟩)⟩⟩
  have IsAbsExistsPred156 : ∀ γ δ, CoreArithmeticNs42 𝔥 a j w γ δ → ∀ Z ⊆ absDef_314 g, a γ '' (Z ∩ IsAbsExistsPred6 𝔥) = arithmeticAction δ.1 '' Z ∩ IsAbsExistsPred6 𝔥 := fun γ δ r Z z =>
    Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨⟨x, u.1, (r x u.2).1.symm.trans e⟩, e ▸ core_arithmetic_mem_lem_340 d γ u.2⟩) fun y ⟨⟨x, u, e⟩, v⟩ => by
      have m := core_arithmetic_mem_lem_340 d γ⁻¹ v
      have e' : a γ⁻¹ y = x := by
        rw [← matrix_linear_eq_lem_4446 sqrtNormIntegralDef δ m.1, ← (r _ m).1, core_arithmetic_iff_lem_708 d γ v, ← e, matrix_linear_eq_lem_4446 sqrtNormIntegralDef δ (z u)]
      exact ⟨_, ⟨e'.symm ▸ u, m⟩, core_arithmetic_iff_lem_708 d γ v⟩
  have key : ∀ E ⊆ IsAbsExistsPred6 𝔥, IsAbsExistsPred10 a G₀ (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) E ∩ IsAbsExistsPred6 𝔥) = IsAbsExistsPred10 a G₀ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, u, _, ⟨⟨s, s1, x, v, e⟩, m⟩, e'⟩ => by
      obtain ⟨γ', core_arithmetic_le_lem_1694, y2⟩ := st.sep s s1 x (h v) (e ▸ m)
      exact ⟨γ * γ', mul_mem u core_arithmetic_le_lem_1694, x, v, by rw [core_arithmetic_eq_lem_12912 d _ _ (h v), (y2 x (h v)).1, ← e, e']⟩)
      fun _ ⟨γ, u, x, v, e⟩ => ⟨γ, u, x, ⟨matrix_linear_le_lem_1054 E v, h v⟩, e⟩
  have ac := fun (Γ : Subgroup G) x hx => And.intro (d.mul x hx).1 fun γ (_ : γ ∈ Γ) =>
    And.intro (core_arithmetic_mem_lem_340 d γ hx) fun δ (_ : δ ∈ Γ) => core_arithmetic_eq_lem_12912 d δ γ hx
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := o.q _ G a G₀ (IsAbsExistsPred6 𝔥) (artinGaloisDef_872 M) (forms 𝔥 a j w G₀) _ (WittSubspaceNs904 𝔥 a G₀) r1 (ac _)
    (fun W h => by
      obtain ⟨Z, z, rfl⟩ := (ci W).1 h
      refine ⟨abs_exists_lem_198 d artin_galois_mem_lem_526 inter_subset_right (fun s u x v => ⟨?_, core_arithmetic_mem_lem_340 d s v.2⟩) _, fun γ u => ?_⟩
      · obtain ⟨δ, core_arithmetic_le_lem_1694, y2⟩ := hΛ s u
        exact (inv Z z).subset ⟨δ, core_arithmetic_le_lem_1694, x, v.1, y2 x v.2⟩
      · obtain ⟨δ, r⟩ := st.rep γ u
        exact (ci _).2 ⟨_, mv δ Z z, IsAbsExistsPred156 γ δ r Z (closed_iff_lem.1 z).1⟩)
    (cl G₀ le_rfl) (by
      rintro _ ⟨T, t1, t2, rfl⟩ γ u
      obtain ⟨δ, r⟩ := st.rep γ u
      refine ⟨_, (o.t0 g M 𝒯 l).2.1 T t1 δ, ?_, IsAbsExistsPred156 γ δ r T (t2.trans h_step_hyp_2702)⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, s1, y, core_arithmetic_le_lem_1694, rfl⟩ := t2 hx
      exact ⟨_, matrix_linear_prop_lem_2132.conj_mem s s1 δ, _, core_arithmetic_mem_lem_340 d γ core_arithmetic_le_lem_1694, by
        rw [(r y core_arithmetic_le_lem_1694).1, ← polynomial_rings_eq_lem_878 sqrtNormIntegralDef _ _ core_arithmetic_le_lem_1694.1, ← polynomial_rings_eq_lem_878 sqrtNormIntegralDef _ _ core_arithmetic_le_lem_1694.1, inv_mul_cancel_right]⟩)
    (fun S' => ⟨fun ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, e⟩ => ⟨_, ⟨abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔨), ⟨𝔨, linear_recurrence_eq_lem_500, rfl⟩, om _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486), rfl⟩,
      e.trans (key _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)).symm⟩, by
      rintro ⟨_, ⟨T, t1, t2, rfl⟩, rfl⟩
      obtain ⟨𝔨, x, linear_recurrence_eq_lem_486, rfl⟩ := ((o.t0 g M 𝒯 l).1 T).1 t1
      obtain ⟨s, s1, s2⟩ := ((o.matrix_linear_le_lem_842 g 𝔥 τ norm_sum_eq_lem_28).2 (artin_galois_exists_of_submodule_lem g M)).2 𝔨 x ((o.val_fld_5530 g x).2.1 𝔨 linear_recurrence_eq_lem_486).1 (coreArithmeticDef_430 ▸ (matrix_linear_le_lem_1054 _).trans t2)
      obtain ⟨c1, -, c2⟩ := o.complex_analytic_eq_lem_634 g _ ((sqrtNormIntegralDef g).2.1 s⁻¹).1
      obtain ⟨h_step_hyp_25170, c⟩ := c1 𝔨
      obtain ⟨-, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (c2 𝔨 h_step_hyp_25170 c).2.2 x linear_recurrence_eq_lem_486.1
      obtain ⟨-, polynomial_rings_eq_lem_3516, -, polynomial_rings_exists_lem_690, -⟩ := (o.val_fld_5530 g _).2.1 h_step_hyp_25170 (mvpoly_poly_eq_lem_1986 linear_recurrence_eq_lem_486)
      rw [← polynomial_rings_eq_lem_3516, ← funext ((sqrtNormIntegralDef g).1 (s⁻¹).1)] at polynomial_rings_eq_lem_4406
      rw [← coreArithmeticDef_430] at s2
      have core_arithmetic_le_lem_4402 : IsAbsExistsPred6 h_step_hyp_25170 ⊆ IsAbsExistsPred6 𝔥 := fun y u => by
        obtain ⟨z, matrix_linear_mem_lem_1776, rfl⟩ := polynomial_rings_eq_lem_4406.superset u
        obtain ⟨z', matrix_linear_ne_zero_lem_38, rfl⟩ := s2 matrix_linear_mem_lem_1776
        rwa [matrix_linear_eq_lem_4446 sqrtNormIntegralDef s matrix_linear_ne_zero_lem_38.1]
      have val_fld_2500 : IsAbsExistsPred6 (h_step_hyp_25170 ⊓ 𝔥) = IsAbsExistsPred6 h_step_hyp_25170 := (artin_galois_eq_lem_3634 inf_le_left).antisymm fun y u => by
        obtain ⟨m1, log_sum_prod_exists_lem⟩ := (o.core_arithmetic_le_lem_2090 g).2.2.2.2 y u.1
        exact artin_galois_eq_lem_3634 (le_inf (log_sum_prod_exists_lem _ ((polynomial_rings_exists_lem_690 y).1 u).2.2) (log_sum_prod_exists_lem _ (val_eq_lem_8 o.l1 d (core_arithmetic_le_lem_4402 u)).2.2))
          ((((o.val_fld_5530 g y).2.1 _ m1).2.2.2.1 y).2 m1)
      have val_fld_2352 : abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔨 x) = abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 h_step_hyp_25170) := Subset.antisymm
        (fun _ ⟨t, t1, y, core_arithmetic_le_lem_1694, e⟩ => ⟨t * s, mul_mem t1 s1, _, polynomial_rings_eq_lem_4406.subset ⟨y, core_arithmetic_le_lem_1694, rfl⟩, by
          rw [← polynomial_rings_eq_lem_878 sqrtNormIntegralDef _ _ core_arithmetic_le_lem_1694.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, core_arithmetic_le_lem_1694, e⟩ => by
          obtain ⟨z, matrix_linear_mem_lem_1776, rfl⟩ := polynomial_rings_eq_lem_4406.superset core_arithmetic_le_lem_1694
          exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, matrix_linear_mem_lem_1776, e.trans (polynomial_rings_eq_lem_878 sqrtNormIntegralDef _ _ matrix_linear_mem_lem_1776.1).symm⟩
      exact ⟨h_step_hyp_25170 ⊓ 𝔥, inf_le_right, val_fld_2500.symm ▸ ⟨_, (polynomial_rings_exists_lem_690 _).2 (mvpoly_poly_eq_lem_1986 linear_recurrence_eq_lem_486)⟩, by rw [val_fld_2500, val_fld_2352]; exact key _ core_arithmetic_le_lem_4402⟩⟩) matrix_linear_le_lem_1950
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := o.q _ G a ⊤ (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w G₀) (forms 𝔥 a j w ⊤) _ (WittSubspaceNs904 𝔥 a ⊤) p1 (ac _)
    (fun W h => by
      obtain ⟨h1, h2⟩ := closed_iff_lem.1 h
      refine ⟨abs_exists_lem_198 d st.fin h1 ((matrix_le_lem_184 d h1).1 ((cl G₀ le_rfl W).1 h).2) _, fun γ _ => closed_iff_lem.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ core_arithmetic_mem_lem_340 d γ (h1 u), fun x u n => ?_⟩⟩
      obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := h2 _ (core_arithmetic_mem_lem_340 d γ⁻¹ u) fun v => n ⟨_, v, core_arithmetic_iff_lem_708 d γ u⟩
      obtain ⟨f', v1, v2⟩ := (norm_integral_eq_of_measurable_lem g 𝔥 G a j w d G₀ f f1).1 st.matrix_linear_prop_lem_2132 γ⁻¹
      refine ⟨f', v1, mt (v2 x u).1 f2, ?_⟩
      rintro _ ⟨y, core_arithmetic_le_lem_1694, rfl⟩
      rw [v2 _ (core_arithmetic_mem_lem_340 d γ (h1 core_arithmetic_le_lem_1694)), det_eq_lem_222 d γ (h1 core_arithmetic_le_lem_1694)]
      exact linear_recurrence_eq_lem_228 y core_arithmetic_le_lem_1694)
    (fun W => (cl ⊤ le_top W).trans (and_congr_left fun e => ⟨fun h => (cl G₀ le_rfl W).2 ⟨h,
      (matrix_le_lem_184 d (closed_iff_lem.1 h).1).2 fun γ _ => (matrix_le_lem_184 d (closed_iff_lem.1 h).1).1 e γ trivial⟩,
        fun h => ((cl G₀ le_rfl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩ γ -
      obtain ⟨h_step_hyp_25170, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := dom g 𝔥 G a j w d γ 𝔨 linear_recurrence_eq_lem_486
      refine ⟨h_step_hyp_25170, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406 ▸ linear_recurrence_eq_lem_500.image _, ?_⟩
      rw [← polynomial_rings_eq_lem_4406]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
        exact ⟨_, st.matrix_linear_prop_lem_2132.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by
          rw [← core_arithmetic_eq_lem_12912 d _ _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486 u), ← core_arithmetic_eq_lem_12912 d _ _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486 u), inv_mul_cancel_right]⟩
      · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, st.matrix_linear_prop_lem_2132.conj_mem' s s1 γ, x, u, rfl⟩, by
          rw [← core_arithmetic_eq_lem_12912 d _ _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486 u), ← core_arithmetic_eq_lem_12912 d _ _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486 u), ← mul_assoc, mul_inv_cancel_left]⟩)
    (fun S' => ⟨fun ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, e⟩ => ⟨_, ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩, e.trans (core_arithmetic_eq_lem_5028 d G₀ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)).symm⟩, by
      rintro ⟨_, ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩, rfl⟩
      exact ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_5028 d G₀ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)⟩⟩) matrix_linear_le_lem_512
  have hu : ∀ W, IsAbsExistsPred14 (fun p q => ∃ γ, q = a γ p) W = IsAbsExistsPred10 a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  have op := polynomial_rings_eq_lem_2634 (core_arithmetic_iff_lem_736 (val_fld_864 hO))
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((cl ⊤ le_top W).1 h).2, core_arithmetic_exists_lem_1208.1, ?_, core_arithmetic_exists_lem_1208.2⟩, op, o.polynomial_rings_not_lem_24 _ _ _ _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_1208 op⟩
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (o.val_fld_5530 g x).2.2.2 hx.1
    have b := (alg ⊥ x mvpoly_poly_eq_lem_1986).1
    have s := singleton_subset_iff.2 hx
    rw [polynomial_rings_eq_lem_4406] at b
    rw [hu, ← core_arithmetic_eq_lem_5028 d G₀ s, ← key _ s]
    exact core_arithmetic_exists_lem_182 _ (p2 _ (r2 _ b (om _ s)))
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := alg 𝔥 τ norm_sum_eq_lem_28
    rw [← coreArithmeticDef_430] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    have b := ((o.n1 _ _ _ hN).2.2.2.2 _ mvpoly_poly_eq_lem_1986).1
    obtain rfl := (((o.l1 g).1 τ hτ.1).2.2.2.2 Y).1 hY
    rw [show F.dim (absDef_314 g) (artinGaloisDef_872 M) _ = _ from polynomial_rings_eq_lem_4406] at b
    rw [show chains_2 _ _ _ = _ from (matrix_linear_ne_zero_lem_334.trans core_arithmetic_ne_zero_lem_70).trans matrix_linear_le_lem_238]
    exact b

end CoreArithmeticNs192.Top
