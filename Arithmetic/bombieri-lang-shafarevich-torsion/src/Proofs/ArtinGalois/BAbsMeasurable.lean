import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.ArtinGaloisNs714TacStep34
import Proofs.ArtinGalois.TensorLiouvilleNs172PrimeSpectrumIdeal
import Proofs.ArtinGalois.ProjectiveVarietiesArtinGaloisExists
import Proofs.ArtinGalois.MatrixLinearNs1486Den
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.B
open MvPolynomial SmoothHypersurfaces Set IntermediateField
namespace ArtinGaloisNs714

theorem absMeasurableDef {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → CombinatoricsGraphNs8 N A) (P) : mvpolyPolyCoeffDef_14 (complexAnalyticDef_134 f G) P = f (mvpolyPolyCoeffDef_14 G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [mvpolyPolyCoeffDef_14, complexAnalyticDef_134, coeff_map] : mvpolyPolyCoeffDef_14 (complexAnalyticDef_134 f G) = f.comp (mvpolyPolyCoeffDef_14 G)) P

variable (o : PolynomialRingsStruct298) {N n d p : ℕ} {K E Ω R R₀ R' J ι : Type} [Field K] [Field E] [Field Ω] [Field R] [Field R₀] [Field R'] [Fintype J]
include o
theorem up {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {G : J → CombinatoricsGraphNs8 N A} (h : IsMatrixLinearExistsPred82 n d 0 0 G) : IsMatrixLinearExistsPred82 n d 0 0 (complexAnalyticDef_134 ψ G) :=
  ((o.gen N A J G).2.2.2 B ψ).2.2.2 n d 0 0 h

theorem artin_galois_prop_lem_36 [CharZero K] [Algebra K Ω] [Algebra K R] [Algebra Ω R'] {j : R →+* R'} (matrix_det_prod_eq_lem_42 : IsArtinGaloisPropPred20 (algebraMap K Ω) j) (f : UniformBounds.ArtinGaloisNs Ω R')
    (h : GT.GeneralType K R) : GT.GeneralType Ω R' := by
  let _ := ((algebraMap Ω R').comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω R' := .of_algebraMap_eq fun _ => rfl
  exact o.sub K Ω R' R ⟨j, matrix_det_prod_eq_lem_42.1⟩ h f ⟨fun a => isAlgebraic_algebraMap (⟨a, matrix_det_prod_eq_lem_42.2.1.ge mem_top⟩ : adjoin Ω (range j))⟩

theorem artin_galois_prop_lem_2850 (sp : Spec) [CharZero E] [IsAlgClosed E] [Algebra E Ω] [Algebra E R₀] [Algebra Ω R'] {j : R₀ →+* R'} (fg : UniformBounds.ArtinGaloisNs E R₀)
    (matrix_det_prod_eq_lem_42 : IsArtinGaloisPropPred20 (algebraMap E Ω) j) {G : J → CombinatoricsGraphNs8 N Ω} (lin_indep_exists_lem : IsMatrixLinearExistsPred82 n d 0 0 G) {x : Fin N → R'} {l : Fin N} (xl : x l = 1)
    (top : adjoin Ω (range x) = ⊤) (on : ∀ i, aeval x (G i) = 0) : ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (G₀ : J → CombinatoricsGraphNs8 N B),
      T ⊆ B → complexAnalyticDef_134 (B.val : B →+* Ω) G₀ = G → ∀ σ : B →ₐ[E] E, ∃ x' : Fin N → R₀,
        IsMatrixLinearExistsPred82 n d 0 0 (complexAnalyticDef_134 (σ : B →+* E) G₀) ∧ CoreArithmeticNs390 (complexAnalyticDef_134 (σ : B →+* E) G₀) x' := by
  obtain ⟨T₁, f1, h1⟩ := sp E Ω R₀ R' j fg matrix_det_prod_eq_lem_42 (Fin N) Unit x (fun _ => univ) fun _ => image_univ.symm ▸ top
  obtain ⟨T₂, f2, h2⟩ := o.val_fld_5356 N n d 0 0 Ω J G lin_indep_exists_lem
  refine ⟨T₁ ∪ T₂, f1.union f2, ?_⟩
  rintro B G₀ h rfl σ
  obtain ⟨x', a, b⟩ := h1 B σ (subset_union_left.trans h)
  have e : x' l = 1 := by
    have := b (X l - 1) (by rw [eval₂_sub, eval₂_X, eval₂_one, xl, sub_self])
    rwa [eval₂_sub, eval₂_X, eval₂_one, sub_eq_zero] at this
  refine ⟨x', up o _ (h2 B _ G₀ Subtype.val_injective (fun z m => ⟨⟨z, h (.inr m)⟩, rfl⟩) rfl),
    ((o.gen N E J _).1 R₀ _ x').1.2 ⟨Function.ne_iff.2 ⟨l, e.trans_ne one_ne_zero⟩, fun i => (eval₂_map (σ : B →+* E) x' _ (G₀ i)).trans
      (b _ ((eval₂_map (B.val : B →+* Ω) x _ (G₀ i)).symm.trans (on i)))⟩,
    top_unique ((a ()).ge.trans (adjoin.mono _ _ _ ?_))⟩
  rintro _ ⟨i, -, rfl⟩
  exact ⟨i, l, by rw [e, div_one]⟩

theorem ideal_exists_of_prime_lem (complexAnalyticDef_42 : IsPolynomialRingsEqPred734) (sp : Spec) (IsConvexMeasureLePred102 : CoreArithmeticNs162) (core_arithmetic_eq_lem_10620 : PolynomialRingsNs920) (ci : IsMatrixExistsPred236) (pu : ConvexMeasureNs56) (gc : PolynomialRingsStruct306) (matrix_linear_le_lem_1054 : PolynomialRingsStruct400)
    [CharZero K] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra K R] [Algebra Ω R'] [Finite ι] [inst : Algebra ℚ Ω]
    (ld : ∀ (O : ValuationSubring Ω) (y : Ω), Over ℚ O → ∃ (q : ℕ) (z : Fin q → K) (c : Fin q → Ω), (∀ i, z i ≠ 0 ∧ c i ∈ O) ∧
      ∀ D : Derivation ℚ Ω Ω, D y / y = ∑ i, c i * (D (algebraMap K Ω (z i)) / algebraMap K Ω (z i)))
    {y : ι → K} {G : J → CombinatoricsGraphNs8 N K} {x : Fin N → R} {j : R →+* R'} (top : adjoin ℚ (range y) = ⊤) (lin_indep_exists_lem : IsMatrixLinearExistsPred82 n d 0 0 G) (pt : CoreArithmeticNs390 G x)
    (tr : Algebra.trdeg K R = n) (g : GT.GeneralType K R) (matrix_det_prod_eq_lem_42 : IsArtinGaloisPropPred20 (algebraMap K Ω) j) {τ : Fin p → K} (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (polynomial_rings_prop_lem_664 : IsPolynomialRingsExistsPred504 n R' (algebraMap K Ω ∘ τ)) (le : MatrixLinearNs1578 n p Ω R') :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → Ω), π ≠ 0 ∧ ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) →
      IsMatrixLinearPropPred34 ℚ O {z | (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ IsPolynomialRingsExistsPred106 (N - (n + 1)) (O.comap (algebraMap K Ω)) G →
        (O.comap (algebraMap K Ω)).valuation z = 1} τ π := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨E, τ', _, hE, tb, h_step_hyp_22512⟩ := tac_step_34 (τ := algebraMap K Ω ∘ τ) (ind.map' (f := IsScalarTower.toAlgHom ℚ K Ω) (algebraMap K Ω).injective)
  obtain ⟨l₀, n0⟩ := Function.ne_iff.1 pt.1.1
  have t1 := mvpolyPolySuppDef_90 matrix_det_prod_eq_lem_42.1 matrix_det_prod_eq_lem_42.2.1 (TensorLiouvilleNs172.norm_integral_eq_of_measurable_lem n0 pt.2)
  have core_arithmetic_eq_lem_2118 := matrix_det_prod_eq_lem_42.2.2.trans tr
  obtain ⟨R₀, _, _, j₀, fg, h_step_hyp_13722, -, g₀⟩ := core_arithmetic_eq_lem_10620 n p E Ω R' τ' core_arithmetic_eq_lem_2118 (h_step_hyp_22512.symm ▸ polynomial_rings_prop_lem_664)
  obtain ⟨T₁, f1, h1⟩ := artin_galois_prop_lem_2850 o sp fg h_step_hyp_13722 (up o (algebraMap K Ω) lin_indep_exists_lem) (l := l₀) ((congrArg j (inv_mul_cancel₀ n0)).trans (map_one j)) t1
    fun i => by
      have := congrArg j ((TensorLiouvilleNs172.matrix_eq_lem_1402 (lin_indep_exists_lem.1 i) (x l₀)⁻¹ x).trans (mul_eq_zero_of_right _ (show aeval x (G i) = 0 from pt.1.2 (G i) (Ideal.subset_span ⟨i, rfl⟩))))
      rw [map_zero, aeval_def, eval₂_comp_left, show j.comp (algebraMap K R) = (algebraMap Ω R').comp (algebraMap K Ω) from
        RingHom.ext matrix_det_prod_eq_lem_42.1] at this
      exact (eval₂_map (algebraMap K Ω) _ (algebraMap Ω R') (G i)).trans this
  obtain ⟨e⟩ := complexAnalyticDef_42 N (N - (n + 1)) d J
  obtain ⟨C, polynomial_rings_eq_lem_3538, c1, c2⟩ := abelian_heights_eq_lem_562 G
  obtain ⟨T, hT⟩ : ∃ T : Fin e.t → Set K, ∀ l, T l = {mvpolyPolyCoeffDef_14 G (e.φ l), (mvpolyPolyCoeffDef_14 G (e.φ l))⁻¹} ∪ (range y ∪ C) := ⟨_, fun _ => rfl⟩
  have artinGaloisDef_540 : ∀ l, (T l).Finite := fun l => by
    rw [hT]
    exact (toFinite _).union ((finite_range y).union polynomial_rings_eq_lem_3538)
  have coreArithmeticDef_1746 : ∀ l, adjoin ℚ (T l) = ⊤ := fun l => top_unique (top.ge.trans (adjoin.mono _ _ _ fun z m => (hT l).ge (.inr (.inl m))))
  obtain ⟨B, schemesCurvesDef_832, hB, ⟨σ₀⟩⟩ := ring E (f1.union ((polynomial_rings_eq_lem_3538.union (finite_iUnion artinGaloisDef_540)).image (algebraMap K Ω)))
  choose G₀ hG using fun i => ideal_prime_eq_zero_lem (B.val : B →+* Ω) (complexAnalyticDef_134 (algebraMap K Ω) G i)
    fun α => ⟨⟨_, hB (.inr ⟨_, .inl (c1 i α), rfl⟩)⟩, (coeff_map (algebraMap K Ω) (G i) α).symm⟩
  replace hG : complexAnalyticDef_134 (B.val : B →+* Ω) G₀ = complexAnalyticDef_134 (algebraMap K Ω) G := _root_.funext hG
  obtain ⟨s, hs⟩ : ∃ s : ∀ l, T l → B, ∀ l c, (s l c : Ω) = algebraMap K Ω c :=
    ⟨fun l c => ⟨_, hB (.inr ⟨c, .inr (mem_iUnion.2 ⟨l, c.2⟩), rfl⟩)⟩, fun _ _ => rfl⟩
  choose q P A z D hA polynomial_rings_iff_lem_290 using fun l => gc ℚ K (T l) (artinGaloisDef_540 l) (coreArithmeticDef_1746 l)
  choose D' hD using fun l ν b => ((o.val_fld_4424 ℚ Ω).2.2 K).1 (D l ν b)
  choose r φ hφ using fun l ν =>
    haveI := mvpoly_poly_exists_lem_126 (coreArithmeticDef_1746 l) (hA l ν).2.1
    haveI := (artinGaloisDef_540 l).to_subtype
    pu K Ω p τ E ((congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))) ind hE (Fin (P l)) (A l ν) (z l ν) (D l ν) (D' l ν) B (T l) (s l) (hA l ν).1 schemesCurvesDef_832
      (hA l ν).2.2.1 (fun b => ((hA l ν).2.2.2 b).2.2) (hD l ν) fun c => ⟨c, (hA l ν).2.1 c.2, (hs l c).symm⟩
  choose x' hx using h1 B G₀ (subset_union_left.trans hB) hG
  obtain ⟨σ, hσ⟩ : ∃ σ : Option (Σ l ν, Fin (r l ν)) → B →ₐ[E] E, ∀ l ν h, σ (some ⟨l, ν, h⟩) = φ l ν h :=
    ⟨fun a => a.elim σ₀ fun u => φ u.1 u.2.1 u.2.2, fun _ _ _ => rfl⟩
  obtain ⟨m, π, h_eq_hyp_8246, core⟩ := ci N n d p E Ω R₀ J _ τ' (fun h => complexAnalyticDef_134 (σ h : B →+* E) G₀) (fun h => x' (σ h)) p0 (InjStruct64 _ _ tb)
    (h_step_hyp_13722.2.2.symm.trans core_arithmetic_eq_lem_2118) (g₀ (artin_galois_prop_lem_36 o matrix_det_prod_eq_lem_42 ((congrArg IntermediateField.FG t1).mp (fg_adjoin_of_finite (finite_range _))) g)) ((IsConvexMeasureLePred102 E Ω R₀ R' j₀ fg h_step_hyp_13722 n p).1.2 le)
    fun h => hx (σ h)
  have e1 : ∀ a, algebraMap E Ω (τ' a) = algebraMap K Ω (τ a) := congrFun h_step_hyp_22512
  have e2 : ∀ i, algebraMap E Ω (mvpoly_poly_eq_lem τ' i) = algebraMap K Ω (mvpoly_poly_eq_lem τ i) := fun i => by
    rw [← ArtinGaloisNs96.artin_galois_eq_lem_3136, ← ArtinGaloisNs96.artin_galois_eq_lem_3136]
    exact congrArg (mvpoly_poly_eq_lem · i) h_step_hyp_22512
  simp only [e1, e2] at core
  have matrix_linear_eventually_lem_124 : ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) → Over ℚ O := fun O h a => by
    rw [IsScalarTower.algebraMap_apply ℚ K Ω]
    exact h a
  refine ⟨m, π, h_eq_hyp_8246, fun O hO => ?_⟩
  by_cases h : (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ IsPolynomialRingsExistsPred106 (N - (n + 1)) (O.comap (algebraMap K Ω)) G
  · obtain ⟨linear_recurrence_eq_lem_486, l, linear_recurrence_eq_lem_500⟩ := (e.good K _ G lin_indep_exists_lem.1).1 h.2
    obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := MatrixLinearNs1486.val_iff_lem_340.1 linear_recurrence_eq_lem_500
    obtain ⟨ν, hν⟩ := polynomial_rings_iff_lem_290 l _ hO ((hT l).le.trans (union_subset (pair_subset linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844) (union_subset (range_subset_iff.2 h.1) (c2 _ linear_recurrence_eq_lem_486))))
    obtain ⟨-, -, a1, a2⟩ := hA l ν
    refine matrix_linear_le_lem_1054 K Ω p m _ O _ τ π _ _ ind a1 (fun i => ⟨fun _ => MatrixLinearNs1486.val_iff_lem_340.2 ⟨a1.tb.1.ne_zero i, hν (a2 i).1, hν (a2 i).2.1⟩, hν (a2 i).1⟩)
      fun i I => hφ l ν _ (fun O₂ u mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => ?_) O (image_subset_iff.2 hν)
    have cf : ∀ i α, ∃ c, algebraMap E Ω ((complexAnalyticDef_134 (φ l ν u : B →+* E) G₀ i).coeff α) = (φ l ν u (s l c) : Ω) := fun i α =>
      ⟨⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩, congrArg Subtype.val ((coeff_map (φ l ν u : B →+* E) (G₀ i) α).trans (congrArg (φ l ν u) (Subtype.ext
        ((((coeff_map (B.val : B →+* Ω) (G₀ i) α).symm.trans (congrArg (fun H : J → CombinatoricsGraphNs8 N Ω => (H i).coeff α) hG)).trans
          (coeff_map (algebraMap K Ω) (G i) α)).trans (hs l ⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩).symm))))⟩
    have := (core O₂ (matrix_linear_eventually_lem_124 O₂ fun a => mvpoly_poly_eq_lem_1986 ⟨_, (A l ν).algebraMap_mem a, rfl⟩)).2 (some ⟨l, ν, u⟩) (fun t => D' l ν (I t))
    rw [hσ] at this
    simp only [hD] at this
    refine this ((e.good Ω O₂ (complexAnalyticDef_134 (algebraMap E Ω) (complexAnalyticDef_134 (φ l ν u : B →+* E) G₀)) fun i => ((hx _).1.1 i).map _).2 ⟨fun i α => (cf i α).elim fun c w => ?_, l, ?_⟩)
      (fun t i α => (cf i α).elim fun c w => by rw [w]; exact (polynomial_rings_eq_lem_4406 c).2 (I t)) i
    · exact mem_of_eq_of_mem ((coeff_map (algebraMap E Ω) _ α).trans w) (show _ ∈ (O₂ : Set Ω) from (polynomial_rings_eq_lem_4406 c).1)
    obtain ⟨c, c', d1, d2⟩ : ∃ c c' : T l, c.1 = mvpolyPolyCoeffDef_14 G (e.φ l) ∧ c'.1 = (mvpolyPolyCoeffDef_14 G (e.φ l))⁻¹ :=
      ⟨⟨_, (hT l).ge (.inl (.inl rfl))⟩, ⟨_, (hT l).ge (.inl (.inr rfl))⟩, rfl, rfl⟩
    have abelianHeightsDef_260 : mvpolyPolyCoeffDef_14 G₀ (e.φ l) = s l c := Subtype.ext (by
      rw [hs, d1, ← absMeasurableDef, ← hG, absMeasurableDef]
      rfl)
    have complexAnalyticDef_38 : s l c * s l c' = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, hs, hs, d1, d2, ← map_mul, mul_inv_cancel₀ linear_recurrence_eq_lem_500, map_one]
      rfl)
    have complexAnalyticDef_128 : (φ l ν u (s l c) : Ω) * φ l ν u (s l c') = 1 :=
      congrArg Subtype.val ((map_mul (φ l ν u) _ _).symm.trans ((congrArg (φ l ν u) complexAnalyticDef_38).trans (map_one (φ l ν u))))
    rw [absMeasurableDef, absMeasurableDef, abelianHeightsDef_260]
    exact MatrixLinearNs1486.val_iff_lem_340.2 ⟨left_ne_zero_of_mul_eq_one complexAnalyticDef_128, (polynomial_rings_eq_lem_4406 c).1,
      mem_of_eq_of_mem (inv_eq_of_mul_eq_one_right complexAnalyticDef_128) (show _ ∈ (O₂ : Set Ω) from (polynomial_rings_eq_lem_4406 c').1)⟩
  · obtain ⟨⟨v, M, M', v1, v2, v3⟩, -⟩ := core O (matrix_linear_eventually_lem_124 O hO)
    choose q' z c c1 matrix_linear_eq_lem_12938 using fun b => ld O (v b) (matrix_linear_eventually_lem_124 O hO)
    refine ArtinGaloisNs1132.artin_galois_prop_of_matrix_sum_lem_6 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun u => absurd u h⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (matrix_linear_eq_lem_12938 b D)).trans (ArtinGaloisNs96.artin_galois_eq_of_sum_lem_26 c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O.zero_mem
end ArtinGaloisNs714

theorem artin_galois_eq_lem_2644 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 → Spec → CoreArithmeticNs162 → PolynomialRingsNs920 → IsMvpolyPolyExistsPred170 → IsMatrixExistsPred236 → ConvexMeasureNs56 → PolynomialRingsStruct306 → PolynomialRingsStruct400 → IsPolynomialRingsExistsPred294 := by
  intro o complexAnalyticDef_42 sp IsConvexMeasureLePred102 core_arithmetic_eq_lem_10620 mvpolyPolyDef_182 ci pu gc matrix_linear_le_lem_1054 N n d K R R' J ι _ _ _ _ _ _ _ _ y G x j top lin_indep_exists_lem pt tr ge g matrix_det_prod_eq_lem_42
  obtain ⟨p, τ, ind, polynomial_rings_prop_lem_664, le⟩ := mvpolyPolyDef_182 n K R R' j (TensorLiouvilleNs172.artin_galois_prop_of_abs_lem pt.2) ge tr matrix_det_prod_eq_lem_42
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), polynomial_rings_prop_lem_664, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : mvpoly_poly_eq_lem τ i = 1 := Fin.cases (motive := fun i => mvpoly_poly_eq_lem τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold convexMeasureDef_624
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  obtain ⟨m, π, h_eq_hyp_8246, h⟩ := ArtinGaloisNs714.ideal_exists_of_prime_lem o complexAnalyticDef_42 sp IsConvexMeasureLePred102 core_arithmetic_eq_lem_10620 ci pu gc matrix_linear_le_lem_1054 (inst := AlgebraicClosure.instAlgebra K) (o.val_fld_2244 ℚ K)
    top lin_indep_exists_lem pt tr g matrix_det_prod_eq_lem_42 p0 ind polynomial_rings_prop_lem_664 le
  obtain ⟨r, f, linear_recurrence_eq_lem_96, hn⟩ := o.val_fld_4608 ℚ K p m τ π h_eq_hyp_8246
  refine ⟨p, r, τ, f, ind, linear_recurrence_eq_lem_96, polynomial_rings_prop_lem_664, fun O matrix_linear_eventually_lem_124 => hn O _ ?_⟩
  rintro O' rfl
  exact h O' matrix_linear_eventually_lem_124

end ProjectiveVarieties.B
