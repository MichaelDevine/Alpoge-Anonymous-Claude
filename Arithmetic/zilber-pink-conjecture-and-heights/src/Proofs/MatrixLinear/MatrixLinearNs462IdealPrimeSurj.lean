import Proofs.CoreArithmetic.MatrixLinearNs1292MatrixLinearMvpoly
import Proofs.MatrixLinear.USum8

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs462
open PureShimura PureShimura.L Matrix Finset PureShimuraBounds.PolynomialRingsNs274
open PureShimura.Top.U hiding CoreArithmeticNs3798
open PureShimura.W (coreArithmeticDef_224)
section
open Complex PureShimura.Lie
theorem ideal_prime_surj_exists_lem : IsMatrixExistsPred244 := by
  rintro n m L L' α J J' E r A U P h matrix_eq_zero_lem_168 ne _ rfl
  have b : ∀ x y, matrix_linear_le_of_matrix_lem_2 L' ℂ (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ x) (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ y) = mvpolyPolyMvpolyDef_106 ℂ α *ᵥ matrix_linear_le_of_matrix_lem_2 L ℂ x y := fun x y => ((MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ h).matrix_linear_le_of_matrix_lem_2 x y).symm
  have j : ∀ y, matrix_linear_le_of_matrix_lem_2 L' ℂ (mvpoly_poly_eq_lem_10 J') (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ y) = mvpolyPolyMvpolyDef_106 ℂ α *ᵥ matrix_linear_le_of_matrix_lem_2 L ℂ (mvpoly_poly_eq_lem_10 J) y := fun y => by
    have q : mvpolyPolyMvpolyDef_106 ℂ α = (submoduleMatrixMatrixDef_2 α).map ofRealHom := Matrix.ext fun _ _ => by simp [mvpolyPolyMvpolyDef_106, submoduleMatrixMatrixDef_2]
    have := congrArg (fun M => M.map ofRealHom) matrix_eq_zero_lem_168
    simp only [Matrix.map_mul, ← q] at this
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, mulVec_mulVec, matrix_eq_lem_400, matrix_eq_lem_400]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : IsPolynomialRingsEqPred490 n ℂ, (∀ k, v k ∈ E) → ∀ k, (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (mvpolyPolyMvpolyDef_106 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => mvpolyPolyMvpolyDef_106 ℂ α *ᵥ P.e i, fun i => mvpolyPolyMvpolyDef_106 ℂ α *ᵥ P.f i, P.c, P.μ, P.matrix_linear_le_lem_378, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · rw [matrix_linear_le_lem_32, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [sumDef_8, j, P.matrix_linear_eq_lem_5466, mulVec_smul]
  · rw [b, b, sumDef_8, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (submodule_mem_lem_272 (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (sumDef_8 σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (sumDef_8 σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [sumDef_8, b]
    exact P.polyIdealPrimeDef _ (c W a) u σ k l
  · simp only [sumDef_8, b, a k l, mulVec_zero, and_self]
end
variable {F G : Sc} {R n m k : ℕ} {σ τ : Type}
theorem artinGaloisDef_56 {β : Matrix (Fin n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin n) ℚ} (b : β' * β = 1) : β.rank = m ∧ m ≤ n :=
  have := β.rank_le_width.antisymm (((Fintype.card_fin m).ge.trans ((congrArg rank b).trans rank_one).ge).trans (rank_mul_le_right β' β))
  ⟨this, this.ge.trans β.rank_le_height⟩
theorem polynomial_rings_prop_of_matrix_det_lem_6 (D : PolynomialRingsNs280) {β : Matrix (Fin D.n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin D.n) ℚ} (a : β * β' = 1) (b : β' * β = 1)
    (h : ∀ i k j, ∃ z : ℤ, (z : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k) :
    ∃ (L : MatrixMatrixSumStruct m) (p : _), PolynomialRingsNs280.MatrixLinearNs62 ⟨m, L, submoduleMatrixMatrixDef_2 β' *ᵥ D.y₀, p⟩ D β ∧ D.MatrixLinearNs62 ⟨m, L, _, p⟩ β' ∧ coreArithmeticDef_224 β (submoduleMatrixMatrixDef_2 β' *ᵥ D.y₀) = D.y₀ ∧
      Top.U.CoreArithmeticNs3798 L D.L β' β ∧ ∀ i k j, (L.c i k j : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := by
  choose c hc using h
  let Φ : IsPolynomialRingsEqPred490 m ℚ →ₗ[ℚ] CoreArithmeticNs1920 m ℚ := ⟨⟨fun x => β' * ad D.L ℚ (β *ᵥ x) * β, fun x y => by
    rw [mulVec_add, matrix_linear_eq_lem_7480, Matrix.mul_add, Matrix.add_mul]⟩, fun t x => by
      simp only [mulVec_smul, matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
  let P := (Int.castRingHom ℚ).mapMatrix (m := Fin m)
  have p : ∀ i, P (of (c i)) = Φ (Pi.single i 1) := fun i => Matrix.ext fun k j => (hc i k j).trans (by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl)
  have s : ∀ x : IsPolynomialRingsEqPred490 m ℚ, ∑ i, x i • P (of (c i)) = β' * ad D.L ℚ (β *ᵥ x) * β := fun x => by
    simp only [p, ← map_smul, ← map_sum]; exact congrArg Φ (pi_eq_sum_univ' x).symm
  have p' : ∀ i, P (of (c i)) = β' * ad D.L ℚ (β *ᵥ Pi.single i 1) * β := p
  have u : ∀ w, β *ᵥ β' *ᵥ w = w := fun w => by rw [mulVec_mulVec, a, one_mulVec]
  obtain ⟨L, rfl⟩ : ∃ L : MatrixMatrixSumStruct m, L.c = c := ⟨⟨fun i => of (c i), fun i j k => Int.cast_injective (α := ℚ) (by
    rw [of_apply, of_apply, Int.cast_neg, hc, hc, matrix_eq_lem_1910, mulVec_neg, Pi.neg_apply]), fun i j =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective (by
        change P _ = P _
        simp only [map_sub, map_mul, map_sum, map_zsmul, of_apply, ← Int.cast_smul_eq_zsmul ℚ, hc]
        rw [s, u, matrix_linear_eq_lem_4996, p', p']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul])⟩, rfl⟩
  replace s : ∀ x, ad L ℚ x = β' * ad D.L ℚ (β *ᵥ x) * β := s
  have s1 : Top.U.CoreArithmeticNs3798 D.L L β β' := ⟨b, fun x => by simp only [s, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul, Matrix.mul_one],
    fun x => by rw [s, u, Matrix.mul_assoc _ β, a, Matrix.mul_one]⟩
  have s2 : Top.U.CoreArithmeticNs3798 L D.L β' β := ⟨a, fun x => by rw [s, u], s1.logHeightFinrankDef_2⟩
  have e : submoduleMatrixMatrixDef_2 β *ᵥ submoduleMatrixMatrixDef_2 β' *ᵥ D.y₀ = D.y₀ := (s2.matrix_det_eq_lem_2 ℝ).coreArithmeticDef_34 _
  have d := (artinGaloisDef_56 b).2.antisymm (artinGaloisDef_56 a).2
  have q := (s1.matrix_det_eq_lem_2 ℝ).IsConvexMeasureExistsPred2 D.mem
  exact ⟨L, q, ⟨(artinGaloisDef_56 b).1, d, Top.U.CoreArithmeticNs3798.hom (D := ⟨m, L, _, q⟩) s2 e⟩, ⟨(artinGaloisDef_56 a).1, d.symm, Top.U.CoreArithmeticNs3798.hom (F := ⟨m, L, _, q⟩) s1 rfl⟩, e, s2, hc⟩
theorem matrixMatrixDef_106 {z : ℤ} {x : ℚ} (e : (z : ℚ) = x) (h : PolynomialRingsNs410 R x) : |z| ≤ R := abs_le_lem_750 (polynomial_rings_eq_of_coeff_lem_18 (Int.castRingHom ℚ) Int.cast_injective (e.symm ▸ h :))
theorem coeff_eq_lem_6 (h : n ≤ R) : Fintype.card (Fin n) ≤ R := (Fintype.card_fin n).trans_le h
variable (l : SumStruct4 F) (b : ContainsSpecialLinear R) (c : n ≤ R)
include l b c
theorem co {J : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] τ → ℂ} (i : Function.Injective J) (h : ∀ a, LinearRecurrenceNs128 R (J (Pi.single a 1))) {x} (s : LinearRecurrenceNs128 R (J x)) : LinearRecurrenceNs128 (F R) x := by
  have e : ∀ x : IsPolynomialRingsEqPred490 n ℚ, (of fun t a => J (Pi.single a 1) t) *ᵥ (fun a => (x a : ℂ)) = J x := fun x => funext fun t => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  obtain ⟨y, p, q⟩ := (l R _ τ _ _ ⊤ b (coeff_eq_lem_6 c) (fun t a => h a t) s).2 x (e x)
  exact i ((e y).symm.trans p) ▸ q
theorem cont_eq_zero_lem {M : Matrix τ (Fin n) ℂ} (i : Function.Injective M.mulVec) (h : CoreArithmeticNs3798 R M) {x} (s : LinearRecurrenceNs128 R (M *ᵥ x)) : LinearRecurrenceNs128 (F R) x :=
  let ⟨_, p, q, _⟩ := ((l R _ τ M _ ⊤ b (coeff_eq_lem_6 c) h s).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  i p ▸ q
omit b c
theorem matrix_linear_eq_lem_342 {L : MatrixMatrixSumStruct n} (s : PolynomialRingsNs1906 R L) {J} (p : J ∈ matrix_linear_nonempty_lem_12 L) {w} (h : CoreArithmeticNs3798 R (ad L ℂ w)) : LinearRecurrenceNs128 (F R) w := by
  have e : ∀ w (t : Fin n × Fin n), ((of fun (t : Fin n × Fin n) i => (L.c i t.1 t.2 : ℂ)) *ᵥ w) t = ad L ℂ w t.1 t.2 := fun w t => by
    simp [mulVec, dotProduct, ad, Matrix.sum_apply, mul_comm]
  exact cont_eq_zero_lem l s.1 s.2.1 (fun x y q => matrix_inj_exists_lem p (Matrix.ext fun i j => (e x (i, j)).symm.trans ((congrFun q _).trans (e y (i, j)))))
    (fun t i => polynomial_rings_le_of_abs_lem_8 (s.2.2 _ _ _) (polynomial_rings_eq_lem_4406 s.1)) fun t => (e w t).symm ▸ h _ _
theorem rel (h : ArtinGaloisNs3068 F G) (bs : IsMvpolyPolySumExistsPred10 F) : MvpolyPolyStruct108 G := by
  intro D R k N j v b hk hN mvpolyPolyAbsDef_78 matrix_linear_le_of_matrix_lem_2 sp matrix_linear_le_lem_2338 Λ
  have g := h.1
  let J : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Fin k × Fin k → ℂ := LinearMap.pi fun p => entryLinearMap ℚ ℂ p.1 p.2 ∘ₗ j
  have h_step_hyp_63304 : Function.Injective J := fun x y e => mvpolyPolyAbsDef_78 (Matrix.ext fun p q => congrFun e (p, q))
  obtain ⟨m, hm, B, artin_galois_le_lem_508⟩ := bs (F R) _ (J '' Set.range v) (abs_lt_lem_418 g b) ((Fintype.card_prod _ _).trans_le ((tensor_liouville_le_lem_8 (coeff_eq_lem_6 hk) (coeff_eq_lem_6 hk)).trans
    (artin_galois_le_lem_2222 g b (k := 1)))) (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ p; exact polynomial_rings_le_lem_1476 (matrix_linear_le_lem_2338 a _ _) (witt_subspace_le_of_fin_place_ideal_lem_2 g R))
  have matrix_linear_eq_lem_10958 : Submodule.span ℤ (J '' Set.range v) = Λ.map (J.restrictScalars ℤ) := Submodule.span_image (J.restrictScalars ℤ)
  choose u u1 core_arithmetic_eq_lem_20322 using fun i => matrix_linear_eq_lem_10958.le (B i).2
  have h_exists_hyp_290 : ∀ x ∈ Λ, ∃ z : IsPolynomialRingsEqPred490 m ℤ, x = ∑ i, (z i : ℚ) • u i := fun x p => ⟨B.repr ⟨J x, matrix_linear_eq_lem_10958.ge ⟨x, p, rfl⟩⟩, h_step_hyp_63304 (by
    have := congrArg Subtype.val (B.sum_repr ⟨J x, matrix_linear_eq_lem_10958.ge ⟨x, p, rfl⟩⟩)
    rw [AddSubmonoidClass.coe_finset_sum] at this
    rw [map_sum]
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul]; exact congrArg (B.repr _ i • ·) (core_arithmetic_eq_lem_20322 i).symm))⟩
  have li : LinearIndependent ℚ u := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (.of_comp (J.restrictScalars ℤ)
    ((funext core_arithmetic_eq_lem_20322 : _ ∘ u = Submodule.subtype _ ∘ B) ▸ B.linearIndependent.map' _ (Submodule.ker_subtype _)))
  let C := (Module.Basis.mk li (sp.trans (Submodule.span_le.2 fun x p => (h_exists_hyp_290 x (Submodule.subset_span p)).elim fun z e =>
    e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))).equivFun
  obtain ⟨β, β', a, a', eβ⟩ : ∃ (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), β * β' = 1 ∧ β' * β = 1 ∧
      ∀ z, β *ᵥ z = ∑ i, z i • u i :=
    ⟨LinearMap.toMatrix' C.symm.toLinearMap, LinearMap.toMatrix' C.toLinearMap, by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp, fun z => by simp [C, LinearMap.toMatrix'_mulVec]⟩
  have e1 : ∀ i, β *ᵥ Pi.single i 1 = u i := fun i => by simp [eβ, Pi.single_apply]
  have key : ∀ (t : ℕ) (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), 2 ≤ t → β * β' = 1 → β' * β = 1 →
      (∀ i, CoreArithmeticNs3798 (F^[t] R) (j (β *ᵥ Pi.single i 1))) →
      (∀ x, CoreArithmeticNs3798 (F (F (F^[t] R))) (j x) → LinearRecurrenceNs128 (F^[3 + t] R) (β' *ᵥ x)) ∧
        ∀ i i', LinearRecurrenceNs128 (F^[3 + t] R) (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) := fun t β β' o a a' s => by
    have c := artin_galois_le_lem_900 g b t
    have w := (witt_subspace_le_of_fin_place_ideal_lem_2 g (F^[t] R)).trans (witt_subspace_le_of_fin_place_ideal_lem_2 g _)
    have kt := coeff_eq_lem_6 (hk.trans (up g R 0 t))
    rw [Function.iterate_add_apply]
    refine (and_iff_left_of_imp fun q i i' => q _ fun p p' => ?_).2 fun x q => co (F := F) l (abs_lt_lem_418 g (abs_lt_lem_418 g c)) (hm.trans ((up g R 2 t).trans w))
      (J := J ∘ₗ β.mulVecLin) (h_step_hyp_63304.comp (Function.LeftInverse.injective (g := β'.mulVec) fun z => by
        rw [mulVecLin_apply, mulVec_mulVec, a', one_mulVec])) (fun i p => polynomial_rings_le_lem_1476 (s i _ _) w) fun p => ?_
    · rw [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, a, one_mulVec]; exact q _ _
    · rw [matrix_linear_le_of_matrix_lem_2]; exact artin_galois_eq_lem_6822 g (abs_lt_lem_418 g c) (coeff_exists_lem_14 g c kt (s i) (s i') p p') (coeff_exists_lem_14 g c kt (s i') (s i) p p')
  have s0 : ∀ i, CoreArithmeticNs3798 (F^[2] R) (j (β *ᵥ Pi.single i 1)) := fun i p q => by
    rw [e1]; exact (congrArg (PolynomialRingsNs410 _) (congrFun (core_arithmetic_eq_lem_20322 i) (p, q))).mpr (artin_galois_le_lem_508 i (p, q))
  obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d : ℕ, d ≠ 0 ∧ d ≤ F^[6] R ∧ (∀ i k i', ∃ z : ℤ, (z : ℚ) = d *
      (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) k) ∧ ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → d = 1) := by
    by_cases q : ∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ
    · refine ⟨1, one_ne_zero, polynomial_rings_eq_lem_4406 (artin_galois_le_lem_900 g b 6), fun i k i' => ?_, fun _ => rfl⟩
      obtain ⟨z, e⟩ := h_exists_hyp_290 _ (q _ (u1 i) _ (u1 i'))
      exact ⟨z k, by rw [e1, e1, e, ← eβ, mulVec_mulVec, a', one_mulVec, Nat.cast_one, one_mul]⟩
    · refine ⟨_, (F^[5] R).factorial_ne_zero, (polynomial_rings_le_lem_838 _).trans (artin_galois_le_lem_2222 (F := F) g (artin_galois_le_lem_900 g b 5) (k := 1)), fun i k i' => ?_, fun p => absurd p q⟩
      have := (key 2 β β' le_rfl a a' s0).2 i i' k
      generalize (β' *ᵥ _) k = x at this
      obtain ⟨t, e⟩ := Nat.dvd_factorial x.den_pos ((K.CoreArithmeticNs186.norm_le_lem_130 _ _ (coeff_ne_zero_lem_18 (Rat.castHom ℂ) this)).2.2.2.2.2.2 x rfl).1
      exact ⟨t * x.num, by rw [e]; push_cast; rw [← x.den_mul_eq_num]; ring⟩
  have core_arithmetic_le_lem_3474 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0
  have a1 : (d : ℚ) • β * ((d : ℚ)⁻¹ • β') = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ core_arithmetic_le_lem_3474, a]
  have a2 : (d : ℚ)⁻¹ • β' * ((d : ℚ) • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ core_arithmetic_le_lem_3474, a']
  have s1 : ∀ i, CoreArithmeticNs3798 (F^[7] R) (j (((d : ℚ) • β) *ᵥ Pi.single i 1)) := fun i p q => by
    rw [smul_mulVec, map_smul, Matrix.smul_apply, Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
    exact artin_galois_eq_lem_796 (F := F) g (artin_galois_le_lem_900 g b 6) (polynomial_rings_le_of_abs_lem_8 ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 d1)) (polynomial_rings_eq_lem_4406 (artin_galois_le_lem_900 g b 6))) (polynomial_rings_le_lem_1476 (s0 i p q) (up g R 2 6))
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key 7 _ _ (by omega) a1 a2 s1
  obtain ⟨L, p, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, y, -, hc⟩ := polynomial_rings_prop_of_matrix_det_lem_6 D a1 a2 fun i k i' => by
    simpa only [smul_mulVec, matrix_linear_eq_zero_lem_1314, mulVec_smul, inv_smul_smul₀ core_arithmetic_le_lem_3474, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ core_arithmetic_le_lem_3474,
      mul_inv_cancel_left₀ core_arithmetic_le_lem_3474] using d2 i k i'
  refine ⟨_, _, _, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, a1, y, PolynomialRingsNs1906.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 10) ⟨artin_galois_le_lem_900 g b _, hm.trans (up g R 2 10), fun i k i' => matrixMatrixDef_106 (hc i k i') (linear_recurrence_eq_lem_500 i i' k)⟩,
    fun x q => (linear_recurrence_eq_lem_486 x (q.mono (up g R 0 9))).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 10), fun i => (s1 i).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 7), fun q x => ?_⟩
  simp only [d3 q, Nat.cast_one, one_smul, eβ]
  exact ⟨h_exists_hyp_290 x, fun ⟨z, e⟩ => e ▸ sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℚ (z i) (u i)).symm ▸ Λ.smul_mem _ (u1 i)⟩
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs462
