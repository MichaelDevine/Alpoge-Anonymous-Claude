module
public import Proofs.MatrixLinear.MatrixLinearNs172SumEqLin
public import Proofs.MatrixLinear.MatrixLinearNs172SumEqMvpoly
public import Proofs.ArtinGalois.LogCotangentWittSubspaceEq
public import Proofs.ArtinGalois.ArtinGaloisNs2158PolynomialRings248
public import Proofs.MatrixLinear.LogCotangentMatrixLinearLePart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs172
open MvPolynomial PolynomialRingsNs1216

variable (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_170 (hgen : S.ω.IsMvpolyPolyEqZeroPred o ζ) (Φ : S.ω.SchemesCurvesNs168 o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (h_mem_hyp_2364 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.CoreArithmeticNs62 K₀}
    (IsConvexMeasureExistsPred82 : S.abelianHeightsDef_224 Z = Set.univ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (x : Fin (S.r + 1) → L) (hx : S.ω.IsAbelianHeightsEqZeroPred8 b x) (D : Derivation S.E L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value_2 a b x D * aeval x (d a l) := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let N := Finset.univ.sup fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree
  choose polynomialRingsDef_188 h_step_hyp_60666 using fun a m => mvpoly_poly_eq_lem_2184 (d a m) b N
    (Finset.le_sup (f := fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree) (Finset.mem_univ (a, m)))
  obtain ⟨polynomialRingsDef_206, hxP⟩ : ∃ P : S.G.CoreArithmeticNs62 L, P.ConvexMeasureNs74 x :=
    CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨o₁, e, he, h_ne_zero_hyp_652⟩ : ∃ o₁ e, S.ω.IsAbelianHeightsEqZeroPred8 o₁ e ∧ (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e :=
    CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous _
  have h_diff_hyp : Z.Specialises S.E (0 : S.G.CoreArithmeticNs62 S.E) := by
    have : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 Z := by rw [IsConvexMeasureExistsPred82]; trivial
    exact this
  have h_mem_hyp_336 : Z.1.rep o₁ ≠ 0 := h_diff_hyp.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z) h_ne_zero_hyp_652 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, h_step_hyp_24272⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have h_eq_hyp_1896 : Z.ConvexMeasureNs74 w := h_step_hyp_24272 ▸ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z).smul (inv_ne_zero h_mem_hyp_336)
  have hwo : w o₁ = 1 := by simp [h_step_hyp_24272, h_mem_hyp_336]
  have hwc : S.ω.IsAbelianHeightsEqZeroPred8 o₁ w := ⟨he.1, hwo, fun i => h_eq_hyp_1896.mvpoly_poly_iff_lem_6 S.homogeneous i⟩
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_eq_hyp_1896 h_ne_zero_hyp_652 hwo he.2.1).1 h_diff_hyp
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  obtain ⟨CombinatoricsGraphNs324, h_le_hyp_12702, h_step_hyp_55994⟩ := MatrixLinearNs1694.matrix_linear_eq_of_inj_lem_50 i₀ i₁ hi 0 D
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) polynomialRingsDef_206).ConvexMeasureNs74 fun m => i₁ (x m) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).ConvexMeasureNs74 fun m => i₀ (w m) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_eq_hyp_1896
  generalize h_step_hyp_53260 : S.G.map S.homogeneous (i₁.restrictScalars S.k) polynomialRingsDef_206 = MatrixLinearNs612 at hX
  generalize h_eq_hyp_5796 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = MatrixLinearNs258 at hW
  have h_mem_hyp_1758 : S.abelianHeightsDef_224 (MatrixLinearNs612 - MatrixLinearNs258) = Set.univ := by
    obtain ⟨ex, hex⟩ := ArtinGaloisNs2158.artin_galois_eq_lem_2942 S polynomialRingsDef_206
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.Specialises S.E (ex - p) := by
      have : ex - p ∈ S.abelianHeightsDef_224 Z := by rw [IsConvexMeasureExistsPred82]; trivial
      exact this
    have := PolynomialRingsNs1216.PolynomialRingsNs1508.polynomial_rings_prop_of_inj_lem_60 S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [h_step_hyp_53260, h_eq_hyp_5796, sub_sub_cancel] at this
    exact this
  let h_eq_hyp_9634 := AlgebraicClosure K
  let h_step_hyp_32544 : S.E →ₐ[S.k] h_eq_hyp_9634 := IsAlgClosed.lift
  letI : Algebra S.E h_eq_hyp_9634 := h_step_hyp_32544.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E h_eq_hyp_9634 := IsScalarTower.of_algebraMap_eq fun c => (h_step_hyp_32544.commutes c).symm
  have h_step_hyp_52030 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K h_eq_hyp_9634 (ζ m)) q = algebraMap K h_eq_hyp_9634 (aeval ζ q) := fun q =>
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom S.k K h_eq_hyp_9634) ζ q
  have h_step_hyp_50690 : S.ω.IsAbelianHeightsEqZeroPred8 o fun m => algebraMap K h_eq_hyp_9634 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K h_eq_hyp_9634 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [h_step_hyp_52030, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, h_step_hyp_40950⟩ : ∃ P : S.G.CoreArithmeticNs62 h_eq_hyp_9634, P.ConvexMeasureNs74 fun m => algebraMap K h_eq_hyp_9634 (ζ m) :=
    CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_step_hyp_50690.2.2 ⟨o, h_step_hyp_50690.1, by simp [hgen.1.2.1]⟩
  have h_eq_hyp_1882 : (MatrixLinearNs612 - MatrixLinearNs258).Specialises S.E Z₁ := ArtinGaloisNs2158.polynomial_rings_prop_lem_248 S h_mem_hyp_1758 h_eq_hyp_9634 Z₁
  have h_step_hyp_23804 : (MatrixLinearNs612 - MatrixLinearNs258).1.rep o ≠ 0 :=
    h_eq_hyp_1882.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) h_step_hyp_40950 (by simp [hgen.1.2.1])
  obtain ⟨y, h_step_hyp_12596⟩ : ∃ y, y = ((MatrixLinearNs612 - MatrixLinearNs258).1.rep o)⁻¹ • (MatrixLinearNs612 - MatrixLinearNs258).1.rep := ⟨_, rfl⟩
  have h_eq_hyp_5614 : (MatrixLinearNs612 - MatrixLinearNs258).ConvexMeasureNs74 y := h_step_hyp_12596 ▸ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _).smul (inv_ne_zero h_step_hyp_23804)
  have hyo : y o = 1 := by simp [h_step_hyp_12596, h_step_hyp_23804]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval y q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_eq_hyp_5614 h_step_hyp_40950 hyo h_step_hyp_50690.2.1).1 h_eq_hyp_1882 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, h_step_hyp_52030] at h
    exact (map_eq_zero_iff _ (algebraMap K h_eq_hyp_9634).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval y q = 0 := by
    intro q hq
    obtain ⟨q', hq', matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_eq_lem_2184 q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (MatrixLinearNs612 - MatrixLinearNs258) q' _ hq' h0
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12 M y hyo, h_step_hyp_12596, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := matrix_linear_eq_of_mvpoly_poly_lem_486 ζ hgen.2.1 y h1 h2
  have hyb : y b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 h_mem_hyp_2364
  have hyc : ∀ m, y m / y b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have h_exists_hyp_348 : (MatrixLinearNs612 - MatrixLinearNs258).ConvexMeasureNs74 fun m => κ (ζ m / ζ b) := by
    have : (fun m => κ (ζ m / ζ b)) = (y b)⁻¹ • y := funext fun m => by
      rw [← hyc]
      simp [div_eq_inv_mul]
    rw [this]
    exact h_eq_hyp_5614.smul (inv_ne_zero hyb)
  have h_step_hyp_24328 : S.ω.IsAbelianHeightsEqZeroPred8 b fun m => κ (ζ m / ζ b) :=
    ⟨hb, show κ (ζ b / ζ b) = 1 by rw [div_self h_mem_hyp_2364, map_one], fun i => h_exists_hyp_348.mvpoly_poly_iff_lem_6 S.homogeneous i⟩
  have zmodDef_48 : ∀ a, S.ω.value_2 a b (fun m => κ (ζ m / ζ b)) (CombinatoricsGraphNs324.restrictScalars S.k) =
      i₁ (S.ω.value_2 a b x D) := by
    intro a
    have e1 := S.G.zmod_eq_lem_400 S.homogeneous a (CombinatoricsGraphNs324.restrictScalars S.k) h_exists_hyp_348 h_step_hyp_24328
    have e2 := S.G.abelian_heights_eq_lem_336 S.homogeneous (i₁.restrictScalars S.k) a (D.restrictScalars S.k)
      (CombinatoricsGraphNs324.restrictScalars S.k) (fun t => h_step_hyp_55994 t) polynomialRingsDef_206
    have matrix_linear_eq_lem_9940 := S.G.abelian_heights_eq_lem_336 S.homogeneous (i₀.restrictScalars S.k) a 0 (CombinatoricsGraphNs324.restrictScalars S.k)
      (fun t => by simpa using h_le_hyp_12702 t) Z
    have matrix_linear_eq_lem_662 : S.G.sum_eq_lem_32 S.homogeneous a (0 : Derivation S.k K₀ K₀) Z = 0 := by
      rw [S.G.zmod_eq_lem_400 S.homogeneous a _ h_eq_hyp_1896 hwc]
      simp [PolynomialRingsNs1216.value_2]
    rw [h_step_hyp_53260] at e2
    rw [h_eq_hyp_5796, matrix_linear_eq_lem_662, map_zero] at matrix_linear_eq_lem_9940
    rw [← e1, map_sub, e2, matrix_linear_eq_lem_9940, sub_zero, S.G.zmod_eq_lem_400 S.homogeneous a _ hxP hx]
    rfl
  have h_mem_hyp_3320 : (0 : S.G.CoreArithmeticNs62 L).ConvexMeasureNs74 fun m => algebraMap S.E L (e m) := by
    have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) h_ne_zero_hyp_652
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L polynomialRingsDef_206 (0 : S.G.CoreArithmeticNs62 L) x _ hxP h_mem_hyp_3320
  have hu : polynomialRingsDef_206.ConvexMeasureNs74 fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L polynomialRingsDef_206 (0 : S.G.CoreArithmeticNs62 L) x _ hxP h_mem_hyp_3320 j l₀ hjl
    have h' : (polynomialRingsDef_206 - 0).ConvexMeasureNs74 _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨c, hc, h_step_hyp_61118⟩ := hxP.artin_galois_ne_zero_lem_280 hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (D (x t)) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  let v : Fin S.ω.g → L := fun a => S.ω.value_2 a b x D
  let Q : MvPolynomial (Fin (S.r + 1)) L :=
    (J l * Λ b - Λ l * J b) * Λ b ^ N - Λ b ^ 2 * ∑ a, C (v a) * aeval Λ (polynomialRingsDef_188 a l)
  have h_eq_hyp_9734 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, polynomial_rings_eq_of_mvpoly_poly_lem_440 φ hφ, h_eq_hyp_9734]
  have key : ∀ (A : Type) [Field A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ Δ : Derivation S.k A A,
      (∀ t, Δ (φ (C t)) = φ (C (D t))) → (∀ s, Δ (φ (X s)) = 0) → φ (Λ b) ≠ 0 →
      φ Q = φ (Λ b) ^ (N + 2) * (Δ (φ (Λ l) / φ (Λ b)) -
        ∑ a, φ (C (v a)) * aeval (fun m => φ (Λ m) / φ (Λ b)) (d a l)) := by
    intro A _ _ φ hφ Δ h_step_hyp_33052 h_step_hyp_58372 polynomial_rings_eq_lem_496
    have matrix_eq_zero_lem_168 : ∀ m, φ (J m) = Δ (φ (Λ m)) := by
      intro m
      rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl,
        matrix_linear_prop_of_mvpoly_poly_lem_324 φ hφ Δ D h_step_hyp_33052 h_step_hyp_58372 x]
      simp only [J, map_sum, map_mul]
    have hq := sum_eq_of_mvpoly_poly_lem_96 Δ (fun m => φ (Λ m)) polynomial_rings_eq_lem_496 N (fun a => d a l) (fun a => polynomialRingsDef_188 a l)
      (fun a => h_step_hyp_60666 a l) (fun a => φ (C (v a))) l
    beta_reduce at hq
    rw [← hq]
    simp only [Q, map_sub, map_mul, map_pow, map_sum, matrix_eq_zero_lem_168, polynomial_rings_eq_of_mvpoly_poly_lem_440 φ hφ]
  let h_mvpoly_poly_hyp_100 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let h_step_hyp_54546 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have h_step_hyp_42788 : ∀ c : S.k, h_mvpoly_poly_hyp_100 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [h_mvpoly_poly_hyp_100, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have h_mvpoly_poly_hyp_50 : ∀ c : S.k, h_step_hyp_54546 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_step_hyp_54546]
  have val_fld_5846 : ∀ P : MvPolynomial (Fin (S.r + 1)) L, h_mvpoly_poly_hyp_100 P = 0 → h_step_hyp_54546 P = 0 := fun P hP =>
    matrix_linear_eq_zero_of_mvpoly_poly_lem_102 i₁ i₀ hi w e hwe P hP
  have h_step_hyp_21372 : ∀ m, h_step_hyp_54546 (Λ m) = c * x m := by
    intro m
    rw [hΛ L h_step_hyp_54546 h_mvpoly_poly_hyp_50]
    have := congrFun h_step_hyp_61118 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    have h_le_hyp_4608 : (Sum.elim (fun t => h_step_hyp_54546 (C (x t))) fun s => h_step_hyp_54546 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [h_step_hyp_54546]
    rw [h_le_hyp_4608]
  have h_step_hyp_37398 : ∀ m, h_mvpoly_poly_hyp_100 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M h_mvpoly_poly_hyp_100 h_step_hyp_42788]
    have h_le_hyp_4608 : (Sum.elim (fun t => h_mvpoly_poly_hyp_100 (C (x t))) fun s => h_mvpoly_poly_hyp_100 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [h_mvpoly_poly_hyp_100]
    rw [h_le_hyp_4608]
  have hcb : h_step_hyp_54546 (Λ b) = c := by rw [h_step_hyp_21372, hx.2.1, mul_one]
  have hMb : h_mvpoly_poly_hyp_100 (Λ b) ≠ 0 := fun h0 => hc (hcb ▸ val_fld_5846 _ h0)
  have h_step_hyp_57236 : h_mvpoly_poly_hyp_100 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := val_fld_5846 _ h0
    rw [hΛ L h_step_hyp_54546 h_mvpoly_poly_hyp_50] at this
    rw [← this]
    have h_le_hyp_4608 : (Sum.elim (fun t => h_step_hyp_54546 (C (x t))) fun s => h_step_hyp_54546 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [h_step_hyp_54546]
    rw [h_le_hyp_4608]
  have h_eq_hyp_98 : (MatrixLinearNs612 - MatrixLinearNs258).ConvexMeasureNs74 fun m => h_mvpoly_poly_hyp_100 (Λ m) := by
    have h := S.G.sound M MatrixLinearNs612 MatrixLinearNs258 _ _ hX hW j l₀ (by rw [← h_step_hyp_37398]; exact h_step_hyp_57236)
    have e' : (fun m => h_mvpoly_poly_hyp_100 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext h_step_hyp_37398
    rw [e']
    exact h
  obtain ⟨c', hc', hUy⟩ := h_eq_hyp_5614.artin_galois_ne_zero_lem_280 h_eq_hyp_98
  have h_step_hyp_3952 : ∀ m, h_mvpoly_poly_hyp_100 (Λ m) / h_mvpoly_poly_hyp_100 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hyc, congrFun hUy m, congrFun hUy b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc']
  have h_le_hyp_2852 : h_mvpoly_poly_hyp_100 Q = 0 := by
    rw [key M h_mvpoly_poly_hyp_100 h_step_hyp_42788 (CombinatoricsGraphNs324.restrictScalars S.k) (fun t => by simpa [h_mvpoly_poly_hyp_100] using h_step_hyp_55994 t)
      (fun s => by simpa [h_mvpoly_poly_hyp_100] using h_le_hyp_12702 (w s)) hMb]
    simp only [h_step_hyp_3952]
    have h_step_hyp_35444 : ∀ a, h_mvpoly_poly_hyp_100 (C (v a)) = S.ω.value_2 a b (fun m => κ (ζ m / ζ b)) (CombinatoricsGraphNs324.restrictScalars S.k) :=
      fun a => by rw [zmodDef_48 a]; simp [h_mvpoly_poly_hyp_100, v]
    simp only [h_step_hyp_35444]
    rw [← sum_eq_of_mvpoly_poly_lem_70 S.homogeneous Φ hb h_mem_hyp_2364 d hd κ (CombinatoricsGraphNs324.restrictScalars S.k) l, sub_self, mul_zero]
  have h_eq_hyp_9128 := val_fld_5846 Q h_le_hyp_2852
  rw [key L h_step_hyp_54546 h_mvpoly_poly_hyp_50 (D.restrictScalars S.k) (fun t => by simp [h_step_hyp_54546]) (fun s => by simp [h_step_hyp_54546])
    (by rw [hcb]; exact hc)] at h_eq_hyp_9128
  have hxq : ∀ m, h_step_hyp_54546 (Λ m) / h_step_hyp_54546 (Λ b) = x m := fun m => by
    rw [h_step_hyp_21372, hcb, mul_div_cancel_left₀ _ hc]
  simp only [hxq] at h_eq_hyp_9128
  rcases mul_eq_zero.1 h_eq_hyp_9128 with h | h
  · exact absurd ((pow_eq_zero_iff (by omega)).1 h) (by rw [hcb]; exact hc)
  · rw [sub_eq_zero] at h
    simpa [h_step_hyp_54546, v] using h

end Corollaries.LogCotangent.MatrixLinearNs172
