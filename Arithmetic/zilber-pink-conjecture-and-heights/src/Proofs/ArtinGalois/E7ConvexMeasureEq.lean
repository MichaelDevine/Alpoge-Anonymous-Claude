import Proofs.ArtinGalois.E7CoreArithmeticInj
import Proofs.MatrixLinear.MatrixLinearNs2018CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module NumberField
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrix_inj_eq_lem_4 matrix_linear_eq_of_matrix_lem_974)
open scoped PureShimura.E.MatrixLinearNs1720
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {F : Type} [Field F] [NumberField F] {D₀ D : PolynomialRingsNs280} {α β : MatrixLinearNs898 D₀ D} {y : IsPolynomialRingsEqPred490 D₀.n ℝ} {U : MatrixLinearNs1520 D.n}
theorem convex_measure_eq_lem_3074 (a : MatrixLinearNs2806 D₀.L D.L α) (b : MatrixLinearNs2806 D₀.L D.L β) (e : coreArithmeticDef_224 α y = coreArithmeticDef_224 β y) : ∀ x ∈ D₀.submoduleDef_14 y, α *ᵥ x = β *ᵥ x :=
  sInf_le (s := {U | D₀.Sub U ∧ y ∈ matrixLinearDef_666 U}) (a := LinearMap.eqLocus α.mulVecLin β.mulVecLin) ⟨fun x u z v =>
    show α *ᵥ _ = β *ᵥ _ by rw [a.matrix_linear_le_of_matrix_lem_2, b.matrix_linear_le_of_matrix_lem_2, show α *ᵥ x = β *ᵥ x from u, show α *ᵥ z = β *ᵥ z from v],
    matrix_linear_iff_lem_1258.2 fun φ => (matrix_iff_lem_134 φ α y).symm.trans ((congrArg _ e).trans (matrix_iff_lem_134 φ β y))⟩
theorem matrix_linear_iff_lem_158 (f : Top.PolynomialRingsNs232 D U) {V : MatrixLinearNs1520 D.n} (h : ∀ ω ∈ coeff_eq_lem_6 D.L ℚ, ∀ x ∈ U, ω *ᵥ x ∈ V) (v : IsPolynomialRingsEqPred490 D.n ℚ) : v ∈ V :=
  (f.2.trans (Submodule.span_le.2 fun _ ⟨ω, w, x, u, e⟩ => e ▸ h ω (mvpoly_poly_eq_lem_914.2 w) x u)) trivial
theorem zmod_eq_lem_400 {U₀ : MatrixLinearNs1520 D₀.n} (f : Top.PolynomialRingsNs232 D₀ U₀) (e : ∀ x ∈ U₀, α *ᵥ x = β *ᵥ x)
    (c : ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D₀, ∃ ω' : CoreArithmeticNs1920 D.n ℚ, α * ω = ω' * α ∧ β * ω = ω' * β) : α = β :=
  ext_iff_mulVec.2 (matrix_linear_iff_lem_158 f (V := LinearMap.eqLocus α.mulVecLin β.mulVecLin) fun ω w x u => show α *ᵥ _ = β *ᵥ _ by
    obtain ⟨ω', p, q⟩ := c ω (mvpoly_poly_eq_lem_914.1 w)
    rw [mulVec_mulVec, mulVec_mulVec, p, q, ← mulVec_mulVec, e x u, mulVec_mulVec])
theorem zmod_eq_lem_180 (f : Top.PolynomialRingsNs232 D U) (K : Type) [Field K] [CharZero K] : ∃ (A : CoreArithmeticNs1920 D.n ℚ) (G : CoreArithmeticNs1920 D.n K →ₗ[K] CoreArithmeticNs1920 D.n K),
    (∀ a, A *ᵥ a ∈ U) ∧ ∀ g ∈ mvpolyPolyDef_42 D.L K, G (g * mvpolyPolyMvpolyDef_106 K A) = g := by
  obtain ⟨A, A1, A2⟩ := IsMatrixLinearLePred72 U
  choose φ h using fun j => linear_recurrence_mem_lem_136 (V := matrix_linear_exists_lem_470 D.L (mvpolyPolyMvpolyDef_106 K A)) (fun v => submodule_mem_lem_290 (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294]
    exact tendsto_ne_zero_lem_4 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w)) _) v (f.2 trivial)) (Pi.single j 1)
  exact ⟨A, (transposeLinearEquiv _ _ K _).toLinearMap ∘ₗ (ofLinearEquiv K).toLinearMap ∘ₗ LinearMap.pi φ, A1, fun g q =>
    Matrix.ext fun p j => (congrFun (h j g (polynomial_rings_iff_lem_98.1 q)) p).trans (by simp)⟩
theorem absDef_28 (polynomial_rings_iff_lem_218 : Top.PolynomialRingsNs232 D U) (f : IsPolynomialRingsEqPred490 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℚ) (h1 : ∀ x ∈ U, ∀ z ∈ U, ad D.L ℚ (f x) *ᵥ z = ad D.L ℚ x *ᵥ f z)
    (h2 : ∀ x ∈ U, ∀ z ∈ U, f (ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ f z) : ∃ c ∈ coeff_eq_lem_6 D.L ℚ, ∀ x ∈ U, c *ᵥ x = f x := by
  choose g hg using matrix_linear_iff_lem_158 polynomial_rings_iff_lem_218 (V := ⟨⟨⟨{v | ∃ w, ∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z}, fun ⟨w, p⟩ ⟨w', q⟩ =>
    ⟨w + w', fun z u => by rw [matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, add_mulVec, add_mulVec, p z u, q z u]⟩⟩, 0, fun z _ => by simp [sum_eq_zero_lem_176]⟩,
    fun c _ ⟨w, p⟩ => ⟨c • w, fun z u => by rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_mulVec, p z u]⟩⟩) fun ω w x u =>
      ⟨ω *ᵥ f x, fun z v => by rw [submodule_matrix_mem_lem_6 w, submodule_matrix_mem_lem_6 w, ← mulVec_mulVec, ← mulVec_mulVec, h1 x u z v]⟩
  have u : ∀ v w, (∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z) → g v = w := fun v w p => matrix_inj_exists_lem D.mem (ext_iff_mulVec.2
    (matrix_linear_iff_lem_158 polynomial_rings_iff_lem_218 (V := LinearMap.eqLocus (ad D.L ℚ (g v)).mulVecLin (ad D.L ℚ w).mulVecLin) fun ω c z q =>
      (matrix_eq_lem_2606 c _ _).symm.trans ((congrArg _ ((hg v z q).trans (p z q).symm)).trans (matrix_eq_lem_2606 c _ _))))
  have l : IsLinearMap ℚ g := ⟨fun a b => u _ _ fun z q => by rw [matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, add_mulVec, add_mulVec, hg a z q, hg b z q],
    fun c a => u _ _ fun z q => by rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_mulVec, hg a z q]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' g) *ᵥ z = g z := LinearMap.toMatrix'_mulVec _
  generalize LinearMap.toMatrix' (l.mk' g) = c at e
  refine ⟨c, mvpoly_poly_eq_lem_914.2 (matrix_linear_iff_lem_158 polynomial_rings_iff_lem_218 (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ c ∘ₗ matrixDef_478 D.L ℚ) (LinearMap.mulRight ℚ c ∘ₗ matrixDef_478 D.L ℚ))
    fun ω w x q => show c * ad D.L ℚ _ = ad D.L ℚ _ * c from ext_iff_mulVec.2 fun v => ?_), fun x q => (e x).trans (u _ _ (h1 x q))⟩
  rw [submodule_matrix_mem_lem_6 w]
  simp only [← mulVec_mulVec, e]
  refine u _ _ fun z r => ?_
  simp only [submodule_matrix_mem_lem_6 w, matrix_linear_eq_lem_4996, ← mulVec_mulVec, sub_mulVec]
  rw [hg v z r, hg v _ (polynomial_rings_iff_lem_218.1 x q z r), h2 x q z r]
variable {l : ℕ} [Fact l.Prime] {ι : MatrixLinearNs898 D₀ D} {ω : F →+* CoreArithmeticNs1920 D.n ℚ} {e : CoreArithmeticNs1920 D₀.n F} {P : CombinatoricsGraphNs978 D₀.n D.n F} {j : F →+* IsAbsIffPred30 l}
  {ε : CoreArithmeticNs1920 D.n ℚ_[l]}
theorem CoreArithmeticInjNs2.det_card_le_of_matrix_lem_40 (h : CoreArithmeticInjNs2 ι ω e P) (polynomial_rings_iff_lem_218 : Top.PolynomialRingsNs232 D U) {z} (n : D.ArtinGaloisNs1668 U z) (t : U ≠ ⊤) : ∃ F₄ : Subfield F, F₄ ≠ ⊤ ∧
    ∀ i j : F →+* IsAbsIffPred30 l, (∀ a ∈ F₄, i a = j a) → ∃ Θ : CoreArithmeticNs1920 D₀.n (IsAbsIffPred30 l), ∀ u ∈ U, core_arithmetic_ne_zero_lem_632 P j (matrix_linear_eq_lem_11738 u) = Θ *ᵥ core_arithmetic_ne_zero_lem_632 P i (matrix_linear_eq_lem_11738 u) := by
  let A : Subalgebra ℚ F :=
    { carrier := {b | ∀ u ∈ U, ω b *ᵥ u ∈ U}
      mul_mem' := fun p q u v => by rw [map_mul, ← mulVec_mulVec]; exact p _ (q u v)
      add_mem' := fun p q u v => by rw [map_add, add_mulVec]; exact add_mem (p u v) (q u v)
      algebraMap_mem' := fun q u v => by
        rw [ω.map_rat_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact U.smul_mem q v }
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  let ρ := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin D.n)
  have convexMeasureDef_652 : ∀ b x, ρ (ω b *ᵥ x) = b • ρ x := fun b x => show P *ᵥ polynomialRingsDef_1212 F _ = b • P *ᵥ polynomialRingsDef_1212 F x by
    rw [← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, h.om, smul_mulVec]
  have pr : ∀ b, ∃ c : E, ∀ u ∈ U, ∀ x ∈ U, (ω c *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = (ω b *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x := fun b => by
    choose p p1 p2 using complex_analytic_exists_of_submodule_lem U fun w u => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 n u
    simp only [sub_dotProduct, sub_eq_zero] at p2
    have q : ∀ x ∈ U, ∀ z, p (ω b *ᵥ ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ p (ω b *ᵥ z) := fun x u z => sub_eq_zero.1 (WittSubspaceNs26.matrix_linear_eq_zero_lem_812 n
      (sub_mem (p1 _) (polynomial_rings_iff_lem_218.1 x u _ (p1 _))) fun a v => by
        rw [sub_dotProduct, ← p2 _ a v, matrix_eq_lem_2606 (h.core_arithmetic_eq_lem_3926 b), matrix_eq_lem_1636, matrix_eq_lem_1636, ← p2 _ _ (polynomial_rings_iff_lem_218.1 x u a v), sub_self])
    obtain ⟨c, m, r⟩ := absDef_28 polynomial_rings_iff_lem_218 (fun x => p (ω b *ᵥ x)) (fun x u z v => by
      rw [matrix_eq_lem_1910, ← q z v, ← q x u]
      exact sub_eq_zero.1 (WittSubspaceNs26.matrix_linear_eq_zero_lem_812 n (sub_mem (neg_mem (p1 _)) (p1 _)) fun a w => by
        rw [sub_dotProduct, neg_dotProduct, ← p2 _ a w, ← p2 _ a w, matrix_eq_lem_1910 x, mulVec_neg, neg_dotProduct, sub_self])) fun x u z _ => q x u z
    obtain ⟨c, rfl⟩ := h.cen.ge (mvpoly_poly_eq_lem_914.1 m)
    exact ⟨⟨c, fun u v => (r u v).symm ▸ p1 _⟩, fun u v x w => by rw [r u v, ← p2 _ x w]⟩
  choose c hc using pr
  let M : Submodule E (IsPolynomialRingsEqPred490 D₀.n F) := ⟨(U.map ρ).toAddSubmonoid, fun b _ ⟨u, v, q⟩ => ⟨_, b.2 u v, q ▸ convexMeasureDef_652 b u⟩⟩
  let B := finBasis E M
  choose u u1 core_arithmetic_eq_lem_20322 using fun k => (B k).2
  let N : CombinatoricsGraphNs978 D₀.n _ F := (Matrix.of fun k => (B k).1)ᵀ
  have matrixDef_726 : ∀ b, N *ᵥ b = ∑ k, b k • (B k).1 := fun b => funext fun a => by simp [N, mulVec, dotProduct, mul_comm]
  obtain ⟨Q, q⟩ := N.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun b z => funext fun k => by_contra fun matrix_linear_eq_lem_4104 => by
    have matrix_linear_mem_lem_1776 : ∑ m, ω ((b k)⁻¹ * b m) *ᵥ u m = 0 := h.lt.inj _ (show ρ _ = 0 by
      simp only [map_sum, convexMeasureDef_652, core_arithmetic_eq_lem_20322, mul_smul, ← Finset.smul_sum, ← matrixDef_726]
      exact (congrArg _ z).trans (smul_zero _))
    have matrix_linear_ne_zero_lem_38 : ∑ m, ω (c ((b k)⁻¹ * b m)) *ᵥ u m = 0 := WittSubspaceNs26.matrix_linear_eq_zero_lem_812 n (sum_mem fun m _ => (c _).2 _ (u1 m)) fun a w => by
      rw [sum_dotProduct, Finset.sum_congr rfl fun m _ => hc _ _ (u1 m) a w, ← sum_dotProduct, matrix_linear_mem_lem_1776, zero_dotProduct]
    have matrix_linear_mem_lem_616 := Fintype.linearIndependent_iff.1 B.linearIndependent (fun m => c ((b k)⁻¹ * b m)) (Subtype.ext (by
      have := congrArg ρ matrix_linear_ne_zero_lem_38
      simp only [map_sum, convexMeasureDef_652, core_arithmetic_eq_lem_20322, map_zero] at this
      rw [Submodule.coe_sum]
      exact this)) k
    rw [inv_mul_cancel₀ matrix_linear_eq_lem_4104] at matrix_linear_mem_lem_616
    refine B.ne_zero k (Subtype.ext ((core_arithmetic_eq_lem_20322 k).symm.trans ((congrArg ρ (WittSubspaceNs26.matrix_linear_eq_zero_lem_812 n (u1 k) fun a w => ?_)).trans (map_zero ρ))))
    rw [← one_mulVec (u k), ← map_one ω, ← hc 1 _ (u1 k) a w, matrix_linear_mem_lem_616, ZeroMemClass.coe_zero, map_zero, zero_mulVec, zero_dotProduct])
  refine ⟨E.toSubfield, fun z => t (Submodule.eq_top_iff'.2 (matrix_linear_iff_lem_158 polynomial_rings_iff_lem_218 fun X w x v => ?_)), fun i j s =>
    ⟨N.map j * (LinearMap.toMatrix' Q).map i, fun x v => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := h.cen.ge (mvpoly_poly_eq_lem_914.1 w)
    exact z.ge (Subfield.mem_top b) x v
  · have r : ρ x = N *ᵥ fun k => (B.repr ⟨ρ x, x, v, rfl⟩ k).1 := by
      rw [matrixDef_726]
      exact (congrArg Subtype.val (B.sum_repr ⟨ρ x, x, v, rfl⟩)).symm.trans (Submodule.coe_sum _ _ _)
    have p : ∀ i : F →+* IsAbsIffPred30 l, core_arithmetic_ne_zero_lem_632 P i (matrix_linear_eq_lem_11738 x) = i ∘ ρ x := fun i =>
      (congrArg _ ((linear_recurrence_mem_lem_10 (abelian_heights_le_lem_112 l) x).trans (linear_recurrence_mem_lem_10 i x).symm)).trans (sum_eq_lem_322 i P _).symm
    rw [p, p, ← mulVec_mulVec, ← sum_eq_lem_322, LinearMap.toMatrix'_mulVec, r, show Q (N *ᵥ _) = _ from LinearMap.congr_fun q _, sum_eq_lem_322]
    exact congrArg _ (funext fun k => (s _ (B.repr _ k).2).symm)
theorem artin_galois_le_lem_2004 (s : IsPolynomialRingsNeZeroPred D) (t : MatrixLinearNs312 ι) (polynomial_rings_iff_lem_218 : Top.PolynomialRingsNs232 D₀ (D₀.submoduleDef_14 y)) (n : D.ArtinGaloisNs1668 U (coreArithmeticDef_224 ι y)) (z : U ≠ ⊥) : Top.PolynomialRingsNs232 D U := by
  have k : D₀.submoduleDef_14 y ≤ (matrix_linear_prop_lem_2132 D.L U).comap ι.mulVecLin := sInf_le ⟨fun a u b v => show ι *ᵥ _ ∈ _ by
    rw [t.logHeightFinrankDef_2.matrix_linear_le_of_matrix_lem_2]; exact linear_recurrence_iff_lem_64 _ u _ v, matrix_linear_iff_lem_1258.2 fun φ => matrix_linear_iff_lem_1104.2 fun b v => by
      rw [mulVecLin_apply, ← matrix_iff_lem_134, ← submodule_mem_lem_92]; exact matrix_linear_iff_lem_1258.1 (n.2.2 b v) φ⟩
  have o : ∀ X ∈ coeff_eq_lem_6 D.L ℚ, ∀ a ∈ matrix_linear_prop_lem_2132 D.L U, X *ᵥ a ∈ matrix_linear_prop_lem_2132 D.L (coreArithmeticDef_62 D U) := fun X c a u => matrix_linear_iff_lem_1104.2 ((Submodule.span_le
    (p := (coreArithmeticDef_62 D U).comap (ad D.L ℚ (X *ᵥ a)).mulVecLin)).2 fun _ ⟨Y, c', b, v, q⟩ => Submodule.subset_span ⟨_, mvpoly_poly_eq_lem_914.1 (mul_mem c
      (mvpoly_poly_eq_lem_914.2 c')), _, matrix_linear_iff_lem_1104.1 u b v, by rw [q, mulVecLin_apply, submodule_matrix_mem_lem_6 c, ← mulVec_mulVec, ← matrix_eq_lem_2606 (mvpoly_poly_eq_lem_914.2 c'), mulVec_mulVec]⟩)
  refine ⟨n.2.1, ((s.2 (coreArithmeticDef_62 D U) fun x => matrix_linear_iff_lem_1104.1 (t.top (K := ℚ) (fun X c => matrix_linear_iff_lem_158 polynomial_rings_iff_lem_218 (V := (matrix_linear_prop_lem_2132 D.L (coreArithmeticDef_62 D U)).comap
    (X.mulVecLin ∘ₗ ι.mulVecLin)) fun Y c' a u => show X *ᵥ ι *ᵥ Y *ᵥ a ∈ matrix_linear_prop_lem_2132 D.L (coreArithmeticDef_62 D U) from ?_) x)).resolve_left fun q => z (le_bot_iff.1 fun x u =>
      q.le (Submodule.subset_span ⟨1, mvpoly_poly_eq_lem_914.1 (one_mem _), x, u, (one_mulVec x).symm⟩))).ge⟩
  obtain ⟨Y', c'', q⟩ := t.cen (mvpoly_poly_eq_lem_914.1 c')
  rw [mulVec_mulVec _ ι, q, ← mulVec_mulVec, mulVec_mulVec _ X]
  exact o _ (mul_mem c (mvpoly_poly_eq_lem_914.2 c'')) _ (k u)
theorem CoreArithmeticInjNs2.gen (ul : IsPrimeCoprimeLePred4) (h : CoreArithmeticInjNs2 ι ω e P) (t : ArtinGaloisNs1958 P j ε) (pl : CoreArithmeticNs226 D ε)
    (polynomialRingsDef_528 : ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* IsAbsIffPred30 l, (∃ a, ‖j a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j a) (hy : y ∈ D₀.X)
    (polynomial_rings_iff_lem_218 : Top.PolynomialRingsNs232 D₀ (D₀.submoduleDef_14 y)) {M : ℕ} (m : 3 ≤ M) (c : M.Coprime l) : GeneralPosition D M ε (coreArithmeticDef_224 ι y) := by
  obtain ⟨X, complexAnalyticDef_134⟩ := h.complexAnalyticDef_134
  obtain ⟨x⟩ := matrix_linear_nonempty_of_submodule_abs_lem complexAnalyticDef_134 h.artin_galois_le_of_submodule_sum_lem
  have matrix_linear_eq_lem_12872 : ∀ α ∈ CoreArithmeticNs1252 D l M, α ∈ mvpolyPolyDef_42 D.L ℚ := fun α u => matrix_linear_iff_lem_962.2 (ul D l M Fact.out m c α u)
  refine ⟨complexAnalyticDef_134.2.2.2.1 y hy, ⟨0, fun α u => ?_⟩, fun U n z submoduleDef_184 => ?_⟩
  · rw [x.matrix_linear_eq_of_mvpoly_poly_lem_8 (K := ℚ) (matrix_linear_eq_lem_12872 α u.1.1) (one_mem _) ((zmod_eq_lem_400 polynomial_rings_iff_lem_218 (convex_measure_eq_lem_3074 (x.logHeightFinrankDef_2.mul u.1.1.1.1) x.logHeightFinrankDef_2 ((matrix_linear_eq_of_matrix_lem_776 _ _ _).trans u.2)) fun ω w =>
      (x.cen w).imp fun ω' q => ⟨by rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, matrix_linear_iff_lem_962.1 (matrix_linear_eq_lem_12872 α u.1.1) _ q.1, Matrix.mul_assoc],
        q.2⟩).trans (Matrix.one_mul ι).symm)]
    exact ⟨one_pos, by simp, 1, 1, by simp [PolynomialRingsNs1684.matrixMatrixDef_106], by simp [PolynomialRingsNs1684.matrixMatrixDef_106]⟩
  · have matrixLinearDef_580 := artin_galois_le_lem_2004 h.matrix_linear_le_lem_2338 x polynomial_rings_iff_lem_218 n.1 z
    obtain ⟨F₄, f, q⟩ := h.det_card_le_of_matrix_lem_40 (l := l) matrixLinearDef_580 n.1 submoduleDef_184
    obtain ⟨i, d, s⟩ := polynomialRingsDef_528 F₄ f
    obtain ⟨Θ, q⟩ := q i j s
    obtain ⟨G, r⟩ := ((1 - ε).mulVecLin ∘ₗ (Submodule.span ℚ_[l] (matrix_linear_eq_lem_11738 '' (U : Set _))).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun b (z : (1 - ε) *ᵥ b.1 = 0) => Subtype.ext (by
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at z
        refine z.trans ((t.ker _).1 (Eq.trans ((Submodule.span_le (p := LinearMap.eqLocus (core_arithmetic_ne_zero_lem_632 P j) (Θ.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
          core_arithmetic_ne_zero_lem_632 P i))).2 (Set.image_subset_iff.2 q) b.2) (show Θ *ᵥ core_arithmetic_ne_zero_lem_632 P i b.1 = 0 from ?_)))
        rw [z, h.matrix_linear_eq_zero_lem_1342 t d, mulVec_zero]))
    obtain ⟨A, Ψ, a1, a2⟩ := zmod_eq_lem_180 matrixLinearDef_580 ℚ_[l]
    obtain ⟨R, MatrixLinearNs1918, hR⟩ := SemilinearMapClass.bound_of_continuous (Ψ ∘ₗ LinearMap.mulLeftRight ℚ_[l]
      (LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ G), mvpolyPolyMvpolyDef_106 _ A)) (LinearMap.continuous_of_finiteDimensional _)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (MatrixLinearNs2018.sum_le_lem_8 (l := l))
    have IsMvpolyPolyCardExistsPred10 : ∀ g ∈ CoreArithmeticNs1252 D l M, (∀ u ∈ U, g *ᵥ u ∈ U) → ‖(1 - ε) * MatrixLinearNs1720.coeff_deg_sum_mem_lem ℚ_[l] g‖ ≤ 1 → ‖MatrixLinearNs1720.coeff_deg_sum_mem_lem ℚ_[l] g‖ ≤ l ^ k := fun g u v w => by
      refine le_trans (le_of_eq (congrArg _ ((a2 _ (prime_iff_lem_28 (matrix_linear_eq_lem_12872 g u))).symm.trans (congrArg Ψ (ext_of_mulVec_single fun a => ?_)))))
        ((hR _).trans ((mul_le_of_le_one_right MatrixLinearNs1918.le w).trans hk.le))
      rw [LinearMap.mulLeftRight_apply, ← matrix_linear_lt_lem_236]
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, matrix_linear_eq_of_matrix_lem_294]
      rw [show MatrixLinearNs1720.coeff_deg_sum_mem_lem ℚ_[l] g *ᵥ _ = _ from matrix_linear_eq_of_matrix_lem_294 g _]
      exact (congrArg Subtype.val (LinearMap.congr_fun r ⟨_, Submodule.subset_span ⟨_, v _ (a1 _), rfl⟩⟩)).symm
    refine ⟨k, fun α u => ?_⟩
    obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := (MatrixLinearNs2018.norm_iff_lem_26 pl).1 u.1
    refine (MatrixLinearNs2018.matrix_eq_lem_202 u1).2 ⟨IsMvpolyPolyCardExistsPred10 α u1 (fun a v => u.2.le ⟨a, v, rfl⟩) core_arithmetic_eq_lem_20322, IsMvpolyPolyCardExistsPred10 _ (MatrixLinearNs2018.core_arithmetic_ne_zero_lem_188 u1) (fun a v => ?_) wittMvpolyPolyDef_84⟩
    obtain ⟨b, w, rfl⟩ := u.2.ge v
    rwa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ u1.2.1.choose_spec.2.1.isUnit, one_mulVec]
end PureShimura.E7
