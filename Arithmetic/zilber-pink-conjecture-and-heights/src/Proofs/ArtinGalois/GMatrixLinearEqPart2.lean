import Proofs.CoreArithmetic.GCoreArithmeticLe
import Proofs.ArtinGalois.CoreArithmeticNs1482ArtinGaloisLe
import Proofs.ComplexAnalytic.MatrixLinearNs1644ArtinGaloisIff
import Proofs.CoreArithmetic.MatrixLinearNs1610MatrixLinear962
import Proofs.MatrixLinear.MatrixLinearNs1450PolynomialRings2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.G
open PureShimura PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 Matrix MvPolynomial Set PureShimuraBounds.U.CoreArithmeticNs1482
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 ArtinGaloisNs4)
variable {D D' E : PolynomialRingsNs280} {M R d δ : ℕ} {K : IntermediateField ℚ ℂ} {κ : Type} [Fintype κ]

section
omit [Fintype κ]
variable {x y z : κ → ℂ}
theorem matrix_linear_eq_lem_3008 (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem matrix_linear_eq_lem_12252 (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem polynomial_rings_ne_zero_lem_164 {c} (a : x c ≠ 0) (sumDef_200 : y ≠ 0) : ConvexMeasureNs1122 x y ↔ ∀ i, eval y (X i - C (x i / x c) * X c) = 0 := by
  simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
  refine ⟨fun ⟨s, _, e⟩ i => by simp only [e, Pi.smul_apply, smul_eq_mul]; field_simp, fun h => ?_⟩
  have e : y = (y c / x c) • x := funext fun i => by rw [h i, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨_, fun b => sumDef_200 (by rw [e, b, zero_smul]), e⟩
theorem sum_prod_eq_lem_38 {S : Subfield ℂ} {a : ℂ} (h : a ∈ S) (i c : κ) : PolynomialRingsNs232 S 1 (X i - C a * X c) := by
  classical
  have k : ∀ (i : κ) m, (X i : MvPolynomial κ ℂ).coeff m ∈ S := fun i m => by
    rw [X, coeff_monomial]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨⟨1, le_rfl, (isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X a c)⟩, fun m => by
    rw [coeff_sub, coeff_C_mul]; exact sub_mem (k i m) (mul_mem h (k c m))⟩
end
theorem artin_galois_mem_lem_212 {B : Type} {Y V : Set B} {θ : B → κ → ℂ} {S : Set ℂ} (h : PolynomialRingsNs2300 Y θ S δ V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ S, σ z = z)
    {a b} (u : a ∈ V) (w : b ∈ Y) (p : ConvexMeasureNs1122 (fun i => σ (θ a i)) (θ b)) : b ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := p
  refine ⟨w, fun P m => ?_⟩
  obtain ⟨⟨k, -, q⟩, c⟩ := t P m
  have := (map_eval σ.toRingHom _ P).symm.trans ((congrArg _ (u.2 P m)).trans (map_zero _))
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (f _ (c n))] at this
  rw [e]
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_856 q s _).trans (mul_eq_zero_of_right _ this)
theorem artin_galois_eq_lem_1504 (h : FinitelyGeneratedOfDegree d K) : Countable K.toSubfield ∧ 0 < d := by
  obtain ⟨m, t, L, -, h1, h2, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact ⟨this, Module.finrank_pos.trans_le h2⟩
theorem artin_galois_exists_lem_604 (fl : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) (b : ContainsSpecialLinear R) (h : FinitelyGeneratedOfDegree d K) : ∃ K', FinitelyGeneratedOfDegree (d * A 1 R) K' ∧ K ≤ K' ∧ ∀ z, PolynomialRingsNs410 R z → z ∈ K' := by
  obtain ⟨-, -, ζ, ⟨P, p0, p1, -, p2⟩, i, e, -⟩ := fl R {z | PolynomialRingsNs410 R z} b fun _ => id
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  have j : IsIntegral (IntermediateField.adjoin ℚ (range t)) ζ := i.tower_top
  have := IntermediateField.adjoin.finiteDimensional j
  exact ⟨_, ⟨m, t, L ⊔ IntermediateField.adjoin _ {ζ}, a1, IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul a3 ((IntermediateField.adjoin.finrank j).trans_le
      ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ ((Polynomial.aeval_map_algebraMap _ ζ P).trans p2))
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.2 p0)).trans (Polynomial.natDegree_map_le.trans p1)))), rfl⟩,
    fun _ u => le_sup_left (a := L) u, fun z u => (IntermediateField.adjoin_simple_le_iff
      (K := (L ⊔ IntermediateField.adjoin _ {ζ}).restrictScalars ℚ)).2 (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ ζ)) (e.ge (IntermediateField.subset_adjoin ℚ _ u))⟩
theorem matrix_linear_le_lem_1514 {x y n m a : ℕ} (h_val_hyp_172 : 3 ≤ y) (h : x ≤ y ^ n) (l : m ≤ a) : (x + 2) ^ m ≤ y ^ ((n + 1) * a) := by
  have := Nat.one_le_pow n y (by omega)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith) m).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) l)
theorem artin_galois_eq_lem_6834 {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (lv : F.CanonicalHeights) (B : D.Base M θ 𝒯) {p} (u : p ∈ D.X) : PolynomialRingsNs2300 D.X θ univ 1 (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {p}) := by
  obtain ⟨c, a⟩ := Function.ne_iff.1 (B.model.ne p u)
  refine ⟨_, forall_mem_range.2 fun i => sum_prod_eq_lem_38 (S := ⊤) (a := θ p i / θ p c) trivial i c, Set.ext fun y => ⟨?_, fun w =>
    ((B.sep p u y w.1).1 ((polynomial_rings_ne_zero_lem_164 a (B.model.ne y w.1)).2 (forall_mem_range.1 w.2))).imp fun _ k => ⟨k.1, p, rfl, k.2⟩⟩⟩
  rintro ⟨γ, g, _, rfl, rfl⟩
  have w := polynomial_rings_mem_lem_578 lv g u
  exact ⟨w, forall_mem_range.2 ((polynomial_rings_ne_zero_lem_164 a (B.model.ne _ w)).1 ((B.sep _ u _ w).2 ⟨γ, g, rfl⟩))⟩
theorem artin_galois_prop_lem_2340 (lv : F.CanonicalHeights) (fr : IsMatrixLinearExistsPred404) (ho : IsAnalyticContNormExistsPred) {r : ℕ} {θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {ζ} (m : ArtinGaloisNs80 D.L D.y₀ θ M R ζ) {p}
    (h : Over D.L D.y₀ θ K p) : IsMvpolyPolyCoeffExistsPred22 D.L D.y₀ θ K (1 : ℕ) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {p}) := by
  obtain ⟨e, e0, e1, e2, -⟩ := MatrixLinearNs1644.artin_galois_iff_lem_538 (Γ := D.core_arithmetic_eq_of_matrix_lem_476 M) lv fr ho fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)
  obtain ⟨k, -, -, f, -⟩ := m.form
  choose φ f1 f2 using fun i => e2 _ k (f i)
  have q : ∀ y ∈ D.X, ∀ x, x ∈ cone_2 D.L D.y₀ θ {y} ↔ ConvexMeasureNs1122 (fun i => φ i y) x := fun y u x =>
    have o : ∀ G, IsFrame D.L D.y₀ y G → ConvexMeasureNs1122 (fun i => θ i G) fun i => φ i y := fun G g =>
      ⟨_, pow_ne_zero k (e0 y G g), funext fun i => (f2 i y G g).symm.trans (mul_comm _ _)⟩
    ⟨fun ⟨_, a, G, g, s⟩ => matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 (o G (a ▸ g))) s, fun s => (e1 y u).elim fun G g => ⟨y, rfl, G, g, matrix_linear_eq_lem_12252 (o G g) s⟩⟩
  have r : ∀ x : Fin r → ℂ, ConvexMeasureNs1122 x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have n : ∀ y ∈ D.X, ∀ x ∈ cone_2 D.L D.y₀ θ {y}, x ≠ 0 := fun y u x ⟨_, a, b⟩ z => m.ne ⟨_, a ▸ u, z ▸ b⟩
  have n' := fun y u => n y u _ ((q y u _).2 (r _))
  obtain ⟨c, a⟩ := Function.ne_iff.1 (n' p h.1)
  replace a := fun {y} => polynomial_rings_ne_zero_lem_164 (x := fun i => φ i p) (y := y) a
  refine ⟨_, forall_mem_range.2 fun i => let t := sum_prod_eq_lem_38 (S := K.toSubfield) (h.2 _ ((q p h.1 _).2 (r _)) i c) i c
    ⟨Nat.cast_le.2 (t.1.elim fun _ w => w.2.totalDegree_le.trans w.1), t.2⟩, Set.ext fun y => ⟨?_, fun w => ?_⟩⟩
  · rintro ⟨γ, g, _, rfl, rfl⟩
    have w := polynomial_rings_mem_lem_578 lv g h.1
    have o := funext fun i => (f1 i).2.1 γ g _ h.1
    exact ⟨w, forall_mem_range.2 fun i x t => (a (n _ w x t)).1 (matrix_linear_eq_lem_12252 ⟨_, fun z => n' _ w (o.trans
      (funext fun i => mul_eq_zero_of_left z _)), o⟩ ((q _ w x).1 t)) i⟩
  · have o := (a (n' y w.1)).2 fun i => w.2 _ ⟨i, rfl⟩ _ ((q y w.1 _).2 (r _))
    exact (m.sep p h.1 y w.1 (Set.ext fun x => (q p h.1 x).trans (Iff.trans ⟨matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 o), matrix_linear_eq_lem_12252 o⟩
      (q y w.1 x).symm))).imp fun _ t => ⟨t.1, p, rfl, t.2⟩
theorem galois_finrank_card_le_lem_4 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (lv : F.CanonicalHeights) (matrixDef_896 : MvpolyPolyCoeffStruct26) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (fr : MvpolyPolyCoeffStruct60) (al : ArtinGaloisStruct436) (ms : IsCoreArithmeticLePred84) {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯}
    (l : ConvexMeasureSitesNs M R) (sd : ArtinGaloisNs818 D R) (B : D.Base M θ 𝒯) {ζ c k} (h : PureShimuraBounds.F.IsNcardAbsExistsPred28 D M θ ζ c k) (f : FinitelyGeneratedOfDegree d K) (z : ζ ∈ K) {p}
    (v : PolynomialRingsNs2300 D.X θ K δ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {p})) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, MatrixLinearNs1724 (D.submoduleDef_14 (arithmeticAction γ p)) (((c δ 1 * d) ^ k + 2) ^ A 9 R) := by
  have g : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)
  have cl := fun W => (fr D _ g W).trans ((mvpolyPolyIdealDef_138 D _ g).2.1 W)
  have w := (cl _).2 ((matrixDef_896 D M _ θ 𝒯 l.1 l.2.1 B _).1 (artin_galois_exists_lem_690 v).1)
  have o : p ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {p} := polynomial_rings_mem_lem_546 _ _ rfl
  have i : ∀ Y, abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) Y = Y → p ∈ Y → abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {p} ⊆ Y := fun Y a b _ ⟨γ, u, _, s, t⟩ => t ▸ artin_galois_eq_lem_3646.1 a γ u _ (s ▸ b)
  obtain ⟨-, _, -, -, h⟩ := (h _ le_rfl g _ w).2 δ d 1 K one_pos f z v
  obtain ⟨-, _, s, T, t1, t2, rfl⟩ := h _ ⟨⟨w, ⟨p, o⟩, fun Y Z a b u => (u o).imp (i Y ((cl Y).1 a).2) (i Z ((cl Z).1 b).2)⟩,
    subset_rfl, fun _ _ a b => (a.2 b).elim⟩
  obtain ⟨γ, u, x, m, rfl⟩ := s.1.2 o
  have a : D.ConvexMeasureNs1540 _ x := ⟨m.1, t2, m.2⟩
  have b := L.matrix_linear_eq_lem_13516 m.1
  refine ⟨_, inv_mem u, (matrix_linear_eq_lem_4446 γ x).symm ▸ ms D R sd.1 sd.2.1 _ x _ a ?_ (Submodule.span_mono (forall_mem_image.2 fun y j =>
    ⟨Submodule.subset_span ⟨y, j, rfl⟩, y, rfl, fun i => by exact_mod_cast t1 y j i⟩))⟩
  rw [← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.abelian_heights_eq_lem_404 a)).2, PolynomialRingsNs280.sd, ← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.abelian_heights_eq_lem_404 b)).2, ← (matrix_linear_exists_lem_634 a).2,
    ← (matrix_linear_exists_lem_634 b).2]
  exact (n1 _ _ _ (tensorKronecker _ _ _ θ 𝒯 B.model).1).2.2.2.1 _ _ (s.2 ⟨⟨_, b.2.1, ⟨x, b.1, b.2.2⟩, rfl⟩,
    i _ (matrix_linear_eq_lem_8302 le_rfl _) ⟨γ, u, x, ⟨b.1, b.2.2⟩, rfl⟩⟩)
theorem artin_galois_exists_lem_744 (f : Fin D.n → Fin E.n) (matrix_linear_le_of_matrix_lem_2 : ∀ x y, (fun a => (ad E.L ℚ x *ᵥ y) (f a)) = ad D.L ℚ (fun a => x (f a)) *ᵥ fun a => y (f a))
    (m : ∀ z ∈ E.X, (fun a => z (f a)) ∈ D.X) (b : ContainsSpecialLinear R) : ∃ α, MatrixLinearNs1734 R α ∧ MatrixLinearNs898 E D α 0 ∧ ∀ z, submoduleMatrixMatrixDef_2 α *ᵥ z + 0 = fun a => z (f a) := by
  have k : ∀ z : IsPolynomialRingsEqPred490 E.n ℚ, (of fun a k => if f a = k then 1 else 0) *ᵥ z = fun a => z (f a) := fun z => funext fun a => by
    simp [mulVec, dotProduct]
  have k' : ∀ z, submoduleMatrixMatrixDef_2 (of fun a k => if f a = k then 1 else 0) *ᵥ z + 0 = fun a => z (f a) := fun z => funext fun a => by
    simp [submoduleMatrixMatrixDef_2, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨_, fun a k => artin_galois_le_lem_174 b (by simp only [of_apply]; split_ifs <;> simp), ⟨fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, matrix_linear_le_of_matrix_lem_2], ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩,
    fun z u => k' z ▸ m z u⟩, k'⟩
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(WittSubspaceNs26.submodule_eq_zero_lem_40 (ArtinGaloisStruct12 D)).2.1, zero_mem _⟩ : D.submoduleDef_14 0 ≤ ⊥) u), mulVec_zero]
theorem artin_galois_exists_lem_118 (h : ArtinGaloisNs818 D R) : ∃ (E : PolynomialRingsNs280) (e : Fin D.n ⊕ Fin D.n ≃ Fin E.n), MatrixLinearStruct24 e ∧ ArtinGaloisNs818 E (R + R) := by
  have a := matrix_linear_le_lem_2262 h (le_self_add (b := R))
  refine ⟨MatrixLinearNs1232.coeffDef_22 D D, MatrixLinearNs1232.complexAnalyticDef_42 _ _, ⟨fun _ _ x x' => MatrixLinearNs1232.core_arithmetic_eq_lem_2720 x x', MatrixLinearNs1232.core_arithmetic_iff_lem_788, rfl⟩, a.1, ⟨add_le_add h.2.1.1 h.2.1.1, fun i j k => ?_⟩,
    fun ⟨i, _⟩ => ?_⟩ <;> obtain ⟨i, rfl⟩ := (MatrixLinearNs1232.complexAnalyticDef_42 D.n D.n).surjective i
  · obtain ⟨j, rfl⟩ := (MatrixLinearNs1232.complexAnalyticDef_42 D.n D.n).surjective j
    obtain ⟨k, rfl⟩ := (MatrixLinearNs1232.complexAnalyticDef_42 D.n D.n).surjective k
    have z : |(0 : ℤ)| ≤ (R + R : ℕ) := Int.natCast_nonneg _
    change |MatrixLinearNs1232.tendstoDef_18 (α := CoreArithmeticNs1920 (D.n + D.n) ℤ) _ _ _ _ _| ≤ _
    rw [MatrixLinearNs1232.core_arithmetic_eq_lem_24196]
    rcases i with i | i <;> refine (congrArg abs (MatrixLinearNs1232.core_arithmetic_eq_lem_25100 _ j k)).trans_le ?_ <;> rcases j with j | j <;> rcases k with k | k <;>
      first | exact z | exact a.2.1.2 i j k
  · change PolynomialRingsNs410 _ (MatrixLinearNs1232.tendstoDef_18 _ _ (MatrixLinearNs1232.complexAnalyticDef_42 D.n D.n i))
    rw [MatrixLinearNs1232.core_arithmetic_eq_lem_24196]
    rcases i with i | i <;> exact a.2.2 (i, ())
theorem den (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (convexMeasureDef_320 : IsMatrixExistsPred116) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) (sd : ArtinGaloisNs818 E R) {x} {φ : CoreArithmeticNs1920 D.n ℚ}
    (p : ∀ a ∈ D.submoduleDef_14 x, ∀ b ∈ D.submoduleDef_14 x, φ *ᵥ (ad D.L ℚ a *ᵥ b) = ad D.L ℚ (φ *ᵥ a) *ᵥ (φ *ᵥ b)) (z : tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x) ∈ E.X) {α β Y}
    (g : mvpoly_poly_eq_lem_28 e α β ∈ E.core_arithmetic_eq_of_matrix_lem_476 M) (t : MatrixLinearNs1724 (E.submoduleDef_14 (arithmeticAction (mvpoly_poly_eq_lem_28 e α β) (tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x)))) Y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (Y + 2) ^ A 9 R ∧ ∀ a, submoduleDef_248 a ∈ D.submoduleDef_14 x → ∃ b, (N : ℚ) • φ *ᵥ submoduleDef_248 a = submoduleDef_248 b := by
  have i := L.matrix_linear_eq_lem_13516 ((core_arithmetic_iff_lem_788 h _ _).1 z).1
  have q : ∀ ψ : ℝ →ₗ[ℚ] ℚ, tendstoDef_18 e (ψ ∘ x) (φ *ᵥ (ψ ∘ x)) = ψ ∘ tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x) := fun ψ =>
    (congrArg (tendstoDef_18 e _) (L.matrix_iff_lem_134 ψ φ x).symm).trans (core_arithmetic_eq_lem_16482 x _ ψ).symm
  have r := fun a w a' w' => (congrArg (tendstoDef_18 e (ad D.L ℚ a *ᵥ a')) (p a w a' w')).trans (core_arithmetic_eq_lem_24304 h _ _ _ _).symm
  rw [← WittSubspaceNs26.matrix_linear_eq_lem_8040, (complex_analytic_eq_lem_634 E E _ _ _ ((lv E 1).2 _ (polynomial_rings_eq_lem_90 lv g)) (WittSubspaceNs26.submodule_eq_zero_lem_40 z)).2.2.2.1] at t
  have linear_recurrence_eq_lem_486 : E.submoduleDef_14 (tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x)) ≤ (D.submoduleDef_14 x).map ((coreArithmeticDef_2656 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le ⟨by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, i.2.1 a w a' w', r a w a' w'⟩, L.matrix_linear_iff_lem_1258.2 fun ψ => ⟨_, L.matrix_linear_iff_lem_1258.1 i.2.2 ψ, q ψ⟩⟩
  have linear_recurrence_eq_lem_476 : D.submoduleDef_14 x ≤ D.submoduleDef_14 x ⊓ (E.submoduleDef_14 (tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x))).comap ((coreArithmeticDef_2656 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le
    ⟨fun a w a' w' => ⟨i.2.1 a w.1 a' w'.1, (congrArg (· ∈ E.submoduleDef_14 _) (r a w.1 a' w'.1)).mpr ((L.matrix_linear_eq_lem_13516 z).2.1 _ w.2 _ w'.2)⟩,
      L.matrix_linear_iff_lem_1258.2 fun ψ => ⟨L.matrix_linear_iff_lem_1258.1 i.2.2 ψ, (congrArg (· ∈ E.submoduleDef_14 _) (q ψ)).mpr (L.matrix_linear_iff_lem_1258.1 (L.matrix_linear_eq_lem_13516 z).2.2 ψ)⟩⟩
  have linear_recurrence_eq_lem_500 : ∀ a b, submoduleDef_162 (mvpoly_poly_eq_lem_28 e α β) *ᵥ tendstoDef_18 e a b = tendstoDef_18 e (submoduleDef_162 α *ᵥ a) (submoduleDef_162 β *ᵥ b) := fun a b => by rw [submoduleDef_162, mvpoly_poly_supp_eq_lem_38, inj_lt_lem_12]; rfl
  have linear_recurrence_eq_lem_320 : ∀ (γ : matrixLinearDef_768 D.n) a, submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_162 γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  obtain ⟨N, n0, n1, polynomial_rings_not_lem_24⟩ := convexMeasureDef_320 D D E e h R sd.1 sd.2.1.1 _ _ t fun b ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ => by
    obtain ⟨a, -, rfl⟩ := linear_recurrence_eq_lem_486 abelianHeightsDef_260
    obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 ((linear_recurrence_eq_lem_500 a (φ *ᵥ a)).symm.trans complexAnalyticDef_38)
    rw [← y2, ← linear_recurrence_eq_lem_320 α a, core_arithmetic_le_lem_1694, mulVec_zero, mulVec_zero, mulVec_zero]
  refine ⟨N, n0, n1, fun a w => ?_⟩
  obtain ⟨f, h_val_hyp_172⟩ := polynomial_rings_not_lem_24 (α.1 *ᵥ a) (submoduleDef_162 β *ᵥ φ *ᵥ submoduleDef_248 a) ⟨_, (linear_recurrence_eq_lem_476 w).2, (linear_recurrence_eq_lem_500 (submoduleDef_248 a) _).trans (congrArg (tendstoDef_18 e · _) (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ a).symm)⟩
  exact ⟨β⁻¹.1 *ᵥ f, by rw [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974, ← h_val_hyp_172, mulVec_smul]; exact congrArg _ (linear_recurrence_eq_lem_320 β _).symm⟩

end PureShimuraBounds.G
