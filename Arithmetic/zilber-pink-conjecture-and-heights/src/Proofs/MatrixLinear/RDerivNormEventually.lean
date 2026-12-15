import Proofs.LinearRecurrence.RMvpolyPolyCard
import Proofs.ArtinGalois.RPolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs1886MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.E.MatrixLinearNs1048 MatrixLinearNs2372.CurveReduction
open Top (PolynomialRingsNs232 ArtinGaloisNs1640)
variable {D D' D'' : PolynomialRingsNs280} {U V W Z : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {N N' : ℕ} {t : IsPolynomialRingsEqPred490 D.n ℤ}

theorem deriv_norm_eventually_lem {ι : Type} {s : Set ι} (h : s.Finite) {P : ι → ℕ → Prop} (k : ∀ a ∈ s, ∃ c, P a c) : ∃ c, ∀ a ∈ s, ∃ c' ≤ c, P a c' := by
  choose! f hf using k
  exact (h.image f).bddAbove.imp fun c b a u => ⟨_, b ⟨a, u, rfl⟩, hf a u⟩
theorem matrix_linear_lt_lem_406 (a : IsPolynomialRingsEqPred490 D.n ℤ) : submoduleDef_248 (N • a) = (N : ℚ) • submoduleDef_248 a := funext fun i => by simp [submoduleDef_248]
theorem combinatorics_graph_eq_lem_24 (h : D.SchemesCurvesNs30 U N) (p : 0 < N') : D.SchemesCurvesNs30 U (N' * N) := ⟨Nat.mul_pos p h.1, fun a => (h.2 a).elim fun b u =>
  ⟨N' • b, matrix_linear_lt_lem_406 b ▸ U.smul_mem _ u.1, fun x v => by
    rw [matrix_linear_lt_lem_406, Nat.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, u.2 x v, smul_zero]⟩⟩
theorem schemes_curves_prop_lem_1326 (h : D.SchemesCurvesNs30 U N) (h' : D.SchemesCurvesNs30 V N) (d : D.deriv_sum_eq_of_coeff_lem U = U) (c : V ≤ D.cen U) : D.SchemesCurvesNs30 (U ⊔ V) N := ⟨h.1, fun a => by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.2 a
  obtain ⟨b', c1, c2⟩ := h'.2 a
  have o : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ v = 0 := fun u p v q => Rat.cast_eq_zero.1 ((WittSubspaceNs26.matrix_linear_mem_lem_958 u v).symm.trans
    (MatrixLinearNs2232.matrix_linear_eq_zero_lem_1582 d _ (submodule_iff_lem_144 p) _ (submodule_iff_lem_144 (c q))))
  have e : submoduleDef_248 (b + b') = submoduleDef_248 b + submoduleDef_248 b' := funext fun _ => Int.cast_add _ _
  refine ⟨b + b', e ▸ Submodule.add_mem_sup mvpoly_poly_eq_lem_1986 c1, fun x m => ?_⟩
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  have := matrix_linear_eq_lem_2948 (L := D.L) u (submoduleDef_248 b')
  simp only [e, sub_dotProduct, add_dotProduct, mulVec_add, dotProduct_add] at polynomial_rings_eq_lem_4406 c2 ⊢
  linarith [polynomial_rings_eq_lem_4406 u p, c2 v q, o _ mvpoly_poly_eq_lem_1986 v q, o u p _ c1]⟩
theorem matrix_linear_eq_zero_lem_868 {ω : CoreArithmeticNs1920 D.n ℚ} (h : ω ∈ coeff_eq_lem_6 D.L ℚ) {a z : IsPolynomialRingsEqPred490 D.n ℚ} (u : ad D.L ℚ a *ᵥ z = 0) : ad D.L ℚ a *ᵥ ω *ᵥ z = 0 := by
  rw [mulVec_mulVec, ← mvpoly_poly_eq_lem_914.1 h, ← mulVec_mulVec, u, mulVec_zero]
theorem matrix_linear_eq_zero_lem_1270 (h : U ≤ D.cen V) : coreArithmeticDef_62 D U ≤ D.cen V := matrix_linear_le_of_card_lem_2.2 fun _ u _ v => matrix_linear_iff_lem_1120.2 fun b w => matrix_linear_eq_zero_lem_868 u (matrix_linear_iff_lem_1120.1 (h v) b w)
theorem matrix_linear_eq_lem_2186 : D.cen (coreArithmeticDef_62 D U) = D.cen U := le_antisymm (matrix_linear_le_lem_430 (matrix_linear_le_lem_1296.trans (matrix_linear_le_lem_430 le_rfl))) (matrix_linear_le_lem_430 (matrix_linear_eq_zero_lem_1270 (matrix_linear_le_lem_430 le_rfl)))
theorem matrix_linear_iff_lem_882 : matrixLinearDef_916 D U ⊥ = D.cen U := rfl
theorem matrix_linear_le_lem_56 (f : PolynomialRingsNs232 D W) (o : D.ArtinGaloisNs1668 W x) (o' : D.ArtinGaloisNs1668 Z x) {A : Set (IsPolynomialRingsEqPred490 D.n ℚ)} (l : A ⊆ W)
    (z : ∀ v, v ∈ Z ↔ ∀ a ∈ A, ad D.L ℚ a *ᵥ v = 0) : Z ≤ coreArithmeticDef_62 D (Z ⊓ W) := fun v m => by
  have c : ∀ ω ∈ coeff_eq_lem_6 D.L ℚ, ∀ v ∈ Z, ω *ᵥ v ∈ Z := fun ω u v m => (z _).2 fun a k => matrix_linear_eq_zero_lem_868 u ((z v).1 m a k)
  obtain ⟨v', v1, v2⟩ := complex_analytic_exists_of_submodule_lem _ (fun _ => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 (matrix_linear_eq_lem_5026 (matrix_linear_mem_lem_2098 o' o))) v
  have v3 : v - v' ∈ Z := sub_mem m ((matrix_linear_le_of_card_lem_2 (U := Z ⊓ W)).2 (fun ω u a k => c ω u a k.1) v1)
  refine sub_eq_zero.1 (WittSubspaceNs26.matrix_linear_eq_zero_lem_812 (MatrixLinearNs2232.matrix_linear_eq_lem_426 o.1) trivial fun b k => (toBilin'_apply' _ _ _).symm.trans ((f.2.trans
    ((Submodule.span_le (p := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℚ) (v - v')))).2 ?_)) k)) ▸ v1
  rintro _ ⟨ω, u, b, k, rfl⟩
  replace u := mvpoly_poly_eq_lem_914.2 u
  obtain ⟨r, r1, r2⟩ := complex_analytic_exists_of_submodule_lem W (fun _ => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 o) (ω *ᵥ (v - v'))
  simp only [sub_dotProduct _ r, sub_eq_zero] at r2
  obtain rfl : r = 0 := WittSubspaceNs26.matrix_linear_eq_zero_lem_812 (matrix_linear_mem_lem_2098 o' o) ⟨(z r).2 fun a m => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 o (o.2.1 a (l m) r r1) fun d n => by
    rw [matrix_eq_lem_1636, ← r2 _ (o.2.1 a (l m) d n), ← matrix_eq_lem_1636, (z _).1 (c ω u _ v3) a m, zero_dotProduct], r1⟩ fun d n => by
      rw [← r2 d n.2, matrix_linear_mem_lem_1862 u, v2 _ (matrix_linear_mem_lem_2596 u d (matrix_linear_le_lem_1296 n))]
  exact (toBilin'_apply' _ _ _).trans ((matrix_linear_mem_lem_1862 u _ _).symm.trans ((r2 b k).trans (zero_dotProduct _)))
theorem matrix_linear_le_lem_1350 (d : D.deriv_sum_eq_of_coeff_lem U = U) (l : U ≤ D.submoduleDef_14 y) (hy : y ∈ D.X) (o : D.ArtinGaloisNs1668 (D.cen U) x) (w : x - y ∈ matrixLinearDef_666 (D.cen U))
    (p : MatrixLinearNs806.MatrixLinearNs946 D (D.cen U) t x) (g : ∀ a ∈ prod_eq_of_matrix_sum_lem D U t, ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) : U ≤ D.submoduleDef_14 x := by
  have m := matrix_linear_eq_lem_13516 o.1
  have n := fun a u => submodule_iff_lem_46.1 (matrix_linear_le_lem_1848 (matrix_linear_le_lem_222 o) (x := a) u)
  have k : ∀ u ∈ U, ∃ c ∈ prod_eq_of_matrix_sum_lem D U t, u - c ∈ D.submoduleDef_14 x := fun u v => by
    obtain ⟨a, a1, c, c1, rfl⟩ := Submodule.mem_sup.1 (matrix_linear_le_lem_1848 (V := D.submoduleDef_14 x ⊔ D.cen U) ⟨hy, fun a u b w => by
      obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
      obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
      rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_eq_lem_1910 a' b, add_assoc]
      exact Submodule.add_mem_sup (m.2.1 a p b q) (add_mem (n a p b' q') (add_mem (neg_mem (n b q a' p')) (o.2.1 a' p' b' q'))),
      sub_sub_cancel x y ▸ matrix_linear_eq_lem_5590.ge (sub_mem (Submodule.mem_sup_left m.2.2) (Submodule.mem_sup_right w))⟩ (l v))
    refine ⟨c, ⟨c1, (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 ?_)⟩, by rwa [add_sub_cancel_right]⟩
    have := matrix_linear_iff_lem_1120.1 p.1 _ v
    rwa [matrix_linear_eq_lem_7480, add_mulVec, matrix_linear_iff_lem_1120.1 ((ArtinGaloisNs1886.matrix_linear_iff_lem_232 o.1).2 (MatrixLinearNs160.mvpoly_poly_coeff_ne_zero_lem_2 p)) a a1, zero_add] at this
  refine d.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨u, v, u', v', rfl⟩
  obtain ⟨c, c1, c2⟩ := k u v
  obtain ⟨c', matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := k u' v'
  have := m.2.1 _ c2 _ combinatoricsGraphDef_634
  rwa [matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub, mulVec_sub, matrix_linear_iff_lem_1120.1 matrix_linear_eq_lem_12938.1 u v, matrix_eq_lem_1910 c u', matrix_linear_iff_lem_1120.1 c1.1 u' v', g c c1 c' matrix_linear_eq_lem_12938.2, neg_zero,
    sub_zero, sub_zero, sub_zero] at this
theorem matrix_linear_eq_zero_lem_1600 (h : x ∈ D.X) {X : ℕ} (s : MatrixLinearNs1724 W X) (k : ∀ a ∈ W, CoreArithmeticNs3214 D x a) : ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, (∀ i, |t i| ≤ (D.n * (D.n * X) : ℕ)) ∧
    submoduleDef_248 t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ submoduleDef_248 t = 0 → ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := exists_linearIndependent ℚ {x ∈ W | ∃ a, x = submoduleDef_248 a ∧ ∀ i, |a i| ≤ X}
  haveI := polynomial_rings_eq_lem_3516.finite
  haveI := Fintype.ofFinite b
  obtain ⟨c, c1, c2⟩ := gen h (s := ((↑) : b → _)) ((congrArg _ Subtype.range_coe).trans (polynomial_rings_eq_lem_4406.trans (le_antisymm
    (Submodule.span_le.2 fun _ => And.left) s))) k
  choose a a1 a2 using fun v : b => (mvpoly_poly_eq_lem_1986 v.2).2
  refine ⟨∑ v, (c v : ℤ) • a v, fun i => ?_, c2 _ (funext fun i => by simp [a1, submoduleDef_248])⟩
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * X : ℕ) : ℤ) fun v _ => ?_).trans ?_)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.2 (c1 v)) (a2 v i) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (polynomial_rings_eq_lem_3516.fintype_card_le_finrank.trans_eq (by simp))
theorem abs_exists_lem_244 (artin_galois_le_lem_820 : IsAbsExistsPred70) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (p0 : IsNormExistsPred54) (t1 : PolynomialRingsNs120) (D : PolynomialRingsNs280) (P : matrixLinearDef_768 D.n) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ y U W (B : ℕ), 2 ≤ B → D.PolynomialRingsNs6 P c y → y ∈ matrixLinearDef_666 W → PolynomialRingsNs232 D W → U ≤ W → MatrixLinearNs2246 D U y → (∃ N ≤ B, D.SchemesCurvesNs30 (coreArithmeticDef_62 D U) N) →
      (∃ N ≤ B, D.SchemesCurvesNs30 W N) → ∃ t x, x ∈ D.submoduleAbsDef (D.cen U) y ∧ x ∈ matrixLinearDef_666 W ∧ CoreArithmeticNs4008 D x U t (B ^ k) ∧ |MatrixLinearNs806.matrixLinearDef_2 D t t| ≤ (B ^ k : ℕ) := by
  obtain ⟨C, hC⟩ := MatrixLinearNs160.abs_exists_lem_68 artin_galois_le_lem_820 P hc
  obtain ⟨a, matrix_linear_le_lem_2338⟩ := matrix_linear_le_lem_2338 D
  obtain ⟨t₀, p0⟩ := p0 D
  obtain ⟨K, hK⟩ := ArtinGaloisNs1886.abs_le_lem_2110 D 1
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have s2 : ∀ {A V X}, MatrixLinearNs1724 A X → MatrixLinearNs1724 V X → MatrixLinearNs1724 (D.cen A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((matrix_linear_le_lem_2338 _ _ (MatrixLinearNs1450.mono
    ((matrix_linear_le_lem_2338 _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (MatrixLinearNs1450.mono h' le_add_self)).1
  obtain ⟨c₁, mvpoly_poly_eq_lem_1986⟩ : PolynomialRingsNs1260 fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a := by pb
  obtain ⟨c₂, polynomial_rings_eq_lem_4406⟩ : PolynomialRingsNs1260 fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁ := by pb
  obtain ⟨c₃, polynomial_rings_eq_lem_3516⟩ : PolynomialRingsNs1260 fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a) := by pb
  obtain ⟨k, polynomial_rings_exists_lem_690⟩ : PolynomialRingsNs1260 fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B := by pb
  refine ⟨k, fun y U W B b r m f l ex ⟨N, n1, polynomial_rings_not_lem_24⟩ ⟨N', convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ => ?_⟩
  have matrix_linear_le_lem_2040 := abelian_heights_eq_lem_404 (U := W) ⟨r.1, f.1, m⟩
  have polynomial_rings_le_lem_1078 := (core_arithmetic_le_lem_6338 D U y ex.1.1).2.2.2.1
  have core_arithmetic_le_lem_1400 := matrix_linear_mem_lem_2098 polynomial_rings_le_lem_1078 matrix_linear_le_lem_2040
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have witt_subspace_eq_lem_2272 : MatrixLinearNs1724 (D.cen U ⊓ W) (B ^ c₁) := MatrixLinearNs1450.mono (matrix_linear_eq_lem_2186 (U := U) ▸ s2 (MatrixLinearNs1450.mono (hC _ y N r (matrix_linear_eq_lem_5026 ex.1.1) polynomial_rings_not_lem_24).1 (sq n1))
    (MatrixLinearNs1450.mono (hC _ y N' r matrix_linear_le_lem_2040 polynomial_rings_le_lem_1608).1 (sq convexMeasureDef_106))) (mvpoly_poly_eq_lem_1986 B b)
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := (matrix_linear_le_lem_2338 _ _ witt_subspace_eq_lem_2272).1 y core_arithmetic_le_lem_1400
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r core_arithmetic_le_lem_1400 log_sum_prod_exists_lem
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := t1 D t₀ _ y M v p0 core_arithmetic_le_lem_1400 v1
  have witt_subspace_eq_lem_3180 : MatrixLinearNs1724 (.span ℚ {submoduleDef_248 (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (ArtinGaloisNs1886.norm_le_lem_688 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (polynomial_rings_eq_lem_4406 B b)))⟩)
  have h1 : ∀ a ∈ D.cen (.span ℚ {submoduleDef_248 (v *ᵥ t₀)}) ⊓ (D.cen U ⊓ W), CoreArithmeticNs3214 D x a := fun a u => core_arithmetic_le_lem_5742.2 a u.2 (ArtinGaloisNs1886.submodule_iff_lem_152.1 u.1)
  obtain ⟨t, g1, g2, coreArithmeticDef_2204⟩ := matrix_linear_eq_zero_lem_1600 x1.1 (s2 witt_subspace_eq_lem_3180 (MatrixLinearNs1450.mono witt_subspace_eq_lem_2272 (le_add_self.trans (polynomial_rings_eq_lem_4406 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (polynomial_rings_eq_lem_3516 B b))
  have core_arithmetic_le_lem_5916 : x ∈ D.submoduleAbsDef (D.cen U) y := ⟨x1.1, (submodule_eq_lem_226.le x1.2).1⟩
  have core_arithmetic_le_lem_306 : x ∈ matrixLinearDef_666 W := sub_add_cancel x y ▸ add_mem (submodule_eq_lem_226.le x1.2).2 m
  have core_arithmetic_le_lem_2382 := MatrixLinearNs2232.matrix_linear_eq_zero_lem_1286 (h1 _ g2)
  have al : ∀ {a b : IsPolynomialRingsEqPred490 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 h)
  have artin_galois_eq_lem_10278 : prod_eq_of_matrix_sum_lem D U t ≤ D.cen (LinearMap.ker (ad D.L ℚ (submoduleDef_248 t)).mulVecLin) := (matrix_linear_le_lem_56 f (abelian_heights_eq_lem_404 ⟨x1.1, f.1, core_arithmetic_le_lem_306⟩)
    (matrix_linear_mem_lem_2098 (matrix_linear_le_lem_94 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_5916) (abelian_heights_eq_lem_404 ⟨x1.1, MatrixLinearNs2232.matrix_linear_mem_lem_2624 _, core_arithmetic_le_lem_2382⟩)) (A := insert (submoduleDef_248 t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, matrix_linear_iff_lem_1120.1 u.1⟩, fun k => ⟨matrix_linear_iff_lem_1120.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (matrix_linear_eq_zero_lem_1270 fun a u => matrix_linear_iff_lem_1120.2 fun d w => al
        (coreArithmeticDef_2204 a ⟨ArtinGaloisNs1886.submodule_iff_lem_152.2 (al (coreArithmeticDef_2204 _ ⟨ArtinGaloisNs1886.submodule_iff_lem_152.2 (matrix_linear_eq_zero_lem_986 _), core_arithmetic_le_lem_5742.1⟩ (al (ArtinGaloisNs1886.submodule_iff_lem_152.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have artin_galois_eq_lem_1364 : MatrixLinearNs806.MatrixLinearNs946 D (D.cen U) t x := ⟨g2.2.1, fun a u w => matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 (artin_galois_eq_lem_10278 ⟨u, al w⟩)) x core_arithmetic_le_lem_2382⟩
  have artin_galois_eq_lem_4184 : ∀ a ∈ prod_eq_of_matrix_sum_lem D U t, ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (matrix_linear_iff_lem_1120.1 (artin_galois_eq_lem_10278 u) d w)
  have matrix_linear_eq_lem_266 := (matrix_linear_eq_lem_6022 core_arithmetic_le_lem_5916).IsSumPrimeExistsPred2 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at matrix_linear_eq_lem_266
  have matrix_linear_eq_lem_11610 := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at matrix_linear_eq_lem_11610
  exact ⟨t, x, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, ⟨⟨matrix_linear_eq_lem_266 (matrix_linear_le_lem_1350 ((val_fld_3346 D U y).2 ex.1).2.1 ex.2.1 r.1 (matrix_linear_le_lem_94 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_5916) core_arithmetic_le_lem_5916.2 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184), N, n1.trans
    (le_add_self.trans (polynomial_rings_exists_lem_690 B b)), polynomial_rings_not_lem_24⟩, artin_galois_eq_lem_1364, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (polynomial_rings_exists_lem_690 B b))),
    artin_galois_eq_lem_4184⟩, matrix_linear_eq_lem_11610.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (polynomial_rings_exists_lem_690 B b)))⟩
theorem sum_mem_lem_286 {α : MatrixLinearNs898 D D'} {β : MatrixLinearNs898 D' D''} (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun a => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc], fun y u =>
    show submoduleMatrixMatrixDef_2 (β * α) *ᵥ y ∈ D''.X by rw [matrix_eq_lem_2850, ← mulVec_mulVec]; exact h'.2 _ (h.2 y u)⟩
theorem core_arithmetic_eq_lem_376 (γ : matrixLinearDef_768 D.n) (a : IsPolynomialRingsEqPred490 D.n ℚ) : submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_162 γ *ᵥ a = a :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (matrix_linear_eq_lem_8980 γ).2).trans (one_mulVec a))
theorem submodule_iff_lem_204 {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (s : ArtinGaloisNs1640 D W) (o : D.Sub (W.map (submoduleDef_162 γ).mulVecLin)) :
    ArtinGaloisNs1640 D (W.map (submoduleDef_162 γ).mulVecLin) := by
  refine ⟨⟨o, fun v _ => ?_⟩,
    (Submodule.equivMapOfInjective (submoduleDef_162 γ).mulVecLin (Function.LeftInverse.injective (g := (submoduleDef_162 γ⁻¹).mulVec) (core_arithmetic_eq_lem_376 γ))
      W).finrank_eq ▸ s.2⟩
  rw [← core_arithmetic_eq_lem_376 γ⁻¹ v, inv_inv, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (s.1.2 trivial)
  rintro _ ⟨ω, u, a, m, rfl⟩
  refine Submodule.subset_span ⟨artinGaloisDef_1108 ℚ γ * ω * artinGaloisDef_1108 ℚ γ⁻¹, fun z => ?_, _, ⟨a, m, rfl⟩, ?_⟩
  · rw [← core_arithmetic_eq_lem_376 γ⁻¹ z, inv_inv, show ad D.L ℚ (submoduleDef_162 γ *ᵥ _) = _ from matrix_linear_eq_lem_7176 h _]
    have := u (submoduleDef_162 γ⁻¹ *ᵥ z)
    have e := (matrix_linear_eq_lem_8980 (R := ℚ) γ).2
    generalize ad D.L ℚ _ = A at this
    linear_combination (norm := noncomm_ring) artinGaloisDef_1108 ℚ γ * (ω * e * A - A * e * ω + this) * artinGaloisDef_1108 ℚ γ⁻¹
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (submoduleDef_162 γ *ᵥ ω *ᵥ ·) (core_arithmetic_eq_lem_376 γ a).symm
theorem matrix_linear_prop_lem_2378 {C : D.LinearRecurrenceNs6} {k η} {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (u : y ∈ D.X) (v : arithmeticAction γ y ∈ D.X) (h : C.PolynomialRingsNs56 k y η) :
    C.PolynomialRingsNs56 k (arithmeticAction γ y) η := by
  obtain ⟨r, abelianHeightsDef_526, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y u _ v).2 ⟨γ, g, rfl⟩
  obtain ⟨h0, s, s0, h⟩ := h
  exact ⟨h0, s / r, div_ne_zero s0 abelianHeightsDef_526, fun i => by rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ abelianHeightsDef_526]; exact h i⟩

end PureShimura.PolynomialRingsNs606.R
