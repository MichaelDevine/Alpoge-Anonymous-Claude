import Proofs.MatrixLinear.ArtinGaloisNs1886SubmoduleIff208

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)

variable {D : PolynomialRingsNs280} {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_linear_eq_zero_lem_390 {U : MatrixLinearNs1520 D.n} {r : IsPolynomialRingsEqPred490 D.n ℚ} (o : ∀ a ∈ U, matrixLinearDef_2 D r a = 0) {w : IsPolynomialRingsEqPred490 D.n ℝ} (hw : w ∈ matrixLinearDef_666 U) :
    matrixLinearDef_2 D (matrix_linear_prop_of_prime_lem_26 r) w = 0 := by
  have z := WittSubspaceNs26.submodule_mem_lem_98 (Matrix.toLinearMap₂' ℝ (matrix_linear_mem_lem_2370 D.L ℝ) (matrix_linear_prop_of_prime_lem_26 r)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', WittSubspaceNs26.matrix_linear_mem_lem_958, show _ ⬝ᵥ _ = _ from o a ha]; simp) hw
  rwa [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z

theorem matrix_linear_eq_lem_1488 (m0 : MatrixLinearNs14) (abs_exists_lem_148 : PolynomialRingsNs1684) (hk : IsMatrixLinearExistsPred430) (el : IsFinrankExistsPred98) : IsMatrixLinearExistsPred256 := by
  intro D T σ y y' u a pa m h
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨α, Q, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := el D y (T.wf _ _ _ _ m).1 a h
  obtain ⟨β, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := hk D D T T σ α y y' y' u u pa a1 m (a2.symm ▸ m)
  obtain ⟨a', c1, c2⟩ := (abs_exists_lem_148 D u u' w).2.2.1 a _ (polynomial_rings_le_lem_1128 ▸ (abs_exists_lem_148 D u u' w).2.2.2 α β Q polynomial_rings_eq_lem_4406)
  refine ⟨a', ?_, c1⟩
  obtain ⟨Q', rfl⟩ := Polynomial.dvd_iff_isRoot.2 a3
  have e : submoduleMatrixMatrixDef_2 (β - 1) = submoduleMatrixMatrixDef_2 β - 1 := (map_sub (Rat.castHom ℝ).mapMatrix β 1).trans (by rw [map_one]; rfl)
  rw [CoreArithmeticNs3214, matrix_eq_lem_1910, matrix_eq_lem_2154, ← c2, mul_comm, map_mul, matrix_eq_lem_2850, ← mulVec_mulVec, map_sub, Polynomial.aeval_X, map_one, map_one, e,
    sub_mulVec, one_mulVec, ← polynomial_rings_eq_lem_3516, sub_self, mulVec_zero, neg_zero]

theorem matrix_linear_eq_lem_2256 : IsMatrixLinearEqPred928 := by
  intro linear_recurrence_eq_lem_228 m0 abs_exists_lem_148 sp pc matrix_linear_eq_lem_1488 D C σ y u m
  obtain ⟨u', w, -⟩ := (m0 D (matrixLinearDef_1564 C) σ y y u m).1
  obtain ⟨hy, -, wittMvpolyPolyDef_84, -⟩ := C.wf _ _ _ _ m
  have l1 := (abs_exists_lem_148 D u u' w).1
  let c : IsPolynomialRingsEqPred490 D.n ℤ →+ IsPolynomialRingsEqPred490 D.n ℚ := (Int.castAddHom ℚ).compLeft _
  let A := (D.cen (D.submoduleDef_14 y)).toAddSubgroup.comap c
  choose ρ r1 r2 using fun a : A => show ∃ b : A, PolynomialRingsNs1332 u (submoduleDef_248 a.1) (submoduleDef_248 b.1) ∧
      ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a.1 - b.1) i by
    obtain ⟨a', h1, h2⟩ := matrix_linear_eq_lem_1488 D (matrixLinearDef_1564 C) σ y y u _ (pc D D C C) m ((matrix_linear_iff_lem_232 hy).1 a.2)
    obtain ⟨b, rfl, h3⟩ := (l1 _ _ h2).2.2.2.2.2 a.1 rfl
    exact ⟨⟨b, (matrix_linear_iff_lem_232 hy).2 h1⟩, h2, h3⟩
  have key := linear_recurrence_eq_lem_228 A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => -matrixLinearDef_2 D a.1 b.1) fun b b' => by
      rw [← neg_add, matrixLinearDef_2, matrixLinearDef_2, matrixLinearDef_2, ← dotProduct_add, ← mulVec_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show -matrixLinearDef_2 D (a.1 + a'.1) b.1 = -matrixLinearDef_2 D a.1 b.1 + -matrixLinearDef_2 D a'.1 b.1 by rw [matrixLinearDef_2, add_dotProduct, neg_add]; rfl) ρ
    (fun a b => congrArg Neg.neg (matrix_linear_eq_lem_2948 (L := D.L) a.1 b.1)) (fun a ne => neg_pos.2 (not_le.1 fun e => ne (Subtype.ext (funext fun i => by
      have := ((sp D).2 y hy).2.1 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a.1)) ((matrix_linear_iff_lem_232 hy).1 a.2) (by
        rw [matrixLinearDef_2, WittSubspaceNs26.matrix_linear_mem_lem_958, show _ ⬝ᵥ _ = _ from matrix_linear_eq_lem_4036 a.1 a.1]; exact_mod_cast e)
      simpa [matrix_linear_prop_of_prime_lem_26, submoduleDef_248] using congrFun this i)))) (fun a b => congrArg Neg.neg (by
      have := ((l1 _ _ (r1 a)).2.2.1 _ _ (r1 b)).2.2.1
      rw [matrix_linear_eq_lem_4036, matrix_linear_eq_lem_4036] at this
      exact_mod_cast this.symm)) fun a => by
      have e : ∀ i, (3 : ℤ) ∣ ((ρ a).1 - a.1) i := fun i => by
        rw [show (ρ a).1 - a.1 = (u 3 - 1) *ᵥ a.1 - (u 3 *ᵥ a.1 - (ρ a).1) by rw [sub_mulVec, one_mulVec]; abel]
        refine dvd_sub ?_ (r2 a 3 three_pos i)
        rw [mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (wittMvpolyPolyDef_84 i j).mul_right _
      choose b hb using e
      replace hb : (ρ a - a).1 = 3 • b := funext fun i => (hb i).trans (nsmul_eq_mul 3 _).symm
      have : c (ρ a - a).1 ∈ D.cen (D.submoduleDef_14 y) := (ρ a - a).2
      rw [hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Submodule.smul_mem_iff _ (by norm_num)] at this
      exact ⟨⟨b, this⟩, Subtype.ext hb⟩
  intro a ha N i hN
  have := r2 ⟨a, (matrix_linear_iff_lem_232 hy).2 ha⟩ N hN i
  rwa [key] at this

theorem split {U : MatrixLinearNs1520 D.n} (h : D.ArtinGaloisNs1668 U y) (a : IsPolynomialRingsEqPred490 D.n ℚ) : ∃ b ∈ U, ∀ x ∈ U, matrixLinearDef_2 D (a - b) x = 0 := by
  have e : ∀ z, z ∈ (toBilin' (matrix_linear_mem_lem_2370 D.L ℚ)).orthogonal U → ∀ x ∈ U, matrixLinearDef_2 D z x = 0 := fun z hz x hx =>
    (matrix_linear_eq_lem_2948 z x).trans ((toBilin'_apply' _ x z).symm.trans (hz x hx))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (matrix_linear_mem_lem_2370 D.L ℚ)) (W := U) fun x z h => by
    rwa [toBilin'_apply', matrix_linear_eq_lem_2948, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun z a b => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 h a (e z b))
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := a)))
  exact ⟨b, hb, (add_sub_cancel_left b z).symm ▸ e z hz⟩

theorem submodule_exists_lem_18 : D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) = ⊥ ↔ D.submoduleDef_14 y ≤ D.cen (D.submoduleDef_14 y) :=
  Submodule.span_eq_bot.trans ⟨fun h a ha => matrix_linear_iff_lem_1120.2 fun x hx => h _ ⟨x, hx, a, ha, rfl⟩,
    fun h _ ⟨x, hx, a, ha, e⟩ => e ▸ matrix_linear_iff_lem_1120.1 (h ha) x hx⟩
theorem matrix_linear_le_lem_430 {U : MatrixLinearNs1520 D.n} : U ≤ D.cen (D.cen U) := fun a ha => matrix_linear_iff_lem_1120.2 fun x hx => by
  rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 hx a ha, neg_zero]

theorem matrix_linear_eq_lem_5048 : IsMatrixLinearEqPred536 := by
  intro m0 k abs_exists_lem_148 sp pc matrix_linear_eq_lem_1488 rc D C σ y y' u m ⟨hy, cm⟩
  obtain ⟨u', w, m', -⟩ := (m0 D (matrixLinearDef_1564 C) σ y y' u m).1
  have hy' := (C.wf _ _ _ _ m).2.1
  have w' := submodule_iff_lem_208 w
  rw [submodule_exists_lem_18] at cm
  have h1 : ∀ a ∈ D.cen (D.submoduleDef_14 y), ∃ a' ∈ D.cen (D.submoduleDef_14 y'), PolynomialRingsNs1332 u a a' := fun a h =>
    (matrix_linear_eq_lem_1488 D (matrixLinearDef_1564 C) σ y y' u a (pc D D C C) m ((matrix_linear_iff_lem_232 hy).1 h)).imp fun _ e => ⟨(matrix_linear_iff_lem_232 hy').2 e.1, e.2⟩
  have h2 : ∀ a ∈ D.cen (D.submoduleDef_14 y'), ∃ a' ∈ D.cen (D.submoduleDef_14 y), PolynomialRingsNs1332 u' a a' := fun a h =>
    (matrix_linear_eq_lem_1488 D (matrixLinearDef_1564 C) _ y' y u' a (pc D D C C) m' ((matrix_linear_iff_lem_232 hy').1 h)).imp fun _ e => ⟨(matrix_linear_iff_lem_232 hy).2 e.1, e.2⟩
  have c1 := (abs_exists_lem_148 D u u' w).2.1 _ _ h1
  have c2 := (k D u' u w' _ _ ((abs_exists_lem_148 D u' u w').2.1 _ _ h2)).2.2.2.1
  have r1 := (k D u' u w' _ _ (k D u u' w _ _ c1).2.2.2.1).1
  have r2 := (k D u u' w _ _ ((k D u u' w _ _ c2).2.1 _ _ c1).1).1
  rw [inf_of_le_left (show D.cen (D.cen (D.submoduleDef_14 y)) ≤ D.cen (D.submoduleDef_14 y) from fun z hz => matrix_linear_iff_lem_1120.2 fun x hx =>
    matrix_linear_iff_lem_1120.1 hz x (cm hx))] at r2
  have val_le_lem_230 := matrix_linear_le_lem_430.trans ((Submodule.eq_of_le_of_finrank_le inf_le_left (r1.trans r2)).ge.trans inf_le_right)
  refine ⟨⟨hy', submodule_exists_lem_18.2 val_le_lem_230⟩, (abs_exists_lem_148 D u u' w).2.1 _ _ fun a ha => ?_⟩
  obtain ⟨a', a1, a2⟩ := h1 a (cm ha)
  obtain ⟨s, s1, s2⟩ := split (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 hy')) a'
  have mvpoly_poly_eq_lem_1986 := sub_mem a1 (val_le_lem_230 s1)
  obtain ⟨b, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h2 _ mvpoly_poly_eq_lem_1986
  replace polynomial_rings_eq_lem_3516 := ((abs_exists_lem_148 D u' u w').1 _ _ polynomial_rings_eq_lem_3516).1
  have e1 := rc D C σ y y' u _ _ m ((matrix_linear_iff_lem_232 hy).1 polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516
  rw [show matrixLinearDef_2 D y' (matrix_linear_prop_of_prime_lem_26 (a' - s)) = 0 from (matrix_linear_eq_lem_2948 _ _).trans (matrix_linear_eq_zero_lem_390 s2 (matrix_linear_eq_lem_13516 hy').2.2), Complex.ofReal_zero, mul_zero,
    map_eq_zero, mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero] at e1
  have l : D.submoduleDef_14 y ≤ D.submoduleDef_14 y ⊓ LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℚ) b) := sInf_le ⟨fun x hx z hz => by
    rw [matrix_linear_iff_lem_1120.1 (cm hz.1) x hx.1]; exact zero_mem _, submodule_eq_lem_226.ge ⟨(matrix_linear_eq_lem_13516 hy).2.2, matrix_linear_iff_lem_1258.2 fun φ => by
      have := congrArg φ ((matrix_linear_eq_lem_2948 _ _).trans e1)
      rw [LinearMap.mem_ker, toBilin'_apply', ← map_zero φ, ← this]
      simp only [dotProduct, mulVec, map_sum, matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, of_apply, ← Rat.smul_def, ← zsmul_eq_mul, map_smul, map_zsmul,
        Function.comp, smul_eq_mul]⟩⟩
  have e2 : matrixLinearDef_2 D b a = 0 := (toBilin'_apply' _ b a).symm.trans (l ha).2
  rw [(((abs_exists_lem_148 D u u' w).1 _ _ polynomial_rings_eq_lem_3516).2.2.1 _ _ a2).2.2.1] at e2
  have matrix_linear_eq_lem_9940 := ((sp D).2 y' hy').2.1 _ ((matrix_linear_iff_lem_232 hy').1 mvpoly_poly_eq_lem_1986) (by
    rw [matrixLinearDef_2, WittSubspaceNs26.matrix_linear_mem_lem_958, mulVec_sub, dotProduct_sub, show _ ⬝ᵥ _ = _ from e2, show _ ⬝ᵥ _ = _ from s2 s s1]; simp)
  obtain rfl : a' = s := sub_eq_zero.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun matrix_linear_eq_lem_9940 i))
  exact ⟨_, s1, a2⟩

end PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
