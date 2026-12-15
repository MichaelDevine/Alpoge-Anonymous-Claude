import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.MatrixLinear.LMatrixLinear1410

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L Matrix Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {D : PolynomialRingsNs280} {U V : MatrixLinearNs1520 D.n} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}
theorem matrix_linear_mem_lem_2466 (h : D.ArtinGaloisNs1668 U y) : ∀ a ∈ D.submoduleDef_14 y, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U := by
  let N : MatrixLinearNs1520 D.n :=
    { carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U}
      add_mem' := fun a b x u => by rw [matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem (a x u) (b x u)
      zero_mem' := fun x _ => by rw [sum_eq_zero_lem_176, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a x u => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact U.smul_mem c (a x u) }
  suffices D.submoduleDef_14 y ≤ N from fun a u => this u
  refine sInf_le (show D.Sub N ∧ y ∈ matrixLinearDef_666 N from ⟨fun a u b v x w => ?_, matrix_linear_iff_lem_1258.2 fun φ x w => ?_⟩)
  · rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (v x w)) (v _ (u x w))
  · rw [← submodule_mem_lem_92]; exact matrix_linear_iff_lem_1258.1 (h.2.2 x w) φ
theorem matrix_linear_eq_lem_8040 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) *ᵥ y = arithmeticAction γ y := by
  have : submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = γ.1.map (Int.cast : ℤ → ℝ) := by ext i j; simp [submoduleMatrixMatrixDef_2, submoduleDef_162]
  rw [this]; rfl
theorem matrix_linear_le_lem_2412 (h : U ≤ V) : D.submoduleAbsDef U y ⊆ D.submoduleAbsDef V y := fun _ a => ⟨a.1, matrix_linear_iff_lem_238.2 h a.2⟩
variable (x : CoreArithmeticStruct38)
include x
theorem matrix_linear_le_lem_2434 (h : D.ArtinGaloisNs1668 U y) (h' : D.ArtinGaloisNs1668 V y) (s : D.submoduleAbsDef U y ⊆ D.submoduleAbsDef V y) : D.finrankDef_12 U y ≤ D.finrankDef_12 (U ⊓ V) y :=
  ((x.val_fld_3436 D U y h).2.1 _ (matrix_linear_mem_lem_2098 h h') fun _ a => ⟨a.1, by rw [submodule_eq_lem_226]; exact ⟨a.2, (s a).2⟩⟩).1
theorem MatrixLinearStruct130 (h : D.ArtinGaloisNs1668 U y) (h' : D.ArtinGaloisNs1668 V y) (s : D.finrankDef_12 U y ≤ D.finrankDef_12 (U ⊓ V) y) : D.submoduleAbsDef U y ⊆ D.submoduleAbsDef V y :=
  (((x.val_fld_3436 D _ y (matrix_linear_mem_lem_2098 h h')).2.1 U h (matrix_linear_le_lem_2412 inf_le_left)).2 s).ge.trans (matrix_linear_le_lem_2412 inf_le_right)
omit x in
theorem finrank_submodule_le_lem_28 (h : D.ArtinGaloisNs1668 U y) (h' : D.ArtinGaloisNs1668 V y) (s : D.finrankDef_12 U y ≤ D.finrankDef_12 (U ⊓ V) y) : matrixLinearDef_666 U ⊓ D.pp y ≤ matrixLinearDef_666 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 inf_le_left))
    (by rw [finrank_eq_lem_152 h, finrank_eq_lem_152 (matrix_linear_mem_lem_2098 h h')]; omega)).ge.trans (inf_le_left.trans (matrix_linear_iff_lem_238.2 inf_le_right))
theorem matrix_linear_eq_lem_3450 (g : PureShimura.IsMatrixLinearEqPred634 D.L D.y₀ γ) (h : D.ArtinGaloisNs1668 U y) : D.ArtinGaloisNs1668 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) ∧
    arithmeticAction γ '' D.submoduleAbsDef U y = D.submoduleAbsDef (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) ∧ D.finrankDef_12 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) = D.finrankDef_12 U y ∧
    D.submoduleDef_14 (arithmeticAction γ y) = (D.submoduleDef_14 y).map (submoduleDef_162 γ).mulVecLin ∧ (D.CoreArithmeticNs236 U y → D.CoreArithmeticNs236 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y)) := by
  have := x.complex_analytic_eq_lem_634 D D _ U y ((x.lv D 1).2 γ g) h
  rwa [show (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVec = arithmeticAction γ from funext (matrix_linear_eq_lem_8040 γ)] at this
theorem polynomial_rings_eq_lem_3068 (g : PureShimura.IsMatrixLinearEqPred634 D.L D.y₀ γ) (h : y ∈ D.X) : D.sd (arithmeticAction γ y) = D.sd y := by
  obtain ⟨-, -, a, b, -⟩ := matrix_linear_eq_lem_3450 x g (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 h))
  rw [PolynomialRingsNs280.sd, b, a]; rfl
omit x in
theorem artin_galois_eq_lem_118 (γ : matrixLinearDef_768 D.n) (U : MatrixLinearNs1520 D.n) : (U.map (submoduleDef_162 γ).mulVecLin).map (submoduleDef_162 γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem matrix_linear_eq_lem_2542 (matrix_linear_iff_of_submodule_lem_24 : MatrixLinearNs1216.MatrixStruct20) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : D.ArtinGaloisNs1668 U y) {n : ℕ} (d : D.SchemesCurvesNs30 U n) : D.SchemesCurvesNs30 (U.map (submoduleDef_162 γ).mulVecLin) n := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((x.core_arithmetic_le_lem_6338 D U y h).2.1 n).1 d
  exact ((x.core_arithmetic_le_lem_6338 D _ _ (matrix_linear_eq_lem_3450 x (((x.lv D 3).1 γ).1 g).1 h).1).2.1 n).2 ⟨_, ((matrix_linear_iff_of_submodule_lem_24 D).choose_spec U y n v h core_arithmetic_eq_lem_15176).2.2 γ g⟩
theorem matrix_linear_eq_lem_12118 (matrix_linear_iff_of_submodule_lem_24 : MatrixLinearNs1216.MatrixStruct20) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {c : ℝ} (h : H.ConvexMeasurePermNs D y c) : H.ConvexMeasurePermNs D (arithmeticAction γ y) c := by
  obtain ⟨U, X, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := h
  obtain ⟨-, -, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_3450 x (((x.lv D 3).1 γ).1 g).1 a2.1
  exact ⟨_, X, fun e => a1 (by rw [← artin_galois_eq_lem_118 γ U, e, Submodule.map_bot]), polynomial_rings_eq_lem_4406 a2, mvpoly_poly_eq_lem_1986 ▸ Submodule.map_mono a3, matrix_linear_eq_lem_2542 x matrix_linear_iff_of_submodule_lem_24 g a2.1 polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩
theorem schemes_curves_prop_lem_1326 (matrix_linear_iff_of_submodule_lem_24 : MatrixLinearNs1216.MatrixStruct20) (D : PolynomialRingsNs280) (N : ℕ) : ∃ N', ∀ (U V : MatrixLinearNs1520 D.n) y, D.ArtinGaloisNs1668 U y → D.ArtinGaloisNs1668 V y → D.ArtinGaloisNs1668 (U ⊔ V) y →
    (∃ n ≤ N, D.SchemesCurvesNs30 U n) → (∃ n ≤ N, D.SchemesCurvesNs30 V n) → ∃ n ≤ N', D.SchemesCurvesNs30 (U ⊔ V) n := by
  classical
  obtain ⟨c, PP, c0, hr⟩ := x.red D
  have f := PP.finite_toSet.biUnion fun P _ => (Set.finite_Iic N).biUnion fun n _ => x.find D P c n c0
  obtain ⟨N', hN⟩ := ((f.prod f).image fun p => if h : ∃ n, D.SchemesCurvesNs30 (p.1 ⊔ p.2) n then h.choose else 0).bddAbove
  refine ⟨N', fun U V y a b s ⟨n, n1, polynomial_rings_not_lem_24⟩ ⟨m, m1, log_sum_prod_exists_lem⟩ => ?_⟩
  obtain ⟨γ, g, P, p, r⟩ := hr y a.1
  have g' := (((x.lv D 3).1 γ).1 g).1
  have s' := (matrix_linear_eq_lem_3450 x g' s).1
  have e := (x.core_arithmetic_le_lem_6338 D _ _ s').1
  have d := matrix_linear_eq_lem_2542 x matrix_linear_iff_of_submodule_lem_24 (inv_mem g) s' e.choose_spec
  rw [artin_galois_eq_lem_118] at d
  refine ⟨_, hN ⟨(U.map (submoduleDef_162 γ).mulVecLin, V.map (submoduleDef_162 γ).mulVecLin), ⟨Set.mem_biUnion p (Set.mem_biUnion n1 ⟨matrix_linear_eq_lem_2542 x matrix_linear_iff_of_submodule_lem_24 g a polynomial_rings_not_lem_24, _, r, (matrix_linear_eq_lem_3450 x g' a).1⟩),
    Set.mem_biUnion p (Set.mem_biUnion m1 ⟨matrix_linear_eq_lem_2542 x matrix_linear_iff_of_submodule_lem_24 g b log_sum_prod_exists_lem, _, r, (matrix_linear_eq_lem_3450 x g' b).1⟩)⟩, ?_⟩, d⟩
  simp only [← Submodule.map_sup, dif_pos e]
theorem matrix_linear_exists_lem_1286 (matrix_linear_iff_of_submodule_lem_24 : MatrixLinearNs1216.MatrixStruct20) (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (D : PolynomialRingsNs280) (N c : ℕ) : ∃ N', ∀ (U : MatrixLinearNs1520 D.n) y y' t, D.ArtinGaloisNs1668 U y →
    D.submoduleAbsDef U y ⊆ D.submoduleAbsDef (D.submoduleDef_14 y) y → y' ∈ D.submoduleAbsDef U y → MatrixLinearNs806.MatrixLinearNs946 D U t y' → (∃ n ≤ N, D.SchemesCurvesNs30 U n) → H.ConvexMeasurePermNs D y' c →
      ∃ V, D.ArtinGaloisNs1668 V y ∧ D.submoduleAbsDef V y ⊆ D.submoduleAbsDef (D.submoduleDef_14 y) y ∧ D.finrankDef_12 U y < D.finrankDef_12 V y ∧ ∃ n ≤ N', D.SchemesCurvesNs30 V n := by
  obtain ⟨N', hN⟩ := schemes_curves_prop_lem_1326 x matrix_linear_iff_of_submodule_lem_24 D (max N c)
  refine ⟨N', fun U y y' t h s w p ⟨n, n1, polynomial_rings_not_lem_24⟩ ⟨V, m, v0, v1, v2, v3, matrix_linear_le_lem_1238⟩ => ?_⟩
  have h' := matrix_linear_le_lem_94 h w
  have nm := abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 h.1)
  have am := ((x.val_fld_5530 D _ y).1 (matrix_linear_eq_lem_13516 h.1)).1 y' (s w)
  have polynomial_rings_eq_lem_7108 : V ≤ D.submoduleDef_14 y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.ArtinGaloisNs1668 (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, mvpoly_poly_eq_lem_1986, b', polynomial_rings_eq_lem_4406, rfl⟩ := Submodule.mem_sup.1 hb
      rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_eq_lem_1910 a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b mvpoly_poly_eq_lem_1986) (neg_mem (matrix_linear_mem_lem_2466 h' b' (v2 polynomial_rings_eq_lem_4406) a a1))))
        (add_mem (Submodule.mem_sup_left (matrix_linear_mem_lem_2466 h' a' (v2 a2) b mvpoly_poly_eq_lem_1986)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' polynomial_rings_eq_lem_4406)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [matrix_linear_eq_lem_13676, mulVec_add, matrix_linear_eq_lem_5590]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.ArtinGaloisNs1668 (U ⊔ V) y := matrix_linear_le_lem_94 k ⟨h.1, matrix_linear_iff_lem_238.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', matrix_linear_subset_lem_56 x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k ⟨n, le_max_of_le_left n1, polynomial_rings_not_lem_24⟩ ⟨m, le_max_of_le_right (by exact_mod_cast matrix_linear_le_lem_1238), v3⟩⟩
  · obtain ⟨a, a1, b, mvpoly_poly_eq_lem_1986, rfl⟩ := Submodule.mem_sup.1 (matrix_linear_eq_lem_5590.le hz.1)
    rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (finrank_submodule_le_lem_28 h nm (matrix_linear_le_lem_2434 x h nm s) ⟨matrix_linear_mem_of_submodule_lem_232 h.2.2 _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 a a1), _, rfl⟩)
      (matrix_linear_mem_of_submodule_lem_232 nm.2.2 _ (matrix_linear_mem_of_submodule_lem_232 nm.2.2 b (matrix_linear_iff_lem_238.2 polynomial_rings_eq_lem_7108 mvpoly_poly_eq_lem_1986)))
  · have e := ((x.val_fld_3436 D U y' h').2.1 _ k (matrix_linear_le_lem_2412 le_sup_left)).2 (((finrank_le_lem_46 k' w.1).trans le).trans (finrank_le_lem_46 h' h.1))
    have val_iff_lem_340 := ((x.val_fld_3346 D V y').2 v1).2.2 U y' h' ((matrix_linear_le_lem_2412 le_sup_right).trans e.ge)
    have prod_eq_of_matrix_sum_lem := matrix_linear_iff_lem_1120.1 ((((prod_mem_of_submodule_lem_12 D).2 y' w.1).1 _).2 (p.2 _ p.1 (matrix_linear_eq_zero_lem_986 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun a ha => p.2 a (val_iff_lem_340 ha) (prod_eq_of_matrix_sum_lem a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 w.1 hz.2, this, mulVec_zero]; exact zero_mem _
end

section
open OptimalSubvarieties MatrixLinearNs2372
variable {g r M : ℕ} {𝔩 𝔨 𝔪 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (a : CoreArithmeticStruct268)
theorem artin_galois_le_lem_684 (l : coreArithmeticDef_1042) (𝔲 : Sub r) (h : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : 𝔩 ≤ (subsetEqualIndicator g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.val_fld_388 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, mvpoly_poly_eq_lem_1986, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', polynomial_rings_eq_lem_4406, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) polynomial_rings_eq_lem_4406, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 mvpoly_poly_eq_lem_1986 (by simp [PolynomialRingsNs660])).trans (by simp [matrixLinearDef_962])⟩
theorem mvpoly_poly_submodule_exists_lem_26 (h : 𝔩 ≤ 𝔨) (T : ArtinGaloisNs1088 (g + r)) : submodule_abs_mem_lem_20 𝔩 T ≤ submodule_abs_mem_lem_20 𝔨 T := Submodule.span_mono (Set.image_mono h)
include a
theorem matrix_linear_iff_lem_1116 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (h' : OptimalSubvarieties.ArtinGaloisNs1668 𝔨 T) : OptimalSubvarieties.submoduleAbsDef 𝔩 T ⊆ OptimalSubvarieties.submoduleAbsDef 𝔨 T ↔ submodule_abs_mem_lem_20 𝔩 T ≤ submodule_abs_mem_lem_20 𝔨 T := by
  obtain ⟨-, -, e, i, -⟩ := (a.l.val_fld_546 g r 𝔩 T h).2.2.2.1 𝔨 h'
  rw [i]
  show finrank ℂ (submodule_abs_mem_lem_20 𝔩 T) ≤ finrank ℂ (submodule_abs_mem_lem_20 (𝔩 ⊓ 𝔨) T) ↔ _
  rw [e]
  exact ⟨fun u => (Submodule.eq_of_le_of_finrank_le inf_le_left u).ge.trans inf_le_right, fun u => by rw [inf_eq_left.2 u]⟩
theorem matrix_linear_subset_lem_40 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (h' : OptimalSubvarieties.ArtinGaloisNs1668 𝔨 T) (n : 𝔨 ≤ 𝔩.normalizer) (m : OptimalSubvarieties.ArtinGaloisNs1668 𝔪 T) (s : OptimalSubvarieties.submoduleAbsDef 𝔩 T ⊆ OptimalSubvarieties.submoduleAbsDef 𝔪 T)
    (s' : OptimalSubvarieties.submoduleAbsDef 𝔨 T ⊆ OptimalSubvarieties.submoduleAbsDef 𝔪 T) : OptimalSubvarieties.submoduleAbsDef (𝔩 ⊔ 𝔨) T ⊆ OptimalSubvarieties.submoduleAbsDef 𝔪 T := by
  obtain ⟨-, -, e, -, i⟩ := (a.l.val_fld_546 g r 𝔩 T h).2.2.2.1 𝔨 h'
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := i n
  have core_arithmetic_le_lem_3670 : finrank ℂ (submodule_abs_mem_lem_20 (𝔩 ⊔ 𝔨) T) + finrank ℂ (submodule_abs_mem_lem_20 (𝔩 ⊓ 𝔨) T) = finrank ℂ (submodule_abs_mem_lem_20 𝔩 T) + finrank ℂ (submodule_abs_mem_lem_20 𝔨 T) := core_arithmetic_le_lem_2850
  have core_arithmetic_le_lem_3792 := Submodule.finrank_sup_add_finrank_inf_eq (submodule_abs_mem_lem_20 𝔩 T) (submodule_abs_mem_lem_20 𝔨 T)
  rw [e] at core_arithmetic_le_lem_3670
  exact (matrix_linear_iff_lem_1116 a core_arithmetic_le_lem_4728 m).2 ((Submodule.eq_of_le_of_finrank_le (sup_le (mvpoly_poly_submodule_exists_lem_26 le_sup_left T) (mvpoly_poly_submodule_exists_lem_26 le_sup_right T)) (by omega)).ge.trans
    (sup_le ((matrix_linear_iff_lem_1116 a h m).1 s) ((matrix_linear_iff_lem_1116 a h' m).1 s')))
theorem matrix_linear_eq_lem_2528 {𝔲 : Sub r} (IsMatrixSumEqPred2 : MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {γ : IsMultiplicativeSpectrumPoint (g + r)} (i : MatrixLinearNs1276 γ) {c : ℕ} (h : MatrixLinearNs1842.IsCoreArithmeticExistsPred482 𝔲 c T) : MatrixLinearNs1842.IsCoreArithmeticExistsPred482 𝔲 c (MatrixLinearNs2372.arithmeticAction γ.1 T) := by
  obtain ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := h
  obtain ⟨h_step_hyp_35684, c1⟩ := matrix_linear_exists_lem_996 a.G γ 𝔫
  obtain ⟨t1, -, t2⟩ := matrix_linear_dvd_lem_14 a.G a.l i c1
  obtain ⟨matrix_linear_le_lem_2088, -, matrix_linear_lt_lem_352, -⟩ := t2 T n1.1
  have matrix_linear_eq_lem_12402 := ((matrix_linear_dvd_lem_14 a.G a.l i (tensor_liouville_prop_lem_220 a.G a.l i 𝔲 n1.1)).2.2 T n1.1).2.2.1
  have matrix_linear_prop_lem_1706 := ((matrix_linear_dvd_lem_14 a.G a.l i ((a.l.val_fld_1450 g r _ ((a.l.val_fld_346 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 T n1.1).2.2.1
  refine ⟨h_step_hyp_35684, matrix_linear_le_lem_2088 n1, by rw [← matrix_linear_lt_lem_352, ← matrix_linear_eq_lem_12402]; exact Set.image_mono polynomial_rings_not_lem_24, fun u => convexMeasureDef_106 fun Z z => ?_, t1 c polynomial_rings_le_lem_1608⟩
  obtain ⟨Z', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_prop_lem_1706.ge (u (matrix_linear_lt_lem_352.le ⟨Z, z, rfl⟩))
  rwa [← matrix_linear_eq_lem_4446 a.G a.l i z.1, ← matrix_linear_ne_zero_lem_38, matrix_linear_eq_lem_4446 a.G a.l i matrix_linear_mem_lem_1776.1]
theorem matrix_linear_exists_lem_910 (g r N c : ℕ) : ∃ N', ∀ (𝔮 𝔫 val_fld_1926 : Lie (g + r)) (𝔲 val_fld_1400 : Sub r) T T', MatrixLinearNs1842.PolynomialRingsNs2078 𝔲 → MatrixLinearNs1842.PolynomialRingsNs2078 val_fld_1400 → ConvexMeasureNs80 𝔮 𝔫 val_fld_1926 val_fld_1400 → subsetEqualIndicator g 𝔲 ≤ 𝔫 → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T →
    OptimalSubvarieties.ArtinGaloisNs1668 𝔫 T → T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔫 T → OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 T' → OptimalSubvarieties.submoduleAbsDef 𝔫 T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T → MatrixLinearNs466 𝔫 N → MatrixLinearNs1842.IsCoreArithmeticExistsPred482 val_fld_1400 c T' →
      ∃ 𝔪, OptimalSubvarieties.ArtinGaloisNs1668 𝔪 T ∧ subsetEqualIndicator g 𝔲 ≤ 𝔪 ∧ OptimalSubvarieties.submoduleAbsDef 𝔪 T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T ∧ OptimalSubvarieties.finrankDef_12 𝔫 T < OptimalSubvarieties.finrankDef_12 𝔪 T ∧ MatrixLinearNs466 𝔪 N' := by
  obtain ⟨c₀, c0, red⟩ := a.G.red g
  obtain ⟨𝒩, f, hN⟩ := (a.l.val_fld_1900 g r).2.1 c₀ (max N c) c0
  choose z hz using (a.l.val_fld_1900 g r).1
  obtain ⟨N', b⟩ := ((f.prod f).image fun p => z (p.1 ⊔ p.2 ⊓ p.1.normalizer)).bddAbove
  refine ⟨N', fun 𝔮 𝔫 val_fld_1926 𝔲 val_fld_1400 T T' IsMatrixSumEqPred2 h_step_hyp_55838 s u artin_galois_le_lem_2152 n w h_step_hyp_59112 tac_step_4 sz ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ => ?_⟩
  have MatrixLinearNs2856 := a.l.val_fld_546 g r
  have MatrixLinearNs992 := (a.l.val_fld_3830 g r).2.2
  obtain ⟨n', abelianHeightsDef_260, complexAnalyticDef_38⟩ := (MatrixLinearNs2856 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.val_fld_1226 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := matrix_linear_eq_lem_3084 a.l i
  have back : ∀ 𝔩, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T' → MatrixLinearNs466 𝔩 (max N c) → ∃ h_step_hyp_4844 ∈ 𝒩, ∃ h_step_hyp_36778, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ⁻¹.1) h_step_hyp_4844 h_step_hyp_36778 ∧ OptimalSubvarieties.ArtinGaloisNs1668 h_step_hyp_4844 (MatrixLinearNs2372.arithmeticAction γ.1 T') ∧
      OptimalSubvarieties.submoduleAbsDef h_step_hyp_4844 (MatrixLinearNs2372.arithmeticAction γ.1 T') = MatrixLinearNs2372.arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef 𝔩 T' ∧ ∀ 𝔲, subsetEqualIndicator g 𝔲 ≤ 𝔩 → subsetEqualIndicator g 𝔲 ≤ h_step_hyp_4844 := fun 𝔩 h z => by
    obtain ⟨h_step_hyp_27536, c1⟩ := matrix_linear_exists_lem_996 a.G γ 𝔩
    obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_dvd_lem_14 a.G a.l i c1
    obtain ⟨h_step_hyp_4844, m, -, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := (hN _ _ hr (t1 _ z)).2 ((matrix_linear_le_lem_2088 T' w.1).1 h)
    exact ⟨h_step_hyp_4844, m, _, (matrix_linear_exists_lem_996 a.G γ⁻¹ h_step_hyp_4844).choose_spec, x1, core_arithmetic_le_lem_5742.trans (matrix_linear_le_lem_2088 T' w.1).2.2.1.symm, fun 𝔲 e => core_arithmetic_le_lem_5916 𝔲 (t2 𝔲 e)⟩
  obtain ⟨h_step_hyp_8878, m1, -, -, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := back 𝔫 n' (convex_measure_eventually_lem_94 sz (le_max_left _ _))
  obtain ⟨h_step_hyp_8440, log_sum_prod_exists_lem, -, -, core_arithmetic_le_lem_1694, y2, -⟩ := back 𝔨 linear_recurrence_eq_lem_486 (convex_measure_eventually_lem_94 linear_recurrence_eq_lem_844 (le_max_right _ _))
  have u1 : subsetEqualIndicator g val_fld_1400 ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (MatrixLinearNs992 T n.1).2.2.2.2.2 𝔲 IsMatrixSumEqPred2 |>.1
  have am' := am.artin_galois_iff_lem_678.1 (tac_step_4 w)
  have matrix_linear_mem_lem_2754 := ((MatrixLinearNs2856 _ T (am.matrix_linear_prop_lem_2132 a.l)).2.1 T' (tac_step_4 w)).2.1
  have km : OptimalSubvarieties.submoduleAbsDef 𝔨 T' ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T' := linear_recurrence_eq_lem_500.trans (by
    rw [tensorLiouvilleDef_70, sup_comm]
    exact matrix_linear_subset_lem_40 a ((MatrixLinearNs992 T' w.1).2.2.2.2.2 val_fld_1400 h_step_hyp_55838).2.1 ((MatrixLinearNs992 T' w.1).1.matrix_linear_prop_lem_2132 a.l) (artin_galois_le_lem_684 a.l val_fld_1400 (MatrixLinearNs992 T' w.1).1.2.1) (am'.matrix_linear_prop_lem_2132 a.l)
      ((submodule_exists_lem_20 u1 _).trans (by rw [abelianHeightsDef_260, matrix_linear_mem_lem_2754]; exact tac_step_4)) (submodule_exists_lem_20 (am'.matrix_linear_le_lem_1848 a.l) _))
  have matrix_eq_lem_630 : OptimalSubvarieties.ArtinGaloisNs1668 (h_step_hyp_8440 ⊓ h_step_hyp_8878.normalizer) (MatrixLinearNs2372.arithmeticAction γ.1 T') ∧ OptimalSubvarieties.submoduleAbsDef h_step_hyp_8440 (MatrixLinearNs2372.arithmeticAction γ.1 T') ⊆ OptimalSubvarieties.submoduleAbsDef (h_step_hyp_8440 ⊓ h_step_hyp_8878.normalizer) (MatrixLinearNs2372.arithmeticAction γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 g r).2.1
    have ap := (p2 _ x1.1).1.tensor_liouville_le_lem_206 a.l x1
    obtain ⟨e1, e2, -⟩ := (MatrixLinearNs2856 h_step_hyp_8440 _ core_arithmetic_le_lem_1694).2.2.2.1 _ (ap.matrix_linear_prop_lem_2132 a.l)
    rw [← inf_assoc, inf_eq_left.2 (show h_step_hyp_8440 ≤ 𝔭 from fun A h => (p1 A).2 (core_arithmetic_le_lem_1694.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono linear_recurrence_eq_lem_500).trans (((matrix_linear_dvd_lem_14 a.G a.l i (tensor_liouville_prop_lem_220 a.G a.l i val_fld_1400 w.1)).2.2 T' w.1).2.2.1.le.trans (submodule_exists_lem_20 (sup_le (ap.matrix_linear_le_lem_1848 a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (core_arithmetic_le_lem_5916 _ u1 h))) ((core_arithmetic_le_lem_5916 _ u1).trans h_step_hyp_8878.le_normalizer)
  have deriv_norm_integral_le_lem := (((MatrixLinearNs2856 h_step_hyp_8878 _ x1).2.2.2.1 _ matrix_eq_lem_630.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := matrix_linear_exists_lem_996 a.G γ⁻¹ (h_step_hyp_8878 ⊔ h_step_hyp_8440 ⊓ h_step_hyp_8878.normalizer)
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_dvd_lem_14 a.G a.l i' c1
  obtain ⟨matrix_linear_lt_lem_352, -, matrix_linear_eq_lem_12402, -⟩ := matrix_linear_le_lem_2088 _ x1.1
  rw [matrix_linear_eq_lem_4446 a.G a.l i w.1] at matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402
  have up : ∀ 𝔩, MatrixLinearNs2372.arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef 𝔩 T' ⊆ OptimalSubvarieties.submoduleAbsDef (h_step_hyp_8878 ⊔ h_step_hyp_8440 ⊓ h_step_hyp_8878.normalizer) (MatrixLinearNs2372.arithmeticAction γ.1 T') → OptimalSubvarieties.submoduleAbsDef 𝔩 T' ⊆ OptimalSubvarieties.submoduleAbsDef 𝔪 T' :=
    fun 𝔩 h Z z => matrix_linear_eq_lem_12402.le ⟨_, h ⟨Z, z, rfl⟩, matrix_linear_eq_lem_4446 a.G a.l i z.1⟩
  have s1 := up 𝔫 (core_arithmetic_le_lem_5742.ge.trans (submodule_exists_lem_20 le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (matrix_eq_lem_630.2.trans (submodule_exists_lem_20 le_sup_right _)))
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := (MatrixLinearNs2856 𝔪 T' (matrix_linear_lt_lem_352 deriv_norm_integral_le_lem)).2.1 T (s1 (abelianHeightsDef_260.ge (matrix_linear_mem_lem_1500 _ n.1)))
  refine ⟨𝔪, witt_subspace_eq_lem_336, t2 _ ((core_arithmetic_le_lem_5916 _ u).trans le_sup_left), ?_, not_le.1 fun le => linear_recurrence_eq_lem_320 ?_, convex_measure_eventually_lem_94 (t1 _ (hz _)) (b ⟨(h_step_hyp_8878, h_step_hyp_8440), ⟨m1, log_sum_prod_exists_lem⟩, rfl⟩)⟩
  · obtain ⟨h_submodule_hyp_14, c2⟩ := matrix_linear_exists_lem_996 a.G γ (tensorLiouvilleDef_70 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (matrix_linear_dvd_lem_14 a.G a.l i c2).2.2 T' w.1
    have := matrix_linear_subset_lem_40 a x1 matrix_eq_lem_630.1 inf_le_right (r1 (am'.matrix_linear_prop_lem_2132 a.l)) (by rw [core_arithmetic_le_lem_5742, ← r2, abelianHeightsDef_260, matrix_linear_mem_lem_2754]; exact Set.image_mono tac_step_4)
      ((submodule_exists_lem_20 inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [core_arithmetic_exists_lem_182, ← matrix_linear_mem_lem_2754, ← matrix_linear_eq_lem_12402]
    rintro _ ⟨Z, matrix_linear_mem_lem_1776, rfl⟩
    obtain ⟨Z', matrix_linear_ne_zero_lem_38, rfl⟩ := r2.ge (this matrix_linear_mem_lem_1776)
    rwa [matrix_linear_eq_lem_4446 a.G a.l i matrix_linear_ne_zero_lem_38.1]
  · have e1 := tensor_liouville_le_lem_246 a.l n' (matrix_linear_lt_lem_352 deriv_norm_integral_le_lem) s1
    have e2 := ((MatrixLinearNs2856 𝔪 T' (matrix_linear_lt_lem_352 deriv_norm_integral_le_lem)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.val_fld_3704 g r _ _ _ 𝔲 val_fld_1400 T T' s u artin_galois_le_lem_2152 w h_step_hyp_59112).2.2]
    exact Set.subset_inter ((s2.trans e2).trans abelianHeightsDef_260.le) (linear_recurrence_eq_lem_500.trans (submodule_exists_lem_20 (sup_le (h_step_hyp_59112.matrix_linear_le_lem_1848 a.l) (s.le.2.2.2.trans inf_le_left)) _))
end
end MixedShimura
