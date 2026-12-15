import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660
import Proofs.ArtinGalois.ArtinGaloisNs2926PolynomialRingsNs2
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2160.MatrixLinearNs2412
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule Finset
namespace ArtinGaloisNs2926
open MatrixLinearNs718.ArtinGaloisNs2926
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {W : ValuationSubring K} {a b : K} {f : ι → K}
def ρ (W : ValuationSubring K) : W →+* PolynomialRingsNs1156 W := IsLocalRing.residue W
theorem artin_galois_mem_lem_1260 (h : a ∈ W) : matrixLinearDef_666 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem matrix_linear_mem_lem_1366 (h : a ∈ W) (h' : b ∈ W) : matrixLinearDef_666 W (a * b) = matrixLinearDef_666 W a * matrixLinearDef_666 W b := by
  rw [artin_galois_mem_lem_1260 h, artin_galois_mem_lem_1260 h', artin_galois_mem_lem_1260 (mul_mem h h'), ← map_mul]; rfl
theorem matrix_linear_mem_lem_1402 : matrixLinearDef_666 W 1 = 1 := (artin_galois_mem_lem_1260 (one_mem W)).trans (map_one (ρ W))
theorem sum_mem_lem_1288 (h : a ∈ W) (n : ℕ) : matrixLinearDef_666 W (a ^ n) = matrixLinearDef_666 W a ^ n := by rw [artin_galois_mem_lem_1260 h, artin_galois_mem_lem_1260 (pow_mem h n), ← map_pow]; rfl
theorem abs_sum_prod_mem_lem_14 (h : ∀ i, f i ∈ W) : matrixLinearDef_666 W (∑ i, f i) = ∑ i, matrixLinearDef_666 W (f i) := by
  rw [sum_congr rfl fun i _ => artin_galois_mem_lem_1260 (h i), ← map_sum, artin_galois_mem_lem_1260 (sum_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem abs_prod_exists_lem (h : ∀ i, f i ∈ W) : matrixLinearDef_666 W (∏ i, f i) = ∏ i, matrixLinearDef_666 W (f i) := by
  rw [prod_congr rfl fun i _ => artin_galois_mem_lem_1260 (h i), ← map_prod, artin_galois_mem_lem_1260 (prod_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem artin_galois_exists_lem_56 (x : PolynomialRingsNs1156 W) : ∃ a ∈ W, matrixLinearDef_666 W a = x :=
  let ⟨a, e⟩ := IsLocalRing.residue_surjective (R := W) x
  ⟨a.1, a.2, (artin_galois_mem_lem_1260 a.2).trans e⟩
theorem artin_galois_mem_lem_964 (h : ∀ i, f i ∈ W) (N : ℕ) : matrixLinearDef_666 W '' PolynomialRingsNs2 f N = PolynomialRingsNs2 (matrixLinearDef_666 W ∘ f) N := by
  rw [PolynomialRingsNs2, Set.image_image]
  exact Set.image_congr fun α _ => (abs_prod_exists_lem fun i => pow_mem (h i) _).trans (prod_congr rfl fun i _ => sum_mem_lem_1288 (h i) _)
theorem polynomial_rings_eq_lem_500 [Algebra 𝕜 L] [PolynomialRingsNs1660 𝕜 L] [Algebra 𝕜 K] (φ : K →ₐ[𝕜] L) (f : ι → K)
    (h : ∀ a, φ a ∈ IntermediateField.adjoin 𝕜 (Set.range (φ ∘ f))) : PolynomialRingsNs1660 𝕜 K :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  { fg := ⟨(Set.finite_range f).toFinset, eq_top_iff.2 fun a _ => by
      obtain ⟨b, m, e⟩ := (IntermediateField.adjoin_map 𝕜 _ φ).ge (Set.range_comp φ f ▸ h a)
      rw [Set.Finite.coe_toFinset]
      exact φ.injective e ▸ m⟩
    reg := fun a g =>
      let ⟨q, e⟩ := IntermediateField.mem_bot.1 (PolynomialRingsNs1660.reg (φ a) (g.algHom φ))
      IntermediateField.mem_bot.2 ⟨q, φ.injective ((φ.commutes q).trans e)⟩ }
end ArtinGaloisNs2926
open ArtinGaloisNs2926 MatrixLinearNs718.ArtinGaloisNs2926
theorem convex_measure_le_lem_46 (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 𝕜) (matrix_linear_eq_lem_8648 : IsFinrankEventuallyPred2 𝕜) : IsNcardExistsPred28 𝕜 := by
  intro W R L σ _ _ _ _ _ z D s G I H fr s0 mvpolyPolyAbsDef_50 IsAbsSumIffPred2
  obtain ⟨K, _, _, _, _, y, fd, _, hy, hK⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra K L) (_ : Algebra 𝕜 K) (_ : IsScalarTower 𝕜 K L)
      (y : σ → K), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ algebraMap K L ∘ y = z ∧ ∀ a, algebraMap K L a ∈ IntermediateField.adjoin 𝕜 (Set.range z) :=
    ⟨IntermediateField.adjoin 𝕜 (Set.range z), _, _, _, inferInstance, fun i => ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fr.fin, fr.sep, rfl, fun a => a.2⟩
  have := polynomial_rings_eq_lem_500 (IsScalarTower.toAlgHom 𝕜 K L) y (hy ▸ hK :)
  have := polynomial_rings_eq_lem_500 (Algebra.ofId 𝕜 L) (0 : σ → 𝕜) fun a => IntermediateField.algebraMap_mem _ a
  obtain ⟨n, m, m', du⟩ := det_sum_exists_lem (k := K) (L := L)
  obtain ⟨U, fU, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ : ∃ U : Submodule 𝕜 L, U.FG ∧ G ≤ U ∧ (∀ r ∈ I, H r ≤ U) ∧ 1 ∈ U ∧ ∀ l, m l ∈ U ∧ m' l ∈ U :=
    ⟨G ⊔ I.sup H ⊔ span 𝕜 (insert 1 (Set.range m ∪ Set.range m')), (mvpolyPolyAbsDef_50.sup (fg_finset_sup I H fun r _ => IsAbsSumIffPred2 r)).sup
      (fg_span (((Set.finite_range m).union (Set.finite_range m')).insert 1)), le_sup_of_le_left le_sup_left,
      fun r h => le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h)), mem_sup_right (subset_span (.inl rfl)),
      fun l => ⟨mem_sup_right (subset_span (.inr (.inl ⟨l, rfl⟩))), mem_sup_right (subset_span (.inr (.inr ⟨l, rfl⟩)))⟩⟩
  obtain ⟨d, e, d0, -, hd⟩ := den ((fU.mul (fU.mul fU)).map ((Algebra.linearMap K L ∘ₗ
    Algebra.trace K L).restrictScalars 𝕜)) (by rintro _ ⟨x, -, rfl⟩; exact hK _)
  refine ⟨(Q 𝕜 z (e * 3) * U).map (LinearMap.mulLeft 𝕜 (d⁻¹ ^ 3)), ((fg_span (artin_galois_mem_lem_284 _ _)).mul fU).map _, ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := matrix_linear_eq_lem_7804 W R 𝕜 L
  unfold CoreArithmeticNs3170
  filter_upwards [a1, (matrix_linear_eq_lem_7804 W R K L).1, (matrix_linear_eq_lem_8648 W R K L).1 fd, a3 _ (artin_galois_mem_lem_284 z e), eventually_all.2 fun i => R.mem L (z i),
    eventually_all.2 fun i => (R.mem L (m i)).and (R.mem L (m' i)), R.mem L d, R.mem L d⁻¹,
    show {p | p.Prime} ∈ CombinatoricsGraphNs812 from mem_inf_of_right (mem_principal_self _)]
    with p ⟨_, c1, c2⟩ ⟨⟨o⟩, matrix_linear_eq_lem_12938, _⟩ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 wz matrix_linear_mem_lem_2754 wd h_step_hyp_29008 hp o' C hC j r hr q g hg
  obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := @mvpoly_poly_eq_lem_1986 o
  have : FiniteDimensional (PolynomialRingsNs1156 (W K p)) (PolynomialRingsNs1156 (W L p)) := Module.finite_of_finrank_pos (polynomial_rings_eq_lem_3516 ▸ Module.finrank_pos)
  have t0 : ∀ a ∈ W L p, algebraMap K L (Algebra.trace K L a) ∈ W L p ∧
      o.β (Algebra.trace _ _ (matrixLinearDef_666 (W L p) a)) = matrixLinearDef_666 _ (algebraMap K L (Algebra.trace K L a)) := fun a h =>
    ⟨o.mvpoly_poly_le_lem_86.1.ge (polynomial_rings_exists_lem_690 a h).1, (congrArg o.β (polynomial_rings_exists_lem_690 a h).2).trans (o.mvpoly_poly_le_lem_86.2 _)⟩
  have coreArithmeticDef_2492 : ∀ {V : Submodule 𝕜 L} {x}, x ∈ V → matrixLinearDef_666 _ x ∈ IsPolynomialRingsExistsPred102 (W 𝕜 p) (W L p) V := fun h => subset_span ⟨_, h, rfl⟩
  have mvpolyPolyDef_182 : ∀ {V : Submodule 𝕜 L}, V ≤ U → IsPolynomialRingsExistsPred102 (W 𝕜 p) (W L p) V ≤ IsPolynomialRingsExistsPred102 _ _ U := fun h => span_mono (Set.image_mono h)
  have := matrix_linear_prop_of_matrix_lem (τ := o.β.toAddMonoidHom.comp (Algebra.trace (PolynomialRingsNs1156 (W K p)) (PolynomialRingsNs1156 (W L p))).toAddMonoidHom) (d := matrixLinearDef_666 _ d) (e := e) hp hC.lin
    hC.mon hC.gen o.β.range (by
      rintro _ ⟨c, rfl⟩ x
      exact (congrArg o.β (map_smul (Algebra.trace _ _) c x)).trans (map_mul _ _ _))
    (fun x => (congrArg o.β (artin_galois_eq_of_prime_lem_136 hp x)).trans (map_pow _ _ _)) (fun x => ⟨_, rfl⟩) (fun i => ⟨_, (o.mvpoly_poly_le_lem_86.2 (y i)).trans (congrArg _ (congrFun hy i))⟩)
    (m := matrixLinearDef_666 _ ∘ m) (m' := matrixLinearDef_666 _ ∘ m') (fun x => by
      obtain ⟨x, h, rfl⟩ := artin_galois_exists_lem_56 x
      have t := fun l => t0 _ (mul_mem (matrix_linear_mem_lem_2754 l).1 h)
      refine ((congrArg _ (du x)).trans (abs_sum_prod_mem_lem_14 fun l => mul_mem (t l).1 (matrix_linear_mem_lem_2754 l).2)).trans (sum_congr rfl fun l _ => ?_)
      rw [matrix_linear_mem_lem_1366 (t l).1 (matrix_linear_mem_lem_2754 l).2, ← (t l).2, matrix_linear_mem_lem_1366 (matrix_linear_mem_lem_2754 l).1 h]; rfl)
    (matrix_linear_mem_lem_1402 (W := W L p) ▸ coreArithmeticDef_2492 wittMvpolyPolyDef_84) (fun l => ⟨coreArithmeticDef_2492 (u4 l).1, coreArithmeticDef_2492 (u4 l).2⟩) (fun a h b h' c h'' => by
      obtain ⟨a, i, w, rfl⟩ := (a2 p U a).1 h
      obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
      obtain ⟨c, i'', w'', rfl⟩ := (a2 p U c).1 h''
      have t := t0 _ (mul_mem w (mul_mem w' w''))
      rw [← matrix_linear_mem_lem_1366 w' w'', ← matrix_linear_mem_lem_1366 w (mul_mem w' w''), Q, ← artin_galois_mem_lem_964 wz, ← polynomial_rings_eq_lem_4406.1]
      have := coreArithmeticDef_2492 (hd (algebraMap K L (Algebra.trace K L (a * (b * c)))) ⟨_, mul_mem_mul i (mul_mem_mul i' i''), rfl⟩)
      rw [matrix_linear_mem_lem_1366 wd t.1, ← t.2] at this
      exact this)
    (show j ≤ p by nlinarith) (mul_le_mul' (pow_le_pow_left' (mvpolyPolyDef_182 u1) j) (mvpolyPolyDef_182 (core_arithmetic_eq_lem_20322 r hr)) hg)
  obtain ⟨x, i, w, v⟩ := (a2 p (Q 𝕜 z (e * 3) * U) _).1 (mul_le.2 (fun a h b h' => by
    rw [Q, ← artin_galois_mem_lem_964 wz] at h
    obtain ⟨a, i, w, rfl⟩ := (a2 p (Q 𝕜 z (e * 3)) a).1 (span_mono (Set.image_mono subset_span) h)
    obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
    exact matrix_linear_mem_lem_1366 w w' ▸ coreArithmeticDef_2492 (mul_mem_mul i i')) this)
  exact ⟨_, ⟨x, i, rfl⟩, (matrix_linear_mem_lem_1366 (pow_mem h_step_hyp_29008 3) w).trans (by
    rw [v, sum_mem_lem_1288 h_step_hyp_29008, ← mul_assoc, ← mul_pow, ← matrix_linear_mem_lem_1366 h_step_hyp_29008 wd, inv_mul_cancel₀ d0, matrix_linear_mem_lem_1402, one_pow, one_mul])⟩
end MatrixLinearNs2160.MatrixLinearNs2412
