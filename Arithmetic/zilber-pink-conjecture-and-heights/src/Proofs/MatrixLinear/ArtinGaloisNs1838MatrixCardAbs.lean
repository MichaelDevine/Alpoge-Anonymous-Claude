import Proofs.CombinatoricsGraph.ArtinGaloisNs298DegExistsPred4
import Proofs.MatrixLinear.MatrixLinearNs1698ArtinGaloisNs636
import Proofs.MatrixLinear.ArtinGaloisNs1838SubmoduleNeMatrix
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
open CoreArithmeticNs1418 (E ContainsSpecialLinear Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n m' n' : Type} {X Y : ℕ}
def IsMatrixCardAbsExistsPred (e : m' → m) (f : n' → n) : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ :=
  ⟨⟨fun A => A.submatrix e f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem MatrixLinearNs1146.mvpoly_poly_tot_deg_le_lem_20 [Fintype n] {A : Matrix n n ℚ} (h : MatrixLinearNs1146 X A) : ∃ z : ℤ, |z| ≤ (Fintype.card n * X : ℕ) ∧ (z : ℚ) = A.trace := by
  obtain ⟨B, b, rfl⟩ := h
  exact ⟨B.trace, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℤ) fun i _ => b i i).trans
    (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]))), by simp [trace]⟩
theorem matrix_linear_prop_of_submodule_matrix_lem_10 [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)} (h : MatrixLinearNs1724 U X)
    (β : LinearMap.BilinForm ℚ (Matrix m n ℚ)) (hβ : ∀ x, MatrixLinearNs1146 X x → SmoothHypersurfaces Y (β x)) : ComplexAnalyticNs60 (β.orthogonal U) Y :=
  ⟨β '' {x ∈ U | MatrixLinearNs1146 X x}, by rintro _ ⟨x, hx, rfl⟩; exact hβ x hx.2, fun y => ⟨by
    rintro hy _ ⟨x, hx, rfl⟩; exact hy x hx.1, fun hy x hx => by
    have := push (s := {0}) h (LinearMap.flip β y) (fun B b m => hy _ ⟨_, ⟨m, B, b, rfl⟩, rfl⟩) x hx
    rwa [Submodule.span_zero_singleton, Submodule.mem_bot] at this⟩⟩
end
theorem submodule_card_prop_lem_2 {Y : ℕ} {t : AbelianHeightsNs14 g ℚ} (h : MatrixLinearNs1146 Y t) {𝔷 : Lie g} (z : ∀ A, A ∈ 𝔷 ↔ A * t = t * A) :
    ComplexAnalyticNs60 𝔷.toSubmodule (Fintype.card (artinGaloisDef_1040 g) * (1 * Y) + Fintype.card (artinGaloisDef_1040 g) * (Y * 1)) :=
  ⟨Set.range fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ (LinearMap.mulRight ℚ t - LinearMap.mulLeft ℚ t), by
    rintro _ ⟨p, rfl⟩
    exact matrix_abs_le_lem_22.2 fun a b => matrix_abs_le_lem_22.1 (((submodule_matrix_le_lem_12 a b).mul h).core_arithmetic_prop_lem_12 (h.mul (submodule_matrix_le_lem_12 a b))) p.1 p.2,
  fun x => (z x).trans (sub_eq_zero.symm.trans ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
    fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩)⟩
theorem submodule_prop_lem_18 (m1 : IsMatrixLinearIffPred110) {𝔮 : Lie (g + r)} (hp : ∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) (hw : IsConvexMeasureLtPred g r ∈ 𝔮) {X : ℕ}
    (h : MatrixLinearNs1724 𝔮.toSubmodule X) : MatrixLinearNs1724 (tensorLiouvilleDef_20 𝔮).toSubmodule X ∧ MatrixLinearNs1724 (submoduleAbsDef_2 𝔮) X ∧ MatrixLinearNs1724 (core_arithmetic_eq_lem_192 𝔮) X := by
  have e0 : ∀ c a v S, IsMatrixCardAbsExistsPred (fun i => matrix_linear_eq_lem_9940 g r (.inl i)) (fun i => matrix_linear_eq_lem_9940 g r (.inl i)) (linearRecurrenceDef c a v S) = a :=
    fun c a v S => by ext i j; change linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r _) (matrix_linear_eq_lem_9940 g r _) = _; rw [linearRecurrenceDef, diff_deriv_eq_lem_2]; rfl
  have e1 : ∀ c a v S, IsMatrixCardAbsExistsPred (fun i => matrix_linear_eq_lem_9940 g r (.inl i)) (fun i => matrix_linear_eq_lem_9940 g r (.inr (.inr i))) (linearRecurrenceDef c a v S) = v :=
    fun c a v S => by ext i j; change linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r _) (matrix_linear_eq_lem_9940 g r _) = _; rw [linearRecurrenceDef, diff_deriv_eq_lem_2]; rfl
  have e2 : ∀ c a v S, IsMatrixCardAbsExistsPred (fun i => matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (fun i => matrix_linear_eq_lem_9940 g r (.inr (.inr i))) (linearRecurrenceDef c a v S) = S :=
    fun c a v S => by ext i j; change linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r _) (matrix_linear_eq_lem_9940 g r _) = _; rw [linearRecurrenceDef, diff_deriv_eq_lem_2]; rfl
  have k : ∀ A ∈ 𝔮, ∃ c, ∃ a ∈ tensorLiouvilleDef_20 𝔮, ∃ v ∈ submoduleAbsDef_2 𝔮, ∃ S ∈ core_arithmetic_eq_lem_192 𝔮, A = linearRecurrenceDef c a v S := fun A hA => by
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 m1).1 (hp A hA)
    obtain ⟨h0, h1, h2⟩ := IsMatrixLinearIffPred80 m1 hp (𝔮.le_normalizer hw) hA
    refine ⟨c, a, (matrix_linear_iff_lem_96 m1 hp).2 (Set.mem_of_eq_of_mem ?_ (𝔮.sub_mem h0 (𝔮.smul_mem c hw))), v, h1, S, h2, rfl⟩
    change matrixLinearDef_1478 ℚ m1 (0, a, 0, 0) = matrixLinearDef_1478 ℚ m1 (c, a, 0, 0) - c • matrixLinearDef_1478 ℚ m1 (1, 0, 0, 0)
    rw [← map_smul, ← map_sub]; congr 1; simp
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [← e0 0 a 0 0]
    refine push h _ (fun B b m => ?_) _ ((matrix_linear_iff_lem_96 m1 hp).1 ha)
    refine ⟨?_, MatrixLinearNs1146.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, ha, v, -, S, -, e⟩ := k _ m
    rwa [e, e0]
  · rw [← e1 0 0 a 0]
    refine push h _ (fun B b m => ?_) _ ((submodule_abs_iff_lem_8 m1).1 ha)
    refine ⟨?_, MatrixLinearNs1146.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, ha, S, -, e⟩ := k _ m
    rwa [e, e1]
  · rw [← e2 0 0 0 a]
    refine push h _ (fun B b m => ?_) _ ((submodule_abs_iff_lem_4 m1).1 ha)
    refine ⟨?_, MatrixLinearNs1146.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, -, S, ha, e⟩ := k _ m
    rwa [e, e2]
def IsSubmoduleCardExistsPred (𝔫 : Lie g) (t : AbelianHeightsNs14 g ℚ) : Prop := ∀ τ, MatrixLinearNs2372.ArtinGaloisNs1668 𝔫 τ → ∃ τ' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔫 τ, artinGaloisDef_132 τ' * toR t = toR t * artinGaloisDef_132 τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → artinGaloisDef_132 τ' * toR A = toR A * artinGaloisDef_132 τ'
theorem submodule_exists_of_card_lem_2 (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (t1 : MatrixLinearNs1854.PolynomialRingsNs120) (g R : ℕ) (d1 : Fintype.card (artinGaloisDef_1040 g) ≤ R) (d2 : Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ≤ R) :
    ∃ f, CoreArithmeticNs226 18 R f ∧ ∀ (𝔫 : Lie g) X, MatrixLinearNs1724 𝔫.toSubmodule X → ∃ t ∈ 𝔫, MatrixLinearNs1146 (f X) t ∧ IsSubmoduleCardExistsPred 𝔫 t := by
  have k := card_eq_lem_484 R (artinGaloisDef_1040 g × artinGaloisDef_1040 g)
  have n := CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g))
  refine ⟨_, (k.comp (k.add (k.comp ((k.comp (n.mul (n.mul ((CoreArithmeticNs226.const R 1).mul (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R))))).add
    (CoreArithmeticNs226.const R 1))))).mono, fun 𝔫 X h => ?_⟩
  let β : LinearMap.BilinForm ℚ (AbelianHeightsNs14 g ℚ) := (LinearMap.mul ℚ (AbelianHeightsNs14 g ℚ)).flip.compr₂ (traceLinearMap _ ℚ ℚ)
  have s1 := matrix_linear_eq_lem_2854 (matrix_linear_prop_of_submodule_matrix_lem_10 h β fun x hx => matrix_abs_le_lem_22.2 fun i j => ((submodule_matrix_le_lem_12 i j).mul hx).mvpoly_poly_tot_deg_le_lem_20)
  have hW : ∀ y, y ∈ β.orthogonal 𝔫.toSubmodule ↔ ∀ x ∈ 𝔫, (y * x).trace = 0 := fun _ => Iff.rfl
  generalize β.orthogonal 𝔫.toSubmodule = W at s1 hW
  beta_reduce
  generalize coreArithmeticDef_352 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (Fintype.card (artinGaloisDef_1040 g) * _) = Y at s1 ⊢
  have s2 : MatrixLinearNs1724 (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}) (Y + 1) := sup_le
    (s1.trans (Submodule.span_mono fun A h => ⟨Submodule.mem_sup_left h.1, MatrixLinearNs1146.mono h.2 (Nat.le_succ Y)⟩))
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      matrix_abs_lt_lem_74.mono (Nat.le_add_left 1 Y)⟩))
  have witt_subspace_eq_lem_2272 := matrix_linear_eq_lem_2854 ((matrix_linear_eq_lem_7846 h).convex_measure_prop_lem_8 (matrix_linear_eq_lem_7846 s2))
  generalize coreArithmeticDef_352 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (coreArithmeticDef_352 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) X + _) = Z at witt_subspace_eq_lem_2272 ⊢
  have combinatoricsGraphDef_306 : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := abs_lt_lem_434 ℚ
  by_cases c : ∃ x ∈ 𝔫.toSubmodule ⊓ (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}), MatrixLinearNs1146 Z x ∧ x ∉ W
  · obtain ⟨_, ⟨x1, core_arithmetic_le_lem_5742⟩, ⟨B, b, rfl⟩, core_arithmetic_le_lem_5916⟩ := c
    obtain ⟨w, hw, _, hy, e⟩ := Submodule.mem_sup.1 core_arithmetic_le_lem_5742
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have a0 : a.num ≠ 0 := Rat.num_ne_zero.2 (by rintro rfl; exact core_arithmetic_le_lem_5916 (by rwa [← e, zero_smul, add_zero]))
    have e1 : combinatoricsGraphDef_32 ((a.num * a.den) • B) = ((a.num : ℚ) * a.den) • B.map (Int.cast : ℤ → ℚ) := by
      ext i j; simp only [combinatoricsGraphDef_32, map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    refine ⟨_, x1, ⟨B, b, rfl⟩, fun τ hτ => ?_⟩
    obtain ⟨τ', h4, h5⟩ := t1 g 𝔫 τ (a.num.natAbs * a.num.natAbs) ((a.num * a.den) • B) hτ
      (Nat.mul_pos (Int.natAbs_pos.2 a0) (Int.natAbs_pos.2 a0))
      (e1 ▸ 𝔫.smul_mem _ x1) ((hW _).1 (by
        rw [e1, ← e, combinatoricsGraphDef_306, ← Int.cast_natCast, Int.natAbs_mul_self, smul_add, smul_smul, mul_assoc, mul_comm _ a,
          Rat.mul_den_eq_num, Int.cast_mul, sub_add_cancel_right]
        exact W.neg_mem (W.smul_mem _ hw)))
    have core_arithmetic_eq_lem_23628 : ∀ A ∈ 𝔫, A * B.map (Int.cast : ℤ → ℚ) = B.map (Int.cast : ℤ → ℚ) * A → artinGaloisDef_132 τ' * toR A = toR A * artinGaloisDef_132 τ' :=
      fun A hA h => h5.2 A hA (by rw [e1, mul_smul_comm, smul_mul_assoc, h])
    exact ⟨τ', h4, core_arithmetic_eq_lem_23628 _ x1 rfl, core_arithmetic_eq_lem_23628⟩
  · refine ⟨0, zero_mem _, matrix_eq_lem_1320, fun τ hτ => ?_⟩
    obtain ⟨N, hN, h1⟩ := (core_arithmetic_le_lem_6338 g 𝔫 τ hτ).2.2.1
    obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
    have h4 := (hW _).2 h3
    have h5 : combinatoricsGraphDef_32 t ∈ W := (witt_subspace_eq_lem_2272.trans (Submodule.span_le.2 fun x hx => not_not.1 fun n => c ⟨x, hx.1, hx.2, n⟩))
      ⟨h2, Submodule.mem_sup.2 ⟨_, W.neg_mem h4, _, Submodule.mem_span_singleton.2 ⟨(N : ℚ), rfl⟩, by
        rw [combinatoricsGraphDef_306, neg_sub, sub_add_cancel]⟩⟩
    have z : combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
    obtain ⟨τ', core_arithmetic_eq_lem_23628, h7⟩ := t1 g 𝔫 τ N 0 hτ hN (z ▸ zero_mem _) ((hW _).1 (by
      rw [z, sub_zero]; exact sub_add_cancel ((N : ℚ) • combinatoricsGraphDef_32 (J (Fin g) ℤ)) (combinatoricsGraphDef_32 t) ▸ W.add_mem h4 h5))
    have h_dvd_hyp_98 : ∀ A ∈ 𝔫, A * 0 = 0 * A → artinGaloisDef_132 τ' * toR A = toR A * artinGaloisDef_132 τ' := fun A hA h => h7.2 A hA (by rwa [z])
    exact ⟨τ', core_arithmetic_eq_lem_23628, h_dvd_hyp_98 _ (zero_mem _) rfl, h_dvd_hyp_98⟩
theorem matrix_linear_iff_lem_458 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (m1 : IsMatrixLinearIffPred110) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_4138 : IsMatrixLinearIffPred74) (val_fld_3294 : IsMatrixLinearIffPred28) {𝔮 𝔟 : Lie (g + r)}
    {T : ArtinGaloisNs1088 (g + r)} (hA : ConvexMeasureNs1540 𝔮 T) (hw : IsConvexMeasureLtPred g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer)
    {t : AbelianHeightsNs14 g ℚ} (ht : IsSubmoduleCardExistsPred (tensorLiouvilleDef_20 𝔟) t) (L : Sub r) (hL : L = core_arithmetic_eq_lem_192 𝔮) : ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ A * t = t * A) ∧
      CoreArithmeticNs1322 (tensorLiouvilleDef_20 𝔮 ⊓ 𝔷) (submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟)) L ∧
      ConvexMeasureNs80 𝔮 𝔟 (mk true (tensorLiouvilleDef_20 𝔮 ⊓ 𝔷) (submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟)) L) (L ⊓ core_arithmetic_eq_lem_192 𝔟) := by
  have polynomialRingsDef_1072 := hA.2.1
  have pb : ∀ A ∈ 𝔟, IsTensorLiouvilleExistsPred10 A := fun A h => polynomialRingsDef_1072 A (h1 h)
  obtain ⟨artin_galois_eq_lem_1714, -, eq, -⟩ := (val_fld_4138 g r T hA.1).2.2.1 𝔮 polynomialRingsDef_1072 (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, ConvexMeasureNs1540 𝔮 T → ArtinGaloisNs1668 𝔟 T := fun T h =>
    (((val_fld_5106 g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((val_fld_5106 g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, ConvexMeasureNs1540 𝔮 T → (MatrixLinearNs2372.ArtinGaloisNs1668 (tensorLiouvilleDef_20 𝔟) (tau_2 T) ∧ ∀ b ∈ submoduleAbsDef_2 𝔟, artinGaloisDef_132 (tau_2 T) * submoduleMatrixMatrixDef_2 b ∈ submoduleMatrixSubmoduleDef ℝ (submoduleAbsDef_2 𝔟)) ∧ _ := fun T h =>
    have a := (val_fld_4138 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((val_fld_4138 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := matrix_linear_prop_of_submodule_lem_56 l1 hA.1.2 (gb T hA).1.2
  have matrix_linear_mem_lem_1976 : tensorLiouvilleDef_20 𝔟 ≤ tensorLiouvilleDef_20 𝔮 := fun _ h => (matrix_linear_iff_lem_96 m1 polynomialRingsDef_1072).2 (h1 ((matrix_linear_iff_lem_96 m1 pb).1 h))
  have witt_subspace_le_of_fin_place_ideal_lem_2 : submoduleAbsDef_2 𝔟 ≤ submoduleAbsDef_2 𝔮 := fun _ h => (submodule_abs_iff_lem_8 m1).2 (h1 ((submodule_abs_iff_lem_8 m1).1 h))
  have matrix_linear_le_lem_2210 : core_arithmetic_eq_lem_192 𝔟 ≤ core_arithmetic_eq_lem_192 𝔮 := fun _ h => (submodule_abs_iff_lem_4 m1).2 (h1 ((submodule_abs_iff_lem_4 m1).1 h))
  have L2 := hL.le
  have ArtinGaloisNs1838 : core_arithmetic_eq_lem_192 𝔮 ≤ L ⊔ core_arithmetic_eq_lem_192 𝔟 := hL.ge.trans le_sup_left
  have ConvexMeasureNs386 := fun x hx y hy => hL.ge (artin_galois_eq_lem_1714.2.2.2 x hx y hy)
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have tr : CoreArithmeticNs1322 (tensorLiouvilleDef_20 𝔮 ⊓ 𝔷) (submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟)) L := ⟨fun a h => artin_galois_eq_lem_1714.1 a h.1, fun S h => artin_galois_eq_lem_1714.2.1 S (L2 h),
    fun a ha v core_arithmetic_eq_lem_15176 => ⟨artin_galois_eq_lem_1714.2.2.1 a ha.1 v core_arithmetic_eq_lem_15176.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((matrix_linear_iff_lem_96 m1 polynomialRingsDef_1072).1 ha.1)) _ ((submodule_abs_iff_lem_8 m1).1 hx)
      rw [matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (artin_galois_eq_lem_1714.1 a ha.1) tendsto_sum_mem_lem_12] at h4
      have h5 := (IsMatrixLinearIffPred80 m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (core_arithmetic_eq_lem_24942 (artin_galois_eq_lem_1714.1 a ha.1) x v).trans (neg_eq_zero.2 (core_arithmetic_eq_lem_15176.2 _ h5))⟩, fun x hx y hy => ConvexMeasureNs386 x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (tensorLiouvilleDef_20 𝔮 ⊓ 𝔷) (submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ artin_galois_eq_lem_1714).1 A).2 ⟨c, hc, a, ha.1, v, core_arithmetic_eq_lem_15176.1, S, L2 hS, e⟩)
  have hw' := matrix_linear_mem_of_submodule_lem_94 m1 tr true
  have matrix_det_le_of_cont_lem := fun T h => ((val_fld_4138 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  refine ⟨𝔷, matrix_linear_mem_lem_1776, tr, ?_⟩
  generalize mk true (tensorLiouvilleDef_20 𝔮 ⊓ 𝔷) (submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟)) L = val_fld_1926 at *
  refine ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(submodule_abs_iff_lem_4 m1).1 (e2.ge hS.1), (submodule_abs_iff_lem_4 m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((val_fld_4138 g r T h.1).2.1 _ _ _ artin_galois_eq_lem_1714).1.1 (eq ▸ h :)
  obtain ⟨τ', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (matrix_linear_le_of_submodule_matrix_lem_2 ℝ (A := submoduleAbsDef_2 𝔟) (B := submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ witt_subspace_le_of_fin_place_ideal_lem_2, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, sum_eq_lem_1098⟩ := Submodule.mem_sup.1 (matrix_linear_le_of_submodule_matrix_lem_2 ℂ ArtinGaloisNs1838 a2)
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 τ' mvpoly_poly_eq_lem_1986.1 v' s' (submodule_abs_eq_lem_4 ℂ tr.2.1 _ hs')
  have d1 : ConvexMeasureNs1540 val_fld_1926 (IsConvexMeasureExistsPred2 τ' v' s') := matrix_det_le_of_cont_lem _ c1 (by
    rw [c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634]
    refine ⟨⟨mvpoly_poly_eq_lem_1986.1, tr.1, ?_⟩, hv', hs'⟩
    have := (core_arithmetic_le_lem_2090 g).1 {tensorLiouvilleDef_20 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (artinGaloisDef_132 τ') (artinGaloisDef_132 (tau_2 T)) ▸ (matrixLinearDef_666 (tensorLiouvilleDef_20 𝔮)).add_mem (submodule_ne_of_matrix_lem ℝ (A := (tensorLiouvilleDef_20 𝔟).toSubmodule) matrix_linear_mem_lem_1976 mvpoly_poly_eq_lem_1986.2)
      a0.2.2, (matrix_linear_ne_zero_lem_38 _).2 polynomial_rings_eq_lem_4406⟩)
  have d2 : IsConvexMeasureExistsPred2 τ' v' s' ∈ submoduleAbsDef 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ mvpoly_poly_eq_lem_1986, ?_, ?_⟩
    · rw [matrix_linear_eq_lem_12938, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [combinatoricsGraphDef_634, ← sum_eq_lem_1098, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((val_fld_3294 g r _ _ (((val_fld_5106 g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((val_fld_3294 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have core_arithmetic_le_lem_3474 := (((val_fld_4138 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(val_fld_1926.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : submoduleAbsDef_2 (val_fld_1926 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v core_arithmetic_eq_lem_15176 => cp.disjoint.le_bot
    ⟨(submodule_abs_iff_lem_8 m1).2 ((submodule_abs_iff_lem_8 m1).1 core_arithmetic_eq_lem_15176).2, (e1.le ((submodule_abs_iff_lem_8 m1).2 ((submodule_abs_iff_lem_8 m1).1 core_arithmetic_eq_lem_15176).1)).2⟩
  have f2 : core_arithmetic_eq_lem_192 (val_fld_1926 ⊓ 𝔟) = L ⊓ core_arithmetic_eq_lem_192 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, submodule_abs_iff_lem_4 m1, submodule_abs_iff_lem_4 m1, submodule_abs_iff_lem_4 m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, matrix_linear_eq_zero_lem_106 l1 mvpoly_poly_eq_lem_1986.1 fun A hA => by
    have := (matrix_linear_iff_lem_96 m1 d3.2.1).1 hA
    exact polynomial_rings_eq_lem_3516 A ((matrix_linear_iff_lem_96 m1 pb).2 this.2) ((matrix_linear_mem_lem_1776 A).1 (e0.le ((matrix_linear_iff_lem_96 m1 d1.2.1).2 this.1)).2)] at core_arithmetic_le_lem_3474
  exact ⟨_, d2, d1, by omega⟩
theorem matrix_linear_prop_lem_2086 (sqrtNormIntegralDef : ArtinGaloisNs94) (val_fld_1812 : IsDetIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) {α : AbelianHeightsNs14 (g + r) ℚ} (polynomialRingsDef_1072 : IsMatrixLinearMemPred2 α) {𝔮 𝔟 𝔨 h_ideal_hyp_114 h_ideal_hyp_32 h_step_hyp_8440 : Lie (g + r)}
    {𝔲 : Sub r} (matrix_linear_prop_of_prime_lem_26 : CoreArithmeticNs3204 α 𝔮 h_ideal_hyp_114) (IsCoreArithmeticLtPred24 : CoreArithmeticNs3204 α 𝔟 h_ideal_hyp_32) (coreArithmeticDef_926 : CoreArithmeticNs3204 α 𝔨 h_step_hyp_8440) (s : ConvexMeasureNs80 h_ideal_hyp_114 h_ideal_hyp_32 h_step_hyp_8440 𝔲) : ConvexMeasureNs80 𝔮 𝔟 𝔨 𝔲 := by
  have hu := det_iff_lem_4 polynomialRingsDef_1072
  obtain ⟨pq', matrix_linear_eq_lem_2250, -, core_arithmetic_eq_lem_23628⟩ := val_fld_2816 g r _ polynomialRingsDef_1072
  obtain ⟨⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, linear_recurrence_eq_lem_844⟩ := s
  have ci : CoreArithmeticNs3204 α (𝔨 ⊓ 𝔟) (h_step_hyp_8440 ⊓ h_ideal_hyp_32) := fun A => and_congr (coreArithmeticDef_926 A) (IsCoreArithmeticLtPred24 A)
  refine ⟨⟨(matrix_linear_iff_of_det_lem_4 hu IsCoreArithmeticLtPred24 matrix_linear_prop_of_prime_lem_26).2 linear_recurrence_eq_lem_476, (matrix_linear_iff_of_det_lem_4 hu matrix_linear_prop_of_prime_lem_26 (matrix_linear_prop_lem_706 hu IsCoreArithmeticLtPred24)).2 linear_recurrence_eq_lem_486, (matrix_linear_iff_of_det_lem_4 hu coreArithmeticDef_926 matrix_linear_prop_of_prime_lem_26).2 linear_recurrence_eq_lem_500, (matrix_linear_iff_of_det_lem_4 hu (matrix_linear_eq_lem_2250 𝔲) ci).2 linear_recurrence_eq_lem_320⟩,
    fun T h => ?_⟩
  obtain ⟨X, a1, a2, a3⟩ := linear_recurrence_eq_lem_844 _ (((core_arithmetic_eq_lem_23628 _ _ matrix_linear_prop_of_prime_lem_26).2.2 T h.1).2.1 h)
  rw [← ((core_arithmetic_eq_lem_23628 _ _ IsCoreArithmeticLtPred24).2.2 T h.1).2.2.1] at a1
  obtain ⟨T', a1, rfl⟩ := a1
  have polynomial_rings_le_lem_1128 := (((val_fld_2816 g r _ pq').2.2.2 _ _ (artin_galois_eq_lem_822 hu coreArithmeticDef_926)).2.2 _ a2.1).2.1 a2
  have polynomial_rings_le_lem_1056 := matrix_linear_eq_lem_12616 sqrtNormIntegralDef val_fld_1812 val_fld_2816 pq' a1.1
  rw [nonsing_inv_nonsing_inv _ hu] at polynomial_rings_le_lem_1056
  exact ⟨T', a1, polynomial_rings_le_lem_1056 ▸ polynomial_rings_le_lem_1128, ((core_arithmetic_eq_lem_23628 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩

theorem matrix_linear_prop_lem_2304 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (t1 : MatrixLinearNs1854.PolynomialRingsNs120) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138)
    (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (val_fld_3294 : IsMatrixLinearIffPred28) (matrix_linear_exists_lem_470 : MatrixLinearNs1698.coreArithmeticDef_964) (artinGaloisDef_1108 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (mu : ArtinGaloisNs298.IsDegExistsPred4) :
    ArtinGaloisNs298.IsSubmoduleExistsPred24 := by
  intro g M lv r R₀ scheme_eq_lem_284 𝔲 𝔫 T hN hu' hS
  obtain ⟨hB, hg, hr, hM⟩ := scheme_eq_lem_284.matrix_linear_mem_of_mvpoly_poly_lem_134 lv
  obtain ⟨c, c1, c0, c2⟩ := matrix_linear_exists_lem_470 g R₀ hB hg
  obtain ⟨e, matrix_linear_eq_zero_lem_1192, he⟩ := matrix_linear_exists_lem_1030 l1 sqrtNormIntegralDef core_arithmetic_le_lem_6338 s1 witt_subspace_eq_lem_2272 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 val_fld_2816 val_fld_4138 g r c0 _ (hB.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hg) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hr) c1
    (E 10 R₀) (CoreArithmeticNs1418.abs_le_lem_1444 9 1 R₀).le
  have hd : MatrixLinearNs1998 g r (E 10 R₀) := submodule_matrix_card_lt_lem hB hg hr (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by decide) _)
  have d0 : Fintype.card (Fin r) ≤ E 10 R₀ := (Fintype.card_fin r).trans_le (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 10 hr)
  have mvpoly_poly_eq_lem_126 : Le 57 (E 10 R₀) ((R₀ + 2) ^ e) := ((Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 10 R₀)).add Le.abelian_heights_le_lem_14).pow matrix_linear_eq_zero_lem_1192
  have fin : ∀ {a}, Le 99 (E 10 R₀) a → a ≤ E 11 R₀ := CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB
  generalize E 10 R₀ = R at hd d0 mvpoly_poly_eq_lem_126 fin
  obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ := id hd
  obtain ⟨𝔭, hp1, -⟩ := (val_fld_5106 g r).2.1
  obtain ⟨f, pf, hf⟩ := submodule_exists_of_card_lem m1 log_sum_prod_exists_lem g r R d1
  obtain ⟨fn, suppCoeffSumDef_2, hn⟩ := submodule_matrix_exists_of_card_lem (artinGaloisDef_1040 (g + r)) R combinatorics_graph_eq_lem_3330 matrix_eq_zero_lem_198
  obtain ⟨artin_galois_mem_lem_526, pi, hi⟩ := matrix_linear_exists_of_submodule_lem_42 m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  obtain ⟨abelianHeightsDef_16, core_arithmetic_eq_zero_lem_70, hz⟩ := submodule_exists_of_card_lem_2 core_arithmetic_le_lem_6338 t1 g R d1 d2
  have n := CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g))
  have o := CoreArithmeticNs226.const R 1
  have BinaryPolynomial := pi.comp (suppCoeffSumDef_2.comp pf)
  have MatrixLinearNs1854 := (card_eq_lem_484 R (artinGaloisDef_1040 g × artinGaloisDef_1040 g)).comp (((card_eq_lem_484 R (artinGaloisDef_1040 g × artinGaloisDef_1040 g)).comp BinaryPolynomial).add
    ((n.mul (o.mul core_arithmetic_eq_zero_lem_70)).add (n.mul (core_arithmetic_eq_zero_lem_70.mul o))))
  have CoreArithmeticNs1156 := (card_eq_lem_484 R (artinGaloisDef_1040 g × Fin r)).comp (((card_eq_lem_484 R (artinGaloisDef_1040 g × Fin r)).comp BinaryPolynomial).add
    ((CoreArithmeticNs226.const R (Fintype.card (Fin r))).mul (n.mul ((CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).mul (n.mul (o.mul o))))))
  have coreArithmeticDef_1234 := fin ((CoreArithmeticNs226.mono (j := 57) (pf.comp ((((CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).add BinaryPolynomial).add MatrixLinearNs1854).add CoreArithmeticNs1156))).val mvpoly_poly_eq_lem_126).mono
  replace mvpoly_poly_eq_lem_126 := fin mvpoly_poly_eq_lem_126.mono
  obtain ⟨γ, hγ, hT⟩ := (abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c c2 T hN.1
  have val_fld_110 := ((log_sum_prod_exists_lem g r).2.2.1 γ hγ).1
  obtain ⟨h_step_hyp_8878, cn⟩ := det_exists_lem_54 (det_iff_lem_4 val_fld_110) 𝔫
  have artin_galois_eq_lem_4184 := (val_fld_2816 g r _ val_fld_110).2.2.2 _ _ cn
  obtain ⟨q, v, s, 𝔨, q0, witt_subspace_eq_lem_336, hs, core_arithmetic_eq_lem_15176, hs', val_lt_lem_128, hw, -, s0, s1, s2⟩ := he h_step_hyp_8878 _ R₀ hT
    (by rw [(sqrtNormIntegralDef _).1]; exact (artin_galois_eq_lem_4184.2.2 T hN.1).1 hN) (artin_galois_eq_lem_4184.1 γ rfl _ hS)
  have core_arithmetic_iff_lem_206 : MatrixLinearNs1146 ((R₀ + 2) ^ e) (abs_mem_lem_412 ℚ v) := ⟨v, by exact_mod_cast core_arithmetic_eq_lem_15176, rfl⟩
  have is : MatrixLinearNs1146 ((R₀ + 2) ^ e) (abs_mem_lem_412 ℚ s) := ⟨s, by exact_mod_cast hs', rfl⟩
  beta_reduce at coreArithmeticDef_1234
  generalize (R₀ + 2) ^ e = X at witt_subspace_eq_lem_336 s0 s1 s2 core_arithmetic_iff_lem_206 is mvpoly_poly_eq_lem_126 coreArithmeticDef_1234
  obtain ⟨α, pa, val_lt_lem_128, key⟩ : ∃ α, IsMatrixLinearMemPred2 α ∧ CoreArithmeticNs3204 α 𝔨 h_step_hyp_8878 ∧ ∀ ε 𝔥 B L (h_step_hyp_27536 : Lie (g + r)) Y, CoreArithmeticNs1322 𝔥 B L → X ≤ Y →
      CoreArithmeticNs3204 α (mk ε 𝔥 B L) h_step_hyp_27536 → MatrixLinearNs1724 𝔥.toSubmodule Y → MatrixLinearNs1724 B Y → MatrixLinearNs1724 L Y → MatrixLinearNs1724 h_step_hyp_27536.toSubmodule (f Y) :=
    ⟨_, matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) _ ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹), val_lt_lem_128, fun ε 𝔥 B L h_step_hyp_27536 Y t core_arithmetic_le_lem_1694 =>
      hf ε 𝔥 B L h_step_hyp_27536 q Y _ _ t q0 (witt_subspace_eq_lem_336.trans core_arithmetic_le_lem_1694) (core_arithmetic_iff_lem_206.mono core_arithmetic_le_lem_1694) (is.mono core_arithmetic_le_lem_1694) (hs.map _)⟩
  have matrixLinearDef_96 := det_iff_lem_4 pa
  have pa' := (val_fld_2816 g r _ pa).1
  have pb : IsMatrixLinearMemPred2 (α⁻¹ * combinatoricsGraphDef_32 γ.1) := ⟨mul_mem pa'.1 val_fld_110.1, fun j => by rw [← mulVec_mulVec, val_fld_110.2, pa'.2]⟩
  have coreArithmeticDef_926 := polynomial_rings_prop_lem_216 cn (artin_galois_eq_lem_822 matrixLinearDef_96 val_lt_lem_128)
  have hu := det_iff_lem_4 pb
  obtain ⟨pb', polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_23628⟩ := val_fld_2816 g r _ pb
  have n1 := ((core_arithmetic_eq_lem_23628 _ _ coreArithmeticDef_926).2.2 T hN.1).1 hN
  have polynomial_rings_le_lem_1056 := matrix_linear_eq_lem_12616 sqrtNormIntegralDef val_fld_1812 val_fld_2816 pb' hN.1
  rw [nonsing_inv_nonsing_inv _ hu] at polynomial_rings_le_lem_1056
  have back := fun 𝔩 h_step_hyp_27536 (c : CoreArithmeticNs3204 (α⁻¹ * combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) => ((val_fld_2816 g r _ pb').2.2.2 _ _ (artin_galois_eq_lem_822 hu c)).2.2 _ n1.1
  rw [polynomial_rings_le_lem_1056] at back
  generalize artinGaloisDef_1512 (α⁻¹ * combinatoricsGraphDef_32 γ.1) T = T₂ at n1 back
  obtain ⟨-, -, a3, -⟩ := val_fld_4138 g r _ n1.1
  obtain ⟨u1, -, -, u4⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨polynomial_rings_not_lem_24, abelianHeightsDef_260, -⟩ := u4 n1
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ u1
  have IsFinrankHasSumSumExistsPred := matrix_linear_mem_of_submodule_lem_94 m1 u1 false
  have complexAnalyticDef_38 := ((a3 _ polynomial_rings_not_lem_24.2.1 IsFinrankHasSumSumExistsPred).2.2.2 polynomial_rings_not_lem_24).2.1
  rw [e0, e1, e2, ← abelianHeightsDef_260] at complexAnalyticDef_38
  have artin_galois_le_lem_2234 := hf false _ _ _ (mk false (tensorLiouvilleDef_20 𝔨) (submoduleAbsDef_2 𝔨) (core_arithmetic_eq_lem_192 𝔨)) 1 X 0 0 u1 one_pos (q0.trans_le witt_subspace_eq_lem_336) matrix_eq_lem_1320 matrix_eq_lem_1320 isSymm_zero (by
    rw [smul_zero, smul_zero, ((log_sum_prod_exists_lem g r).1 ℚ).2.1]
    exact fun A => by rw [Matrix.one_mul, inv_one, Matrix.mul_one]) s0 s1 s2
  have fr : ∀ ε 𝔥 B L (𝔩 : Lie (g + r)) Y, X ≤ Y → f Y ≤ E 11 R₀ → CoreArithmeticNs1322 𝔥 B L → CoreArithmeticNs3204 (α⁻¹ * combinatoricsGraphDef_32 γ.1) 𝔩 (mk ε 𝔥 B L) →
      MatrixLinearNs1724 𝔥.toSubmodule Y → MatrixLinearNs1724 B Y → MatrixLinearNs1724 L Y → ∃ h_step_hyp_27536, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536 ∧ MatrixLinearNs1724 h_step_hyp_27536.toSubmodule (E 20 R₀) :=
    fun ε 𝔥 B L 𝔩 Y core_arithmetic_le_lem_1694 y2 t c a b d => by
      obtain ⟨h_step_hyp_27536, c'⟩ := det_exists_lem_54 matrixLinearDef_96 (mk ε 𝔥 B L)
      have := polynomial_rings_prop_lem_216 c c'
      rw [mul_nonsing_inv_cancel_left _ _ matrixLinearDef_96] at this
      exact ⟨h_step_hyp_27536, this, matrix_linear_eq_of_matrix_lem_1150 (key ε _ _ _ h_step_hyp_27536 Y t core_arithmetic_le_lem_1694 c' a b d) (CoreArithmeticNs1418.up y2)⟩
  obtain ⟨𝔟, IsCoreArithmeticLtPred24⟩ := matrix_linear_exists_lem_996 hu (mk false (tensorLiouvilleDef_20 𝔨) (submoduleAbsDef_2 𝔨) (core_arithmetic_eq_lem_192 𝔨))
  have fb := fr _ _ _ _ _ _ (by omega) coreArithmeticDef_1234 u1 IsCoreArithmeticLtPred24 (matrix_linear_eq_of_matrix_lem_1150 s0 (by omega)) (matrix_linear_eq_of_matrix_lem_1150 s1 (by omega)) (matrix_linear_eq_of_matrix_lem_1150 s2 (by omega))
  have ub : subsetEqualIndicator g 𝔲 ≤ 𝔟 := (matrix_linear_iff_of_det_lem_4 hu (polynomial_rings_prop_lem_1164 𝔲) IsCoreArithmeticLtPred24).2 fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (submodule_abs_iff_lem_4 m1).2 ((matrix_linear_iff_of_det_lem_4 hu (polynomial_rings_prop_lem_1164 𝔲) coreArithmeticDef_926).1 hu' hA), rfl⟩
  have IsMatrixSumEqPred2 := u1.2.1
  rw [← e0] at s0
  rw [← e1] at s1
  rw [← e2] at s2 IsMatrixSumEqPred2
  generalize mk false (tensorLiouvilleDef_20 𝔨) (submoduleAbsDef_2 𝔨) (core_arithmetic_eq_lem_192 𝔨) = h_step_hyp_49402 at polynomial_rings_not_lem_24 IsFinrankHasSumSumExistsPred complexAnalyticDef_38 artin_galois_le_lem_2234 IsCoreArithmeticLtPred24 s0 s1 s2 IsMatrixSumEqPred2
  have am := (val_fld_5106 g r).2.2 _ n1.1
  have polynomialRingsDef_1072 : ∀ A ∈ h_step_hyp_49402.normalizer ⊓ 𝔭, IsTensorLiouvilleExistsPred10 A := fun A h => (hp1 A).1 h.2
  have artin_galois_le_lem_2152 : ConvexMeasureNs1540 (h_step_hyp_49402.normalizer ⊓ 𝔭) T₂ := ⟨n1.1, polynomialRingsDef_1072, linear_recurrence_iff_lem_90 (le_inf ((am.2.2.2.1 _ polynomial_rings_not_lem_24.2.1).1 polynomial_rings_not_lem_24)
    fun A h => (hp1 A).2 (am.1.2.1 A h)) am.1.2.2⟩
  have matrixLinearDef_1020 : IsConvexMeasureLtPred g r ∈ h_step_hyp_49402.normalizer ⊓ 𝔭 := ⟨IsFinrankHasSumSumExistsPred, (hp1 _).2 ((polynomial_rings_ne_zero_lem_164 m1).2 ⟨1, 0, 0, 0, tendsto_sum_mem_lem_12, isSymm_zero, rfl⟩)⟩
  have lb : h_step_hyp_49402 ≤ h_step_hyp_49402.normalizer ⊓ 𝔭 := le_inf h_step_hyp_49402.le_normalizer fun A h => (hp1 A).2 (polynomial_rings_not_lem_24.2.1 A h)
  have lq : h_step_hyp_49402.normalizer ⊓ 𝔭 ≤ h_step_hyp_49402.normalizer := inf_le_left
  obtain ⟨abelianHeightsDef_526, r1, r2⟩ := submodule_prop_lem_18 m1 polynomialRingsDef_1072 matrixLinearDef_1020 (hi _ _ (hn _ _ artin_galois_le_lem_2234))
  generalize h_step_hyp_49402.normalizer ⊓ 𝔭 = h_step_hyp_53616 at polynomialRingsDef_1072 artin_galois_le_lem_2152 matrixLinearDef_1020 lb lq abelianHeightsDef_526 r1 r2
  obtain ⟨t, -, it, ht⟩ := hz _ _ s0
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, tr, sl⟩ := matrix_linear_iff_lem_458 l1 core_arithmetic_le_lem_2090 m1 abelian_heights_eq_lem_2914 val_fld_5106 val_fld_4138 val_fld_3294 artin_galois_le_lem_2152 matrixLinearDef_1020 lb lq ht _ rfl
  rw [show core_arithmetic_eq_lem_192 h_step_hyp_53616 ⊓ core_arithmetic_eq_lem_192 h_step_hyp_49402 = core_arithmetic_eq_lem_192 h_step_hyp_49402 from inf_eq_right.2 fun _ h => (submodule_abs_iff_lem_4 m1).2 (lb ((submodule_abs_iff_lem_4 m1).1 h))] at sl
  obtain ⟨artin_galois_eq_lem_1714, -, eq, -⟩ := a3 h_step_hyp_53616 polynomialRingsDef_1072 (h_step_hyp_53616.le_normalizer matrixLinearDef_1020)
  obtain ⟨𝔮, matrix_linear_prop_of_prime_lem_26⟩ := matrix_linear_exists_lem_996 hu h_step_hyp_53616
  obtain ⟨val_fld_1926, h_computable_hyp_22⟩ := matrix_linear_exists_lem_996 hu (mk true (tensorLiouvilleDef_20 h_step_hyp_53616 ⊓ 𝔷) (submoduleAbsDef_2 h_step_hyp_53616 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 h_step_hyp_49402)) (core_arithmetic_eq_lem_192 h_step_hyp_53616))
  obtain ⟨D, D1, D2⟩ := mu g M _ _ (artinGaloisDef_1108 g M lv).good r _ _ (hB.E 11) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 11 hg) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 11 hr) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 11 hM) IsMatrixSumEqPred2
    (matrix_linear_eq_of_matrix_lem_1150 s2 mvpoly_poly_eq_lem_126)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at D1 D2
  refine ⟨𝔮, 𝔟, val_fld_1926, _, D, γ, (back _ _ matrix_linear_prop_of_prime_lem_26).2.1 artin_galois_le_lem_2152, ub, by rw [← (back _ _ IsCoreArithmeticLtPred24).2.2.1, complexAnalyticDef_38, (back _ _ coreArithmeticDef_926).2.2.1],
    matrix_linear_prop_lem_2086 sqrtNormIntegralDef val_fld_1812 val_fld_2816 pb matrix_linear_prop_of_prime_lem_26 IsCoreArithmeticLtPred24 h_computable_hyp_22 sl, ⟨⟨CoreArithmeticNs1418.core_arithmetic_le_lem_5026 20 scheme_eq_lem_284.1, CoreArithmeticNs1418.core_arithmetic_le_lem_5026 20 scheme_eq_lem_284.2⟩, CoreArithmeticNs1418.up D1, fun i => CoreArithmeticNs1418.up (D2 i),
      matrix_linear_eq_of_matrix_lem_1150 s2 (CoreArithmeticNs1418.up mvpoly_poly_eq_lem_126)⟩, hγ, ?_⟩
  rintro _ (rfl | rfl | rfl)
  · exact fr true _ _ _ _ _ (by omega) coreArithmeticDef_1234 artin_galois_eq_lem_1714 (eq matrixLinearDef_1020 ▸ matrix_linear_prop_of_prime_lem_26 :) (matrix_linear_eq_of_matrix_lem_1150 abelianHeightsDef_526 (by omega)) (matrix_linear_eq_of_matrix_lem_1150 r1 (by omega))
      (matrix_linear_eq_of_matrix_lem_1150 r2 (by omega))
  · exact fb
  · exact fr true _ _ _ _ _ (by omega) coreArithmeticDef_1234 tr h_computable_hyp_22 (matrix_linear_eq_of_matrix_lem_1150 (matrix_linear_eq_lem_2854 ((matrix_linear_eq_lem_7846 abelianHeightsDef_526).convex_measure_prop_lem_8 (submodule_card_prop_lem_2 it matrix_linear_mem_lem_1776)))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (matrix_linear_eq_of_matrix_lem_1150 (matrix_linear_eq_lem_2854 ((matrix_linear_eq_lem_7846 r1).convex_measure_prop_lem_8 (matrix_linear_prop_of_submodule_matrix_lem_10 s1 (artinGaloisDef_26 g r ℚ) fun x hx => matrix_abs_le_lem_22.2 fun i j =>
        (hx.mvpoly_poly_eq_lem_4.mul (matrix_abs_lt_lem_74.mul (submodule_matrix_le_lem_12 i j))).mvpoly_poly_tot_deg_le_lem_20))) (Nat.le_add_left _ _)) (matrix_linear_eq_of_matrix_lem_1150 r2 (by omega))
end OptimalSubvarieties.ArtinGaloisNs1838
