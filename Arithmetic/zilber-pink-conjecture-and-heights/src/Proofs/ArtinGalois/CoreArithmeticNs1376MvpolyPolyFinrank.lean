import Proofs.CoreArithmetic.CoreArithmeticNs1376ArtinGaloisNe
import Proofs.MatrixLinear.CoreArithmeticInjNsRingMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open Matrix Complex MatrixLinearNs2372.PolynomialRingsNs244
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.CurveReduction (CoreArithmeticNs98)

theorem mvpoly_poly_finrank_exists_lem {E L D : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L] [Fintype D]
    (K : IntermediateField E L) [FiniteDimensional E K] (P : (K →ₐ[E] L) → D → Prop) (h1 : ∀ ι, ∃ d, P ι d)
    (h2 : ∀ ι ι' d, P ι d → P ι' d → ι = ι') : Module.finrank E K ≤ Fintype.card D := by
  choose f hf using h1
  rw [← AlgHom.card E K L]
  exact Fintype.card_le_of_injective f fun a b e => h2 a b _ (hf a) (e ▸ hf b)
theorem artin_galois_eq_lem_6674 (aut : F.IsArtinGaloisExistsPred448) {K : Type} [Field K] [Countable K] (a b : K →+* ℂ) :
    ∃ s : ℂ ≃+* ℂ, ∀ x, s (a x) = b x := by
  obtain ⟨s, hs⟩ := (aut a.fieldRange a.rangeRestrictFieldEquiv.symm.injective.countable).1
    (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun x => (hs (a.rangeRestrictFieldEquiv x)).trans
    (congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply x))⟩
theorem artin_galois_eq_lem_6212 (t0 : IsSumLePred106) {M l : ℕ} (convexMeasureDef_642 : 0 < l) (c₀ : MatrixLinearNs1568 g M) (τ : ArtinGaloisNs1088 g) {a b : ArtinGaloisFramesNs g}
    (h : ∀ i, ((32 * l ^ 2 : ℕ) : ℤ) ∣ a i - b i) : subsetEqualIndicator l c₀ τ a = subsetEqualIndicator l c₀ τ b := by
  rw [subsetEqualIndicator, subsetEqualIndicator, core_arithmetic_exists_lem_744, core_arithmetic_exists_lem_744, core_arithmetic_eq_lem_23184 t0 (by omega) fun i => Dvd.dvd.trans ⟨1, by push_cast; ring⟩ (h i)]
theorem artin_galois_eq_lem_6108 {l : ℕ} (n : ℤ) : coreArithmeticDef_2886 (2 * l) n = ex (1 / (32 * l ^ 2 : ℕ)) ^ n := by
  rw [coreArithmeticDef_2886, ex, ex, ← exp_int_mul]
  congr 1; push_cast; ring
abbrev PolynomialRingsNs280 (g M l : ℕ) := Fin (8 * M ^ 2) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g → Fin (32 * l ^ 2))
def absDef_436 {M l : ℕ} (c₀ : MatrixLinearNs1568 g M) (τ : ArtinGaloisNs1088 g) (d : PolynomialRingsNs280 g M l) (a : ArtinGaloisFramesNs g) : ℂ :=
  ex (1 / (8 * M ^ 2)) ^ d.1.1 * subsetEqualIndicator l c₀ τ ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a)
theorem artin_galois_eq_lem_5278 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (t0 : IsSumLePred106) {M l : ℕ} (lv : ConvexMeasureSitesNs g M) (convexMeasureDef_642 : 0 < l) {c₀ : MatrixLinearNs1568 g M} {τ : ArtinGaloisNs1088 g}
    (h : τ ∈ absDef_314 g) (n0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (r : ∀ c, σ (artin_galois_eq_lem_56 M c₀ τ c) = artin_galois_eq_lem_56 M c₀ τ c) : ∃ d : PolynomialRingsNs280 g M l, ∀ a, σ (subsetEqualIndicator l c₀ τ a) = absDef_436 c₀ τ d a := by
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have core_arithmetic_le_lem_5828 : 0 < 8 * M ^ 2 := by positivity
  have contDef_4 : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, -, -, k, hk⟩ := artin_galois_eq_lem_6502 g M lv σ c₀ τ h τ h n0 z r
  have matrix_linear_mem_lem_1776 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (artin_galois_eq_lem_9808 core_arithmetic_le_lem_5828).pow_eq_one
  replace hk := hk l _ contDef_4 dvd_rfl
  generalize u _ = A at hk
  have matrix_linear_eq_lem_4104 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨(⟨_, Nat.mod_lt k core_arithmetic_le_lem_5828⟩, fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (matrix_linear_eq_lem_4104 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩), fun a => ?_⟩
  rw [hk, absDef_436, ← pow_eq_pow_mod k matrix_linear_mem_lem_1776]
  refine congrArg _ (artin_galois_eq_lem_6212 t0 convexMeasureDef_642 _ _ (core_arithmetic_dvd_lem_166 (fun i j => ?_) a))
  rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (matrix_linear_eq_lem_4104 _)]
  exact Int.dvd_self_sub_emod

theorem mvpoly_poly_supp_le_lem_74 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (aut : F.IsArtinGaloisExistsPred448) (t0 : IsSumLePred106) : IsArtinGaloisExistsPred578 := by
  intro g M m n lv
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + (8 * M ^ 2 + 7 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)))), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G mvpolyPolyDef_182 PolynomialRingsNs1210 convexMeasureDef_642 ⟨⟨s1, s2, n1, polynomial_rings_not_lem_24, complexAnalyticDef_58, norm_sum_le_lem_4⟩, IsMvpolyPolyCoeffNeZeroPred, IsMatrixSumEqPred2⟩
  have contDef_4 : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨contDef_4.ne'⟩
  have pr := artin_galois_eq_lem_9808 contDef_4
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := mvpolyPolyDef_182.basis.isAlgebraic_field
  have IsTensorLiouvilleLePred : Countable (CoreArithmeticNs98 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have artinGaloisDef_1328 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (CoreArithmeticNs98 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [IsMvpolyPolyCoeffNeZeroPred, IsMvpolyPolyCoeffNeZeroPred, artin_galois_eq_lem_6108, artin_galois_eq_lem_6108, zpow_natCast, e])⟩)
  have f2 : ∀ (U : ArtinGaloisFramesNs g → L) τ, (∀ a, G.j (U a) = subsetEqualIndicator l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    CoreArithmeticInjNs.matrix_linear_finite_lem_12 U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact artin_galois_eq_lem_6212 t0 convexMeasureDef_642 _ _ fun i => ⟨b i, by simp⟩)
  have linear_recurrence_eq_lem_228 := ((f1.union (f2 _ _ fun a => (IsMatrixSumEqPred2 a).1)).union (f2 _ _ fun a => (IsMatrixSumEqPred2 a).2)).to_subtype
  let E := IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (CoreArithmeticNs98 T) := by
    rw [IntermediateField.adjoin_adjoin_left, GeneralPosition.K, ← Set.union_assoc, ← Set.union_assoc]
  have IsConvexMeasureEqPred148 : FiniteDimensional (CoreArithmeticNs98 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have abelianHeightsDef_568 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := mvpoly_poly_finrank_exists_lem (D := Fin (32 * l ^ 2) × PolynomialRingsNs280 g M l × PolynomialRingsNs280 g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = absDef_436 c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = absDef_436 c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := artin_galois_eq_lem_6674 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := artin_galois_eq_lem_5278 artin_galois_eq_lem_6502 t0 lv convexMeasureDef_642 s1 n1 (σ := s) (complexAnalyticDef_58 ▸ fx _) fun c => (norm_sum_le_lem_4 c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := artin_galois_eq_lem_5278 artin_galois_eq_lem_6502 t0 lv convexMeasureDef_642 s2 polynomial_rings_not_lem_24 (σ := s) (complexAnalyticDef_58 ▸ fx _) fun c => (norm_sum_le_lem_4 c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, IsMvpolyPolyCoeffNeZeroPred, artin_galois_eq_lem_6108, map_zpow₀, e],
        fun a h => by rw [hs, (IsMatrixSumEqPred2 a).1, hd], fun a h => by rw [hs, (IsMatrixSumEqPred2 a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (CoreArithmeticNs98 T) E K, (Module.finrank_mul_finrank (CoreArithmeticNs98 T) E K).ge.trans ?_⟩
  have mvpoly_poly_eq_lem_1986 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have polynomial_rings_eq_lem_4406 : Fintype.card (PolynomialRingsNs280 g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left mvpoly_poly_eq_lem_1986 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (mvpolyPolyDef_182.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul mvpoly_poly_eq_lem_1986 (Nat.mul_le_mul polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_4406)))

end MatrixLinearNs2372.CoreArithmeticNs1376
