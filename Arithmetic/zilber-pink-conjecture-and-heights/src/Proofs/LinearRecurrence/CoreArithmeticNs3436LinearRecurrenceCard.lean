import Proofs.ArtinGalois.CoreArithmeticNs328ArtinGalois1368

set_option autoImplicit false
open PureShimuraBounds.CoreArithmeticNs328 (CoreArithmeticNs3504 MatrixLinearNs996 sumDef_204 artin_galois_le_lem_2522 artin_galois_le_lem_472 mvpoly_poly_tot_deg_eq_lem_10 mvpoly_poly_tot_deg_eq_lem_16)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds.ContainsSpecialLinear R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.CoreArithmeticNs3436
open Matrix BinaryPolynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 artinGaloisDef_1040 PolynomialRingsNs660)
variable {g l : ℕ} [Fact l.Prime]
theorem linear_recurrence_prop_of_card_lem_8 (l1 : MatrixLinearNs2372.coefficientNorm) (val_fld_3346 : F.PolynomialRingsNs1912) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (r1 : IsMatrixLinearEqPred1190) (D : PolynomialRingsNs280) {g : ℕ} (io : Fintype.card (artinGaloisDef_1040 g) ≤ R₀) :
    CoreArithmeticNs3504 9 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1240 D g) := ⟨(Fintype.card (artinGaloisDef_1040 g)).factorial, (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun y U ρ τ i u M M0 => by
  clear io
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, MatrixLinearNs996, o⟩ := core_arithmetic_lt_lem_330 u.re.1.1.2.1 ((val_fld_3346 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (artinGaloisDef_1040 g)).factorial_pos
  generalize (Fintype.card (artinGaloisDef_1040 g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (PolynomialRingsNs1066 U ρ i m l), (N : ℚ_[l]) • x ∈ matrixPrimeDef_6 l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (PolynomialRingsNs1066 U ρ i m l ∪ AlgClosureLoc6 (PolynomialRingsNs1066 U ρ i m l)), IsSchemesCurvesNeZeroPred10 s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := MatrixMatrixStruct (Algebra.adjoin ℚ_[l] (PolynomialRingsNs1066 U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd MatrixLinearNs996.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := ArtinGaloisNs1516.prod_eq_lem_2 ⟨e, by rw [z.subsetLogPrice m l m0]; exact ⟨_, _, d.complexAnalyticDef_134⟩, s, fun x h => by
      have := core_arithmetic_eq_lem_11990 (prime_exists_lem_52 c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := matrixDef_52 (fun l _ => Submonoid.closure (PolynomialRingsNs1066 U ρ i m l ∪ {x ∈ AlgClosureLoc6 (PolynomialRingsNs1066 U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) MatrixLinearNs996) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact core_arithmetic_eq_lem_11990 (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact core_arithmetic_eq_lem_11990 (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := card_mem_lem_36 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have c := (l1 g).1 τ u.re.2.1
  have p : CoreArithmeticInjNs2 y U ρ i (J (Fin g) ℚ) (MatrixLinearNs2372.artinGaloisDef_132 τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [matrix_eq_lem_1980]; exact c.2.2.1, fun x h => (abelianHeightsDef_526 D g U ρ y τ u.re x h).2⟩, u.un, u.artinGaloisDef_132⟩
  obtain ⟨τ', -, u'⟩ := p.matrix_linear_exists_of_matrix_lem_28 E
  have q : ∀ (l : ℕ) [Fact l.Prime], PolynomialRingsNs1066 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' PolynomialRingsNs1066 U ρ i m l :=
    fun l _ => matrix_linear_eq_of_matrix_lem_98 (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ PolynomialRingsNs1066 U ρ i m l, matrix_linear_le_lem_12 x = -x := fun l _ x h =>
    matrix_linear_iff_lem_166.1 (matrix_linear_mem_lem_220 u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := matrix_linear_mem_lem_616 l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← matrix_linear_le_lem_12, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := core_arithmetic_exists_of_matrix_inj_lem _ (E.inj _) h
    exact e _ _ x (matrix_linear_mem_lem_616 l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (matrix_linear_mem_lem_616 l _ (Submonoid.subset_closure (.inr ⟨core_arithmetic_mem_lem_776 (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (injDef_100 ℂ A) (by rw [← E.map]; exact n))⟩
end PureShimura.MatrixLinearNs1270.CoreArithmeticNs3436
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix BinaryPolynomial Polynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
  {c c₁ c₂ c₃ : CoreArithmeticNs3204 y U ρ i}
theorem card_abs_eq_lem_12 (combinatoricsGraphDef_160 : IsMatrixLinearExistsPred54) (D : PolynomialRingsNs280) {g : ℕ} (io : Fintype.card (artinGaloisDef_1040 g) ≤ R₀) : CoreArithmeticNs3504 8 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_774 D g) :=
  ⟨((Fintype.card (artinGaloisDef_1040 g) + 1) ^ Fintype.card (artinGaloisDef_1040 g) ^ 2) ^ Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) + 1, by
    rw [Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun y U ρ τ i h z => by
  choose α hα using polynomial_rings_eq_lem_90 combinatoricsGraphDef_160 h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((CoreArithmeticNs742 U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (CoreArithmeticNs742 U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : CoreArithmeticNs742 U ρ i}, x ∈ Subalgebra.center ℚ (CoreArithmeticNs742 U ρ i) ↔ ∀ a ∈ CoreArithmeticNs742 U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := matrix_linear_eq_lem_9858 (matrix_linear_eq_of_card_lem_12 fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => matrix_linear_prop_lem_1556 (T := fun x : CoreArithmeticNs742 U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (InjMvpolyPolyStruct (S := (fun x => matrix_linear_prop_lem_860 ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (artinGaloisDef_1040 g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (matrix_linear_prop_lem_860 ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff core_arithmetic_eq_lem_23236] at n
        exact congrArg _ (sub_eq_zero.1 (d.polynomial_rings_dvd_of_mvpoly_poly_lem (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((matrix_linear_prop_lem_860 ℂ).toRatAlgHom.comp (CoreArithmeticNs742 U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => matrix_linear_prop_lem_860 ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (core_arithmetic_eq_lem_23236 e))
  have mem := fun c (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (CoreArithmeticNs742 U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (CoreArithmeticNs742 U ρ i).toSubmodule)
    ((CoreArithmeticNs742 U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : CoreArithmeticNs742 U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, polynomial_rings_not_lem_24⟩ := d.linear_recurrence_exists_of_matrix_lem_4 F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (matrix_linear_iff_lem_1280 _ _ _ _ _).2 (matrix_linear_mem_lem_1514 n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (matrix_linear_iff_lem_1280 _ _ _ _ _).2 ((polynomial_rings_not_lem_24 _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix BinaryPolynomial Polynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
  {c c₁ c₂ c₃ : CoreArithmeticNs3204 y U ρ i}
theorem matrix_linear_eq_lem_3454 (l1 : MatrixLinearNs2372.coefficientNorm) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (r1 : IsMatrixLinearEqPred1190) (combinatoricsGraphDef_160 : IsMatrixLinearExistsPred54) (D : PolynomialRingsNs280) {g : ℕ} (io : Fintype.card (artinGaloisDef_1040 g) ≤ R₀) :
    CoreArithmeticNs3504 9 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1224 D g) := by
  classical
  obtain ⟨a, a₀, h1⟩ := card_abs_eq_lem_12 B₀ combinatoricsGraphDef_160 D io
  refine ⟨a * ((2 + 1) ^ Fintype.card (artinGaloisDef_1040 g) ^ 2 + 1), (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (artinGaloisDef_1040 g) ^ 2 + 1)) (R := fun c₁ c₂ : CoreArithmeticNs3204 y U ρ i => ∀ φ, MatrixLinearNs442 c₁ c₂ φ →
      matrix_linear_prop_lem_860 ℝ φ * artinGaloisDef_132 c₁.τ = artinGaloisDef_132 c₂.τ * matrix_linear_prop_lem_860 ℝ φ) matrix_linear_eq_lem_3112 fun o => by
    let T := fun j : AbelianHeightsNs14 g ℝ => j * j = -1 ∧ MatrixLinearNs442 o o (j - artinGaloisDef_132 o.τ) ∧
      ∀ b ∈ MatrixLinearNs1248 U ρ i, matrix_linear_prop_lem_860 ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * matrix_linear_prop_lem_860 ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using MatrixLinearNs442.combinatoricsGraphDef_12 z (CoreArithmeticNs1252.abs_mem_lem_250 h) ((IsSumEqZeroPred24 o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := matrix_linear_eq_lem_9858 (matrix_linear_prop_lem_1556 (T := T) (InjMvpolyPolyStruct (S := matrixInjDef '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) matrixInjDef) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff matrix_inj_eq_lem_32] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) matrixInjDef (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => matrix_inj_eq_lem_32 e)
    choose! u hu using fun c (p : ∃ φ : (AbelianHeightsNs14 g ℚ)ˣ, MatrixLinearNs442 o c φ.1) => show ∃ u : (AbelianHeightsNs14 g ℝ)ˣ, MatrixLinearNs442 o c u.1 from
      p.elim fun φ p => ⟨Units.map (matrix_linear_prop_lem_860 (ι := artinGaloisDef_1040 g) ℝ).toMonoidHom φ, p.matrix_linear_prop_lem_860 ℝ⟩
    have t : ∀ c, (∃ φ : (AbelianHeightsNs14 g ℚ)ˣ, MatrixLinearNs442 o c φ.1) → T ((u c)⁻¹.1 * artinGaloisDef_132 c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).core_arithmetic_eq_lem_90.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨submodule_le_lem_84.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (artinGaloisDef_132 _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := submodule_le_lem_84.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (abelianHeightsDef_526 _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.matrix_linear_mem_of_submodule_lem_232 c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (abelianHeightsDef_526 _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (coreArithmeticDef_1672 _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * artinGaloisDef_132 c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := MatrixLinearNs442.combinatoricsGraphDef_12 z (CoreArithmeticNs1252.abs_mem_lem_250 h) (((hu _ q).core_arithmetic_eq_lem_90.mul (s.matrix_linear_prop_lem_860 ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (matrix_linear_iff_lem_1280 (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.LinearRecurrenceNs66
open Matrix BinaryPolynomial Topology
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ} {c₁ c₂ c₃ : CoreArithmeticNs3204 y U ρ i}
variable {l m : ℕ} [Fact l.Prime] {n n' χ : AbelianHeightsNs14 g ℚ_[l]}
variable (u : CoreArithmeticNs1252 y U ρ τ i) (z : ArtinGaloisNs912 U ρ τ i) (m0 : 0 < m)
include u
include z m0
omit u z m0 in
theorem complex_analytic_eq_lem_424 (separable_eq_lem_16 : IsMatrixLinearEqPred1190) (polynomial_rings_eq_zero_of_inj_lem_4 : IsPolyValExistsPred2) (norm_lt_of_prime_lem : IsValIffPred16) (D : PolynomialRingsNs280) {g : ℕ} (io : Fintype.card (artinGaloisDef_1040 g) ≤ R₀) : CoreArithmeticNs3504 9 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_250 D g) :=
  ⟨Fintype.card (Fin (Fintype.card (artinGaloisDef_1040 g)) → Fin (Fintype.card (artinGaloisDef_1040 g) + 1)) + Fintype.card (artinGaloisDef_1040 g), by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun y U ρ τ i m M G l _ MvpolyPolyCardStruct14 => by
  have u := G.un
  have z := (separable_eq_lem_16 D g).choose_spec y U ρ τ i u
  have e := z.subsetLogPrice m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := MatrixMatrixStruct (Algebra.adjoin ℚ_[l] (PolynomialRingsNs1066 U ρ i m l))
  have L : ArtinGaloisNs1516 (PolynomialRingsNs1066 U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.complexAnalyticDef_134⟩, 0, fun o k =>
    matrix_linear_iff_lem_48.2 ((Submonoid.closure_le (S := (matrixPrimeDef_6 l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r matrix_linear_le_lem_368 c₁ c₂ T φ ⟨χ, a, b, b'⟩ hasDerivDef_8 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.IsSubmoduleIffPred
    let S : Setoid (CoreArithmeticNs3204 y U ρ i) := ⟨fun c c' => ∃ χ : (AbelianHeightsNs14 g ℚ_[l])ˣ, MatrixLinearNs442 c c' χ.1, fun _ => ⟨1, linear_recurrence_eq_lem_330⟩, fun ⟨_, h⟩ => ⟨_, linear_recurrence_eq_lem_862 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, linear_recurrence_eq_lem_226 h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (matrix_linear_prop_lem_860 ℚ_[l]).toMonoidHom φ, linear_recurrence_eq_lem_402 k⟩] at h₁ h
    obtain ⟨a, matrix_eq_lem_2602, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (val_iff_lem_8 u z G.pos (hχ c₂)) (val_iff_lem_8 u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.schemes_curves_prop_lem_1272 l MvpolyPolyCardStruct14 k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.schemes_curves_prop_lem_1272 l MvpolyPolyCardStruct14 k₂)) (c₂.int l).1.2⟩
    convert linear_recurrence_eq_lem_226 (linear_recurrence_eq_lem_226 (linear_recurrence_eq_lem_862 h₁) (hχ c₂)) (up ((abs_iff_lem_18 (c₁ := c₂) u z G.pos).1 matrix_eq_lem_2602)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have IsMatrixLinearLePred76 := (abs_iff_lem_18 u z G.pos).2 (deriv_norm_integral_le_lem_2 (linear_recurrence_eq_lem_226 (linear_recurrence_eq_lem_402 pr.1) (linear_recurrence_eq_lem_862 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.det_sum_exists_lem (G.schemes_curves_prop_lem_1272 l MvpolyPolyCardStruct14) IsMatrixLinearLePred76 (fun v mv core_arithmetic_iff_lem_206 => by
    have := matrix_linear_iff_of_submodule_lem_24 pr (linear_recurrence_eq_lem_226 (linear_recurrence_eq_lem_862 a) (up ((abs_iff_lem_18 (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem core_arithmetic_iff_lem_206 (c₁.int l).1.2)) b') (hasDerivDef_8.convex_measure_mem_lem_12 _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at IsMatrixLinearLePred76 n ⊢
    obtain ⟨P⟩ := (norm_lt_of_prime_lem l).1
    have c : Continuous fun x : AbelianHeightsNs14 g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := matrix_linear_mem_of_matrix_lem_62 (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := prime_mem_lem_24 (e ▸ IsMatrixLinearLePred76) f
    have m₁ := e ▸ linear_recurrence_mem_lem_20 (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.polynomial_rings_eq_zero_of_inj_lem_4 (G.schemes_curves_prop_lem_1272 l MvpolyPolyCardStruct14) P j m₁ n₀ fun a k a0 => by
      rw [show (matrix_linear_prop_lem_860 ℚ_[l] (x.map f)).map P.j = matrix_linear_prop_lem_860 ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine polynomial_rings_eq_zero_of_inj_lem_4 r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (matrix_linear_le_lem_368 _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := det_card_ne_zero_lem_2 (I.pm j)
    refine ⟨t, (q t _ IsMatrixLinearLePred76.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (artinGaloisDef_1040 g))
    (Fintype.card (Fin (Fintype.card (artinGaloisDef_1040 g)) → Fin (Fintype.card (artinGaloisDef_1040 g) + 1))))
  convert core_arithmetic_eq_lem_11990 (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [matrix_iff_lem_102, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩
end PureShimura.MatrixLinearNs1270.LinearRecurrenceNs66
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.MatrixLinearNs628
open Matrix PureShimura.L BinaryPolynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}
theorem matrix_linear_eq_lem_12738 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (l1 : MatrixLinearNs2372.coefficientNorm) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (r1 : IsMatrixLinearEqPred1190) (D : PolynomialRingsNs280) {g : ℕ}
    (io : Fintype.card (artinGaloisDef_1040 g) ≤ R₀) (n₀ : D.n ≤ R₀) (k₀ : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ R₀) : CoreArithmeticNs3504 20 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1152 D g) := by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨mvpoly_poly_coeff_le_lem_92 D.n (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + Fintype.card (artinGaloisDef_1040 g) ^ 2 * (Fintype.card (artinGaloisDef_1040 g)).factorial + 2 +
    (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs, by
      rw [mvpoly_poly_coeff_le_lem_92, IsSubmoduleMatrixCardExistsPred, IsSubmoduleMatrixCardExistsPred, Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun y U ρ τ i m M N h deriv_norm_integral_le_lem_2 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ PolynomialRingsNs1146 l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    matrix_prime_norm_le_lem fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @det_eq_lem_278 (artinGaloisDef_1040 g) _ _ D y U (PolynomialRingsNs1146 l) (fun c => MatrixLinearNs826.ArtinGaloisNs2478.artin_galois_eq_lem_2448 a2) core_arithmetic_le_lem_6338 val_fld_3346 h.un.re.1 N deriv_norm_integral_le_lem_2 (matrix_prime_norm_le_lem fun d => n (d.mul_left _))
    (PureShimuraBounds.CoreArithmeticNs328.matrix_mem_of_det_lem (u _ (le_add_left le_rfl))) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (submodule_mem_lem_106 l1 abelianHeightsDef_526 h nm) (submodule_mem_lem_106 l1 abelianHeightsDef_526 h nm)
  obtain ⟨π, q⟩ := hf (matrixMatrixDef_14 l1 abelianHeightsDef_526 h nm c₁) (matrixMatrixDef_14 l1 abelianHeightsDef_526 h nm c₂)
  obtain ⟨b, b', d, bi⟩ := matrixDef_10 (Γ := PolynomialRingsNs1146 l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).matrix_linear_le_lem_1332 p
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := sum_exists_of_submodule_matrix_lem d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q T
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := integrable_integral_eq_of_tendsto_lem d complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => linear_recurrence_eq_lem_228 _ _ (core_arithmetic_exists_lem_182 x e) (fun a o => polynomialRingsDef_124 c₁ o e) fun a o => polynomialRingsDef_124 c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (matrix_linear_ne_zero_lem_334 ψ k.1)⟩, ?_⟩
  have t : T ∈ (PolynomialRingsNs1146 l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (PolynomialRingsNs1146 l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (PolynomialRingsNs1146 l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (combinatoricsGraphDef_40 c₂ (d.m' j).1 (bi j).1) (witt_subspace_eq_lem_336 t))
      (combinatoricsGraphDef_40 c₁ (Subalgebra.mul_mem _ (d.m' j).2 complexAnalyticDef_38) (Subring.mul_mem _ (bi j).2 abelianHeightsDef_260))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this
end PureShimura.MatrixLinearNs1270.MatrixLinearNs628
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix BinaryPolynomial Polynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
  {c c₁ c₂ c₃ : CoreArithmeticNs3204 y U ρ i}
theorem linear_recurrence_prop_of_card_lem (l1 : MatrixLinearNs2372.coefficientNorm) (complex_analytic_eq_lem_432 : IsCoreArithmeticEqPred2504) (r1 : IsMatrixLinearEqPred1190) (core_arithmetic_eq_lem_20322 : IsMatrixLinearEqPred82) {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {g G : ℕ} (hG : 4 * Fintype.card (artinGaloisDef_1040 g) = G) (g₀ : G ≤ R₀)
    (convexMeasureDef_662 : MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1240 D g)) (gp : MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1152 D G)) (is : MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1224 D G)) (bp : MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_250 D G))
    (val_lt_lem_128 : MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_742 S D G)) (matrix_linear_le_lem_368 : MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.IsCardAbsExistsPred12 G)) (fl : MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_592 G)) : CoreArithmeticNs3504 20 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_526 S D g) := by
  classical
  obtain ⟨m, m₀, convexMeasureDef_662⟩ := convexMeasureDef_662
  dsimp only [PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1240, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10] at convexMeasureDef_662
  rw [hG] at convexMeasureDef_662
  clear hG
  obtain ⟨a, a₀, gp⟩ := gp
  obtain ⟨b, b₀, is⟩ := is
  obtain ⟨c, c₀, bp⟩ := bp
  obtain ⟨d, d₀, val_lt_lem_128⟩ := val_lt_lem_128
  obtain ⟨e, e₀, matrix_linear_le_lem_368⟩ := matrix_linear_le_lem_368
  obtain ⟨f, f₀, fl⟩ := fl
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), by rw [hC]; exact (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun y k U N ρ τ i r hk un cr deriv_norm_integral_le_lem_2 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := convexMeasureDef_662 y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) deriv_norm_integral_le_lem_2.1
  obtain ⟨ρ, τ, i, h, h_step_hyp_3552⟩ := convexMeasureDef_662 y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, val_lt_lem_128⟩ := val_lt_lem_128 y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk core_arithmetic_exists_lem_182
  obtain ⟨T, t1, t2⟩ := card_le_of_mvpoly_poly_lem_20 (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint G, MatrixLinearNs2372.arithmeticAction γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (matrix_linear_le_lem_368 _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, h_le_hyp_5392⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨IsSumEqZeroPred24 c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, h_le_hyp_5392, fun T coreArithmeticDef_1264 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h deriv_norm_integral_le_lem_2 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 witt_subspace_eq_lem_336) T coreArithmeticDef_1264
          refine ⟨φ, p.1, matrix_linear_eq_of_matrix_prime_lem_12 fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((core_arithmetic_eq_lem_20322 D G).choose_spec y U ρ τ i h.un r (h_step_hyp_3552 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) coreArithmeticDef_1264 p) fun v => ?_, fun ψ v => p.2 _ (MatrixLinearNs442.matrix_linear_le_lem_12 z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h deriv_norm_integral_le_lem_2 c₁ c₂ l v T coreArithmeticDef_1264
          have o : MatrixLinearNs442 c₁ c₂ (φ - φ') := (IsSumEqZeroPred24 c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (core_arithmetic_eq_lem_23236 ((matrix_linear_eq_zero_of_matrix_lem_72 ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (matrix_linear_eq_lem_5886 l1 c₁.re.2.1 c₂.re.2.1 (h_le_hyp_5392 _ o)) (by
              rw [← matrix_mem_lem_208, ← map_mul, matrix_eq_lem_108, mul_sub, trace_sub, p.2 _ (o.matrix_linear_le_lem_12 z), p'.2 _ (o.matrix_linear_le_lem_12 z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), matrix_iff_lem_102, Rat.cast_natCast]
          exact core_arithmetic_eq_lem_11990 (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := fl k₁ τ T linear_recurrence_eq_lem_500 fun σ s => by
    obtain ⟨x, v, w⟩ := val_lt_lem_128 σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, linear_recurrence_eq_lem_486.trans mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68.trans ?_, fun x p => ?_,
    fun σ u s w => (prop_fld_1064 σ s).imp fun v p => ⟨p.1, p.2, complex_analytic_eq_lem_432 S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (matrix_linear_eq_of_matrix_prime_lem_12 fun l _ => ?_).ex
    rw [matrix_iff_lem_102, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact core_arithmetic_eq_lem_11990 (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [submoduleDef_248, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (matrix_eq_lem_1150 ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' deriv_norm_integral_le_lem_2.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
end PureShimura.MatrixLinearNs1270
end
end
