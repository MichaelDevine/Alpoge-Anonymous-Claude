import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs742

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix BinaryPolynomial Polynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
  {c c₁ c₂ c₃ : CoreArithmeticNs3204 y U ρ i}

theorem matrix_linear_eq_lem_9858 {Y : Type} {b : ℕ} {S : Y → Prop} (h : ConvexMeasureNs1758 b S) :
    ∃ f : Y → Fin (b + 1), ∀ x y, S x → S y → f x = f y → x = y := by
  obtain ⟨F, a, e⟩ := h
  obtain ⟨f, -, k⟩ := F.finite_toSet.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin (b + 1)))) (by
    simp only [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast a.trans b.le_succ)
  exact ⟨f, fun x y p q => k (e x p) (e y q)⟩
theorem rep {X C : Type} {E R : X → X → Prop} (e : Equivalence E)
    (h : ∀ o, ∃ f : X → C, ∀ x y, E o x → E o y → f x = f y → R x y) : ∃ f : X → C, ∀ x y, f x = f y → E x y → R x y := by
  choose F h using h
  refine ⟨fun x => F (Quotient.mk ⟨E, e⟩ x).out x, fun x y p q => h _ x y (Quotient.mk_out (s := ⟨E, e⟩) x)
    (e.trans (Quotient.mk_out (s := ⟨E, e⟩) x) q) (p.trans ?_)⟩
  rw [Quotient.sound (s := ⟨E, e⟩) q]
theorem matrix_linear_iff_lem_1280 {M : Type} [Monoid M] (u v : Mˣ) (n a b : M) :
    v.1 * n * u⁻¹.1 * (u.1 * a * u⁻¹.1) = v.1 * b * v⁻¹.1 * (v.1 * n * u⁻¹.1) ↔ n * a = b * n := by
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_right_inj]
  simp only [← mul_assoc, Units.mul_left_inj]
theorem matrix_linear_mem_lem_1514 {a b : AbelianHeightsNs14 g ℚ} (p : a ∈ CoreArithmeticNs742 U ρ i) (q : b ∈ MatrixLinearNs1248 U ρ i) : a * b = b * a := linear_recurrence_eq_of_matrix_lem_16 p q
theorem CoreArithmeticNs1252.abs_mem_lem_250 (h : CoreArithmeticNs1252 y U ρ τ i) : i ∈ MatrixLinearNs1248 U ρ i := Set.forall_mem_insert.2 ⟨rfl, Set.forall_mem_image.2 fun x m =>
  (h.im.2.2 x m).symm⟩

section
variable {K : Type} [Field K] [CharZero K] {φ ψ : AbelianHeightsNs14 g K}
theorem submodule_le_lem_84 {ρ₁ ρ₂ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} : (∀ x ∈ U, φ * matrix_linear_prop_lem_860 K (ρ₁ x) = matrix_linear_prop_lem_860 K (ρ₂ x) * φ) ↔
    ∀ x ∈ ArtinGaloisLocNs U K, φ * coreArithmeticDef_1672 ρ₁ K x = coreArithmeticDef_1672 ρ₂ K x * φ :=
  ⟨fun h => LinearMap.eqOn_span (f := LinearMap.mulLeft K φ ∘ₗ coreArithmeticDef_1672 ρ₁ K) (g := LinearMap.mulRight K φ ∘ₗ coreArithmeticDef_1672 ρ₂ K)
    (Set.forall_mem_image.2 fun x m => show φ * _ = _ * φ by rw [matrix_eq_lem_1150, matrix_eq_lem_1150]; exact h x m), fun h x m => by
      have := h _ (Submodule.subset_span ⟨x, m, rfl⟩)
      rwa [matrix_eq_lem_1150, matrix_eq_lem_1150] at this⟩
theorem matrix_linear_mem_lem_1170 {S : Submodule K (AbelianHeightsNs14 g K)} (h : ∀ x ∈ U, matrix_linear_prop_lem_860 K (ρ x) ∈ S) : ∀ x ∈ ArtinGaloisLocNs U K, coreArithmeticDef_1672 ρ K x ∈ S :=
  (Submodule.span_le (p := S.comap (coreArithmeticDef_1672 ρ K))).2 (Set.image_subset_iff.2 fun x m => (congrArg (· ∈ S) (matrix_eq_lem_1150 ρ K x)).mpr (h x m))
theorem MatrixLinearNs442.mul (p : MatrixLinearNs442 c₂ c₃ ψ) (q : MatrixLinearNs442 c₁ c₂ φ) : MatrixLinearNs442 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => SemiconjBy.mul_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.mul_left (p.2 x m) (q.2 x m)⟩
theorem MatrixLinearNs442.core_arithmetic_eq_lem_90 {u : (AbelianHeightsNs14 g K)ˣ} (p : MatrixLinearNs442 c₁ c₂ u.1) : MatrixLinearNs442 c₂ c₁ u⁻¹.1 :=
  ⟨fun x m => SemiconjBy.units_inv_symm_left (p.1 x m), fun x m => SemiconjBy.units_inv_symm_left (p.2 x m)⟩
variable (c₁ c₂ K) in
def IsSumEqZeroPred24 : Submodule K (AbelianHeightsNs14 g K) where
  carrier := {φ | MatrixLinearNs442 c₁ c₂ φ}
  add_mem' p q := ⟨fun x m => SemiconjBy.add_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.add_left (p.2 x m) (q.2 x m)⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' t _ p := ⟨fun x m => SemiconjBy.smul_left (p.1 x m) t, fun x m => SemiconjBy.smul_left (p.2 x m) t⟩
variable (K) in
theorem MatrixLinearNs442.matrix_linear_prop_lem_860 {φ : AbelianHeightsNs14 g ℚ} (p : MatrixLinearNs442 c₁ c₂ φ) : MatrixLinearNs442 c₁ c₂ (matrix_linear_prop_lem_860 K φ) :=
  ⟨fun x m => SemiconjBy.map (p.1 x m) (MatrixLinearNs1270.matrix_linear_prop_lem_860 K), fun x m => SemiconjBy.map (p.2 x m) (MatrixLinearNs1270.matrix_linear_prop_lem_860 K)⟩
theorem MatrixLinearNs442.coreArithmeticDef_62 (p : MatrixLinearNs442 c₁ c₂ φ) : φ ∈ Submodule.span K (MatrixLinearNs1270.matrix_linear_prop_lem_860 K '' (IsSumEqZeroPred24 c₁ c₂ ℚ)) := linear_recurrence_mem_of_submodule_lem_2.2 fun f =>
  ⟨fun x m => (matrix_eq_lem_1770 f _ φ).symm.trans ((congrArg (·.map f) (p.1 x m)).trans (matrix_eq_lem_744 f _ φ)),
    fun x m => (matrix_eq_lem_1770 f _ φ).symm.trans ((congrArg (·.map f) (p.2 x m)).trans (matrix_eq_lem_744 f _ φ))⟩
theorem ArtinGaloisNs912.convex_measure_mem_lem_12 (z : ArtinGaloisNs912 U ρ τ i) : φ ∈ mvpoly_poly_card_le_lem_30 K (CoreArithmeticNs742 U ρ i) ↔ ∀ b ∈ MatrixLinearNs1248 U ρ i, φ * matrix_linear_prop_lem_860 K b = matrix_linear_prop_lem_860 K b * φ :=
  ⟨fun h b m => linear_recurrence_eq_of_matrix_lem_16 h (Set.forall_mem_image.2 fun _ p => by rw [← map_mul, matrix_linear_mem_lem_1514 p m, map_mul]),
    fun h => let ⟨_, _, d⟩ := z.dA; d.matrix_linear_mem_of_submodule_matrix_lem_32 fun b m => h b fun _ p => m _ (Algebra.subset_adjoin p)⟩
theorem ArtinGaloisNs912.combinatoricsGraphDef_12 (z : ArtinGaloisNs912 U ρ τ i) (h : i ∈ MatrixLinearNs1248 U ρ i) : φ ∈ LinearRecurrenceNs142 (mvpoly_poly_card_le_lem_30 K (CoreArithmeticNs742 U ρ i)) ↔
    (∀ x ∈ ArtinGaloisLocNs U K, φ * coreArithmeticDef_1672 ρ K x = coreArithmeticDef_1672 ρ K x * φ) ∧ ∀ b ∈ MatrixLinearNs1248 U ρ i, φ * matrix_linear_prop_lem_860 K b = matrix_linear_prop_lem_860 K b * φ :=
  ⟨fun p => ⟨submodule_le_lem_84.1 fun x m => (p.2 _ (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), rfl⟩)).symm,
    z.convex_measure_mem_lem_12.1 p.1⟩, fun p => ⟨z.convex_measure_mem_lem_12.2 p.2, fun _ m => linear_recurrence_eq_of_matrix_lem_16 m (Set.forall_mem_image.2 fun _ q => (matrix_linear_mem_of_matrix_lem_52
      (A := Subalgebra.centralizer K {φ}) (Set.forall_mem_insert.2 ⟨Set.forall_mem_singleton.2 (p.2 i h),
        Set.forall_mem_image.2 fun x m => Set.forall_mem_singleton.2 (submodule_le_lem_84.2 p.1 x m)⟩) q φ rfl).symm)⟩⟩
end
theorem matrix_linear_eq_lem_3112 : Equivalence fun c₁ c₂ : CoreArithmeticNs3204 y U ρ i => ∃ φ : (AbelianHeightsNs14 g ℚ)ˣ, MatrixLinearNs442 c₁ c₂ φ.1 :=
  ⟨fun _ => ⟨1, by simp [MatrixLinearNs442]⟩, fun ⟨_, p⟩ => ⟨_, p.core_arithmetic_eq_lem_90⟩, fun ⟨u, p⟩ ⟨v, q⟩ => ⟨v * u, q.mul p⟩⟩
theorem MatrixLinearNs442.matrix_linear_le_lem_12 (z : ArtinGaloisNs912 U ρ τ i) {φ : AbelianHeightsNs14 g ℚ} (p : MatrixLinearNs442 c₁ c₂ φ) : MatrixLinearNs442 c₂ c₁ (matrix_linear_le_lem_12 φ) :=
  ⟨fun x m => neg_inj.1 ((mul_neg _ _).symm.trans ((matrix_linear_eq_lem_2252 (p.1 x m) (matrix_linear_iff_lem_166.1 (c₁.re.2.2.2.1 x m).1)
    (matrix_linear_iff_lem_166.1 (c₂.re.2.2.2.1 x m).1)).trans (neg_mul _ _))), fun b m => core_arithmetic_eq_lem_14624 b ▸ matrix_linear_eq_lem_2252 (p.2 _ (z.artinGaloisDef_92 b m).2)
      (c₁.en _ (z.artinGaloisDef_92 b m).2).2 (c₂.en _ (z.artinGaloisDef_92 b m).2).2⟩

section
variable {l : ℕ} [Fact l.Prime] {n : AbelianHeightsNs14 g ℚ_[l]}
theorem CoreArithmeticNs3204.abs_mem_lem_320 (c : CoreArithmeticNs3204 y U ρ i) {b} (m : b ∈ MatrixLinearNs1248 U ρ i) : matrix_linear_prop_lem_860 ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * matrix_linear_prop_lem_860 _ b * (c.V l)⁻¹.1 :=
  Units.eq_mul_inv_iff_mul_eq _ |>.2 (c.vb l b m).symm
theorem CoreArithmeticNs3204.matrix_linear_eq_lem_1090 (c : CoreArithmeticNs3204 y U ρ i) {x} (m : x ∈ ArtinGaloisLocNs U ℚ_[l]) :
    coreArithmeticDef_1672 c.ρ' _ x = (c.V l).1 * coreArithmeticDef_1672 ρ _ ((c.w l)⁻¹.1 *ᵥ x) * (c.V l)⁻¹.1 := by
  rw [(c.valDef_38 l _ (c.valDef_38 l x m).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
theorem matrix_linear_iff_lem_492 : MatrixLinearNs442 c₁ c₂ ((c₂.V l).1 * n * (c₁.V l)⁻¹.1) ↔ (∀ x ∈ ArtinGaloisLocNs U ℚ_[l], n * coreArithmeticDef_1672 ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) =
    coreArithmeticDef_1672 ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n) ∧ ∀ b ∈ MatrixLinearNs1248 U ρ i, n * matrix_linear_prop_lem_860 _ b = matrix_linear_prop_lem_860 _ b * n :=
  and_congr (submodule_le_lem_84.trans (forall₂_congr fun x m => by rw [c₁.matrix_linear_eq_lem_1090 m, c₂.matrix_linear_eq_lem_1090 m, matrix_linear_iff_lem_1280]))
    (forall₂_congr fun b m => by rw [c₁.abs_mem_lem_320 m, c₂.abs_mem_lem_320 m, matrix_linear_iff_lem_1280])
theorem abs_iff_lem_18 (z : ArtinGaloisNs912 U ρ τ i) (h : i ∈ MatrixLinearNs1248 U ρ i) : MatrixLinearNs442 c c ((c.V l).1 * n * (c.V l)⁻¹.1) ↔ n ∈ LinearRecurrenceNs142 (mvpoly_poly_card_le_lem_30 ℚ_[l] (CoreArithmeticNs742 U ρ i)) :=
  (matrix_linear_iff_lem_492.trans (and_congr_left' ⟨fun p x m => by
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using p _ (c.valDef_38 l x m).1.1, fun p x m => p _ (c.valDef_38 l x m).1.2⟩)).trans
      (z.combinatoricsGraphDef_12 h).symm
theorem CoreArithmeticNs3204.matrix_linear_mem_lem_2754 (z : ArtinGaloisNs912 U ρ τ i) (c : CoreArithmeticNs3204 y U ρ i) : matrix_linear_prop_lem_860 ℚ_[l] c.γ⁻¹.1 * (c.V l).1 ∈ mvpoly_poly_card_le_lem_30 _ (CoreArithmeticNs742 U ρ i) ∧
    (c.V l)⁻¹.1 * matrix_linear_prop_lem_860 ℚ_[l] c.γ.1 ∈ mvpoly_poly_card_le_lem_30 _ (CoreArithmeticNs742 U ρ i) :=
  ⟨z.convex_measure_mem_lem_12.2 fun b m => by simp only [mul_assoc, c.vb l b m]; simp only [← mul_assoc, ← map_mul, Units.inv_mul, one_mul],
    z.convex_measure_mem_lem_12.2 fun b m => by
      rw [mul_assoc, ← map_mul, ← c.γ.inv_mul_cancel_right (c.γ.1 * b), map_mul, c.abs_mem_lem_320 m]
      simp only [← mul_assoc, Units.inv_mul, one_mul]⟩
end
theorem CoreArithmeticNs3204.polynomialRingsDef_124 (c : CoreArithmeticNs3204 y U ρ i) {b} (m : b ∈ MatrixLinearNs1248 U ρ i) :
    ∀ x ∈ U, c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := fun x p => core_arithmetic_eq_lem_23236 (K := ℚ_[2]) (by
  rw [map_mul, map_mul _ (c.ρ' x)]
  refine submodule_le_lem_84.2 (fun x p => ?_) x p
  rw [c.abs_mem_lem_320 m, c.matrix_linear_eq_lem_1090 p, matrix_linear_iff_lem_1280]
  exact submodule_le_lem_84.1 (fun x p => by rw [← map_mul, ← m _ (.inr ⟨x, p, rfl⟩), map_mul]) _ (c.valDef_38 2 x p).1.2)
theorem MatrixLinearNs442.combinatoricsGraphDef_12 (z : ArtinGaloisNs912 U ρ τ i) (h : i ∈ MatrixLinearNs1248 U ρ i) {K : Type} [Field K] [CharZero K] {d j : AbelianHeightsNs14 g K} (p : MatrixLinearNs442 c c d)
    (q : ∀ b ∈ MatrixLinearNs1248 U ρ i, MatrixLinearNs1270.matrix_linear_prop_lem_860 K (c.γ.1 * b * c.γ⁻¹.1) * j = j * MatrixLinearNs1270.matrix_linear_prop_lem_860 K (c.γ.1 * b * c.γ⁻¹.1)) : d * j = j * d := by
  refine LinearMap.eqOn_span (f := LinearMap.mulRight K j) (g := LinearMap.mulLeft K j)
    (Set.forall_mem_image.2 fun r m => ?_) p.coreArithmeticDef_62
  have k := (abs_iff_lem_18 (c := c) (n := (c.V 2)⁻¹.1 * MatrixLinearNs1270.matrix_linear_prop_lem_860 _ r * (c.V 2).1) z h).1 (by
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using MatrixLinearNs442.matrix_linear_prop_lem_860 ℚ_[2] m)
  have e : MatrixLinearNs1270.matrix_linear_prop_lem_860 _ (c.γ⁻¹.1 * r * c.γ.1) = (c.V 2)⁻¹.1 * MatrixLinearNs1270.matrix_linear_prop_lem_860 _ r * (c.V 2).1 := by
    have := congrArg (· * ((c.V 2)⁻¹.1 * MatrixLinearNs1270.matrix_linear_prop_lem_860 _ c.γ.1)) (k.2 _ (c.matrix_linear_mem_lem_2754 z).1)
    simpa only [mul_assoc, Units.mul_inv_cancel_left, ← map_mul, Units.inv_mul, map_one, mul_one] using this
  change MatrixLinearNs1270.matrix_linear_prop_lem_860 K r * j = j * MatrixLinearNs1270.matrix_linear_prop_lem_860 K r
  simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using q (c.γ⁻¹.1 * r * c.γ.1) fun a s =>
    core_arithmetic_eq_lem_23236 (K := ℚ_[2]) (by
      rw [map_mul, map_mul _ _ a, e]; exact k.2 _ (Algebra.subset_adjoin ⟨a, Algebra.subset_adjoin s, rfl⟩))

end PureShimura.MatrixLinearNs1270
