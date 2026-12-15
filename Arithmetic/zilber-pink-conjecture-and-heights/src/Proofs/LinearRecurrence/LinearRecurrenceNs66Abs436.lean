import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs742

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.LinearRecurrenceNs66
open Matrix BinaryPolynomial Topology
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040)

theorem absDef_436 {R : Type} [Monoid R] {φ ψ a b c : R} (h : φ * a = b * φ) (k : ψ * b = c * ψ) : ψ * φ * a = c * (ψ * φ) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]
theorem convexMeasureDef_126 {R : Type} [Monoid R] {χ : Rˣ} {a b : R} (h : χ.1 * a = b * χ.1) : χ⁻¹.1 * b = a * χ⁻¹.1 := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, Units.mul_inv_cancel_right]
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ} {c₁ c₂ c₃ : CoreArithmeticNs3204 y U ρ i}
section
variable {K : Type} [Field K] [CharZero K] {φ ψ : AbelianHeightsNs14 g K}
theorem linear_recurrence_eq_lem_330 : MatrixLinearNs442 c₁ c₁ (1 : AbelianHeightsNs14 g K) := ⟨fun _ _ => by rw [one_mul, mul_one], fun _ _ => by rw [one_mul, mul_one]⟩
theorem linear_recurrence_eq_lem_226 (h : MatrixLinearNs442 c₁ c₂ φ) (k : MatrixLinearNs442 c₂ c₃ ψ) : MatrixLinearNs442 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => absDef_436 (h.1 x m) (k.1 x m), fun b m => absDef_436 (h.2 b m) (k.2 b m)⟩
theorem linear_recurrence_eq_lem_862 {χ : (AbelianHeightsNs14 g K)ˣ} (h : MatrixLinearNs442 c₁ c₂ χ.1) : MatrixLinearNs442 c₂ c₁ χ⁻¹.1 := ⟨fun x m => convexMeasureDef_126 (h.1 x m), fun b m => convexMeasureDef_126 (h.2 b m)⟩
theorem linear_recurrence_eq_lem_402 {φ : AbelianHeightsNs14 g ℚ} (h : MatrixLinearNs442 c₁ c₂ φ) : MatrixLinearNs442 c₁ c₂ (matrix_linear_prop_lem_860 K φ) :=
  ⟨fun x m => (map_mul _ _ _).symm.trans ((congrArg (matrix_linear_prop_lem_860 K) (h.1 x m)).trans (map_mul _ _ _)),
    fun x m => (map_mul _ _ _).symm.trans ((congrArg (matrix_linear_prop_lem_860 K) (h.2 x m)).trans (map_mul _ _ _))⟩
theorem linear_recurrence_mem_lem_80 (h : MatrixLinearNs442 c₁ c₂ φ) (f : K →ₗ[ℚ] ℚ) : MatrixLinearNs442 c₁ c₂ (φ.map f) :=
  ⟨fun x m => (matrix_eq_lem_1770 f _ φ).symm.trans ((congrArg (·.map f) (h.1 x m)).trans (matrix_eq_lem_744 f _ φ)),
    fun x m => (matrix_eq_lem_1770 f _ φ).symm.trans ((congrArg (·.map f) (h.2 x m)).trans (matrix_eq_lem_744 f _ φ))⟩
theorem submodule_abs_eq_lem_16 (h : MatrixLinearNs442 c₁ c₂ φ) {x} (m : x ∈ ArtinGaloisLocNs U K) : φ * coreArithmeticDef_1672 c₁.ρ' K x = coreArithmeticDef_1672 c₂.ρ' K x * φ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨x, m, rfl⟩ := m; rw [matrix_eq_lem_1150, matrix_eq_lem_1150]; exact h.1 x m
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, map_add, mul_add, add_mul, a, b]
  | smul c _ _ a => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, a]
theorem matrix_linear_iff_of_submodule_lem_24 {T φ : AbelianHeightsNs14 g ℚ} (h : MatrixLinearNs26 c₁ c₂ T φ) (k : MatrixLinearNs442 c₂ c₁ ψ) : (ψ * matrix_linear_prop_lem_860 K φ).trace = (ψ * matrix_linear_prop_lem_860 K T).trace := matrix_eq_zero_lem_182 fun f => by
  have t : ∀ M : AbelianHeightsNs14 g K, f M.trace = (M.map f).trace := fun M => map_sum f _ _
  rw [t, t, matrix_eq_lem_1770, matrix_eq_lem_1770, h.2 _ (linear_recurrence_mem_lem_80 k f)]
theorem matrix_linear_mem_lem_1170 {x} (m : x ∈ ArtinGaloisLocNs U K) : coreArithmeticDef_1672 ρ K x ∈ mvpoly_poly_card_le_lem_30 K (CoreArithmeticNs742 U ρ i) :=
  (Submodule.span_le (p := (mvpoly_poly_card_le_lem_30 K (CoreArithmeticNs742 U ρ i)).toSubmodule.comap (coreArithmeticDef_1672 ρ K))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), (matrix_eq_lem_1150 ρ K x).symm⟩) m
theorem linear_recurrence_mem_lem_20 {A : Subalgebra ℚ (AbelianHeightsNs14 g ℚ)} {a} (h : a ∈ LinearRecurrenceNs142 A) : matrix_linear_prop_lem_860 K a ∈ LinearRecurrenceNs142 (mvpoly_poly_card_le_lem_30 K A) := ⟨Algebra.subset_adjoin ⟨a, h.1, rfl⟩,
  fun _ m => linear_recurrence_eq_of_matrix_lem_16 m (by rintro _ ⟨b, m, rfl⟩; rw [← map_mul, h.2 b m, map_mul])⟩
theorem prime_mem_lem_24 {A : Subalgebra ℚ (AbelianHeightsNs14 g ℚ)} (h : φ ∈ LinearRecurrenceNs142 (mvpoly_poly_card_le_lem_30 K A)) (f : K →ₗ[ℚ] ℚ) : φ.map f ∈ LinearRecurrenceNs142 A :=
  ⟨linear_recurrence_mem_of_submodule_lem_2.1 ((submodule_matrix_eq_lem_24 A).le h.1) f, fun a m => by rw [← matrix_eq_lem_744, h.2 _ (Algebra.subset_adjoin ⟨a, m, rfl⟩), matrix_eq_lem_1770]⟩
end
variable {l m : ℕ} [Fact l.Prime] {n n' χ : AbelianHeightsNs14 g ℚ_[l]}
variable (c₁ c₂ n) in
def MatrixLinearNs1132 : Prop := (∀ b ∈ MatrixLinearNs1248 U ρ i, n * matrix_linear_prop_lem_860 _ b = matrix_linear_prop_lem_860 _ b * n) ∧
  ∀ x ∈ ArtinGaloisLocNs U ℚ_[l], n * coreArithmeticDef_1672 ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) = coreArithmeticDef_1672 ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n
theorem valDef_38 (c : CoreArithmeticNs3204 y U ρ i) {x} (h : x ∈ ArtinGaloisLocNs U ℚ_[l]) : (c.V l).1 * coreArithmeticDef_1672 ρ _ ((c.w l)⁻¹.1 *ᵥ x) = coreArithmeticDef_1672 c.ρ' _ x * (c.V l).1 := by
  rw [(c.valDef_38 l _ (c.valDef_38 l x h).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec]
theorem deriv_norm_integral_le_lem_2 (h : MatrixLinearNs442 c₁ c₂ χ) : MatrixLinearNs1132 c₁ c₂ ((c₂.V l)⁻¹.1 * (χ * (c₁.V l).1)) :=
  ⟨fun b m => absDef_436 (absDef_436 (c₁.vb l b m) (h.2 b m)) (convexMeasureDef_126 (c₂.vb l b m)), fun _ m => absDef_436 (absDef_436 (valDef_38 c₁ m) (submodule_abs_eq_lem_16 h m)) (convexMeasureDef_126 (valDef_38 c₂ m))⟩
theorem up (h : MatrixLinearNs1132 c₁ c₂ n) : MatrixLinearNs442 c₁ c₂ ((c₂.V l).1 * (n * (c₁.V l)⁻¹.1)) := ⟨fun x m => by
  have m' : (fun j => (x j : ℚ_[l])) ∈ ArtinGaloisLocNs U ℚ_[l] := Submodule.subset_span ⟨x, m, rfl⟩
  have := absDef_436 (absDef_436 (convexMeasureDef_126 (valDef_38 c₁ m')) (h.2 _ m')) (valDef_38 c₂ m')
  rwa [matrix_eq_lem_1150, matrix_eq_lem_1150] at this, fun b m => absDef_436 (absDef_436 (convexMeasureDef_126 (c₁.vb l b m)) (h.1 b m)) (c₂.vb l b m)⟩
theorem MatrixLinearNs1132.coreArithmeticDef_1672 (h : MatrixLinearNs1132 c₁ c₂ n) {x} (m : x ∈ ArtinGaloisLocNs U ℚ_[l]) : n * coreArithmeticDef_1672 ρ _ x = coreArithmeticDef_1672 ρ _ ((c₂.w l)⁻¹.1 *ᵥ (c₁.w l).1 *ᵥ x) * n := by
  rw [← h.2 _ (c₁.valDef_38 l x m).1.1, mulVec_mulVec, Units.inv_mul, one_mulVec]
variable (u : CoreArithmeticNs1252 y U ρ τ i) (z : ArtinGaloisNs912 U ρ τ i) (m0 : 0 < m)
include u
theorem abs_mem_lem_250 : i ∈ MatrixLinearNs1248 U ρ i := by
  rintro _ (rfl | ⟨x, m, rfl⟩)
  exacts [rfl, (u.im.2.2 x m).symm]
theorem subsetLogPrice (h : MatrixLinearNs1132 c₁ c₂ n) (e : n * n' = 1) : ∀ a ∈ PolynomialRingsNs1066 U ρ i m l, n * a * n' ∈ PolynomialRingsNs1066 U ρ i m l := by
  rintro _ (rfl | ⟨x, ⟨a, b⟩, rfl⟩)
  · exact .inl (by rw [h.1 i (abs_mem_lem_250 u), mul_assoc, e, mul_one])
  exact .inr ⟨_, ⟨(c₂.valDef_38 l _ (c₁.valDef_38 l x a).1.1).1.2, matrix_linear_mem_of_matrix_lem_82 (c₂.int l).2.2 (matrix_linear_mem_of_matrix_lem_82 (c₁.int l).2.1 b)⟩, by
    simp only [mul_smul_comm, smul_mul_assoc, h.coreArithmeticDef_1672 a, mul_assoc, e, mul_one]⟩
include z m0
omit u in
theorem convex_measure_mem_lem_12 (h : MatrixLinearNs1132 c₁ c₂ n) : n ∈ Algebra.adjoin ℚ_[l] (PolynomialRingsNs1066 U ρ i m l) := let ⟨_, _, d⟩ := z.dA
  (z.subsetLogPrice m l m0).ge (d.matrix_linear_mem_of_submodule_matrix_lem_32 fun b c => h.1 b fun a k => c a (Algebra.subset_adjoin k))
theorem val_iff_lem_8 {χ : (AbelianHeightsNs14 g ℚ_[l])ˣ} (h : MatrixLinearNs442 c₁ c₂ χ.1) : MatrixLinearNs1586 (PolynomialRingsNs1066 U ρ i m l) ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 :=
  have e : ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 * ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 = 1 := by
    rw [← Units.val_mul, Units.val_eq_one]; group
  ⟨convex_measure_mem_lem_12 z m0 (deriv_norm_integral_le_lem_2 h), convex_measure_mem_lem_12 z m0 (deriv_norm_integral_le_lem_2 (linear_recurrence_eq_lem_862 h)), e, fun a k => ⟨subsetLogPrice u (deriv_norm_integral_le_lem_2 h) e a k, subsetLogPrice u (deriv_norm_integral_le_lem_2 (linear_recurrence_eq_lem_862 h)) (mul_eq_one_comm.1 e) a k⟩⟩
theorem abs_iff_lem_18 : n ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] (PolynomialRingsNs1066 U ρ i m l)) ↔ MatrixLinearNs1132 c₁ c₁ n := by
  refine ⟨fun h => ?_, fun h => ⟨convex_measure_mem_lem_12 z m0 h, fun a k => linear_recurrence_eq_of_matrix_lem_16 k ?_⟩⟩
  · rw [z.subsetLogPrice m l m0] at h
    exact ⟨fun b k => linear_recurrence_eq_of_matrix_lem_16 h.1 (by rintro _ ⟨a, m, rfl⟩; rw [← map_mul, linear_recurrence_eq_of_matrix_lem_16 m k, map_mul]),
      fun x k => (h.2 _ (matrix_linear_mem_lem_1170 (c₁.valDef_38 l x k).1.2)).symm⟩
  rintro _ (rfl | ⟨x, ⟨a, -⟩, rfl⟩)
  · exact (h.1 i (abs_mem_lem_250 u)).symm
  rw [mul_smul_comm, smul_mul_assoc, h.coreArithmeticDef_1672 a, mulVec_mulVec, Units.inv_mul, one_mulVec]

omit u z m0 in
theorem artinGaloisDef_4 (separable_eq_lem_16 : IsMatrixLinearEqPred1190) (polynomial_rings_eq_zero_of_inj_lem_4 : IsPolyValExistsPred2) (norm_lt_of_prime_lem : IsValIffPred16) : MatrixLinearNs1156 := fun D g => ⟨Fintype.card (Fin (Fintype.card (artinGaloisDef_1040 g)) → Fin (Fintype.card (artinGaloisDef_1040 g) + 1)) +
    Fintype.card (artinGaloisDef_1040 g), fun y U ρ τ i m M G l _ MvpolyPolyCardStruct14 => by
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
