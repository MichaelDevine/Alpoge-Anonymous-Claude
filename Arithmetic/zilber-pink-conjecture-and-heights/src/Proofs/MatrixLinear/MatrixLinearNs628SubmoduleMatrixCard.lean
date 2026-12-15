import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs742
import Proofs.MatrixLinear.MatrixLinearNs628PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.MatrixLinearNs628
open Matrix PureShimura.L BinaryPolynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Subring ℚ}
theorem submodule_matrix_card_exists_lem (x : Matrix ι ι ℚ) : matrix_linear_prop_lem_860 ℚ x = x := by ext; simp
theorem sum_exists_of_submodule_matrix_lem {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : LinearRecurrenceNs14 B.toSubmodule b b')
    (m : ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ Fintype.card ι ^ 2 * (Fintype.card ι).factorial → (a : ℚ)⁻¹ ∈ Γ) :
    ∃ z ∈ Γ.matrix, z ∈ B ∧ (∀ a ∈ B, a * z = z * a) ∧ z * ∑ j, b j * b' j = 1 := by
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := d.core_arithmetic_eq_of_matrix_lem_184
  have c : ∀ w, (∑ j, b j * b' j) * w = 0 → w = 0 := fun w e => by rw [← one_mul w, ← matrix_linear_mem_lem_616, mul_assoc, e, mul_zero]
  obtain ⟨w, abelianHeightsDef_260, -, complexAnalyticDef_128⟩ := polynomial_rings_eventually_lem_74 (x := ∑ j, b j * b' j) (c := 1 * (Fintype.card ι).factorial) (fun t v n e => by
    rcases (d.complexAnalyticDef_134 (K := ℂ)).IsAbsPropPred2 t with ⟨s, -, f⟩ | ⟨a, c, a1, c1, f⟩
    · refine (n ?_).elim
      simp only [← map_mul, ← map_sum] at f
      rw [← one_mulVec v, ← f, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← e]
      exact (congrArg _ (sub_self _)).trans (mulVec_zero _)
    · exact matrix_linear_eq_lem_6506 ⟨a, a1.2, by rw [f]; simp⟩ c1.1 c1.2) (by positivity) (fun w => c _) Γ
    (sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  obtain rfl : w = z := by
    rw [← mul_one w, ← mul_eq_one_comm.1 matrix_linear_mem_lem_616, ← mul_assoc, ← sub_eq_zero.1 (c _ complexAnalyticDef_128), one_mul]
  exact ⟨w, abelianHeightsDef_260, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩

end
theorem matrix_linear_mem_lem_1812 (h : ArtinGaloisNs636 y U ρ τ i m M) (n : ¬l ∣ m) {x : IsPolynomialRingsEqPred490 D.n ℚ_[l]} (a : x ∈ ArtinGaloisLocNs U ℚ_[l]) (b : ∀ j, x j ∈ PadicInt.subring l) :
    coreArithmeticDef_1672 ρ _ x ∈ matrixPrimeDef_6 l := by
  have := matrix_linear_mem_lem_698 (Subring.mem_comap.1 (matrix_prime_norm_le_lem n)) (h.int l _ (.inr ⟨x, ⟨a, b⟩, rfl⟩))
  rwa [map_inv₀, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this
theorem primeDef_2 (c : CoreArithmeticNs3204 y U ρ i) {b} (m : b ∈ MatrixLinearNs1248 U ρ i) : matrix_linear_prop_lem_860 ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * matrix_linear_prop_lem_860 _ b * (c.V l)⁻¹.1 := by
  rw [c.vb l b m, Units.mul_inv_cancel_right]
theorem valDef_38 (c : CoreArithmeticNs3204 y U ρ i) {x} (m : x ∈ U) : ∃ z ∈ ArtinGaloisLocNs U ℚ_[l], ((∀ j, x j ∈ PolynomialRingsNs1146 l) → ∀ j, z j ∈ PadicInt.subring l) ∧
    matrix_linear_prop_lem_860 ℚ_[l] (c.ρ' x) = (c.V l).1 * coreArithmeticDef_1672 ρ _ z * (c.V l)⁻¹.1 := by
  have a := (c.valDef_38 l _ (Submodule.subset_span ⟨x, m, rfl⟩)).1.2
  refine ⟨_, a, fun h => core_arithmetic_mem_lem_602 (c.int l).2.2 h, ?_⟩
  rw [(c.valDef_38 l _ a).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
  exact (matrix_eq_lem_1150 _ _ x).symm
theorem polynomialRingsDef_124 (c : CoreArithmeticNs3204 y U ρ i) {b} (m : b ∈ MatrixLinearNs1248 U ρ i) {x} (p : x ∈ U) :
    c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := core_arithmetic_eq_lem_23236 (K := ℚ_[2]) (by
  obtain ⟨z, a, -, e⟩ := valDef_38 (l := 2) c p
  have : matrix_linear_prop_lem_860 ℚ_[2] b * coreArithmeticDef_1672 ρ _ z = coreArithmeticDef_1672 ρ _ z * matrix_linear_prop_lem_860 ℚ_[2] b := LinearMap.eqOn_span
    (f := LinearMap.mulLeft _ (matrix_linear_prop_lem_860 ℚ_[2] b) ∘ₗ coreArithmeticDef_1672 ρ _) (g := LinearMap.mulRight _ (matrix_linear_prop_lem_860 ℚ_[2] b) ∘ₗ coreArithmeticDef_1672 ρ _)
    (Set.forall_mem_image.2 fun x p => show matrix_linear_prop_lem_860 ℚ_[2] b * coreArithmeticDef_1672 ρ _ _ = coreArithmeticDef_1672 ρ _ _ * matrix_linear_prop_lem_860 ℚ_[2] b by
      rw [matrix_eq_lem_1150]
      exact (map_mul (matrix_linear_prop_lem_860 ℚ_[2]) _ _).symm.trans ((congrArg _ (m _ (.inr ⟨x, p, rfl⟩)).symm).trans (map_mul _ _ _))) a
  rw [map_mul, map_mul _ (c.ρ' x), primeDef_2 c m, e]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (matrix_linear_prop_lem_860 _ b), this, mul_assoc])
theorem IsMvpolyPolyCoeffEventuallyPred (l1 : MatrixLinearNs2372.coefficientNorm) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (h : Real D U ρ y τ) {Γ : Subring ℚ} (m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix) :
    CoreArithmeticNs3162 y U Γ ρ :=
  ⟨fun x e => (h.2.2.2.1 x e).2, ⟨_, ((l1 g).1 τ h.2.1).2.2.1, fun x e => (abelianHeightsDef_526 D g U ρ y τ h x e).1⟩, m⟩

theorem matrixMatrixDef_14 (l1 : MatrixLinearNs2372.coefficientNorm) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (h : ArtinGaloisNs636 y U ρ τ i m M) (n : ¬l ∣ m) (c : CoreArithmeticNs3204 y U ρ i) : CoreArithmeticNs3162 y U (PolynomialRingsNs1146 l) c.ρ' :=
  IsMvpolyPolyCoeffEventuallyPred l1 abelianHeightsDef_526 c.re fun x e o => by
    obtain ⟨z, a, b, f⟩ := valDef_38 (l := l) c e
    show matrix_linear_prop_lem_860 ℚ_[l] _ ∈ matrixPrimeDef_6 l
    rw [f]; exact mul_mem (mul_mem (c.int l).1.1 (matrix_linear_mem_lem_1812 h n a (b o))) (c.int l).1.2
theorem submodule_mem_lem_106 (l1 : MatrixLinearNs2372.coefficientNorm) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (h : ArtinGaloisNs636 y U ρ τ i m M) (n : ¬l ∣ m) : CoreArithmeticNs3162 y U (PolynomialRingsNs1146 l) ρ := IsMvpolyPolyCoeffEventuallyPred l1 abelianHeightsDef_526 h.un.re fun x e o =>
  (congrArg (· ∈ matrixPrimeDef_6 l) (matrix_eq_lem_1150 ρ _ x)).mp (matrix_linear_mem_lem_1812 h n (Submodule.subset_span ⟨x, e, rfl⟩) o)
theorem combinatoricsGraphDef_40 (c : CoreArithmeticNs3204 y U ρ i) {b} (e : b ∈ MatrixLinearNs1248 U ρ i) (o : b ∈ (PolynomialRingsNs1146 l).matrix) : c.γ.1 * b * c.γ⁻¹.1 ∈ (PolynomialRingsNs1146 l).matrix := by
  show matrix_linear_prop_lem_860 ℚ_[l] _ ∈ matrixPrimeDef_6 l
  rw [primeDef_2 c e]; exact mul_mem (mul_mem (c.int l).1.1 o) (c.int l).1.2

theorem mvpolyPolySumDef (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (l1 : MatrixLinearNs2372.coefficientNorm) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (r1 : IsMatrixLinearEqPred1190) : IsPolynomialRingsIffPred := fun D g => by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨mvpoly_poly_coeff_le_lem_92 D.n (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + Fintype.card (artinGaloisDef_1040 g) ^ 2 * (Fintype.card (artinGaloisDef_1040 g)).factorial + 2 +
    ∑ p : Fin D.n × Fin D.n, ((matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ p.1 p.2).den, fun y U ρ τ i m M N h deriv_norm_integral_le_lem_2 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ PolynomialRingsNs1146 l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    matrix_prime_norm_le_lem fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @det_eq_lem_278 (artinGaloisDef_1040 g) _ _ D y U (PolynomialRingsNs1146 l) (fun c => MatrixLinearNs826.ArtinGaloisNs2478.artin_galois_eq_lem_2448 a2) core_arithmetic_le_lem_6338 val_fld_3346 h.un.re.1 N deriv_norm_integral_le_lem_2 (matrix_prime_norm_le_lem fun d => n (d.mul_left _))
    (matrix_eq_lem_1448 _ fun a e => u a (le_add_left e)) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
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
