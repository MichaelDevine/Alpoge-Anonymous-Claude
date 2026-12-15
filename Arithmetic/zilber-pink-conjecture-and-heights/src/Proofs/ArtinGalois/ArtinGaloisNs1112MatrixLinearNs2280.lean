import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs742
import Proofs.MatrixLinear.ArtinGaloisNs1112MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.ArtinGaloisNs1112
open Matrix BinaryPolynomial Filter Topology IntermediateField
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 combinatoricsGraphDef_32)

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pp (k : ℕ) : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
def MatrixLinearNs2280 (u : ℕ → Matrix ι ι ℤ) (V : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ d, 0 < d → Tendsto (fun k => norm_abs_le_lem_50 l (u (d * l ^ k))) atTop (𝓝 V)
theorem MatrixLinearNs2280.mvpoly_poly_eq_lem {u : ℕ → Matrix ι ι ℤ} {V : Matrix ι ι ℚ_[l]} (h : MatrixLinearNs2280 u V) :
    Tendsto (fun k => norm_abs_le_lem_50 l (u (l ^ k))) atTop (𝓝 V) := by simpa only [one_mul] using h 1 one_pos
variable (l) in
theorem matrix_mem_lem_196 {u u' : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j)
    (h' : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u' N - u' N') i j)
    (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (u' N * u N - 1) i j) :
    ∃ V : (Matrix ι ι ℚ_[l])ˣ, (V.1 ∈ matrixPrimeDef_6 l ∧ V⁻¹.1 ∈ matrixPrimeDef_6 l) ∧ MatrixLinearNs2280 u V.1 ∧ MatrixLinearNs2280 u' V⁻¹.1 := by
  obtain ⟨V, m, a⟩ := tendsto_exists_of_matrix_lem l h
  obtain ⟨V', m', a'⟩ := tendsto_exists_of_matrix_lem l h'
  have e1 : V' * V = 1 := artin_galois_eventually_lem_6 (A := fun k => u' (l ^ k) * u (l ^ k)) (B := fun _ => 1)
    (by simp only [map_mul]; exact (MatrixLinearNs2280.mvpoly_poly_eq_lem a').mul (MatrixLinearNs2280.mvpoly_poly_eq_lem a)) (by simp only [map_one]; exact tendsto_const_nhds)
    fun k => e _ (pp k)
  exact ⟨⟨V, V', mul_eq_one_comm.1 e1, e1⟩, ⟨m, m'⟩, a, a'⟩
theorem core_arithmetic_eq_lem_5414 {A B : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => norm_abs_le_lem_50 l (A k)) atTop (𝓝 X))
    (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : Tendsto (fun k => norm_abs_le_lem_50 l (B k)) atTop (𝓝 X) := by
  have : Tendsto (fun k => norm_abs_le_lem_50 l (A k - B k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_eq_lem_480 fun k => h k i j
  simpa only [map_sub, sub_sub_cancel, sub_zero] using a.sub this
theorem tendsto_eq_of_matrix_lem_4 {A : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (h : Tendsto (fun k => norm_abs_le_lem_50 l (A k)) atTop (𝓝 X)) {a : ι → ℤ}
    {b : ℕ → ι → ℤ} {d : ℕ} (c : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (A k *ᵥ a - b k) i) :
    Tendsto (fun k i => (b k i : ℚ_[l])) atTop (𝓝 (X *ᵥ fun i => (a i : ℚ_[l]))) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (tendsto_finset_sum Finset.univ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).mul_const (a j : ℚ_[l])).sub
    (tendsto_eq_lem_480 fun k => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c k i))
  simpa [mulVec, dotProduct] using this
theorem linear_recurrence_le_lem (V : (Matrix ι ι ℚ_[l])ˣ) : ∃ γ : (Matrix ι ι ℚ)ˣ, ∀ a b, V.1 * matrix_linear_prop_lem_860 _ a = matrix_linear_prop_lem_860 _ b * V.1 → γ.1 * a * γ⁻¹.1 = b := by
  obtain ⟨φ, h⟩ := matrix_linear_mem_of_matrix_lem_62 (Padic.denseRange_ratCast l) V.1 (O := {x | x.det ≠ 0})
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ((isUnit_iff_isUnit_det _).1 V.isUnit).ne_zero)
  obtain ⟨γ, e⟩ : IsUnit (V.1.map φ) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => h (by
    rw [← RingHom.map_det, z, map_zero]))
  exact ⟨γ, fun a b k => by rw [Units.mul_inv_eq_iff_eq_mul, e, ← matrix_eq_lem_1770, k, matrix_eq_lem_744]⟩

variable {D : PolynomialRingsNs280} {g : ℕ} {U U' : MatrixLinearNs1520 D.n} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {v : ℕ → AbelianHeightsNs14 g ℤ} {w : CoreArithmeticNs1920 D.n ℚ_[l]} {V : AbelianHeightsNs14 g ℚ_[l]}
theorem abs_exists_lem_148 (h : MatrixLinearNs2280 v V) {a b : AbelianHeightsNs14 g ℚ} (k : MatrixLinearNs2372.CoreArithmeticNs2200 v v a b) : V * matrix_linear_prop_lem_860 _ a = matrix_linear_prop_lem_860 _ b * V := by
  obtain ⟨d, A, B, p, e1, e2, c⟩ := k
  have : V * norm_abs_le_lem_50 l A = norm_abs_le_lem_50 l B * V := artin_galois_eventually_lem_6 (A := fun k => v (l ^ k) * A) (B := fun k => B * v (l ^ k))
    (by simp only [map_mul]; exact h.mvpoly_poly_eq_lem.mul_const _) (by simp only [map_mul]; exact h.mvpoly_poly_eq_lem.const_mul _) fun k => c _ (pp k)
  rw [← matrix_tendsto_dvd_lem, ← matrix_tendsto_dvd_lem, show matrixMatrixDef_208 A = _ from e1, show matrixMatrixDef_208 B = _ from e2, matrix_iff_lem_102, matrix_iff_lem_102, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (by exact_mod_cast p.ne') this
theorem cen {σ : ℂ ≃+* ℂ} {τ τ' : ArtinGaloisNs1088 g} (m : MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ' v) (h : MatrixLinearNs2280 v V) (X : AbelianHeightsNs14 g ℚ_[l]) :
    matrix_linear_le_lem_12 V * V * X = X * (matrix_linear_le_lem_12 V * V) := by
  choose κ _ c using fun k => m.mul (l ^ k) (pp k)
  have core_arithmetic_eq_lem_20772 : norm_abs_le_lem_50 l (J (Fin g) ℤ) = J (Fin g) ℚ_[l] := Matrix.map_J _ _
  have t : Tendsto (fun k => norm_abs_le_lem_50 l ((v (l ^ k))ᵀ * J (Fin g) ℤ * v (l ^ k))) atTop (𝓝 (Vᵀ * J (Fin g) ℚ_[l] * V)) := by
    simp only [map_mul, core_arithmetic_eq_lem_20772]
    exact (((continuous_id.matrix_transpose.tendsto V).comp h.mvpoly_poly_eq_lem).mul_const _).mul h.mvpoly_poly_eq_lem
  have t2 := (core_arithmetic_eq_lem_5414 t c).const_mul (-J (Fin g) ℚ_[l])
  have e : ∀ k, -J (Fin g) ℚ_[l] * norm_abs_le_lem_50 l (κ k • J (Fin g) ℤ) = κ k • 1 := fun k => by
    rw [map_zsmul, core_arithmetic_eq_lem_20772, mul_smul_comm, neg_mul, J_squared, neg_neg]
  simp only [e] at t2
  rw [show matrix_linear_le_lem_12 V * V = -J (Fin g) ℚ_[l] * (Vᵀ * J (Fin g) ℚ_[l] * V) by simp only [matrix_linear_le_lem_12, mul_assoc]]
  exact tendsto_nhds_unique (t2.mul_const X) ((t2.const_mul X).congr fun k => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
theorem matrix_linear_le_lem_378 (h : MatrixLinearNs2280 u w) (c : CombinatoricsGraphNs26 u U U') : ∀ x ∈ ArtinGaloisLocNs U ℚ_[l], w *ᵥ x ∈ ArtinGaloisLocNs U' ℚ_[l] := by
  refine submodule_le_lem_84 (P := (ArtinGaloisLocNs U' ℚ_[l]).comap w.mulVecLin) one_pos fun a m => ?_
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun k => c (1 * l ^ k) (mul_pos one_pos (pp k)) a m
  rw [one_smul]
  exact (Submodule.closed_of_finiteDimensional (ArtinGaloisLocNs U' ℚ_[l])).mem_of_tendsto (tendsto_eq_of_matrix_lem_4 (h 1 one_pos) polynomial_rings_eq_lem_4406)
    (Eventually.of_forall fun k => Submodule.subset_span ⟨_, mvpoly_poly_eq_lem_1986 k, funext fun i => Rat.cast_intCast _⟩)
theorem artin_galois_eq_lem_3960 {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {A : AbelianHeightsNs14 g ℤ} {d : ℕ} {a : IsPolynomialRingsEqPred490 D.n ℤ} (h : combinatoricsGraphDef_32 A = (d : ℚ) • ρ (submoduleDef_248 a)) :
    norm_abs_le_lem_50 l A = (d : ℚ_[l]) • coreArithmeticDef_1672 ρ _ fun i => (a i : ℚ_[l]) := by
  rw [← matrix_tendsto_dvd_lem, show matrixMatrixDef_208 A = _ from h, matrix_iff_lem_102, Rat.cast_natCast,
    show (fun i => (a i : ℚ_[l])) = fun i => (submoduleDef_248 a i : ℚ_[l]) from funext fun i => (Rat.cast_intCast _).symm, matrix_eq_lem_1150]
  rfl
theorem valDef_38 (hw : MatrixLinearNs2280 u w) (hV : MatrixLinearNs2280 v V) {ρ ρ' : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} (c : CombinatoricsGraphNs26 u U U') {d : ℕ} (p : 0 < d)
    (H : ∀ N : ℕ, 0 < N → ∀ a b (A B : AbelianHeightsNs14 g ℤ), submoduleDef_248 a ∈ U → submoduleDef_248 b ∈ U' → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) →
      combinatoricsGraphDef_32 A = (d : ℚ) • ρ (submoduleDef_248 a) → combinatoricsGraphDef_32 B = (d : ℚ) • ρ' (submoduleDef_248 b) → MatrixLinearNs2372.TensorLiouvilleNs68 N (v N * A) (B * v N)) :
    ∀ x ∈ ArtinGaloisLocNs U ℚ_[l], V * coreArithmeticDef_1672 ρ _ x = coreArithmeticDef_1672 ρ' _ (w *ᵥ x) * V := by
  obtain ⟨e, q, R⟩ := matrix_linear_exists_lem_1088 ρ
  obtain ⟨e', q', R'⟩ := matrix_linear_exists_lem_1088 ρ'
  refine submodule_le_lem_84 (P := LinearMap.eqLocus (LinearMap.mulLeft _ V ∘ₗ coreArithmeticDef_1672 ρ _) (LinearMap.mulRight _ V ∘ₗ coreArithmeticDef_1672 ρ' _ ∘ₗ w.mulVecLin))
    (mul_pos q q') fun a m => ?_
  change V * coreArithmeticDef_1672 ρ _ _ = coreArithmeticDef_1672 ρ' _ (w *ᵥ _) * V
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun k => c (d * l ^ k) (mul_pos p (pp k)) a m
  obtain ⟨A, hA⟩ := R (e * e') d a (Dvd.intro _ rfl)
  choose B hB using fun k => R' (e * e') d (b k) (Dvd.intro_left _ rfl)
  have polynomial_rings_eq_lem_3516 : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (u (d * l ^ k) *ᵥ (e * e') • a - (e * e') • b k) i := fun k i => by
    rw [mulVec_smul, ← smul_sub, Pi.smul_apply, nsmul_eq_mul]; exact (polynomial_rings_eq_lem_4406 k i).mul_left _
  have t := ((((coreArithmeticDef_1672 ρ' ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (tendsto_eq_of_matrix_lem_4 (hw d p) polynomial_rings_eq_lem_3516)).const_smul (d : ℚ_[l])).mul hV.mvpoly_poly_eq_lem
  have := artin_galois_eventually_lem_6 (A := fun k => v (l ^ k) * A) (B := fun k => B k * v (l ^ k))
    (by simp only [map_mul]; exact hV.mvpoly_poly_eq_lem.mul_const _) (t.congr fun k => by rw [map_mul, artin_galois_eq_lem_3960 (hB k)]; rfl) fun k =>
      H _ (pp k) _ _ _ _ (by rw [submodule_eq_lem_434]; exact U.smul_mem _ m) (by rw [submodule_eq_lem_434]; exact U'.smul_mem _ (mvpoly_poly_eq_lem_1986 k)) (polynomial_rings_eq_lem_3516 k) hA (hB k)
  rw [artin_galois_eq_lem_3960 hA, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 p.ne') this
end

theorem val_lt_lem_128 (a1 : MatrixLinearNs2372.IsArtinGaloisExistsPred268) (a3 : MatrixLinearNs2372.IsArtinGaloisExistsPred34) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (polynomial_rings_eq_lem_3886 : IsZetaLseriesExistsPred) (mkPlacedTensor : MatrixLinearNs806.IsMatrixLinearEqPred1416) (separable_eq_lem_16 : IsMatrixLinearEqPred1190) (S : WittSubspaceNs1120) : IsPolyIdealAbsExistsPred S := fun D g => by
  obtain ⟨ζ, core_arithmetic_eq_of_matrix_lem_184, mk⟩ := matrix_linear_exists_lem_880 a1 g
  obtain ⟨_, separable_eq_lem_16⟩ := separable_eq_lem_16 D g
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (matrix_linear_lt_lem_352 D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, matrix_linear_eq_lem_12938⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, matrix_deriv_coeff_eq_lem, d, p, H⟩ := polynomial_rings_eq_lem_3886 S D g U ρ σ y y u τ τ' v un.re mu mv matrix_linear_eq_lem_12938
  obtain ⟨u', mu', val_eq_of_prime_lem_22⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', h_step_hyp_63414, core_arithmetic_iff_lem_206⟩, en⟩ := a3 g σ τ τ' v mv
  choose V PolynomialRingsNs1990 MatrixLinearNs1474 _ using fun (l : ℕ) (_ : Fact l.Prime) => matrix_mem_lem_196 l mv.core_arithmetic_ne_zero_lem_468 h_step_hyp_63414.core_arithmetic_ne_zero_lem_468 core_arithmetic_iff_lem_206
  choose w abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 using fun (l : ℕ) (_ : Fact l.Prime) =>
    matrix_mem_lem_196 l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 val_eq_of_prime_lem_22
  have c1 := mkPlacedTensor _ _ _ _ _ _ mu un.re.1
  have c2 := mkPlacedTensor _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => submodule_mem_lem_396 (K := ℚ_[2]) (by
    have := matrix_linear_le_lem_378 (complexAnalyticDef_38 2 f) matrix_deriv_coeff_eq_lem _ (matrix_linear_le_lem_378 (complexAnalyticDef_128 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := linear_recurrence_le_lem (V 2 f)
  have k : ∀ b ∈ MatrixLinearNs1248 U ρ i, (∀ l h, (V l h).1 * matrix_linear_prop_lem_860 _ b = matrix_linear_prop_lem_860 _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      matrix_linear_prop_lem_860 ℝ (γ.1 * b * γ⁻¹.1) * artinGaloisDef_132 τ' = artinGaloisDef_132 τ' * matrix_linear_prop_lem_860 ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := en b ((separable_eq_lem_16 y U ρ τ i un).artinGaloisDef_92 b m).1.symm
    rw [hγ b b' (abs_exists_lem_148 (MatrixLinearNs1474 2 f) linear_recurrence_eq_lem_486)]
    exact ⟨fun l h => abs_exists_lem_148 (MatrixLinearNs1474 l h) linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨PolynomialRingsNs1990 l h, abelianHeightsDef_260 l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨matrix_linear_le_lem_378 (complexAnalyticDef_38 l h) c1 x m, matrix_linear_le_lem_378 (complexAnalyticDef_128 l h) c2 x m⟩, valDef_38 (complexAnalyticDef_38 l h) (MatrixLinearNs1474 l h) matrix_deriv_coeff_eq_lem p H x m⟩⟩, v, mv⟩
  have e : matrix_linear_le_lem_12 (V 2 f)⁻¹.1 * matrix_linear_le_lem_12 (V 2 f).1 = 1 := by rw [← zmod_eq_lem_358, Units.mul_inv, polynomial_rings_lt_lem_178]
  rw [matrix_mem_lem_208, matrix_mem_lem_208, ← one_mul ((V 2 f).1 * _), ← one_mul (matrix_linear_le_lem_12 _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (matrix_linear_le_lem_12 (V 2 f).1),
    cen mv (MatrixLinearNs1474 2 f), ← mul_assoc (matrix_linear_le_lem_12 (V 2 f).1), matrix_linear_eq_lem_2252 ((k b m).1 2 f) rfl rfl, mul_assoc]

end PureShimura.MatrixLinearNs1270.ArtinGaloisNs1112
