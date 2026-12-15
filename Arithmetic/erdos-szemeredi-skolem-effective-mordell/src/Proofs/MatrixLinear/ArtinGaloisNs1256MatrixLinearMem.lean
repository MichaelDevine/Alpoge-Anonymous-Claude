module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Matrix
open scoped Nat

theorem matrix_linear_mem_of_submodule_lem_216 {E : Type} [Fintype E] (S : Submodule ℤ (E → ℤ))
    (hS : ∀ (n : ℕ) (c : E → ℤ), n ≠ 0 → (n : ℤ) • c ∈ S → c ∈ S) :
    ∃ ρ : (E → ℤ) →ₗ[ℤ] (E → ℤ), (∀ c, ρ c ∈ S) ∧ ∀ c ∈ S, ρ c = c := by
  have : Module.IsTorsionFree ℤ ((E → ℤ) ⧸ S) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hq
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective S q
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    refine hS r.natAbs c (Int.natAbs_ne_zero.mpr hr) ?_
    rcases Int.natAbs_eq r with h | h
    · rwa [← h]
    · rw [h, neg_smul] at hq
      simpa using S.neg_mem hq
  obtain ⟨h, hh⟩ := Module.projective_lifting_property S.mkQ LinearMap.id S.mkQ_surjective
  refine ⟨LinearMap.id - h ∘ₗ S.mkQ, fun c => ?_, fun c hc => ?_⟩
  · have e := LinearMap.congr_fun hh (S.mkQ c)
    rw [← Submodule.Quotient.mk_eq_zero]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at e
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply,
      Submodule.Quotient.mk_sub]
    rw [← Submodule.mkQ_apply S (h _), e, Submodule.mkQ_apply, sub_self]
  · have : S.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero S).2 hc
    simp [this]

def mvpolyPolySubmoduleDef_30 (D : ℕ) {σ μ ι : Type} [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) :
    Submodule ℤ (μ → MvPolynomial σ ℤ) where
  carrier := {w | ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = D ^ a • w}
  add_mem' := by
    rintro w₁ w₂ ⟨a₁, x₁, h₁⟩ ⟨a₂, x₂, h₂⟩
    refine ⟨a₁ + a₂, D ^ a₂ • x₁ + D ^ a₁ • x₂, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h₁, h₂, smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm a₂ a₁]
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c w ⟨a, x, h⟩
    exact ⟨a, c • x, by rw [Matrix.mulVec_smul, h, smul_comm]⟩

private def mvpolyPolyDef_886 {σ μ : Type} (U : Finset (σ →₀ ℕ)) : (μ × U → ℤ) →ₗ[ℤ] (μ → MvPolynomial σ ℤ) where
  toFun c m := ∑ β : U, monomial (β : σ →₀ ℕ) (c (m, β))
  map_add' c d := by
    funext m
    simp [Finset.sum_add_distrib]
  map_smul' n c := by
    funext m
    simp [Finset.smul_sum, smul_monomial]

private theorem coeff_eq_of_mvpoly_poly_lem_348 {σ μ : Type} (U : Finset (σ →₀ ℕ)) (y : μ → MvPolynomial σ ℤ)
    (hy : ∀ m, (y m).support ⊆ U) : mvpolyPolyDef_886 U (fun e => (y e.1).coeff e.2) = y := by
  funext m
  change ∑ β : U, monomial (β : σ →₀ ℕ) ((y m).coeff β) = y m
  rw [Finset.sum_coe_sort U (fun β => monomial β ((y m).coeff β))]
  conv_rhs => rw [(y m).as_sum]
  symm
  refine Finset.sum_subset (hy m) fun β _ hβ => ?_
  rw [notMem_support_iff.mp hβ, map_zero]

theorem matrix_linear_eq_of_mvpoly_poly_lem_408 {Λ : Type} [CommRing Λ] {σ μ ι : Type} [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ))
    (v : ι → MvPolynomial σ ℤ) : A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ (mvpolyPolyIdealDef_42 Λ ∘ v) = mvpolyPolyIdealDef_42 Λ ∘ (A *ᵥ v) := by
  funext m
  exact (RingHom.map_mulVec _ _ _ _).symm

theorem sum_eq_of_mvpoly_poly_lem_98 {Λ : Type} [CommRing Λ] {σ ι E : Type} [Fintype E] (d : ℕ)
    (p : ι → MvPolynomial σ ℤ) (c : E → ℤ) (V : E → ι → MvPolynomial σ ℤ) :
    mvpolyPolyIdealDef_42 Λ ∘ (d • p - ∑ e, c e • V e) = (d : Λ) • (mvpolyPolyIdealDef_42 Λ ∘ p) - ∑ e, (c e : Λ) • (mvpolyPolyIdealDef_42 Λ ∘ V e) := by
  funext i
  simp [Finset.sum_apply, map_sum, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]

theorem matrix_linear_prop_of_mvpoly_poly_lem_418 {Λ : Type} [CommRing Λ] {σ μ ι κ : Type} [Fintype μ] [Fintype ι] [Fintype κ]
    (D : ℕ) (hD0 : D ≠ 0) (hD : IsUnit (D : Λ))
    (A : Matrix μ ι (MvPolynomial σ ℤ)) (B : Matrix ι κ (MvPolynomial σ ℤ))
    (det_exists_lem_30 : ∀ v, A *ᵥ v = 0 → ∃ (a : ℕ) (z : κ → MvPolynomial σ ℤ), B *ᵥ z = D ^ a • v)
    (h_exists_hyp_262 : ∀ (n : ℕ) (w : μ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, A *ᵥ x = n • w) →
      ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = D ^ a • w)
    (x : ι → MvPolynomial σ Λ) (hx : A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ x = 0) :
    ∃ z, B.map (mvpolyPolyIdealDef_42 Λ) *ᵥ z = x := by
  classical
  have hK : ∀ v, A *ᵥ v = 0 → ∃ z, B.map (mvpolyPolyIdealDef_42 Λ) *ᵥ z = mvpolyPolyIdealDef_42 Λ ∘ v := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a, z, hz⟩ := det_exists_lem_30 v core_arithmetic_eq_lem_15176
    obtain ⟨u, hu⟩ := hD.pow a
    refine ⟨(↑u⁻¹ : Λ) • (mvpolyPolyIdealDef_42 Λ ∘ z), ?_⟩
    rw [Matrix.mulVec_smul, matrix_linear_eq_of_mvpoly_poly_lem_408, hz]
    funext i
    simp only [Pi.smul_apply, Function.comp_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, ← hu,
      smul_smul, Units.inv_mul, one_smul]
  set T : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i => (x i).support with hT
  let lam : ι × T → Λ := fun k => (x k.1).coeff k.2
  let artinGaloisDef_1474 : ι × T → ι → MvPolynomial σ ℤ := fun k => Pi.single k.1 (monomial (k.2 : σ →₀ ℕ) 1)
  have h_step_hyp_712 : x = ∑ k, lam k • (mvpolyPolyIdealDef_42 Λ ∘ artinGaloisDef_1474 k) := by
    funext i
    have hsub : (x i).support ⊆ T := Finset.subset_biUnion_of_mem (fun i => (x i).support) (Finset.mem_univ i)
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Pi.smul_apply, Function.comp_apply, artinGaloisDef_1474, lam, Pi.single_apply, apply_ite (mvpolyPolyIdealDef_42 Λ), map_zero,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mvpolyPolyIdealDef_42, map_monomial, map_one,
      smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_coe_sort T (fun β => monomial β ((x i).coeff β))]
    conv_lhs => rw [(x i).as_sum]
    exact Finset.sum_subset hsub fun β _ hβ => by rw [notMem_support_iff.mp hβ, map_zero]
  let y : ι × T → μ → MvPolynomial σ ℤ := fun k => A *ᵥ artinGaloisDef_1474 k
  set U : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun p : (ι × T) × μ => (y p.1 p.2).support with hU
  let ideal_norm_ideal_iff_lem : ι × T → μ × U → ℤ := fun k e => (y k e.1).coeff e.2
  have h_step_hyp_60178 : ∀ k, mvpolyPolyDef_886 U (ideal_norm_ideal_iff_lem k) = y k := fun k =>
    coeff_eq_of_mvpoly_poly_lem_348 U (y k) fun m => Finset.subset_biUnion_of_mem (fun p : (ι × T) × μ => (y p.1 p.2).support)
      (Finset.mem_univ (k, m))
  have hAx : ∑ k, lam k • (mvpolyPolyIdealDef_42 Λ ∘ y k) = 0 := by
    rw [← hx, h_step_hyp_712, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, matrix_linear_eq_of_mvpoly_poly_lem_408]
  have hrel : ∀ e : μ × U, ∑ k, lam k * ((ideal_norm_ideal_iff_lem k e : ℤ) : Λ) = 0 := by
    intro e
    have := congrArg (fun w => (w e.1).coeff e.2) hAx
    simpa [Finset.sum_apply, coeff_sum, ideal_norm_ideal_iff_lem, mvpolyPolyIdealDef_42, coeff_map] using this
  let S := (mvpolyPolySubmoduleDef_30 D A).comap (mvpolyPolyDef_886 U)
  have h_exists_hyp_278 : ∀ (n : ℕ) (c : μ × U → ℤ), n ≠ 0 → (n : ℤ) • c ∈ S → c ∈ S := by
    intro n c hn hc
    obtain ⟨a, v, core_arithmetic_eq_lem_15176⟩ := hc
    rw [map_smul, natCast_zsmul, smul_smul] at core_arithmetic_eq_lem_15176
    exact h_exists_hyp_262 _ _ (mul_ne_zero (pow_ne_zero _ hD0) hn) ⟨v, core_arithmetic_eq_lem_15176⟩
  obtain ⟨ρ, h_mem_hyp_3278, h_step_hyp_4938⟩ := matrix_linear_mem_of_submodule_lem_216 S h_exists_hyp_278
  let u : μ × U → μ → MvPolynomial σ ℤ := fun e => mvpolyPolyDef_886 U (ρ fun j => if e = j then 1 else 0)
  have h_step_hyp_306 : ∀ k, A *ᵥ artinGaloisDef_1474 k = ∑ e, ideal_norm_ideal_iff_lem k e • u e := by
    intro k
    have hmem : ideal_norm_ideal_iff_lem k ∈ S := ⟨0, artinGaloisDef_1474 k, by rw [pow_zero, one_smul]; exact (h_step_hyp_60178 k).symm⟩
    have hsum : mvpolyPolyDef_886 U (ρ (ideal_norm_ideal_iff_lem k)) = ∑ e, ideal_norm_ideal_iff_lem k e • u e := by
      conv_lhs => rw [pi_eq_sum_univ (ideal_norm_ideal_iff_lem k)]
      rw [map_sum, map_sum]
      simp only [map_smul, u]
    change y k = _
    rw [← hsum, h_step_hyp_4938 _ hmem, h_step_hyp_60178 k]
  choose a v core_arithmetic_eq_lem_15176 using fun e => h_mem_hyp_3278 fun j => if e = j then (1 : ℤ) else 0
  set matrix_linear_eq_lem_2192 := ∑ e, a e
  have hV : ∀ e, A *ᵥ (D ^ (matrix_linear_eq_lem_2192 - a e) • v e) = D ^ matrix_linear_eq_lem_2192 • u e := by
    intro e
    rw [Matrix.mulVec_smul, core_arithmetic_eq_lem_15176 e, smul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))]
  have hw : ∀ k, A *ᵥ (D ^ matrix_linear_eq_lem_2192 • artinGaloisDef_1474 k - ∑ e, ideal_norm_ideal_iff_lem k e • (D ^ (matrix_linear_eq_lem_2192 - a e) • v e)) = 0 := by
    intro k
    have he : ∀ e, A *ᵥ (ideal_norm_ideal_iff_lem k e • (D ^ (matrix_linear_eq_lem_2192 - a e) • v e)) = ideal_norm_ideal_iff_lem k e • (D ^ matrix_linear_eq_lem_2192 • u e) := fun e => by
      rw [Matrix.mulVec_smul, hV]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp_rw [he, h_step_hyp_306 k, Finset.smul_sum]
    simp_rw [smul_comm (D ^ matrix_linear_eq_lem_2192) (ideal_norm_ideal_iff_lem k _)]
    exact sub_self _
  choose z hz using fun k => hK _ (hw k)
  have key : ∑ k, lam k • (mvpolyPolyIdealDef_42 Λ ∘ (D ^ matrix_linear_eq_lem_2192 • artinGaloisDef_1474 k - ∑ e, ideal_norm_ideal_iff_lem k e • (D ^ (matrix_linear_eq_lem_2192 - a e) • v e))) =
      ((D : Λ) ^ matrix_linear_eq_lem_2192) • x := by
    simp_rw [sum_eq_of_mvpoly_poly_lem_98, smul_sub, Finset.smul_sum, smul_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hrel, zero_smul, Finset.sum_const_zero, sub_zero]
    conv_rhs => rw [h_step_hyp_712, Finset.smul_sum]
    simp_rw [smul_smul, Nat.cast_pow, mul_comm]
  obtain ⟨w, hw'⟩ := hD.pow matrix_linear_eq_lem_2192
  refine ⟨(↑w⁻¹ : Λ) • ∑ k, lam k • z k, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hz]
  rw [key, ← hw', smul_smul, Units.inv_mul, one_smul]

theorem ConvexMeasurePermNs.mono {g g' : ℕ} {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι]
    {B : Matrix μ ι (MvPolynomial σ ℤ)} (h : ConvexMeasurePermNs g B) (hg : g ≤ g') : ConvexMeasurePermNs g' B :=
  ⟨h.1.trans hg, fun m i => ⟨(h.2 m i).1.trans hg, (h.2 m i).2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩⟩

theorem mvpoly_poly_eq_lem_2492 {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, mvpolyPolyIdealDef_42 ℚ q = n • p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    refine ⟨r.den, r.den_ne_zero, monomial s r.num, ?_⟩
    rw [mvpolyPolyIdealDef_42, map_monomial, smul_monomial, nsmul_eq_mul, eq_intCast, mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨n, hn, p', hp'⟩ := hp
    obtain ⟨m, hm, q', hq'⟩ := hq
    refine ⟨n * m, mul_ne_zero hn hm, m • p' + n • q', ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hp', hq', smul_add, smul_smul, smul_smul, mul_comm m n]

theorem mvpoly_poly_eq_lem_1946 {σ κ : Type} [Fintype κ] (p : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : κ → MvPolynomial σ ℤ, mvpolyPolyIdealDef_42 ℚ ∘ q = n • p := by
  classical
  choose n hn q hq using fun j => mvpoly_poly_eq_lem_2492 (p j)
  refine ⟨∏ j, n j, Finset.prod_ne_zero_iff.mpr fun j _ => hn j,
    fun j => (∏ j' ∈ Finset.univ.erase j, n j') • q j, ?_⟩
  funext j
  simp only [Function.comp_apply, Pi.smul_apply, map_nsmul, hq, smul_smul]
  rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

theorem matrix_linear_eq_lem_10420 : IsMatrixLinearEqPred688 := by
  intro G G' hL hF hT g σ μ ι _ _ _ A hA
  obtain ⟨m, B, hB, hAB, hBf⟩ := hF g σ μ ι A hA
  have h1 : G g ≤ G' g := hL.le (i := 1) (by simp) (by norm_num)
  have h2 : G (G g) ≤ G' g := hL.le (i := 2) le_rfl (by norm_num)
  refine ⟨m, B, hB.mono h1, hAB, fun Λ _ _ hU x hx => ?_⟩
  refine matrix_linear_prop_of_mvpoly_poly_lem_418 (G' g)! (Nat.factorial_ne_zero _) hU A B ?_ ?_ x hx
  · intro v core_arithmetic_eq_lem_15176
    have hq : A.map (mvpolyPolyIdealDef_42 ℚ) *ᵥ (mvpolyPolyIdealDef_42 ℚ ∘ v) = 0 := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_408, core_arithmetic_eq_lem_15176]
      funext i
      simp
    obtain ⟨matrixMatrixDef_106, h_step_hyp_57614⟩ := hBf ℚ (Field.toIsField ℚ)
      (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) _ hq
    obtain ⟨n, hn, z', hz'⟩ := mvpoly_poly_eq_lem_1946 matrixMatrixDef_106
    have hinj : Function.Injective (mvpolyPolyIdealDef_42 ℚ : MvPolynomial σ ℤ → MvPolynomial σ ℚ) :=
      MvPolynomial.map_injective _ Int.cast_injective
    have h_step_hyp_42790 : B *ᵥ z' = n • v := by
      have h := matrix_linear_eq_of_mvpoly_poly_lem_408 (Λ := ℚ) B z'
      rw [hz', Matrix.mulVec_smul, h_step_hyp_57614] at h
      funext i
      apply hinj
      have := congrFun h i
      simp only [Pi.smul_apply, Function.comp_apply] at this
      rw [← this, Pi.smul_apply, map_nsmul]
    obtain ⟨a, z, hz⟩ := hT (G g) σ ι (Fin m) B hB n v hn ⟨z', h_step_hyp_42790⟩
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h2
    exact ⟨a, c ^ a • z, by rw [Matrix.mulVec_smul, hz, smul_smul, hc, mul_pow, mul_comm]⟩
  · intro n w hn hex
    obtain ⟨a, y, hy⟩ := hT g σ μ ι A hA n w hn hex
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h1
    exact ⟨a, c ^ a • y, by rw [Matrix.mulVec_smul, hy, smul_smul, hc, mul_pow, mul_comm]⟩

end Arithmetic2.ArtinGaloisNs1256
