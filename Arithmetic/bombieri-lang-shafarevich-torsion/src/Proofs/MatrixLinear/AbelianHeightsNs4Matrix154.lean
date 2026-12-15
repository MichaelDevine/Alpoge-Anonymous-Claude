import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

namespace CoreArithmeticNs48

section h_step_hyp_4446

variable {g : ℕ}

noncomputable def matrixDef_154 (Ω : Matrix (Fin g) (Fin g) ℂ) : V (Fin g) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := convex_measure_exists_lem_240 Ω
  map_add' a b := by
    ext i
    simp only [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, Pi.add_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_inj_eq_lem_48 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : matrixDef_154 Ω a = convex_measure_exists_lem_240 Ω a := rfl

theorem inj_eq_zero_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) : Function.Injective (matrixDef_154 Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : a.1 = 0 := by
    have hm : (Ω.map Complex.im) *ᵥ a.1 = 0 := by
      ext i
      have := congrArg Complex.im (congrFun ha i)
      simpa [matrix_inj_eq_lem_48, convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using this
    by_contra coeff_ne_zero_of_val_lem
    have := h.2.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
    rw [hm, dotProduct_zero] at this
    exact lt_irrefl _ this
  have h2 : a.2 = 0 := by
    ext i
    have := congrFun ha i
    simp only [matrix_inj_eq_lem_48, convex_measure_exists_lem_240, artinGaloisDef_132, h1, Pi.add_apply, Pi.zero_apply] at this
    simpa [mulVec, dotProduct, artinGaloisDef_132] using this
  exact Prod.ext h1 h2

theorem finrank_matrix_eq_lem : Module.finrank ℝ (V (Fin g)) = Module.finrank ℝ (Fin g → ℂ) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

noncomputable def finrankMatrixBijDef {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) : V (Fin g) ≃ₗ[ℝ] (Fin g → ℂ) :=
  LinearEquiv.ofBijective (matrixDef_154 Ω) ⟨inj_eq_zero_of_matrix_lem h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_matrix_eq_lem).1 (inj_eq_zero_of_matrix_lem h)⟩

noncomputable def coreArithmeticDef_2112 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) : V (Fin g) →ₗ[ℝ] V (Fin g) :=
  (finrankMatrixBijDef h).symm.toLinearMap ∘ₗ (Complex.I • LinearMap.id) ∘ₗ (finrankMatrixBijDef h).toLinearMap

theorem matrix_linear_eq_of_matrix_lem_394 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (v : V (Fin g)) :
    convex_measure_exists_lem_240 Ω (coreArithmeticDef_2112 h v) = Complex.I • convex_measure_exists_lem_240 Ω v := by
  have := (finrankMatrixBijDef h).apply_symm_apply (Complex.I • convex_measure_exists_lem_240 Ω v)
  exact this

theorem matrix_linear_eq_of_matrix_lem_140 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) {v w : V (Fin g)} (hw : convex_measure_exists_lem_240 Ω w = Complex.I • convex_measure_exists_lem_240 Ω v) :
    w = coreArithmeticDef_2112 h v :=
  inj_eq_zero_of_matrix_lem h (by rw [matrix_inj_eq_lem_48, matrix_inj_eq_lem_48, hw, matrix_linear_eq_of_matrix_lem_394])

theorem submodule_sum_eq_lem_10 : Submodule.span ℝ (Set.range (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin g) → V (Fin g))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : x = ∑ i, x.1 i • linear_recurrence_eq_of_computable_lem ((Pi.single i 1, 0) : PolynomialRingsStruct384 (Fin g)) +
      ∑ i, x.2 i • linear_recurrence_eq_of_computable_lem ((0, Pi.single i 1) : PolynomialRingsStruct384 (Fin g)) := by
    ext j <;> simp only [linear_recurrence_eq_of_computable_lem, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp [Pi.single_apply] <;>
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)] <;> simp
  rw [hx]
  exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end h_step_hyp_4446

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {Y : PolynomialRingsNs1366 g' k' Γ}

theorem matrix_linear_eq_lem_9542 (ψ : Hom Y X) (w : V (Fin g')) : ψ.real (coreArithmeticDef_2112 Y.absDef_314 w) = coreArithmeticDef_2112 X.absDef_314 (ψ.real w) := by
  obtain ⟨N, hN⟩ := ψ.linear
  refine matrix_linear_eq_of_matrix_lem_140 X.absDef_314 ?_
  rw [hN, matrix_linear_eq_of_matrix_lem_394, hN, mulVec_smul]

def submoduleDef_120 (φ : Hom Y X) : Submodule ℚ (PolynomialRingsStruct384 (Fin g)) := ⨆ ρ : Hom X X, LinearMap.range (ρ.comp φ).nat_deg_ne_zero_of_coeff_lem

theorem submodule_mem_lem_196 (φ : Hom Y X) (ρ : Hom X X) (w : V (Fin g')) :
    ρ.real (φ.real w) ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' (submoduleDef_120 φ : Set (PolynomialRingsStruct384 (Fin g)))) := by
  have key : Submodule.span ℝ (Set.range (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin g') → V (Fin g'))) ≤
      (Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' (submoduleDef_120 φ : Set (PolynomialRingsStruct384 (Fin g))))).comap (ρ.real ∘ₗ φ.real) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨(ρ.comp φ).nat_deg_ne_zero_of_coeff_lem c, Submodule.mem_iSup_of_mem ρ ⟨c, rfl⟩, ?_⟩
    show linear_recurrence_eq_of_computable_lem (ρ.nat_deg_ne_zero_of_coeff_lem (φ.nat_deg_ne_zero_of_coeff_lem c)) = ρ.real (φ.real (linear_recurrence_eq_of_computable_lem c))
    rw [φ.prop_fld_2090, ρ.prop_fld_2090]
  exact key (submodule_sum_eq_lem_10 ▸ Submodule.mem_top)

theorem matrix_linear_eq_zero_lem_906 (a b : PolynomialRingsStruct384 (Fin g)) : linear_recurrence_eq_of_computable_lem (a + b) = linear_recurrence_eq_of_computable_lem a + linear_recurrence_eq_of_computable_lem b := map_add matrixLinearDef_536 a b

theorem matrix_linear_eq_zero_lem_852 : linear_recurrence_eq_of_computable_lem (0 : PolynomialRingsStruct384 (Fin g)) = 0 := map_zero matrixLinearDef_536

theorem submodule_le_lem (φ : Hom Y X) : IsSubmoduleSubmoduleMatrixMemPred X.Ω (submoduleDef_120 φ) := by
  intro v core_arithmetic_eq_lem_15176 w hw
  rw [matrix_linear_eq_of_matrix_lem_140 X.absDef_314 hw]
  have key : Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' (submoduleDef_120 φ : Set (PolynomialRingsStruct384 (Fin g)))) ≤
      (Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' (submoduleDef_120 φ : Set (PolynomialRingsStruct384 (Fin g))))).comap (coreArithmeticDef_2112 X.absDef_314) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.iSup_induction _ (motive := fun u : PolynomialRingsStruct384 (Fin g) =>
      coreArithmeticDef_2112 X.absDef_314 (linear_recurrence_eq_of_computable_lem u) ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' (submoduleDef_120 φ : Set (PolynomialRingsStruct384 (Fin g))))) hu ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      show coreArithmeticDef_2112 X.absDef_314 (linear_recurrence_eq_of_computable_lem (ρ.nat_deg_ne_zero_of_coeff_lem (φ.nat_deg_ne_zero_of_coeff_lem c))) ∈ _
      rw [← ρ.prop_fld_2090, ← φ.prop_fld_2090, ← matrix_linear_eq_lem_9542 ρ, ← matrix_linear_eq_lem_9542 φ]
      exact submodule_mem_lem_196 φ ρ _
    · rw [matrix_linear_eq_zero_lem_852, map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [matrix_linear_eq_zero_lem_906, map_add]
      exact add_mem hx hy
  exact key core_arithmetic_eq_lem_15176

theorem matrix_linear_eq_zero_lem_544 : IsSubmoduleSubmoduleMatrixMemPred X.Ω ⊥ := by
  intro v core_arithmetic_eq_lem_15176 w hw
  have abs_sum_le_lem_246 : v = 0 := by
    simpa [matrix_linear_eq_zero_lem_852] using core_arithmetic_eq_lem_15176
  rw [matrix_linear_eq_of_matrix_lem_140 X.absDef_314 hw, abs_sum_le_lem_246, map_zero]
  exact zero_mem _

theorem matrix_linear_prop_lem_684 (cut : MatrixLinearNs2020) (X : PolynomialRingsNs1366 g k Γ) (a : V (Fin g)) (ν : ℕ) (g₀ : g ≠ 0)
    (h_step_hyp_23374 : ν ≠ 0) (hs : SchemesCurvesNs322 X (.range fun ρ : Hom X X => ρ.real a)) : ν • a ∉ X.matrixMatrixDef_12 := by
  intro ha
  have ne : (⊥ : Submodule ℚ (PolynomialRingsStruct384 (Fin g))) ≠ ⊤ := by
    intro h
    have h1 : ((Pi.single ⟨0, Nat.pos_of_ne_zero g₀⟩ 1, 0) : PolynomialRingsStruct384 (Fin g)) ∈ (⊥ : Submodule ℚ (PolynomialRingsStruct384 (Fin g))) :=
      h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 := congrArg (fun x : PolynomialRingsStruct384 (Fin g) => x.1 ⟨0, Nat.pos_of_ne_zero g₀⟩) h1
    simp at h2
  obtain ⟨r, r₀, coreArithmeticDef_1504, F, F₀, hF, hz⟩ := cut g k Γ X ⊥ ν ne h_step_hyp_23374 matrix_linear_eq_zero_lem_544
  refine F₀ (hs r r₀ coreArithmeticDef_1504 F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ 0 (zero_mem _) ?_
  rw [sub_zero, ← map_nsmul]
  exact ρ.core_arithmetic_mem_lem_1064 ha

theorem matrix_linear_eq_lem_9854 (cut : MatrixLinearNs2020) (X : PolynomialRingsNs1366 g k Γ) (a : V (Fin g)) (ν : ℕ) (h_step_hyp_23374 : ν ≠ 0)
    (hs : SchemesCurvesNs322 X (.range fun ρ : Hom X X => ρ.real a)) (φ : Hom Y X) (b : V (Fin g'))
    (hb : ν • a - φ.real b ∈ X.matrixMatrixDef_12) : submoduleDef_120 φ = ⊤ := by
  by_contra ne
  obtain ⟨r, r₀, coreArithmeticDef_1504, F, F₀, hF, hz⟩ := cut g k Γ X (submoduleDef_120 φ) ν ne h_step_hyp_23374 (submodule_le_lem φ)
  refine F₀ (hs r r₀ coreArithmeticDef_1504 F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ _ (submodule_mem_lem_196 φ ρ b) ?_
  rw [← map_nsmul, ← map_sub]
  exact ρ.core_arithmetic_mem_lem_1064 hb

def IsMatrixLinearExistsPred140 (X : PolynomialRingsNs1366 g k Γ) (σ : Γ) (p : ℕ) (x : PolynomialRingsStruct384 (Fin g)) : Prop :=
  ∃ s : ℕ, p ^ s • (X.action σ (x : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) - (x : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)) = 0

theorem matrix_linear_prop_lem_376 {σ : Γ} {p : ℕ} {x y : PolynomialRingsStruct384 (Fin g)} (hx : IsMatrixLinearExistsPred140 X σ p x) (hy : IsMatrixLinearExistsPred140 X σ p y) :
    IsMatrixLinearExistsPred140 X σ p (x + y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s + t, ?_⟩
  have e₁ : ∀ z : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ s • p ^ t • z := fun z => by rw [pow_add, mul_smul]
  have e₂ : ∀ z : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ t • p ^ s • z := fun z => by
    rw [pow_add, mul_comm, mul_smul]
  rw [QuotientAddGroup.mk_add, map_add, add_sub_add_comm, smul_add, e₂, hs, e₁, ht, smul_zero, smul_zero, add_zero]

theorem matrix_linear_prop_of_prime_lem_20 {σ : Γ} {p : ℕ} (hp : p.Prime) (hY : Y.IsAbelianHeightsEqZeroPred12 σ p) (ψ : Hom Y X) (c : PolynomialRingsStruct384 (Fin g')) :
    IsMatrixLinearExistsPred140 X σ p (ψ.nat_deg_ne_zero_of_coeff_lem c) := by
  obtain ⟨m₁, h_step_hyp_9226, hm₁⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 c
  have hm : (k' * m₁) • c ∈ Y.lattice := by
    rw [mul_smul]
    exact Y.exponent _ hm₁
  obtain ⟨s, m', hm', h_step_hyp_53228⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero Y.ne_zero h_step_hyp_9226) p hp.one_lt.ne'
  have core_arithmetic_eq_of_prime_lem_4 : Nat.Coprime (p ^ s) m' := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hm')
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 core_arithmetic_eq_of_prime_lem_4
  have h_mem_hyp_2948 : ((k' * m₁ : ℕ) : ℤ) • c ∈ Y.lattice := by rw [natCast_zsmul]; exact hm
  have hc : c = (u * (p ^ s : ℕ) : ℤ) • c + (v * m' : ℤ) • c := by rw [← add_smul, huv, one_smul]
  have h1 : ((m' • ((u * (p ^ s : ℕ) : ℤ) • c) : PolynomialRingsStruct384 (Fin g')) : PolynomialRingsStruct384 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : ((m' : ℤ) * (u * (p ^ s : ℕ))) = u * ((k' * m₁ : ℕ) : ℤ) := by rw [h_step_hyp_53228]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem h_mem_hyp_2948 u
  have matrix_linear_eq_lem_5578 := ψ.action σ _ _ (hY m' _ hm' (by rw [← QuotientAddGroup.mk_nsmul]; exact h1))
  have h2 : (((p ^ s) • ((v * m' : ℤ) • c) : PolynomialRingsStruct384 (Fin g')) : PolynomialRingsStruct384 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : (((p ^ s : ℕ) : ℤ) * (v * m')) = v * ((k' * m₁ : ℕ) : ℤ) := by rw [h_step_hyp_53228]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem h_mem_hyp_2948 v
  obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (Y.action σ ((v * m' : ℤ) • c : PolynomialRingsStruct384 (Fin g')))
  have complex_analytic_exists_of_submodule_lem_2 := ψ.action σ _ _ hc'.symm
  have h3 : ((p ^ s • (c' - (v * m' : ℤ) • c) : PolynomialRingsStruct384 (Fin g')) : PolynomialRingsStruct384 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, hc', ← map_nsmul,
      ← QuotientAddGroup.mk_nsmul, h2, map_zero, zero_sub, neg_eq_zero]
  refine ⟨s, ?_⟩
  have h4 := (QuotientAddGroup.eq_zero_iff _).2 (ψ.lattice _ ((QuotientAddGroup.eq_zero_iff _).1 h3))
  rw [map_nsmul, map_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub] at h4
  conv_lhs => rw [hc, map_add, QuotientAddGroup.mk_add, map_add, matrix_linear_eq_lem_5578, complex_analytic_exists_of_submodule_lem_2]
  rw [add_sub_add_left_eq_sub]
  exact h4

theorem matrix_linear_prop_of_prime_lem_8 {φ : Hom Y X} (htop : submoduleDef_120 φ = ⊤) {σ : Γ} {p : ℕ} (hp : p.Prime)
    (hY : Y.IsAbelianHeightsEqZeroPred12 σ p) : X.IsAbelianHeightsEqZeroPred12 σ p := by
  intro n y hn hy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx : x ∈ submoduleDef_120 φ := htop ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ : IsMatrixLinearExistsPred140 X σ p x := by
    refine Submodule.iSup_induction _ (motive := IsMatrixLinearExistsPred140 X σ p) hx ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      exact matrix_linear_prop_of_prime_lem_20 hp hY (ρ.comp φ) c
    · exact ⟨0, by simp⟩
    · intro x y hx hy
      exact matrix_linear_prop_lem_376 hx hy
  have hn' : n • (X.action σ (x : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) - (x : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)) = 0 := by
    rw [smul_sub, ← map_nsmul, hy, map_zero, sub_zero]
  have core_arithmetic_eq_of_prime_lem_4 : Nat.Coprime (p ^ s) n := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)
  have h1 : addOrderOf (X.action σ (x : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) - (x : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)) ∣ 1 :=
    core_arithmetic_eq_of_prime_lem_4.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hs) (addOrderOf_dvd_of_nsmul_eq_zero hn')
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  rw [one_smul] at h2
  exact sub_eq_zero.1 h2

end CoreArithmeticNs48

theorem MatrixLinearNs2798 : MatrixLinearNs2020 → CoreArithmeticNs48 := by
  intro cut g k Γ X a ν g₀ h_step_hyp_23374 hs
  refine ⟨CoreArithmeticNs48.matrix_linear_prop_lem_684 cut X a ν g₀ h_step_hyp_23374 hs, fun g' k' Y φ b hb S hY => ?_⟩
  intro e p _ ι σ γ hp hσ hγ
  exact CoreArithmeticNs48.matrix_linear_prop_of_prime_lem_8 (CoreArithmeticNs48.matrix_linear_eq_lem_9854 cut X a ν h_step_hyp_23374 hs φ b hb) Fact.out (hY e p ι σ γ hp hσ hγ)

end CoreArithmeticNs2522.AbelianHeightsNs4
