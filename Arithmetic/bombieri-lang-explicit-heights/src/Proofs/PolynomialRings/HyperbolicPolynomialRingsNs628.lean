import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

open MvPolynomial

namespace Arithmetic2.Hyperbolic

namespace PolynomialRingsNs444

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def PolynomialRingsNs628 (ξ : Fin n → K) (t s : K) : Prop :=
  ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k),
    h ≠ 0 ∧ s * aeval ξ h = mvpolyPolyDef_778 ξ t S

theorem polynomial_rings_eq_of_mvpoly_poly_lem_220 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t (S + T) = mvpolyPolyDef_778 ξ t S + mvpolyPolyDef_778 ξ t T := by
  simp [mvpolyPolyDef_778]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_834 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t (S * T) = mvpolyPolyDef_778 ξ t S * mvpolyPolyDef_778 ξ t T := by
  simp [mvpolyPolyDef_778]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1038 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t (S - T) = mvpolyPolyDef_778 ξ t S - mvpolyPolyDef_778 ξ t T := by
  simp [mvpolyPolyDef_778]

theorem poly_eq_of_mvpoly_lem_40 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_778 ξ t (Polynomial.C h) = aeval ξ h := by
  simp [mvpolyPolyDef_778]

theorem mvpoly_poly_eq_lem_2262 (ξ : Fin n → K) (t : K) :
    mvpolyPolyDef_778 ξ t (Polynomial.X : Polynomial (MvPolynomial (Fin n) k)) = t := by
  simp [mvpolyPolyDef_778]

theorem PolynomialRingsNs628.add {ξ : Fin n → K} {t s₁ s₂ : K} (h₁ : PolynomialRingsNs628 (k := k) ξ t s₁)
    (h₂ : PolynomialRingsNs628 (k := k) ξ t s₂) : PolynomialRingsNs628 (k := k) ξ t (s₁ + s₂) := by
  obtain ⟨S₁, g₁, hg₁, e₁⟩ := h₁
  obtain ⟨S₂, g₂, hg₂, e₂⟩ := h₂
  refine ⟨S₁ * Polynomial.C g₂ + S₂ * Polynomial.C g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_220, polynomial_rings_eq_of_mvpoly_poly_lem_834, polynomial_rings_eq_of_mvpoly_poly_lem_834, poly_eq_of_mvpoly_lem_40, poly_eq_of_mvpoly_lem_40, ← e₁, ← e₂, map_mul]
  ring

theorem PolynomialRingsNs628.mul {ξ : Fin n → K} {t s₁ s₂ : K} (h₁ : PolynomialRingsNs628 (k := k) ξ t s₁)
    (h₂ : PolynomialRingsNs628 (k := k) ξ t s₂) : PolynomialRingsNs628 (k := k) ξ t (s₁ * s₂) := by
  obtain ⟨S₁, g₁, hg₁, e₁⟩ := h₁
  obtain ⟨S₂, g₂, hg₂, e₂⟩ := h₂
  refine ⟨S₁ * S₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_834, ← e₁, ← e₂, map_mul]
  ring

theorem poly_mem_lem (ξ : Fin n → K) (t : K) : PolynomialRingsNs628 (k := k) ξ t t :=
  ⟨Polynomial.X, 1, one_ne_zero, by rw [map_one, mul_one, mvpoly_poly_eq_lem_2262]⟩

theorem polynomial_rings_prop_lem_744 {ξ : Fin n → K} (hξ : AlgebraicIndependent k ξ) (t : K) {s : K}
    (hs : s ∈ IntermediateField.adjoin k (Set.range ξ)) : PolynomialRingsNs628 (k := k) ξ t s := by
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ := hs
  by_cases hq : q = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    simp [hq, mvpolyPolyDef_778]
  · have hq' : aeval ξ q ≠ 0 := by
      intro h0
      apply hq
      apply algebraicIndependent_iff_injective_aeval.1 hξ
      simpa using h0
    refine ⟨Polynomial.C p, q, hq, ?_⟩
    rw [poly_eq_of_mvpoly_lem_40]
    change aeval ξ p / aeval ξ q * aeval ξ q = aeval ξ p
    field_simp

theorem artin_galois_mem_of_mvpoly_poly_lem [CharZero k] {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    (Y : Arithmetic2.V.SchemeSetting.ArtinGaloisNs80 k K) :
    ∃ α : K, IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {α} = ⊤ := by
  set F := IntermediateField.adjoin k (Set.range ξ)
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have htop : IntermediateField.adjoin F (Set.range Y.x) = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, eq_top_iff,
      ← Y.adjoin_x]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
  have hfin : FiniteDimensional F (IntermediateField.adjoin F (Set.range Y.x)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F K :=
    ((IntermediateField.equivOfEq htop).trans
      IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  exact Field.exists_primitive_element F K

theorem polynomial_rings_prop_lem_272 {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ) {t : K}
    (ht : IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {t} = ⊤) (s : K) :
    PolynomialRingsNs628 (k := k) ξ t s := by
  set F := IntermediateField.adjoin k (Set.range ξ)
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_field
  have hs : s ∈ (IntermediateField.adjoin F {t}).toSubalgebra := by rw [ht]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic t)] at hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact poly_mem_lem ξ t
  | algebraMap r => exact polynomial_rings_prop_lem_744 hξ.1 t r.2
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem mvpoly_poly_nat_deg_iff_lem_4 [CharZero k] {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    (Y : Arithmetic2.V.SchemeSetting.ArtinGaloisNs80 k K) :
    ∃ (t : K) (P : Polynomial (MvPolynomial (Fin n) k)), P.Monic ∧ 0 < P.natDegree ∧
      (∀ S, mvpolyPolyDef_778 ξ t S = 0 ↔ P ∣ S) ∧ ∀ s, PolynomialRingsNs628 (k := k) ξ t s := by
  obtain ⟨α, hα⟩ := artin_galois_mem_of_mvpoly_poly_lem hξ Y
  let : Algebra (MvPolynomial (Fin n) k) K := (aeval ξ).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) :=
    algebraicIndependent_iff_injective_aeval.1 hξ.1
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) k) K :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hξ.1.aevalEquiv (RingEquiv.refl K)
      (RingHom.ext fun _ => rfl)).1 (hξ.isAlgebraic (R := k))
  obtain ⟨y, hy, hint⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin n) k) α).exists_integral_multiple
  have ht : y • α = aeval ξ y * α := Algebra.smul_def y α
  have polynomial_rings_eq_lem_5492 : aeval ξ y ∈ IntermediateField.adjoin k (Set.range ξ) := by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨y, rfl⟩
  have hy' : aeval ξ y ≠ 0 := fun h0 => hy (hinj (by rw [map_zero]; exact h0))
  have hgen :
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {y • α} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hαt : (aeval ξ y)⁻¹ * (y • α) = α := by rw [ht]; field_simp
    have hmem : (aeval ξ y)⁻¹ * (y • α) ∈
        IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {y • α} :=
      mul_mem (inv_mem (IntermediateField.algebraMap_mem _
        (⟨aeval ξ y, polynomial_rings_eq_lem_5492⟩ : IntermediateField.adjoin k (Set.range ξ))))
        (IntermediateField.mem_adjoin_simple_self _ _)
    rwa [hαt] at hmem
  have : Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  refine ⟨y • α, minpoly _ (y • α), minpoly.monic hint, minpoly.natDegree_pos hint,
    fun S => ⟨fun h => minpoly.isIntegrallyClosed_dvd hint h, ?_⟩,
    polynomial_rings_prop_lem_272 hξ hgen⟩
  rintro ⟨Q, rfl⟩
  change Polynomial.aeval (y • α) (minpoly _ (y • α) * Q) = 0
  rw [map_mul, minpoly.aeval, zero_mul]

end PolynomialRingsNs444

open PolynomialRingsNs444 in
theorem polynomial_rings_eq_lem_3178 : IsTensorLiouvilleExistsPred := by
  intro k K ι _ _ _ _ _ n ξ u hY hξ
  classical
  obtain ⟨Y⟩ := hY
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, P, h_step_hyp_1450, hPdeg, hdvd, h_eq_hyp_7502⟩ := mvpoly_poly_nat_deg_iff_lem_4 hξ Y
  have := Fintype.ofFinite ι
  have hP' : mvpolyPolyDef_778 ξ t (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have hd := (hdvd _).1 h0
    have coeff_ne_zero_of_val_lem : Polynomial.derivative P ≠ 0 := fun h => by
      have := Polynomial.derivative_eq_zero.1 h
      omega
    have h1 := Polynomial.natDegree_le_of_dvd hd coeff_ne_zero_of_val_lem
    have h2 := Polynomial.natDegree_derivative_lt (p := P) (by omega)
    omega
  obtain ⟨S₀, h₀, hh₀, e₀⟩ := h_eq_hyp_7502 (mvpolyPolyDef_778 ξ t (Polynomial.derivative P))⁻¹
  obtain ⟨Q, hQ⟩ := (hdvd (S₀ * Polynomial.derivative P - Polynomial.C h₀)).1 (by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1038, polynomial_rings_eq_of_mvpoly_poly_lem_834, poly_eq_of_mvpoly_lem_40, ← e₀]
    field_simp
    ring)
  choose S h hh e using fun i => h_eq_hyp_7502 (u i)
  set Δ := h₀ * ∏ i, h i with h_step_hyp_61278
  have hΔ : Δ ≠ 0 := mul_ne_zero hh₀ (Finset.prod_ne_zero_iff.2 fun i _ => hh i)
  set a := -(Q * Polynomial.C (∏ i, h i))
  set b := S₀ * Polynomial.C (∏ i, h i)
  have h_step_hyp_22856 : a * P + b * Polynomial.derivative P = Polynomial.C Δ := by
    rw [h_step_hyp_61278, Polynomial.C_mul]
    linear_combination (Polynomial.C (∏ i, h i)) * hQ
  have inj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap k ℂ)) :=
    MvPolynomial.map_injective _ (algebraMap k ℂ).injective
  let Z : CombinatoricsGraphNs30 n :=
    { eqn := mvpolyPolyMvpolyDef_172 P
      matrix_linear_eq_lem_10600 := MvPolynomial.map (algebraMap k ℂ) Δ
      monic := h_step_hyp_1450.map _
      degree_pos := by rw [mvpolyPolyMvpolyDef_172, h_step_hyp_1450.natDegree_map]; exact hPdeg
      matrix_linear_ne_zero_lem_192 := fun h0 => hΔ (inj (by rw [h0, map_zero]))
      artin_galois_eq_lem_1140 := ⟨a.map (MvPolynomial.map (algebraMap k ℂ)),
        b.map (MvPolynomial.map (algebraMap k ℂ)), by
          rw [mvpolyPolyMvpolyDef_172, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
            ← Polynomial.map_add, h_step_hyp_22856, Polynomial.map_C]⟩ }
  refine ⟨t, Δ, Z, ⟨rfl, ⟨P, rfl, ⟨_, _, h_step_hyp_22856⟩, hdvd⟩, h_eq_hyp_7502⟩, fun i => ?_⟩
  refine ⟨Polynomial.C (h₀ * ∏ j ∈ Finset.univ.erase i, h j) * S i, ?_⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_834, poly_eq_of_mvpoly_lem_40, ← e i, h_step_hyp_61278,
    ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i)]
  simp only [map_mul]
  ring

end Arithmetic2.Hyperbolic
