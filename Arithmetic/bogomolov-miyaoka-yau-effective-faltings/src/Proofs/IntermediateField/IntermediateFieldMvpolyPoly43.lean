import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459

namespace IntermediateFieldMvpolyNs12

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def AuxNs1967 (ξ : Fin n → K) (t s : K) : Prop :=
  ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k),
    h ≠ 0 ∧ s * aeval ξ h = auxDef_7241 ξ t S

theorem eq_of_mvpoly_poly_lem_8 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t (S + T) = auxDef_7241 ξ t S + auxDef_7241 ξ t T := by
  simp [auxDef_7241]

theorem eq_of_mvpoly_poly_lem_37 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t (S * T) = auxDef_7241 ξ t S * auxDef_7241 ξ t T := by
  simp [auxDef_7241]

theorem eq_of_mvpoly_poly_lem_48 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t (S - T) = auxDef_7241 ξ t S - auxDef_7241 ξ t T := by
  simp [auxDef_7241]

theorem poly_aeval_eq_of_mvpoly_lem_7 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    auxDef_7241 ξ t (Polynomial.C h) = aeval ξ h := by
  simp [auxDef_7241]

theorem mvpoly_poly_eq_lem_85 (ξ : Fin n → K) (t : K) :
    auxDef_7241 ξ t (Polynomial.X : Polynomial (MvPolynomial (Fin n) k)) = t := by
  simp [auxDef_7241]

theorem AuxNs1967.add {ξ : Fin n → K} {t s₁ s₂ : K} (h₁ : AuxNs1967 (k := k) ξ t s₁)
    (h₂ : AuxNs1967 (k := k) ξ t s₂) : AuxNs1967 (k := k) ξ t (s₁ + s₂) := by
  obtain ⟨S₁, g₁, hg₁, e₁⟩ := h₁
  obtain ⟨S₂, g₂, hg₂, e₂⟩ := h₂
  refine ⟨S₁ * Polynomial.C g₂ + S₂ * Polynomial.C g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [eq_of_mvpoly_poly_lem_8, eq_of_mvpoly_poly_lem_37, eq_of_mvpoly_poly_lem_37, poly_aeval_eq_of_mvpoly_lem_7, poly_aeval_eq_of_mvpoly_lem_7, ← e₁, ← e₂, map_mul]
  ring

theorem AuxNs1967.mul {ξ : Fin n → K} {t s₁ s₂ : K} (h₁ : AuxNs1967 (k := k) ξ t s₁)
    (h₂ : AuxNs1967 (k := k) ξ t s₂) : AuxNs1967 (k := k) ξ t (s₁ * s₂) := by
  obtain ⟨S₁, g₁, hg₁, e₁⟩ := h₁
  obtain ⟨S₂, g₂, hg₂, e₂⟩ := h₂
  refine ⟨S₁ * S₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [eq_of_mvpoly_poly_lem_37, ← e₁, ← e₂, map_mul]
  ring

theorem aux_lem_1632 (ξ : Fin n → K) (t : K) : AuxNs1967 (k := k) ξ t t :=
  ⟨Polynomial.X, 1, one_ne_zero, by rw [map_one, mul_one, mvpoly_poly_eq_lem_85]⟩

theorem of_intermediate_field_lem_21 {ξ : Fin n → K} (hξ : AlgebraicIndependent k ξ) (t : K) {s : K}
    (hs : s ∈ IntermediateField.adjoin k (Set.range ξ)) : AuxNs1967 (k := k) ξ t s := by
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ := hs
  by_cases hq : q = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    simp [hq, auxDef_7241]
  · have hq' : aeval ξ q ≠ 0 := by
      intro h0
      apply hq
      apply algebraicIndependent_iff_injective_aeval.1 hξ
      simpa using h0
    refine ⟨Polynomial.C p, q, hq, ?_⟩
    rw [poly_aeval_eq_of_mvpoly_lem_7]
    change aeval ξ p / aeval ξ q * aeval ξ q = aeval ξ p
    field_simp

theorem aux_lem_41 [CharZero k] {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    (Y : aux_sym_5167.V.aux_sym_956.AuxNs400 k K) :
    ∃ α : K, IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {α} = ⊤ := by
  set F := IntermediateField.adjoin k (Set.range ξ)
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have htop : IntermediateField.adjoin F (Set.range Y.x) = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, eq_top_iff,
      ← Y.intermediate_field_fld_3]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
  have hfin : FiniteDimensional F (IntermediateField.adjoin F (Set.range Y.x)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F K :=
    ((IntermediateField.equivOfEq htop).trans
      IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  exact Field.exists_primitive_element F K

theorem of_intermediate_field_lem_9 {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ) {t : K}
    (ht : IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {t} = ⊤) (s : K) :
    AuxNs1967 (k := k) ξ t s := by
  set F := IntermediateField.adjoin k (Set.range ξ)
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_field
  have hs : s ∈ (IntermediateField.adjoin F {t}).toSubalgebra := by rw [ht]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic t)] at hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact aux_lem_1632 ξ t
  | algebraMap r => exact of_intermediate_field_lem_21 hξ.1 t r.2
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem aux_lem_28197 [CharZero k] {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    (Y : aux_sym_5167.V.aux_sym_956.AuxNs400 k K) :
    ∃ (t : K) (P : Polynomial (MvPolynomial (Fin n) k)), P.Monic ∧ 0 < P.natDegree ∧
      (∀ S, auxDef_7241 ξ t S = 0 ↔ P ∣ S) ∧ ∀ s, AuxNs1967 (k := k) ξ t s := by
  obtain ⟨α, hα⟩ := aux_lem_41 hξ Y
  let : Algebra (MvPolynomial (Fin n) k) K := (aeval ξ).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) :=
    algebraicIndependent_iff_injective_aeval.1 hξ.1
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) k) K :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hξ.1.aevalEquiv (RingEquiv.refl K)
      (RingHom.ext fun _ => rfl)).1 (hξ.isAlgebraic (R := k))
  obtain ⟨y, hy, hint⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin n) k) α).exists_integral_multiple
  have ht : y • α = aeval ξ y * α := Algebra.smul_def y α
  have aux_sym_8175 : aeval ξ y ∈ IntermediateField.adjoin k (Set.range ξ) := by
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
        (⟨aeval ξ y, aux_sym_8175⟩ : IntermediateField.adjoin k (Set.range ξ))))
        (IntermediateField.mem_adjoin_simple_self _ _)
    rwa [hαt] at hmem
  have : Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  refine ⟨y • α, minpoly _ (y • α), minpoly.monic hint, minpoly.natDegree_pos hint,
    fun S => ⟨fun h => minpoly.isIntegrallyClosed_dvd hint h, ?_⟩,
    of_intermediate_field_lem_9 hξ hgen⟩
  rintro ⟨Q, rfl⟩
  change Polynomial.aeval (y • α) (minpoly _ (y • α) * Q) = 0
  rw [map_mul, minpoly.aeval, zero_mul]

end IntermediateFieldMvpolyNs12

open IntermediateFieldMvpolyNs12 in
theorem aux_lem_14322 : auxDef_868 := by
  intro k K ι _ _ _ _ _ n ξ u hY hξ
  classical
  obtain ⟨Y⟩ := hY
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, P, h_step_1237, hPdeg, hdvd, h_step_43002⟩ := aux_lem_28197 hξ Y
  have := Fintype.ofFinite ι
  have hP' : auxDef_7241 ξ t (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have hd := (hdvd _).1 h0
    have aux_sym_8036 : Polynomial.derivative P ≠ 0 := fun h => by
      have := Polynomial.derivative_eq_zero.1 h
      omega
    have h1 := Polynomial.natDegree_le_of_dvd hd aux_sym_8036
    have h2 := Polynomial.natDegree_derivative_lt (p := P) (by omega)
    omega
  obtain ⟨S₀, h₀, hh₀, e₀⟩ := h_step_43002 (auxDef_7241 ξ t (Polynomial.derivative P))⁻¹
  obtain ⟨Q, hQ⟩ := (hdvd (S₀ * Polynomial.derivative P - Polynomial.C h₀)).1 (by
    rw [eq_of_mvpoly_poly_lem_48, eq_of_mvpoly_poly_lem_37, poly_aeval_eq_of_mvpoly_lem_7, ← e₀]
    field_simp
    ring)
  choose S h hh e using fun i => h_step_43002 (u i)
  set Δ := h₀ * ∏ i, h i with h_step_54219
  have hΔ : Δ ≠ 0 := mul_ne_zero hh₀ (Finset.prod_ne_zero_iff.2 fun i _ => hh i)
  set a := -(Q * Polynomial.C (∏ i, h i))
  set b := S₀ * Polynomial.C (∏ i, h i)
  have h_step_20222 : a * P + b * Polynomial.derivative P = Polynomial.C Δ := by
    rw [h_step_54219, Polynomial.C_mul]
    linear_combination (Polynomial.C (∏ i, h i)) * hQ
  have inj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap k ℂ)) :=
    MvPolynomial.map_injective _ (algebraMap k ℂ).injective
  let Z : aux_sym_280 n :=
    { eqn := aux_sym_4501 P
      aux_sym_8326 := MvPolynomial.map (algebraMap k ℂ) Δ
      monic := h_step_1237.map _
      degree_pos := by rw [aux_sym_4501, h_step_1237.natDegree_map]; exact hPdeg
      aux_sym_2307 := fun h0 => hΔ (inj (by rw [h0, map_zero]))
      aux_sym_1393 := ⟨a.map (MvPolynomial.map (algebraMap k ℂ)),
        b.map (MvPolynomial.map (algebraMap k ℂ)), by
          rw [aux_sym_4501, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
            ← Polynomial.map_add, h_step_20222, Polynomial.map_C]⟩ }
  refine ⟨t, Δ, Z, ⟨rfl, ⟨P, rfl, ⟨_, _, h_step_20222⟩, hdvd⟩, h_step_43002⟩, fun i => ?_⟩
  refine ⟨Polynomial.C (h₀ * ∏ j ∈ Finset.univ.erase i, h j) * S i, ?_⟩
  rw [eq_of_mvpoly_poly_lem_37, poly_aeval_eq_of_mvpoly_lem_7, ← e i, h_step_54219,
    ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i)]
  simp only [map_mul]
  ring

end aux_sym_5167.AuxNs5459
