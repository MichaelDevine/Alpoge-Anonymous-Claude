module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Proofs.Weierstrass.WeierstrassGaloisNumberField5
public import Proofs.NumberField.NumberFieldMatrixDetNeZero7
public import Proofs.NumberField.NumberFieldMatrixDet37
public import Proofs.NumberField.NumberFieldMatrixFinsetEq

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem alg_hom_of_weierstrass_matrix_lem_2
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_23143 : valuationMvpolyPolyDef_2) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_step_12010 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : aux_decl_720 F L W₁ p ι ζ)
    (P₂ : aux_decl_720 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (h_step_22640 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (M : ℕ) (hM : M ^ 2 ≤ p) (h₁ : 0 < -aux_sym_7900 v (aux_sym_4971 W₁) ∧ -aux_sym_7900 v (aux_sym_4971 W₁) < M)
    (h₂ : 0 < -aux_sym_7900 v (aux_sym_4971 W₂) ∧ -aux_sym_7900 v (aux_sym_4971 W₂) < M)
    (h_step_6623 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), AuxNs3302 w σ ∧
      AuxNs2996 P₁.e σ M₁ ∧ AuxNs2996 P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      matrixTraceZmodDef ψ M₁ M₂) :
    auxDef_1645 p A N ρ (algebraMap F L (aux_sym_4971 W₁)) (algebraMap F L (aux_sym_4971 W₂)) w
      (auxDef_3039 (F := F) w * auxDef_8261 p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hc⟩ := h_step_6623
  have hpP : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have h_step_4869 : 0 < n₁ := by have := h₁.1; rw [hn₁] at this; exact_mod_cast this
  have h_step_54210 : 0 < n₂ := by have := h₂.1; rw [hn₂] at this; exact_mod_cast this
  have h_step_20571 : n₁ < M := by have := h₁.2; rw [hn₁] at this; exact_mod_cast this
  have h_step_31919 : n₂ < M := by have := h₂.2; rw [hn₂] at this; exact_mod_cast this
  have h_step_31254 : n₁ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left h_step_20571 two_ne_zero) hM
  have h_step_38368 : n₂ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left h_step_31919 two_ne_zero) hM
  have hMp : M ≤ p := le_trans (Nat.le_self_pow two_ne_zero M) hM
  have h_step_31562 : n₁ < p := by nlinarith
  have h_step_23705 : n₂ < p := by nlinarith
  have he : 0 < auxDef_3039 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  set e := auxDef_3039 (F := F) w with h_step_49467
  obtain ⟨K, hK, hsum⟩ := finset_sum_le_lem_105 hp h_step_4869 h_step_54210 h_step_31254 h_step_38368
  set Λ : ℝ := (aux_sym_7900 w (n : L) : ℝ) + N * (e * auxDef_8261 p) with hΛ
  obtain ⟨Ω, _, _, ν, κ, x₁, x₂, g₁, g₂, ε₁, ε₂, r₁, r₂, D₁, hν, hκ, hx₁, hx₂, hg₁, hg₂, hε₁, hε₂,
    h_step_18570, h_step_29366, hr, h_step_41229⟩ := matrix_det_ne_zero_of_weierstrass_lem_4 h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143 h_step_8187
      h_step_22712 h_step_21208 hΔ₁ h_step_12010 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv h_step_35262
      ⟨h₁.1, by rw [hn₁]; exact_mod_cast h_step_31562⟩ ⟨h₂.1, by rw [hn₂]; exact_mod_cast h_step_23705⟩
      σ M₁ M₂ hσ hM₁ hM₂ Λ
  set ψ' := g₂⁻¹ * ψ * g₁ with hψ'
  have hdet' : ψ'.det = t := by
    rw [hψ', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hg₁, hg₂, hψ]
    simp
  have hr₁ : r₁ ≠ 0 := by
    rintro rfl
    apply hns ε₁
    rw [h_step_18570]
    have h1 : !![(1 : ZMod p), 0; 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h1, mul_one, Matrix.mul_nonsing_inv _ (by rw [hg₁]; exact isUnit_one)]
  have h_step_13948 : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k hk hkp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (not_le.2 hkp)
  have h_step_25315 : r₁ * (n₂ : ZMod p) = r₂ * n₁ := by
    rw [hn₁, hn₂] at hr
    simpa using hr
  obtain ⟨h_step_42554, h_step_19888⟩ := eq_zero_of_matrix_det_lem_18 (by omega) hg₁ hg₂ hε₁ hε₂ h_step_18570 h_step_29366
    (h_step_13948 n₁ h_step_4869 h_step_31562) (h_step_13948 n₂ h_step_54210 h_step_23705) h_step_25315 hr₁ (hψ ▸ ht) hc
  let f : ℕ → ℕ × ZMod p × ℕ := fun k => (k * n₂, ((k * n₂ : ℕ) : ZMod p) / ψ' 0 0 * ψ' 0 1, k * n₁)
  let s : Finset (ℕ × ZMod p × ℕ) := (Finset.Icc 1 K).image f
  have hf : Set.InjOn f (Finset.Icc 1 K : Set ℕ) := by
    intro k _ k' _ h
    exact Nat.eq_of_mul_eq_mul_right h_step_54210 (congrArg Prod.fst h)
  have h_step_34893 : ∀ z ∈ s, AuxNs1222 ψ' !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)] := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    exact zmod_of_matrix_det_lem (hdet' ▸ ht) h_step_42554 h_step_19888 (Finset.mem_Icc.1 hk).1 h_step_4869 h_step_54210
      (hK k hk).1 (hK k hk).2
  obtain ⟨h_step_38300, G, -, hcusp⟩ := hR.aux_sym_554 ψ' s hdet' h_step_34893
  set l₁ : ℝ := e * n₁ / p with hl₁
  set l₂ : ℝ := e * n₂ / p with hl₂
  have h_step_55267 : 0 < l₁ := by positivity
  have h_step_52455 : 0 < l₂ := by positivity
  have h_step_38438 : ν x₁ = l₁ := by rw [hx₁, hn₁]; simp [hl₁]; rfl
  have hx₂' : ν x₂ = l₂ := by rw [hx₂, hn₂]; simp [hl₂]; rfl
  have hs : ∀ z ∈ s, (z.1 : ℝ) * l₁ = z.2.2 * l₂ := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [f, hl₁, hl₂]
    push_cast
    ring
  obtain ⟨D₂, h_step_1551⟩ := coeff_finsupp_le_of_ring_hom_lem_2 ν κ hκ h_step_55267 h_step_52455 h_step_38438 hx₂' h_step_38300 G N s hs
  set D := max D₁ D₂
  set g : ℕ → ℕ → aux_sym_540 p := fun a b => MvPowerSeries.coeff
    (Finsupp.single 0 a + Finsupp.single 1 b) (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
      MvPowerSeries.C (h_step_38300 ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N) with hg
  have h_step_49925 : ringHomPrimeFinsetDef κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D =
      (n : Ω) * ringHomPrimeFinsetDef κ g x₁ x₂ D := by
    unfold ringHomPrimeFinsetDef
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hcusp (Finsupp.single 0 a + Finsupp.single 1 b)
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true, one_ne_zero,
      zero_ne_one, ite_false, add_zero, zero_add] at h
    dsimp only [g]
    rw [h, map_mul, map_natCast]
    ring
  have aux_sym_6924 : (n : L) ≠ 0 := by exact_mod_cast hR.pos.2.ne'
  have h_step_33061 : ν (algebraMap L Ω (n : L)) = ((aux_sym_7900 w (n : L) : ℝ) : WithTop ℝ) := hν _ aux_sym_6924
  have hT : (((aux_sym_7900 w (n : L) : ℝ) + N * (e * auxDef_8261 p) : ℝ) : WithTop ℝ) ≤
      ν (ringHomPrimeFinsetDef κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D) := by
    rw [h_step_49925, AddValuation.map_mul, ← map_natCast (algebraMap L Ω), h_step_33061, WithTop.coe_add]
    refine add_le_add le_rfl (le_trans ?_ (h_step_1551 D (le_max_right _ _)))
    refine WithTop.coe_le_coe.2 ?_
    have hsum' : ∑ z ∈ s, (z.1 : ℝ) * l₁ = e * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p := by
      rw [Finset.sum_image hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, hl₁]
      push_cast
      ring
    rw [hsum']
    have aux_sym_7719 : (0 : ℝ) ≤ e := by positivity
    unfold auxDef_8261
    have := mul_le_mul_of_nonneg_left hsum aux_sym_7719
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hN]
  have hX := AddValuation.map_add ν
    (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
      ringHomPrimeFinsetDef κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
    (ringHomPrimeFinsetDef κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
  rw [sub_add_cancel] at hX
  have h_step_42742 : ((Λ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A) :=
    le_trans (le_min (h_step_41229 D (le_max_left _ _)) hT) hX
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
    map_mul, AddValuation.map_mul, h_step_33061, hν ρ h_step_22640, h_step_38438, hx₂'] at h_step_42742
  have key : Λ ≤ (aux_sym_7900 w (n : L) : ℝ) + aux_sym_7900 w ρ + A * l₁ + A * l₂ := by
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at h_step_42742
    exact h_step_42742
  unfold auxDef_1645 auxDef_9287
  rw [alg_hom_eq_lem_345 hwv, alg_hom_eq_lem_345 hwv]
  have hv₁ : aux_sym_7900 v (aux_sym_4971 W₁) = -(n₁ : ℤ) := by omega
  have hv₂ : aux_sym_7900 v (aux_sym_4971 W₂) = -(n₂ : ℤ) := by omega
  rw [hv₁, hv₂]
  have hm₁ : min 0 (((e : ℤ) * -(n₁ : ℤ) : ℤ) : ℝ) = -(e * n₁ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, h_step_4869])]
    ring
  have hm₂ : min 0 (((e : ℤ) * -(n₂ : ℤ) : ℤ) : ℝ) = -(e * n₂ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, h_step_54210])]
    ring
  rw [hm₁, hm₂]
  rw [hΛ, hl₁, hl₂] at key
  have hA : (A : ℝ) / p * (-(e * n₁ : ℝ) + -(e * n₂)) = -(A * (e * n₁ / p) + A * (e * n₂ / p)) := by
    field_simp
    ring
  rw [hA]
  linarith

end AuxNs3019
