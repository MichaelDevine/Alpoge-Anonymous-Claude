module
public import Proofs.CoreArithmetic.CoreArithmeticNs1502CoreArithmeticEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open Corollaries.CoreArithmeticNs1502
open scoped MatrixGroups ModularForm

theorem core_arithmetic_lt_lem_40 : IsAbelianHeightsEqPred626 := by
  classical
  intro hMod hInt h_exists_hyp_14 h_computable_hyp_72 formHeight h_step_hyp_53692 h_step_hyp_20774 h_step_hyp_13192 p n s k _ κ ρ S J a b c F _ _ φ j x y τ w hp hT
    hκ hρ hc ha hb haJ h_step_hyp_53618 hlead hj hx hy h_step_hyp_59630 h_eq_hyp_6708 hxw hyw witt_subspace_eq_zero_lem_174
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  set M : ℕ := p ^ 8 with hM
  have prop_fld_1538 : M ≠ 0 := by positivity
  obtain ⟨L, v, core_arithmetic_eq_lem_15176, h_mvpoly_poly_hyp_50, h_le_hyp_4354, hint, zmodDef_48⟩ := h_step_hyp_53692 F φ w M (Nat.one_le_iff_ne_zero.mpr prop_fld_1538)
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / M) with hζ
  have h_step_hyp_42796 : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M prop_fld_1538
  have h_mem_hyp_3942 : ζ ∈ L := h_le_hyp_4354 ζ h_step_hyp_42796.pow_eq_one
  set h_step_hyp_2214 : L := ⟨ζ, h_mem_hyp_3942⟩
  have h_step_hyp_7278 : IsPrimitiveRoot h_step_hyp_2214 M := IsPrimitiveRoot.coe_submonoidClass_iff.mp h_step_hyp_42796
  have h_val_hyp_90 : v h_step_hyp_2214 = 1 := core_arithmetic_eq_lem_18770 v prop_fld_1538 h_step_hyp_7278.pow_eq_one
  have h_ne_zero_hyp_588 : h_step_hyp_2214 ≠ 0 := h_step_hyp_7278.ne_zero prop_fld_1538
  have hvp : v (p : L) = 1 := (zmodDef_48 (p : F) (p : L) (by simp)).2 h_eq_hyp_6708
  have h_eq_hyp_2232 : v (M : L) = 1 := by simp [hM, hvp]
  have hpL : (p : L) ≠ 0 := fun h => by simp [h] at hvp
  have h_step_hyp_40630 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h_zmod_mem_hyp_4 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L := by
    apply h_le_hyp_4354
    rw [hM, pow_succ', pow_mul, h_step_hyp_40630, one_pow]
  have h_step_hyp_32978 : ∀ b : matrixZmodPrimeDef p, (b : ℂ) ∈ L := by
    have hle : matrixZmodPrimeDef p ≤ L.toSubring := by
      unfold matrixZmodPrimeDef
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr h_zmod_mem_hyp_4)
    exact fun b => hle b.2
  have h_step_hyp_25060 : ∀ b : matrixZmodPrimeDef p, IsIntegral ℤ (b : ℂ) := by
    have hi : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) :=
      IsIntegral.of_pow hp0 (by rw [h_step_hyp_40630]; exact isIntegral_one)
    have hle : matrixZmodPrimeDef p ≤ (integralClosure ℤ ℂ).toSubring := by
      unfold matrixZmodPrimeDef
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hi)
    exact fun b => hle b.2
  set B := abelianHeightsDef_438 v core_arithmetic_eq_lem_15176 with hB
  have h_abs_le_hyp_16 : ∀ i : ℕ, ((p : L) ^ i)⁻¹ ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
  have h_step_hyp_30970 : ∀ b : matrixZmodPrimeDef p, (⟨b, h_step_hyp_32978 b⟩ : L) ∈ B := fun b => hint _ (h_step_hyp_25060 b)
  have h_step_hyp_26498 : ∀ i : ℕ, h_step_hyp_2214 ^ i ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_pow, h_val_hyp_90, one_pow]
  obtain ⟨K, _, χ, hχ⟩ := h_step_hyp_13192 p L v core_arithmetic_eq_lem_15176 h_step_hyp_32978 hint
  have h_step_hyp_1176 : χ (p : matrixZmodPrimeDef p) ≠ 0 := by
    intro h
    rw [hχ (p : matrixZmodPrimeDef p) (p : L) (by simp), hvp] at h
    exact lt_irrefl _ h
  choose artinGaloisDef_132 hc1 norm_le_lem_26 hc3 h_eq_hyp_1426 using fun γ : SL(2, ZMod p) => h_computable_hyp_72 p n s k κ ρ S γ hMod hp hT hκ hρ
  set t : ℕ := (n + p * s) / 24 with ht
  let artinGaloisDef_1328 : SL(2, ZMod p) → ℕ → (Fin 3 → ZMod p) → L := fun γ m z =>
    ((p : L) ^ 6)⁻¹ * ⟨(p : ℂ) ^ 6 * artinGaloisDef_132 γ m z, h_step_hyp_32978 ⟨_, norm_le_lem_26 γ m z⟩⟩
  have prop_fld_2202 : ∀ γ m z, ((artinGaloisDef_1328 γ m z : L) : ℂ) = artinGaloisDef_132 γ m z := by
    intro γ m z
    simp only [artinGaloisDef_1328]
    push_cast
    field_simp
  have h_mem_hyp_620 : ∀ γ m z, artinGaloisDef_1328 γ m z ∈ B := fun γ m z => B.mul_mem (h_abs_le_hyp_16 6) (h_step_hyp_30970 ⟨_, norm_le_lem_26 γ m z⟩)
  let h_step_hyp_552 := {γ : SL(2, ZMod p) // ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0}
  have h_step_hyp_26354 : ∀ i : h_step_hyp_552, ∃ z, v (artinGaloisDef_1328 i.1 t z) = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hlead i.1 i.2 K χ (fun z => ⟨(p : ℂ) ^ 6 * artinGaloisDef_132 i.1 t z, norm_le_lem_26 i.1 t z⟩) h_step_hyp_1176
      (fun z => by
        change (p : ℂ) ^ 6 * artinGaloisDef_132 i.1 t z = _
        rw [h_eq_hyp_1426 i.1 z])
    refine ⟨z, ?_⟩
    have h1 : v ⟨(p : ℂ) ^ 6 * artinGaloisDef_132 i.1 t z, h_step_hyp_32978 ⟨_, norm_le_lem_26 i.1 t z⟩⟩ = 1 :=
      le_antisymm (hint _ (h_step_hyp_25060 ⟨_, norm_le_lem_26 i.1 t z⟩)) (not_lt.mp fun h => hz ((hχ _ _ rfl).mpr h))
    simp only [artinGaloisDef_1328, map_mul, map_inv₀, map_pow, hvp, one_pow, inv_one, one_mul, h1]
  have h_card_hyp_160 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
          Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g : Fin 2 → Fin 2 → ZMod p))
            Subtype.val_injective
      _ = p ^ 4 := by simp [ZMod.card]; ring
  have h_card_hyp_100 : Fintype.card h_step_hyp_552 * Fintype.card (Fin 3 → ZMod p) < M := by
    have h2 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    calc _ ≤ p ^ 4 * p ^ 3 := by
          rw [h2]; exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans h_card_hyp_160)
      _ < p ^ 8 := by rw [← pow_add]; exact Nat.pow_lt_pow_right hp1 (by norm_num)
  obtain ⟨e, he⟩ := h_step_hyp_20774 L v h_step_hyp_552 (Fin 3 → ZMod p) (fun i z => artinGaloisDef_1328 i.1 t z) M h_step_hyp_2214 core_arithmetic_eq_lem_15176 h_step_hyp_7278 h_eq_hyp_2232
    h_card_hyp_100 (fun i z => h_mem_hyp_620 i.1 t z) h_step_hyp_26354
  let h_step_hyp_21502 : SL(2, ZMod p) → L := fun γ => ∑ z, h_step_hyp_2214 ^ e z * artinGaloisDef_1328 γ t z
  have h_mem_hyp_3882 : ∀ γ, h_step_hyp_21502 γ ∈ B := fun γ =>
    B.sum_mem fun z _ => B.mul_mem (h_step_hyp_26498 _) (h_mem_hyp_620 γ t z)
  obtain ⟨q, hq⟩ : 24 ∣ n + p * s := by
    rcases hT with ⟨hn, h_dvd_hyp_98, ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩⟩ <;> omega
  have polynomial_rings_le_lem_1402 : t = q := by rw [ht, hq]; omega
  set r : ℕ := (n + p * s) / 2 with hr
  have hrq : r = 12 * q := by rw [hr, hq]; omega
  have h_le_hyp_2446 : n ≤ 19 := by rcases hT.1 with h | h | h | h <;> omega
  set m' : ℕ := (p - n) / 2 + 1 with hm'
  let abelianHeightsDef_238 : L := ⟨φ x, h_mvpoly_poly_hyp_50 x⟩
  let combinatoricsGraphDef_230 : L := ⟨φ j, h_mvpoly_poly_hyp_50 j⟩
  have h_eq_zero_hyp_56 : 1 < v combinatoricsGraphDef_230 := (zmodDef_48 j combinatoricsGraphDef_230 rfl).1 h_step_hyp_59630
  have h_ne_zero_hyp_1214 : combinatoricsGraphDef_230 ≠ 0 := fun h => by rw [h, map_zero] at h_eq_zero_hyp_56; linarith
  have hvx : v abelianHeightsDef_238 < 1 := by
    by_cases hx0 : x = 0
    · have : abelianHeightsDef_238 = 0 := by ext; simp [abelianHeightsDef_238, hx0]
      rw [this, map_zero];      norm_num
    · have hinv : 1 < w.valuation F x⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hx0)).mpr hxw
      have h1 := (zmodDef_48 x⁻¹ abelianHeightsDef_238⁻¹ (by simp [abelianHeightsDef_238])).1 hinv
      have h_ne_zero_hyp_1910 : abelianHeightsDef_238 ≠ 0 := fun h => by rw [h, _root_.inv_zero, map_zero] at h1; linarith
      rw [map_inv₀] at h1
      exact (one_lt_inv₀ (v.pos h_ne_zero_hyp_1910)).mp h1
  let polynomialRingsDef_94 : L := abelianHeightsDef_238 / combinatoricsGraphDef_230 ^ (p - 1)
  have hvs : v polynomialRingsDef_94 < 1 := by
    have h1 : 1 ≤ v combinatoricsGraphDef_230 ^ (p - 1) := one_le_pow₀ h_eq_zero_hyp_56.le
    calc v polynomialRingsDef_94 = v abelianHeightsDef_238 / v combinatoricsGraphDef_230 ^ (p - 1) := by simp [polynomialRingsDef_94, map_div₀, map_pow]
      _ ≤ v abelianHeightsDef_238 := div_le_self (v.nonneg _) h1
      _ < 1 := hvx
  have h_mem_hyp_3402 : polynomialRingsDef_94 ∈ B := hvs.le
  let constL : SL(2, ZMod p) → L := fun γ =>
    (if (a ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0) +
      (if (b ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0)
  have h_mem_hyp_356 : ∀ γ, constL γ ∈ B := fun γ =>
    B.add_mem (by split_ifs; exacts [h_abs_le_hyp_16 12, B.zero_mem])
      (by split_ifs; exacts [h_abs_le_hyp_16 12, B.zero_mem])
  have h_eventually_hyp_18 : ∀ (γ : SL(2, ZMod p)) (u : Fin 2 → ZMod p), u ≠ 0 → u ᵥ* γ.1 ≠ 0 := by
    intro γ u hu h
    apply hu
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have : (u ᵥ* γ.1) ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 = 0 ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 := by rw [h]
    rwa [Matrix.vecMul_vecMul, hγ, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  have h_step_hyp_23802 : ∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 = 0 →
      constL γ = ((p : L) ^ 12)⁻¹ := by
    intro γ h_step_hyp_48100
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hγ' : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h_le_hyp_352 : ∀ (u : Fin 2 → ZMod p) (d : ZMod p), u ᵥ* J = d • u →
        (u ᵥ* γ.1) ᵥ* ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) = d • (u ᵥ* γ.1) := by
      intro u d hu
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hγ, Matrix.one_mul,
        ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul]
    have coeff_ne_zero_of_val_lem := h_eventually_hyp_18 γ
    obtain ⟨h1, h2⟩ := core_arithmetic_eq_zero_of_matrix_prime_lem (by omega) _ (a ᵥ* γ.1) (b ᵥ* γ.1) c hc (coeff_ne_zero_of_val_lem a ha)
      (coeff_ne_zero_of_val_lem b hb) (h_le_hyp_352 a c haJ) (h_le_hyp_352 b (-c) h_step_hyp_53618)
    rcases h2 h_step_hyp_48100 with h | h
    · have h' : ¬ (b ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h, h'⟩
      simp [constL, h, h']
    · have h' : ¬ (a ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h', h⟩
      simp [constL, h, h']
  let h_step_hyp_8210 : SL(2, ZMod p) → Fin 2 → L := fun γ => ![h_step_hyp_21502 γ ^ (12 * p), constL γ - polynomialRingsDef_94]
  have h_step_hyp_18616 : ∀ γ i, v (h_step_hyp_8210 γ i) ≤ 1 := by
    intro γ i
    fin_cases i
    · exact B.pow_mem (h_mem_hyp_3882 γ) _
    · exact B.sub_mem (h_mem_hyp_356 γ) h_mem_hyp_3402
  have h_exists_hyp_100 : ∀ γ, ∃ i, v (h_step_hyp_8210 γ i) = 1 := by
    intro γ
    by_cases hg : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0
    · refine ⟨0, ?_⟩
      change v (h_step_hyp_21502 γ ^ (12 * p)) = 1
      rw [map_pow, he ⟨γ, hg⟩, one_pow]
    · refine ⟨1, ?_⟩
      change v (constL γ - polynomialRingsDef_94) = 1
      have h_step_hyp_42244 : v ((p : L) ^ 12)⁻¹ = 1 := by rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
      rw [h_step_hyp_23802 γ (not_not.mp hg), core_arithmetic_eq_lem_2208 v core_arithmetic_eq_lem_15176 (by rw [h_step_hyp_42244]; exact hvs), h_step_hyp_42244]
  have h_step_hyp_8424 : Fintype.card SL(2, ZMod p) * Fintype.card (Fin 2) < M := by
    calc _ ≤ p ^ 4 * 2 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ h_card_hyp_160
      _ < p ^ 4 * p ^ 4 := Nat.mul_lt_mul_of_pos_left (by
          calc 2 < p := by omega
            _ ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p) (by positivity)
      _ ≤ p ^ 8 := by rw [← pow_add]
  obtain ⟨f2, hf2⟩ := h_step_hyp_20774 L v SL(2, ZMod p) (Fin 2) h_step_hyp_8210 M h_step_hyp_2214 core_arithmetic_eq_lem_15176 h_step_hyp_7278 h_eq_hyp_2232 h_step_hyp_8424 h_step_hyp_18616 h_exists_hyp_100
  let h_step_hyp_56296 : L := h_step_hyp_2214 ^ f2 1 * (h_step_hyp_2214 ^ f2 0)⁻¹
  have h_mem_hyp_1990 : h_step_hyp_56296 ∈ B := B.mul_mem (h_step_hyp_26498 _) (by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, h_val_hyp_90, one_pow, inv_one])
  have val_fld_4140 : ∀ γ, v (h_step_hyp_21502 γ ^ (12 * p) + h_step_hyp_56296 * (constL γ - polynomialRingsDef_94)) = 1 := by
    intro γ
    have h := hf2 γ
    rw [Fin.sum_univ_two] at h
    have heq : h_step_hyp_21502 γ ^ (12 * p) + h_step_hyp_56296 * (constL γ - polynomialRingsDef_94) =
        (h_step_hyp_2214 ^ f2 0)⁻¹ * (h_step_hyp_2214 ^ f2 0 * h_step_hyp_8210 γ 0 + h_step_hyp_2214 ^ f2 1 * h_step_hyp_8210 γ 1) := by
      simp only [h_step_hyp_8210, h_step_hyp_56296, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    rw [heq, map_mul, h, mul_one, map_inv₀, map_pow, h_val_hyp_90, one_pow, inv_one]
  let red : SL(2, ℤ) → SL(2, ZMod p) := fun γ =>
    SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let f : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    ∑ z, ζ ^ e z * ∑ h ∈ S, matrixZmodDef_28 ρ (h * red γ) (contDef_28 κ s τ) z
  let c' : SL(2, ℤ) → ℕ → ℂ := fun γ m => ∑ z, ζ ^ e z * artinGaloisDef_132 (red γ) m z
  have hsum : ∀ γ (τ : ℍ), HasSum (fun m => c' γ m * Function.Periodic.qParam p τ ^ m)
      (f γ τ) := by
    intro γ τ
    have := hasSum_sum (s := Finset.univ) fun z _ => (hc1 (red γ) τ z).mul_left (ζ ^ e z)
    convert this using 1
    funext m
    simp only [c', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h_step_hyp_16958 : ∀ γ δ : SL(2, ℤ), f γ ∣[(k : ℤ)] δ = f (γ * δ) := by
    intro γ δ
    funext τ
    rw [ModularForm.SL_slash_apply]
    have hθ : ∀ y, contDef_28 κ s (δ • τ) y * denom δ τ ^ (-(k : ℤ)) =
        matrixZmodDef_28 ρ (red δ) (contDef_28 κ s τ) y := by
      intro y
      have := (hMod p n s k κ ρ hp hT hκ hρ).1 δ τ y
      simpa only [ModularForm.SL_slash_apply] using this
    simp only [f, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← core_arithmetic_eq_of_matrix_prime_lem_24]
    simp only [hθ]
    rw [core_arithmetic_eq_of_matrix_prime_lem_20]
    simp [red, map_mul, mul_assoc]
  have h_eq_hyp_7062 : ∀ γ ∈ CongruenceSubgroup.Gamma p, f γ = f 1 := by
    intro γ hγ
    have h1 : red γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    have h2 : red 1 = 1 := map_one _
    simp only [f, h1, h2]
  obtain ⟨g₀, hg₀, h_det_eq_hyp⟩ := formHeight p (k : ℤ) f c' hp1.le hsum h_step_hyp_16958 h_eq_hyp_7062
  obtain ⟨coreArithmeticDef_570, h_mem_hyp_674, h_step_hyp_58554, h_step_hyp_40902, h_step_hyp_50952⟩ := h_exists_hyp_14 p (by omega)
  obtain ⟨P, IsPrimePrimeLePred, h_step_hyp_5184, h_dvd_hyp_170, h_step_hyp_61828⟩ := core_arithmetic_dvd_of_discr_lem formHeight p r (3 * m') hp1.le
  obtain ⟨Q, PolynomialRingsStruct384, h_step_hyp_20682, h_lt_hyp_2012, h_step_hyp_49418⟩ :=
    core_arithmetic_dvd_of_discr_lem formHeight p r (3 * (p - 1) + 3 * m') hp1.le
  have h_step_hyp_63278 : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10 := by
    rcases hT.2.2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have h_eq_hyp_5290 : ((12 * (p * k) : ℕ) : ℤ) = ((12 * p : ℕ) : ℤ) * (k : ℤ) := by push_cast; ring
  have h_step_hyp_40144 : 12 * (p * k) = r * 12 + 3 * m' * 4 + 12 * (p - 1) := by
    rcases h_step_hyp_63278 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_step_hyp_3340 : 12 * (p * k) = r * 12 + (3 * (p - 1) + 3 * m') * 4 := by
    rcases h_step_hyp_63278 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_step_hyp_20602 : ((12 * (p * k) : ℕ) : ℤ) =
      ((r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4) + ((12 * (p - 1) : ℕ) : ℤ) := by
    rw [h_step_hyp_40144]; push_cast; ring
  have h_le_hyp_7042 : ((12 * (p * k) : ℕ) : ℤ) = (r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4 := by
    rw [h_step_hyp_3340]; push_cast; ring
  set lam : ℂ := (h_step_hyp_56296 : ℂ) with h_step_hyp_52304
  set IsCoreArithmeticEqPred2394 : ℂ := (polynomialRingsDef_94 : ℂ) with h_step_hyp_33422
  let Φ : ModularForm (Gamma p) ((12 * (p * k) : ℕ) : ℤ) :=
    ModularForm.mcast h_eq_hyp_5290.symm (g₀.pow (12 * p)) +
      lam • ModularForm.mcast h_step_hyp_20602.symm (P.mul (coreArithmeticDef_570 a + coreArithmeticDef_570 b)) +
      (-(lam * IsCoreArithmeticEqPred2394)) • ModularForm.mcast h_le_hyp_7042.symm Q
  have h_step_hyp_19410 : ⇑Φ = ⇑g₀ ^ (12 * p) + lam • (⇑P * (⇑(coreArithmeticDef_570 a) + ⇑(coreArithmeticDef_570 b))) +
      (-(lam * IsCoreArithmeticEqPred2394)) • ⇑Q := by
    simp only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_add, _root_.neg_smul,
      FunLike.coe_add, ModularForm.coe_mcast, FunLike.coe_smul, ModularForm.coe_mul,
      FunLike.coe_neg, add_left_inj, Φ]
    exact ModularForm.coe_pow g₀ (12 * p)
  have h_step_hyp_23682 : ∀ γ : SL(2, ℤ), ⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
      (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) +
        lam • ((⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(coreArithmeticDef_570 (a ᵥ* (red γ).1)) + ⇑(coreArithmeticDef_570 (b ᵥ* (red γ).1)))) +
        (-(lam * IsCoreArithmeticEqPred2394)) • (⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ) := by
    intro γ
    have h1 : (⇑g₀ ^ (12 * p)) ∣[((12 * (p * k) : ℕ) : ℤ)] γ = (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) := by
      rw [h_eq_hyp_5290]
      exact core_arithmetic_dvd_lem_110 _ _ _ _
    have h2 : (⇑P * (⇑(coreArithmeticDef_570 a) + ⇑(coreArithmeticDef_570 b))) ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        (⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(coreArithmeticDef_570 (a ᵥ* (red γ).1)) + ⇑(coreArithmeticDef_570 (b ᵥ* (red γ).1))) := by
      rw [h_step_hyp_20602, ModularForm.mul_slash_SL2, SlashAction.add_slash, h_step_hyp_58554 a γ ha, h_step_hyp_58554 b γ hb]
    have h3 : ⇑Q ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        ⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ := by
      rw [h_le_hyp_7042]
    rw [h_step_hyp_19410, SlashAction.add_slash, SlashAction.add_slash, ModularForm.SL_smul_slash,
      ModularForm.SL_smul_slash, h1, h2, h3]
  have hper : ∀ u, AnalyticAt ℂ (cuspFunction p ⇑(coreArithmeticDef_570 u)) 0 := fun u =>
    ModularFormClass.analyticAt_cuspFunction_zero (coreArithmeticDef_570 u) (by exact_mod_cast hp0) (by simp)
  have h_mem_hyp_3536 : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) =
      PowerSeries.mk (c' γ) ^ (12 * p) +
        lam • (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * IsPrimePrimeLePred) *
          (qExpansion p ⇑(coreArithmeticDef_570 (a ᵥ* (red γ).1)) + qExpansion p ⇑(coreArithmeticDef_570 (b ᵥ* (red γ).1)))) +
        (-(lam * IsCoreArithmeticEqPred2394)) • PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * PolynomialRingsStruct384) := by
    intro γ
    obtain ⟨h_le_hyp_4510, h_card_hyp_48⟩ := h_det_eq_hyp γ
    obtain ⟨hPa, h_eq_hyp_1520⟩ := h_step_hyp_61828 γ
    obtain ⟨hQa, hQq⟩ := h_step_hyp_49418 γ
    have deriv_coeff_nat_deg_le_lem_6 := abs_eq_lem_934 p _ h_le_hyp_4510 (12 * p - 1)
    rw [show 12 * p - 1 + 1 = 12 * p by omega] at deriv_coeff_nat_deg_le_lem_6
    have h_mem_hyp_2988 := core_arithmetic_prop_lem_78 (hper (a ᵥ* (red γ).1)) (hper (b ᵥ* (red γ).1))
    have h_ne_zero_hyp_1314 := core_arithmetic_prop_lem_1462 hPa h_mem_hyp_2988
    rw [h_step_hyp_23682, qExpansion_add (core_arithmetic_prop_lem_78 deriv_coeff_nat_deg_le_lem_6.1
        (core_arithmetic_prop_lem_2312 _ h_ne_zero_hyp_1314)) (core_arithmetic_prop_lem_2312 _ hQa),
      qExpansion_add deriv_coeff_nat_deg_le_lem_6.1 (core_arithmetic_prop_lem_2312 _ h_ne_zero_hyp_1314), qExpansion_smul h_ne_zero_hyp_1314,
      qExpansion_smul hQa, qExpansion_mul hPa h_mem_hyp_2988, qExpansion_add (hper _) (hper _), deriv_coeff_nat_deg_le_lem_6.2, h_card_hyp_48,
      h_eq_hyp_1520, hQq]
  let R : Subring ℂ := B.map L.subtype
  have h_step_hyp_21180 : ∀ u : L, u ∈ B → (u : ℂ) ∈ R := fun u hu => ⟨u, hu, rfl⟩
  have hSC : ∀ z ∈ R, PowerSeries.C z ∈ (PowerSeries.map R.subtype).range := by
    intro z hz
    refine (witt_mem_lem R _).mpr fun m => ?_
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hz, R.zero_mem]
  have h_mem_hyp_42 : ∀ T : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℂ) T ∈ (PowerSeries.map R.subtype).range := by
    intro T
    refine (witt_mem_lem R _).mpr fun m => ?_
    rw [PowerSeries.coeff_map]
    simp
  have h_step_hyp_796 : ∀ γ m, c' γ m = ((∑ z, h_step_hyp_2214 ^ e z * artinGaloisDef_1328 (red γ) m z : L) : ℂ) := by
    intro γ m
    push_cast
    simp only [c', prop_fld_2202]
    rfl
  have h_mem_hyp_2632 : ∀ γ m, c' γ m ∈ R := fun γ m => by
    rw [h_step_hyp_796]
    exact h_step_hyp_21180 _ (B.sum_mem fun z _ => B.mul_mem (h_step_hyp_26498 _) (h_mem_hyp_620 _ _ _))
  have h_step_hyp_40020 : ∀ (u : Fin 2 → ZMod p) (i : ℕ), u ≠ 0 → (qExpansion p ⇑(coreArithmeticDef_570 u)).coeff i ∈ R := by
    intro u i hu
    have h := h_step_hyp_21180 (((p : L) ^ 12)⁻¹ * ⟨_, h_step_hyp_32978 ⟨_, h_step_hyp_40902 u i hu⟩⟩)
      (B.mul_mem (h_abs_le_hyp_16 12) (h_step_hyp_30970 ⟨_, h_step_hyp_40902 u i hu⟩))
    convert h using 1
    push_cast
    field_simp
  have h_eq_hyp_8736 : lam ∈ R := h_step_hyp_21180 _ h_mem_hyp_1990
  have h_lt_hyp_96 : IsCoreArithmeticEqPred2394 ∈ R := h_step_hyp_21180 _ h_mem_hyp_3402
  have hmem : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) ∈
      (PowerSeries.map R.subtype).range := by
    intro γ
    rw [h_mem_hyp_3536 γ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _
      ((witt_mem_lem R _).mpr fun m => by rw [PowerSeries.coeff_mk]; exact h_mem_hyp_2632 γ m) _)
      (Subring.mul_mem _ (hSC _ h_eq_hyp_8736) (Subring.mul_mem _ (h_mem_hyp_42 _) (Subring.add_mem _
        ((witt_mem_lem R _).mpr fun m => h_step_hyp_40020 _ m (h_eventually_hyp_18 _ a ha))
        ((witt_mem_lem R _).mpr fun m => h_step_hyp_40020 _ m (h_eventually_hyp_18 _ b hb)))))) ?_
    exact Subring.mul_mem _ (hSC _ (R.neg_mem (R.mul_mem h_eq_hyp_8736 h_lt_hyp_96))) (h_mem_hyp_42 _)
  have h_step_hyp_40776 : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ u : L,
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = u ∧ v u ≤ 1 := by
    intro γ i
    obtain ⟨u, hu, h_step_hyp_13926⟩ := Subring.mem_map.mp ((witt_mem_lem R _).mp (hmem γ) i)
    exact ⟨u, h_step_hyp_13926.symm, hu⟩
  have h_lt_hyp_2160 : ∀ γ, ∀ m < t, c' γ m = 0 := by
    intro γ m hm
    simp [c', hc3 (red γ) m _ hm]
  have hidx : 12 * p * t = p * r := by rw [polynomial_rings_le_lem_1402, hrq]; ring
  have h_step_hyp_5516 : ∀ γ : SL(2, ℤ),
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff (p * r) =
        ((h_step_hyp_21502 (red γ) ^ (12 * p) + h_step_hyp_56296 * (constL (red γ) - polynomialRingsDef_94) : L) : ℂ) ∧
      ∀ i < p * r, (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    obtain ⟨core_arithmetic_eq_lem_23628, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := coeff_eq_zero_lem_312 (c' γ) t (12 * p) (h_lt_hyp_2160 γ)
    rw [hidx] at core_arithmetic_eq_lem_23628 polynomial_rings_le_of_mvpoly_poly_lem_152
    have h_coeff_eq_hyp_34 : ((constL (red γ) : L) : ℂ) = (qExpansion p ⇑(coreArithmeticDef_570 (a ᵥ* (red γ).1))).coeff 0 +
        (qExpansion p ⇑(coreArithmeticDef_570 (b ᵥ* (red γ).1))).coeff 0 := by
      rw [h_step_hyp_50952 _ (h_eventually_hyp_18 _ a ha), h_step_hyp_50952 _ (h_eventually_hyp_18 _ b hb)]
      simp only [constL]
      split_ifs <;> push_cast <;> simp
    have h_coeff_hyp_56 : IsPrimePrimeLePred.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_dvd_hyp_170]
    have h_coeff_hyp_68 : PolynomialRingsStruct384.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_lt_hyp_2012]
    have h_eq_hyp_3238 : c' γ t = ((h_step_hyp_21502 (red γ) : L) : ℂ) := h_step_hyp_796 γ t
    rw [h_mem_hyp_3536 γ]
    simp only [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, core_arithmetic_eq_lem_23628,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        ite_eq_left le_rfl,
        Nat.sub_self, coeff_eq_lem_570, PowerSeries.coeff_map, map_add, h_coeff_hyp_56, h_coeff_hyp_68, ← h_coeff_eq_hyp_34,
        h_eq_hyp_3238]
      simp only [map_one, Int.cast_one, smul_eq_mul, one_mul, mul_one]
      rw [h_step_hyp_52304, h_step_hyp_33422]
      push_cast
      ring
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, polynomial_rings_le_of_mvpoly_poly_lem_152 i hi,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
        ite_eq_right (not_le.mpr hi)]
      ring
  have h_step_hyp_9634 : ∀ γ : SL(2, ℤ), ∃ (r' : ℕ) (u : L), v u = 1 ∧
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff r' = u ∧
      ∀ i < r', (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := fun γ =>
    ⟨p * r, _, val_fld_4140 (red γ), (h_step_hyp_5516 γ).1, (h_step_hyp_5516 γ).2⟩
  have hθ : contDef_28 κ s τ =
      (fun y : Fin 3 → ZMod p => matrixDef_484 κ τ y * ModularForm.eta τ ^ s) := rfl
  have hf1 : f 1 τ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 := congrFun witt_subspace_eq_zero_lem_174 z
    rw [Finset.sum_apply] at h0
    have h2 : red 1 = 1 := map_one _
    have : ∑ h ∈ S, matrixZmodDef_28 ρ (h * red 1) (contDef_28 κ s τ) z = 0 := by
      simp only [h2, mul_one, hθ, core_arithmetic_eq_of_matrix_prime_lem_24]
      rw [← Finset.sum_mul, h0, Pi.zero_apply, zero_mul]
    rw [this, mul_zero]
  have hg0 : g₀ τ = 0 := by rw [hg₀]; exact hf1
  have h_step_hyp_37758 : φ j ≠ 0 := fun h => h_ne_zero_hyp_1214 (by ext; simp [combinatoricsGraphDef_230, h])
  have h_eq_hyp_322 : IsCoreArithmeticEqPred2394 * ModularForm.E₄ τ ^ (3 * (p - 1)) =
      φ x * ModularForm.discriminant τ ^ (p - 1) := by
    have hs : IsCoreArithmeticEqPred2394 = φ x / φ j ^ (p - 1) := by simp [IsCoreArithmeticEqPred2394, polynomialRingsDef_94, abelianHeightsDef_238, combinatoricsGraphDef_230]
    rw [hs, pow_mul, ← hj, mul_pow]
    field_simp
  have h_step_hyp_40042 : Φ τ = 0 := by
    have h := congrFun h_step_hyp_19410 τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at h
    rw [h, hg0, h_step_hyp_5184, h_step_hyp_20682, h_mem_hyp_674 a τ ha, h_mem_hyp_674 b τ hb, zero_pow (by positivity), pow_add]
    linear_combination
      (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m')) * h_eq_hyp_322 +
        (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m') *
          ModularForm.discriminant τ ^ (p - 1)) * hx
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  set μ : ℂ := (ModularForm.discriminant τ)⁻¹ ^ ((12 : ℕ) : ℂ)⁻¹ with hμ
  have h_step_hyp_3076 : μ ^ 12 = (ModularForm.discriminant τ)⁻¹ := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at h_step_hyp_3076
    exact (inv_ne_zero hΔ) h_step_hyp_3076.symm
  have hjc : (combinatoricsGraphDef_230 : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 := by
    rw [h_step_hyp_3076, ← hj]
    change φ j = _
    field_simp
  have hDL : ((1 : L) : ℂ) = μ ^ 12 * ModularForm.discriminant τ := by
    rw [h_step_hyp_3076, inv_mul_cancel₀ hΔ]
    simp
  exact (hInt p (p * k) Φ L v τ μ combinatoricsGraphDef_230 1 hp1.le core_arithmetic_eq_lem_15176 hμ0 hjc hDL h_step_hyp_40776).2
    (by rw [AbsoluteValue.map_one]; exact h_eq_zero_hyp_56) h_step_hyp_9634 h_step_hyp_40042

end Corollaries
