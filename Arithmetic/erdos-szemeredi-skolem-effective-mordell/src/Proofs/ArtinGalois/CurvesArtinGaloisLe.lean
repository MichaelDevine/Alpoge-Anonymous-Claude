module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisMem
import Proofs.ArtinGalois.CoreArithmeticNs3454PolynomialRingsDvd
import Proofs.CombinatoricsGraph.CoreArithmeticNs3454DetNatDeg
import Proofs.CoreArithmetic.CoreArithmeticNs3454ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

open Arithmetic2.CoreArithmeticNs3454 Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs1018 in
private theorem artin_galois_le_lem_1634 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} {n : ℕ} (hC : MatrixLinearNs232 F K) (hM : Corollaries.Curves.IsModel G t y)
    (IsPolyCoeffNatDegLePred6 : DegreeLe G n) : genus F K ≤ n * (2 * n ^ 2 + 1) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := artin_galois_eq_lem_5640 hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : ArtinGaloisStruct84 F K := artin_galois_prop_lem_1396 hC hM
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have h_inj_hyp_58 := transcendental_iff_injective.1 ht
  have h_ne_zero_hyp_1506 : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have h_ne_zero_hyp_500 : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_ne_zero_hyp_1506
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _
      (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have h_ne_zero_hyp_1224 : aeval t G.leadingCoeff ≠ 0 := fun h ↦ h_ne_zero_hyp_500 (h_inj_hyp_58 (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := artin_galois_prop_lem_2118 ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    artin_galois_eq_lem_4248 (hmem _) h_ne_zero_hyp_1224 (artin_galois_eq_lem_810 hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have prop_fld_1244 : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have h_tot_deg_le_hyp_56 : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, h_lt_hyp_516, hlt⟩ := convex_measure_eq_lem_4896 hK ht
  have h_eq_hyp_8842 : ∀ w ∈ Corollaries.Curves.core_arithmetic_eq_lem_2900 F K, δ ^ 2 * lt w ∈ IsAbsMemPred44 F K t :=
    fun w hw O hO h_mem_hyp_2992 ↦ deriv_mem_lem ht hzint hgen lt h_lt_hyp_516 hw hO h_mem_hyp_2992
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2
      (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨IsSubmoduleAbsExistsPred58, h_step_hyp_32658, -⟩ := convex_measure_eq_lem_4896 hK hu
  have h_step_hyp_24056 : IsSubmoduleAbsExistsPred58 (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) =
        t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ matrix_linear_exists_lem_1318, Derivation.map_one_eq_zero]
    have h1 := congrArg IsSubmoduleAbsExistsPred58 h0
    rw [map_zero, map_add, map_smul, map_smul, h_step_hyp_32658, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * IsSubmoduleAbsExistsPred58 (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc IsSubmoduleAbsExistsPred58 (KaehlerDifferential.D F K t)
        = t * (t⁻¹ * IsSubmoduleAbsExistsPred58 (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, IsSubmoduleAbsExistsPred58 w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, h_step_hyp_24056, smul_eq_mul, mul_comm]
  have h_step_hyp_30938 : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    matrix_linear_exists_lem_1318 (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have h_le_hyp_15204 : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ h_step_hyp_30938)
  set θ := c • z with hθ
  have h_step_hyp_9248 : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← h_le_hyp_15204]; rfl
  have h_step_hyp_11984 : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := artin_galois_prop_lem_2118 hu (IsCoeffNatDegSumNeZeroPred n G)
      (by rw [artin_galois_eq_of_coeff_nat_deg_lem_8 matrix_linear_exists_lem_1318 IsPolyCoeffNatDegLePred6.2, hM.root, zero_div])
    rw [artin_galois_eq_lem_2224 h_ne_zero_hyp_1506,
      artin_galois_eq_of_nat_deg_lem_8 (p := G.leadingCoeff) matrix_linear_exists_lem_1318 (IsPolyCoeffNatDegLePred6.2 G.natDegree)] at h
    rw [h_step_hyp_9248, hz]
    convert h using 1
    field_simp
  have h_step_hyp_40404 : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [h_step_hyp_9248]
    exact artin_galois_eq_lem_4248 (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with prop_fld_1140
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := deriv_nat_deg_eq_lem (minpoly F⟮t⟯ z) c z
    rw [← h1, h_tot_deg_le_hyp_56] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [h_le_hyp_15204] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ matrix_linear_exists_lem_1318
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ Corollaries.Curves.core_arithmetic_eq_lem_2900 F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ IsAbsMemPred42 F K t := by
    intro w hw O hO h_mem_hyp_2992
    have h_step_hyp_35052 : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left h_mem_hyp_2992
    have h := deriv_mem_lem_22 hu heq h_step_hyp_11984 h_step_hyp_40404 IsSubmoduleAbsExistsPred58 h_step_hyp_32658 hw hO h_step_hyp_35052
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := IsPolyCoeffNatDegLePred6.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 :=
      ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have deriv_coeff_nat_deg_le_lem_6 : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [deriv_coeff_nat_deg_le_lem_6]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * IsSubmoduleAbsExistsPred58 w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem h_step_hyp_35052 j))
  obtain ⟨m₁, e, he1, matrix_linear_eq_lem_6442, h_eq_hyp_1590⟩ := artin_galois_eq_lem_6992 F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, h_step_hyp_44570⟩ := artin_galois_eq_lem_3046 F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 matrix_linear_eq_lem_6442.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, h_step_hyp_26672⟩ := matrix_det_ne_zero_lem_30 matrix_linear_eq_lem_12400 F K hK t ht m₂ e f he1 matrix_linear_eq_lem_6442 h_eq_hyp_1590 hf1 hf2 h_step_hyp_44570
  obtain ⟨ω', d', l₀, hnb⟩ := matrix_linear_eq_lem_6992 core_arithmetic_eq_lem_2534 F K hK t ht m₂ ω d h_step_hyp_26672
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have h_step_hyp_21130 : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, h_step_hyp_21130]
  have h_step_hyp_46074 : ∀ x ∈ IsAbsMemPred44 F K t, x * (t ^ M)⁻¹ ∈ IsAbsMemPred42 F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', polynomial_rings_eq_lem_496, hab, h_step_hyp_57044⟩ := (hnb.inf _).1 hx'
    have h_norm_lt_hyp_2 : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [h_norm_lt_hyp_2] at h_step_hyp_57044
    have h_step_hyp_27416 : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, h_step_hyp_21130]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l =
          x * (t ^ M)⁻¹ := by
        rw [h_step_hyp_57044]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, h_step_hyp_21130]
        ring
      rw [e1, e2]
    have matrix_linear_eq_lem_10524 := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at matrix_linear_eq_lem_10524
    rw [hcoe, hcoe, hcoe, h_step_hyp_21130] at matrix_linear_eq_lem_10524
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ polynomial_rings_eq_lem_496 l (h_inj_hyp_58 (h.trans (map_zero _).symm))
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply h_inj_hyp_58
      simp only [map_mul, map_pow, aeval_X]
      field_simp at matrix_linear_eq_lem_10524
      linear_combination matrix_linear_eq_lem_10524
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), h_step_hyp_27416.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at matrix_linear_eq_of_mvpoly_poly_lem_444
      exact mul_ne_zero (mul_ne_zero hp0 (polynomial_rings_eq_lem_496 l)) (pow_ne_zero _ X_ne_zero) matrix_linear_eq_of_mvpoly_poly_lem_444
    have h1 := congrArg natDegree matrix_linear_eq_of_mvpoly_poly_lem_444
    rw [natDegree_mul (mul_ne_zero hp0 (polynomial_rings_eq_lem_496 l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (polynomial_rings_eq_lem_496 l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have h_eq_hyp_2454 : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply,
          algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ prop_fld_1244), zero_smul]
  have hrange : ∀ w ∈ Corollaries.Curves.core_arithmetic_eq_lem_2900 F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using h_step_hyp_46074 _ (h_eq_hyp_8842 w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : Corollaries.Curves.core_arithmetic_eq_lem_2900 F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc Corollaries.Curves.genus F K = Module.finrank F (Corollaries.Curves.core_arithmetic_eq_lem_2900 F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := h_eq_hyp_2454
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact IsPolyCoeffNatDegLePred6.1

private theorem abs_le_lem_2312 (n : ℕ) : n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ 4 := by
          nlinarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3)]
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem artin_galois_le_lem_2796 {G G' : ℕ → ℕ} (hL : Arithmetic2.V.EffectiveForm.Lift G G') (n : ℕ) :
    n ^ 2 * (2 * n - 1) ≤ G' n ∧ n * (2 * n ^ 2 + 1) ≤ G' n := by
  have coreArithmeticDef_2274 : id ≤ G := fun x =>
    calc x ≤ x + 2 := Nat.le_add_right x 2
      _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G x := hL.1.2 x
  have hG : n * (2 * n ^ 2 + 1) ≤ G' n :=
    calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := abs_le_lem_2312 n
      _ ≤ G n := hL.1.2 n
      _ ≤ G^[98] (G n) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G n)
      _ = G^[99] n := (Function.iterate_succ_apply G 98 n).symm
      _ ≤ G' n := hL.2 n
  refine ⟨le_trans ?_ hG, hG⟩
  calc n ^ 2 * (2 * n - 1) ≤ n ^ 2 * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n * (2 * n ^ 2) := by ring
    _ ≤ n * (2 * n ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem artin_galois_eq_lem_4648 : IsArtinGaloisEqPred446 := by
  intro _ G G' hL k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h_step_hyp_33510, hgen⟩ := artin_galois_le_lem_2796 hL n
  refine ⟨fun hP => ?_, (artin_galois_le_lem_1634 hC hM hD).trans hgen⟩
  calc {p : k × k | P.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 ≠ 0} ∪
          {p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative P).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (points_2 k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
        add_le_add
          (Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs282.deriv_ncard_abs_ne_zero_lem
            Arithmetic2.CoreArithmeticNs3454.artin_galois_eq_lem_7470 hC hM hP)
          (by push_cast; exact Arithmetic2.CoreArithmeticNs3454.combinatorics_graph_eq_lem_1112 k K P t y n hM hD hP)
    _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 h_step_hyp_33510)

end Corollaries.Curves
