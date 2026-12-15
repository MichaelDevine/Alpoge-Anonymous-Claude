module
public import Proofs.WittSubspace.ArtinGaloisNs2402WittMvpoly6
public import Proofs.MatrixLinear.WittSubspaceNs344MatrixLinearLe
public import Proofs.PolynomialRings.PolynomialRingsNs1992InjEq112

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

namespace ArtinGaloisFrobeniusNs2

section primePrimeDef_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def primeDef_154 (m : ℕ) (l : ι) : ConvexMeasureNs106 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_eq_lem_88 (m : ℕ) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 = X (primeDef_154 m l) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem artin_galois_eq_lem_908 (m : ℕ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) = X (primeDef_154 m l) ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, coeff_eq_lem_88, Nat.add_sub_cancel]
  try rfl

theorem artin_galois_eq_lem_3178 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * val_iff_lem_160 p (primeDef_154 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, primeDef_154, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem tot_deg_mem_of_mvpoly_poly_lem (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K F ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine supp_iff_lem_50.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_12
    (f := fun l => (primeDef_154 m l)) (e := fun _ => p ^ m)
    (fun l => artin_galois_eq_lem_908 m l) hb
  have hw : deg_ne_lem p τ (PolynomialRingsNs1992.up (fun l => (primeDef_154 m l))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialRingsNs1992.witt_subspace_eq_lem_2628 (fun l => artin_galois_eq_lem_3178 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end primePrimeDef_18

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittCoeffDef_6 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_68 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittCoeffDef_6 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eq_of_mvpoly_lem_24 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittCoeffDef_6 (CoreArithmeticNs16 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y l)) P) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (rename y (map (wittCoeffDef_6 K m) P)) := by
  have h : (wittCoeffDef_6 (CoreArithmeticNs16 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y l)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (wittCoeffDef_6 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, coeff_eq_of_witt_lem_68, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, IsPolynomialRingsExistsPred102, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', coeff_eq_of_witt_lem_68, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem artin_galois_prop_of_witt_mvpoly_lem_10 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    coeffDef_64 p K (m + 1) (β := β) den = IsPolynomialRingsExistsPred102 p _ K (rename Sum.inl (map (wittCoeffDef_6 K m) den)) := by
  rw [← witt_eq_of_mvpoly_lem_24 m Sum.inl den, coeff_eq_of_witt_lem_68, coeffDef_64, wittMvpolyPolyDef_6, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem witt_mvpoly_poly_le_lem_4 {α β : Type} (n : ℕ) (a : α) : coeffDef_60 p K n (β := β) a = IsPolynomialRingsExistsPred102 p _ K (X (.inl a)) := by
  rw [coeffDef_60, IsPolynomialRingsExistsPred102, aeval_X]

theorem tot_deg_le_of_mvpoly_poly_lem_326 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem witt_subspace_mem_lem_518 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p _ K τ (τ l) := by
  have h := tot_deg_mem_of_mvpoly_poly_lem (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius


section coreArithmeticDef_2934
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem sum_prod_mem_lem_224 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → CoreArithmeticNs16 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (b i)) : ∏ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact witt_subspace_mem_lem_580 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact witt_subspace_mem_lem_190 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem matrix_linear_mem_of_mvpoly_poly_lem_128 {M : Submodule K (CoreArithmeticNs16 K dep)} {x y : CoreArithmeticNs16 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ IsSubmoduleAbsLePred p dep K 1 c)
    (hy : y ∈ IsSubmoduleAbsLePred p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * IsSubmoduleAbsLePred p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ IsSubmoduleAbsLePred p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine matrix_linear_le_lem_2256 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hx i) (abs_mem_lem_232 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem prod_eq_lem_40 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → CoreArithmeticNs16 K dep) (j : ι') (y : CoreArithmeticNs16 K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self]
  have h_prod_mem_hyp_4 : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
      ∏ i ∈ Finset.univ.erase j, g i * z i :=
    fun w => Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h_prod_mem_hyp_4, h_prod_mem_hyp_4]
  ring

theorem artin_galois_mem_of_submodule_prod_lem {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (CoreArithmeticNs16 K dep))
    (N Z : Submodule K (CoreArithmeticNs16 K dep)) (g : ι' → CoreArithmeticNs16 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ IsSubmoduleAbsLePred p dep K 1 c₁) (hg : ∀ i, g i ∈ IsSubmoduleAbsLePred p dep K 1 c₂)
    (IsConvexMeasureExistsPred82 : ∀ q : ι' → CoreArithmeticNs16 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → CoreArithmeticNs16 K dep, (∀ i, z i ∈ IsSubmoduleAbsLePred p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * IsSubmoduleAbsLePred p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine matrix_linear_mem_of_submodule_lem_104 (by simpa using hA) (Submodule.mem_sup_left (IsConvexMeasureExistsPred82 z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ h_step_hyp_3496 hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ IsSubmoduleAbsLePred p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := sum_prod_mem_lem_224 Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine witt_subspace_mem_lem_190 (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact witt_subspace_mem_lem_580 hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (h_step_hyp_3496 j (Finset.mem_insert_self j S)) (fun v core_arithmetic_eq_lem_15176 b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← prod_eq_lem_40]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact h_step_hyp_3496 i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine matrix_linear_mem_of_submodule_lem_132 le_rfl ?_ (matrix_linear_mem_of_submodule_lem_122 h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            matrix_linear_mem_of_submodule_lem_132 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine matrix_linear_mem_of_submodule_lem_132 le_rfl ?_ (matrix_linear_mem_of_submodule_lem_122 h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← prod_eq_lem_40, Function.update_eq_self]
    rw [e]
    exact key

theorem prod_mem_of_submodule_lem_6 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (CoreArithmeticNs16 K dep))
    (N Z : Submodule K (CoreArithmeticNs16 K dep)) (g z : ι' → CoreArithmeticNs16 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ IsSubmoduleAbsLePred p dep K 1 c₁) (hg : ∀ i, g i ∈ IsSubmoduleAbsLePred p dep K 1 c₂)
    (IsConvexMeasureExistsPred82 : ∀ q : ι' → CoreArithmeticNs16 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * IsSubmoduleAbsLePred p dep K 1 c) (hz₁ : ∀ i, z i ∈ IsSubmoduleAbsLePred p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := artin_galois_mem_of_submodule_prod_lem V N Z g hc hc₁ hc₂ hV hg IsConvexMeasureExistsPred82 Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine matrix_linear_mem_of_submodule_lem_132 le_rfl (le_of_eq ?_) h
  ring
end coreArithmeticDef_2934


end ArtinGaloisFrobeniusNs2

open ArtinGaloisFrobeniusNs2 in
theorem artin_galois_exists_lem_172 : IsWittSubspaceEqPred1050 := by
  intro core_arithmetic_eq_lem_14920 primePrimeDef_18 d N n k a a' κ E hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _
    den num e u mon τ γ' t γ G hden hτ h_step_hyp_14332 h_le_hyp_8336 => ?_⟩
  have hc : ((d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 : ℕ) : ℝ) ≤ k' :=
    Nat.cast_le.2 hk'
  push_cast at hc
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_hyp_4904 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h_le_hyp_8370 : (0 : ℝ) ≤ E * N := by positivity
  have h_le_hyp_15348 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
  have h_le_hyp_11084 : (0 : ℝ) ≤ a' * κ := by positivity
  have hbound : ∀ x : ℝ, x ≤ 2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ →
      (d : ℝ) * x ≤ d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_left hx core_arithmetic_exists_lem_828]
  have schemes_curves_mem_lem_272 : 1 ≤ k' := le_trans (Nat.le_add_left 1 _) hk'
  have h_le_hyp_916 : k ≤ k' := le_trans (by omega) hk'
  have hb := primePrimeDef_18 p K α β σ μ (m + 1) d k' a E den num e u mon (Nat.succ_pos m) schemes_curves_mem_lem_272
  have pf := fun i : Fin d => (core_arithmetic_eq_lem_14920 p K (m + 1)).2.2.2.1 (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))
    fun x y hxy => Sum.inl_injective (Prod.ext_iff.1 hxy).1
  choose 𝒳 h_step_hyp_7792 h_step_hyp_2660 h_step_hyp_25744 h infPlaceFinPlaceDiscrDef hhom h_step_hyp_30048 using h_step_hyp_14332
  have h_step_hyp_55810 : ∀ i : Fin d, ∀ x ∈ submoduleAbsDef_20 p K (m + 1) k (rel p K (m + 1) (den i) (num i)) * IsSubmoduleAbsLePred p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) x ∈
        submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon) * IsSubmoduleAbsLePred p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul] at h1
    have hdl : (IsSubmoduleAbsLePred p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap ≤ IsSubmoduleAbsLePred p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul ((hb i).2.2.2 k h_le_hyp_916 ha) (hdl hb')) h1
  have h_mem_hyp_1764 : ∀ i : Fin d, ∀ x ∈ (𝒳 i ⊔ submoduleAbsDef_20 p K (m + 1) k (rel p K (m + 1) (den i) (num i))) * IsSubmoduleAbsLePred p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) x ∈
        ((𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap ⊔
          submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon)) * IsSubmoduleAbsLePred p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul, Submodule.map_sup] at h1
    have hdl : (IsSubmoduleAbsLePred p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap ≤ IsSubmoduleAbsLePred p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul (sup_le_sup le_rfl ((hb i).2.2.2 k h_le_hyp_916) ha) (hdl hb')) h1
  have h_step_hyp_16102 : ∀ i : Fin d, wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i =
      IsPolynomialRingsExistsPred102 p _ K (rename (fun l => ((.inl (.inl l) : MvpolyPolyAbsStruct α β μ), i)) (map (wittCoeffDef_6 K m) (den i))) := by
    intro i
    rw [← witt_eq_of_mvpoly_lem_24, wittMvpolyPolyDef_86, Nat.add_sub_cancel]
    rfl
  have h_step_hyp_57626 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))
      (coeffDef_64 p K (m + 1) (β := β) (den i)) = wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i := by
    intro i
    rw [artin_galois_prop_of_witt_mvpoly_lem_10, (pf i).2.2.2.1, rename_rename, h_step_hyp_16102]
    rfl
  have h_step_hyp_17962 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))
      (coeffDef_60 p K (m + 1) (β := β) u) = IsPolynomialRingsExistsPred102 p _ K (X ((.inl (.inl u) : MvpolyPolyAbsStruct α β μ), i)) := by
    intro i
    rw [witt_mvpoly_poly_le_lem_4, (pf i).2.2.2.1, rename_X]
  have matrix_linear_eq_of_matrix_lem_1334 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))
      (IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) (h i))) = wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e (h i) i := by
    intro i
    rw [(pf i).2.2.2.1, rename_rename]
    rfl
  have h_step_hyp_27370 : ∀ l : MvpolyPolyAbsStruct α β μ × Fin d, IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => m + 1) K (X l) ∈
      IsSubmoduleAbsLePred p _ K 1 1 := fun l => witt_subspace_mem_lem_518 m 1 l zero_le_one
  have hδ : ∀ i : Fin d, wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i ∈ IsSubmoduleAbsLePred p _ K 1 N := by
    intro i
    rw [h_step_hyp_16102]
    refine matrix_linear_le_lem_2256 ?_ (tot_deg_mem_of_mvpoly_poly_lem m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((tot_deg_le_of_mvpoly_poly_lem_326 _ _).trans (hden i))
  have hf : ∀ i : Fin d, wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e (h i) i ∈ IsSubmoduleAbsLePred p _ K 1 κ := by
    intro i
    refine matrix_linear_le_lem_2256 ?_ (tot_deg_mem_of_mvpoly_poly_lem m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((hhom i).totalDegree_le)
  have hcong : ∀ (i : Fin d), ∀ q ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap,
      wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q ∈
        (Submodule.span K {wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 2 i} ⊔
          submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon)) *
          IsSubmoduleAbsLePred p _ K 1 (2 * E * (N + 1) + a + E + k : ℝ) := by
    intro i q hq
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨B, hB, h_step_hyp_18422⟩ := h_step_hyp_25744 i Q hQ
    have h_eq_hyp_2940 := h_step_hyp_55810 i _ h_step_hyp_18422
    rw [map_mul, map_pow, map_sub, map_mul, map_pow, h_step_hyp_57626, h_step_hyp_17962] at h_eq_hyp_2940
    have hq' := (pf i).1 1 k Q (h_step_hyp_7792 i hQ)
    have hB' := (pf i).1 1 k B hB
    have hg : wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ∈ IsSubmoduleAbsLePred p _ K 1 (N + 1 : ℝ) :=
      matrix_linear_le_lem_2256 (by linarith) (h_step_hyp_27370 _)
    have h_step_hyp_48538 : wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 0 i * wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i ∈
        IsSubmoduleAbsLePred p _ K 1 (N + 1 : ℝ) := matrix_linear_le_lem_2256 (le_of_eq (by ring)) (witt_subspace_mem_lem_190 (h_step_hyp_27370 _) (hδ i))
    have h1 := matrix_linear_mem_of_mvpoly_poly_lem_128 (by linarith) hg h_step_hyp_48538 (hb i).1 E
    have hU := (hb i).2.1
    have e1 : wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E *
          pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) Q =
        wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 2 i *
            pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) B +
          ((wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
              (wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 0 i * wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) Q +
            wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i ^ E *
                (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) Q -
                  IsPolynomialRingsExistsPred102 p _ K (X ((.inl (.inl u) : MvpolyPolyAbsStruct α β μ), i)) ^ a *
                    pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) B) *
              wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 0 i ^ E +
            -(wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
                (wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 0 i * wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              (IsPolynomialRingsExistsPred102 p _ K (X ((.inl (.inl u) : MvpolyPolyAbsStruct α β μ), i)) ^ a *
                pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) B) +
            -(wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 2 i -
                IsPolynomialRingsExistsPred102 p _ K (X ((.inl (.inl u) : MvpolyPolyAbsStruct α β μ), i)) ^ a *
                  wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i)) B) := by
      ring
    rw [AlgHom.toLinearMap_apply, e1]
    refine add_mem (matrix_linear_mem_of_submodule_lem_132 le_sup_left (by linarith)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hB')) (matrix_linear_mem_of_submodule_lem_132 le_sup_right le_rfl ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact matrix_linear_mem_of_submodule_lem_132 le_rfl (by linarith) (matrix_linear_mem_of_submodule_lem_122 h1 hq')
    · exact matrix_linear_mem_of_submodule_lem_132 le_rfl (by linarith) (matrix_linear_mem_of_submodule_lem_122 h_eq_hyp_2940 (abs_mem_lem_232 (h_step_hyp_27370 _) E))
    · exact matrix_linear_mem_of_submodule_lem_132 le_rfl (by linarith)
        (matrix_linear_mem_of_submodule_lem_122 (neg_mem h1) (witt_subspace_mem_lem_190 (abs_mem_lem_232 (h_step_hyp_27370 _) a) hB'))
    · exact matrix_linear_mem_of_submodule_lem_132 le_rfl (by linarith)
        (matrix_linear_mem_of_submodule_lem_122 (matrix_linear_mem_of_submodule_lem_104 le_rfl (neg_mem hU)) hB')
  have IsConvexMeasureExistsPred82 : ∀ q : Fin d → MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin d), (∀ i, q i ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap) →
      ∏ i, wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        log_exp_le_of_norm_lem_12 p K (m + 1) k' den num e u a E mon τ γ G 1 := by
    intro q hq
    have h_step_hyp_58130 : ∀ i, q i ∈ IsSubmoduleAbsLePred p _ K 1 k := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 1 k Q (h_step_hyp_7792 i hQ)
    have h_step_hyp_35594 : ∀ i, q i ∈ IsSubmoduleAbsLePred p _ K (fun l : MvpolyPolyAbsStruct α β μ × Fin d => τ l.1) γ' := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 _ γ' Q (h_step_hyp_2660 i hQ)
    have h1 : ∏ i, wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈ IsSubmoduleAbsLePred p _ K 1 k' := by
      have := sum_prod_mem_lem_224 Finset.univ (fun i => wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * 1 + k : ℝ)) fun i _ => witt_subspace_mem_lem_190 (abs_mem_lem_232 (h_step_hyp_27370 _) E) (h_step_hyp_58130 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact matrix_linear_le_lem_2256 (by linarith [hbound (E * 1 + k) (by linarith)]) this
    have h2 : ∏ i, wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        IsSubmoduleAbsLePred p _ K (fun l : MvpolyPolyAbsStruct α β μ × Fin d => τ l.1) (γ 0) := by
      have := sum_prod_mem_lem_224 Finset.univ (fun i => wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * τ (.inr (.inl 1)) + γ' : ℝ)) fun i _ => witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_518 m
          (fun l : MvpolyPolyAbsStruct α β μ × Fin d => τ l.1) ((.inr (.inl 1) : MvpolyPolyAbsStruct α β μ), i) (hτ _).1) E) (h_step_hyp_35594 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine matrix_linear_le_lem_2256 ?_ this
      linarith [h_le_hyp_8336, show (d : ℝ) * (E * τ (.inr (.inl 1)) + γ') = d * (γ' + E * τ (.inr (.inl 1))) by ring]
    have hZ' : ∀ q' : Fin d → MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin d),
        (∀ i, q' i ∈ Submodule.span K {wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 2 i}) →
        ∏ i, (fun _ => (1 : MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin d))) i * q' i ∈
          Submodule.span K {∏ i, wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 2 i} := by
      intro q' hq'
      choose c hc' using fun i => Submodule.mem_span_singleton.1 (hq' i)
      refine Submodule.mem_span_singleton.2 ⟨∏ i, c i, ?_⟩
      simp only [one_mul, ← hc', smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    have h3 := prod_mem_of_submodule_lem_6 (fun i => Submodule.span K {wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 2 i})
      (submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon))
      (Submodule.span K {∏ i, wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 2 i}) (fun _ => 1)
      (fun i => wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
      (c := 2 * E * (N + 1) + a + E + k) (c₁ := E + k + 1) (c₂ := 0) (by linarith) (by linarith) le_rfl
      (fun i => (Submodule.span_singleton_le_iff_mem _ _).2 (matrix_linear_le_lem_2256 (by linarith) (h_step_hyp_27370 _)))
      (fun _ => witt_subspace_mem_lem_580 le_rfl) hZ' (fun i => hcong i (q i) (hq i))
      (fun i => matrix_linear_le_lem_2256 (by linarith) (witt_subspace_mem_lem_190 (abs_mem_lem_232 (h_step_hyp_27370 _) E) (h_step_hyp_58130 i)))
    simp only [one_mul, Fintype.card_fin] at h3
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simp only [norm_iff_lem, ite_true, pow_one]
    exact matrix_linear_mem_of_submodule_lem_132 le_sup_left
      (by linarith [hbound (2 * E * (N + 1) + a + E + k + (E + k + 1) + 0) (by linarith)]) h3
  have h_eq_hyp_2870 := prod_mem_of_submodule_lem_6
    (fun i => (𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap)
    (submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon))
    (log_exp_le_of_norm_lem_12 p K (m + 1) k' den num e u a E mon τ γ G 1)
    (fun i => wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E)
    (fun i => wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i ^ E *
      wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a')
    (c := k) (c₁ := E * N + a' * κ + k) (c₂ := E) core_arithmetic_exists_lem_758 (by positivity) h_step_hyp_4904
    (fun i => by
      rintro _ ⟨Q, hQ, rfl⟩
      exact matrix_linear_le_lem_2256 (by linarith) ((pf i).1 1 k Q (h_step_hyp_7792 i hQ)))
    (fun i => matrix_linear_le_lem_2256 (le_of_eq (mul_one _)) (abs_mem_lem_232 (h_step_hyp_27370 _) E)) IsConvexMeasureExistsPred82
    (fun i => by
      have := h_mem_hyp_1764 i _ (h_step_hyp_30048 i)
      rwa [map_mul, map_pow, map_pow, h_step_hyp_57626, matrix_linear_eq_of_matrix_lem_1334] at this)
    (fun i => matrix_linear_le_lem_2256 (by linarith) (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hδ i) E) (abs_mem_lem_232 (hf i) a')))
  refine ⟨h, fun i => ⟨infPlaceFinPlaceDiscrDef i, hhom i⟩, ?_⟩
  have heq : prodWittMvpolyDef (β := β) (μ := μ) p K (m + 1) den E *
      ∏ i, wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' =
      ∏ i, wittMvpolyPolyDef_44 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * (wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i ^ E *
        wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a') := by
    rw [prodWittMvpolyDef, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [heq]
  rw [Fintype.card_fin] at h_eq_hyp_2870
  refine matrix_linear_mem_of_submodule_lem_132 le_rfl ?_ h_eq_hyp_2870
  push_cast
  linarith [hbound (k + (E * N + a' * κ + k) + E) (by linarith)]

end Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
