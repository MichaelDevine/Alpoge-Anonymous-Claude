import Proofs.ArtinGalois.MatrixLinearNs1664CoeffEqMvpoly
import Proofs.MatrixLinear.WittSubspaceNs940MatrixLinearLe
import Proofs.WittSubspace.WittSubspaceNs60SpecializePart2
import Proofs.ArtinGalois.WittSubspaceNs60WittCoeff4
import Proofs.CoreArithmetic.ExplicitBoundsWittMvpolyPoly

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial WittSubspaceNs940

section primePrimeDef_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem tot_deg_mem_of_mvpoly_poly_lem (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K F ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * F.totalDegree) :=
  ExplicitBounds.MatrixLinearNs1664.tot_deg_mem_of_mvpoly_poly_lem m F τ t₀ ht hτ

theorem witt_subspace_mem_lem_518 (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p _ K τ (τ l) := by
  simpa using tot_deg_mem_of_mvpoly_poly_lem (p := p) (K := K) m (X l) τ (τ l) hl
    fun l' hl' => by rw [vars_X, Finset.mem_singleton] at hl'; rw [hl']

end primePrimeDef_18

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittCoeffDef_14 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_76 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittCoeffDef_14 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eq_of_mvpoly_lem_44 {ι γ : Type} (m : ℕ) (y : γ → ι)
    (P : MvPolynomial γ (WittVector p K)) :
    wittCoeffDef_14 (CoreArithmeticNs16 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y l)) P) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (rename y (map (wittCoeffDef_14 K m) P)) := by
  have h : (wittCoeffDef_14 (CoreArithmeticNs16 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y l)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K).toRingHom.comp
        ((rename y).toRingHom.comp (map (wittCoeffDef_14 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, coeff_eq_of_witt_lem_76,
        WittVector.map_coeff, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, IsPolynomialRingsExistsPred102,
        aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', coeff_eq_of_witt_lem_76, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

end frobenius

section coreArithmeticDef_2934
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem sum_prod_mem_lem_224 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → CoreArithmeticNs16 K dep)
    (b : ι' → ℝ) (h : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (b i)) :
    ∏ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using matrix_linear_mem_lem_1504 (p := p) (dep := dep) (K := K) (ω := ω) le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact witt_subspace_mem_lem_190 (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem matrix_linear_mem_of_mvpoly_poly_lem_128 {M : Submodule K (CoreArithmeticNs16 K dep)} {x y : CoreArithmeticNs16 K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ IsSubmoduleAbsLePred p dep K 1 c) (hy : y ∈ IsSubmoduleAbsLePred p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
    x ^ E - y ^ E ∈ M * IsSubmoduleAbsLePred p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ IsSubmoduleAbsLePred p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine matrix_linear_le_lem_914 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hx i) (abs_mem_lem_232 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem sum_prod_mem_of_mvpoly_poly_lem_10 {ι' : Type} {M : Submodule K (CoreArithmeticNs16 K dep)} (S : Finset ι')
    (f g : ι' → CoreArithmeticNs16 K dep) {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K 1 c)
    (hg : ∀ i ∈ S, g i ∈ IsSubmoduleAbsLePred p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * IsSubmoduleAbsLePred p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * IsSubmoduleAbsLePred p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have h_step_hyp_2866 : ∏ i ∈ S, g i ∈ IsSubmoduleAbsLePred p dep K 1 (S.card * c) := by
      have := sum_prod_mem_lem_224 S g (fun _ => c) fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rw [show f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i by ring]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem (matrix_linear_mem_of_submodule_lem_152 le_rfl ?_ (matrix_linear_mem_of_submodule_lem_18
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (hf j (Finset.mem_insert_self j S))))
      (matrix_linear_mem_of_submodule_lem_152 le_rfl ?_
        (matrix_linear_mem_of_submodule_lem_18 (hfg j (Finset.mem_insert_self j S)) h_step_hyp_2866)) <;>
      · push_cast
        linarith

theorem submodule_le_lem_120 {M : Submodule K (CoreArithmeticNs16 K dep)} {y : CoreArithmeticNs16 K dep} {s t : ℝ}
    (hy : y ∈ M * IsSubmoduleAbsLePred p dep K 1 s) :
    Submodule.span K {y} * IsSubmoduleAbsLePred p dep K 1 t ≤ M * IsSubmoduleAbsLePred p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (matrix_linear_mem_of_submodule_lem_18 hy hb)

private theorem artin_galois_mem_of_submodule_prod_lem {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (CoreArithmeticNs16 K dep)) (N Z : Submodule K (CoreArithmeticNs16 K dep)) (g : ι' → CoreArithmeticNs16 K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ IsSubmoduleAbsLePred p dep K 1 c₁) (hg : ∀ i, g i ∈ IsSubmoduleAbsLePred p dep K 1 c₂)
    (IsConvexMeasureExistsPred82 : ∀ q : ι' → CoreArithmeticNs16 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → CoreArithmeticNs16 K dep, (∀ i, z i ∈ IsSubmoduleAbsLePred p dep K 1 c₁) →
      (∀ i ∈ S, z i ∈ (V i ⊔ N) * IsSubmoduleAbsLePred p dep K 1 c) → (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈
        (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  classical
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    exact matrix_linear_mem_of_submodule_lem_42 (by simpa using hA)
      (Submodule.mem_sup_left (IsConvexMeasureExistsPred82 z fun i => hz i (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro z hz₁ h_step_hyp_3496 hzV
    let IsCombinatoricsGraphLtPred14 : CoreArithmeticNs16 K dep → CoreArithmeticNs16 K dep := fun y => ∏ i, g i * Function.update z j y i
    have h_prod_mem_hyp_4 : ∀ y, IsCombinatoricsGraphLtPred14 y = y * IsCombinatoricsGraphLtPred14 1 := by
      have h : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
          ∏ i ∈ Finset.univ.erase j, g i * z i := fun w =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      intro y
      simp only [IsCombinatoricsGraphLtPred14, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h]
      ring
    have hφ : IsCombinatoricsGraphLtPred14 1 ∈ IsSubmoduleAbsLePred p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := sum_prod_mem_lem_224 Finset.univ (fun i => g i * Function.update z j 1 i)
        (fun _ => c₂ + c₁) fun i _ => witt_subspace_mem_lem_190 (hg i) (by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact matrix_linear_mem_lem_1504 hc₁
          · rw [Function.update_of_ne hij]; exact hz₁ i)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have hz : ∏ i, g i * z i = z j * IsCombinatoricsGraphLtPred14 1 := by
      rw [← h_prod_mem_hyp_4]; simp only [IsCombinatoricsGraphLtPred14, Function.update_eq_self]
    rw [hz]
    refine Submodule.mul_induction_on (C := fun y => y * IsCombinatoricsGraphLtPred14 1 ∈
        (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
      (h_step_hyp_3496 j (Finset.mem_insert_self j S)) (fun v core_arithmetic_eq_lem_15176 b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
      have h1 : v₁ * IsCombinatoricsGraphLtPred14 1 ∈
          (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
        rw [← h_prod_mem_hyp_4]
        refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hV i hv₁
          · rw [Function.update_of_ne hij]; exact hz₁ i
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact h_step_hyp_3496 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hv₁
          · rw [Function.update_of_ne hij]
            exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
      have h2 : n₁ * IsCombinatoricsGraphLtPred14 1 ∈ (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
        matrix_linear_mem_of_submodule_lem_152 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
      rw [show (v₁ + n₁) * b * IsCombinatoricsGraphLtPred14 1 = v₁ * IsCombinatoricsGraphLtPred14 1 * b + n₁ * IsCombinatoricsGraphLtPred14 1 * b by ring]
      refine add_mem (matrix_linear_mem_of_submodule_lem_152 le_rfl ?_ (matrix_linear_mem_of_submodule_lem_18 h1 hb))
        (matrix_linear_mem_of_submodule_lem_152 le_rfl ?_ (matrix_linear_mem_of_submodule_lem_18 h2 hb)) <;>
        rw [hcard] <;> linarith
    · rw [add_mul]
      exact add_mem hx hy

theorem prod_mem_of_submodule_lem_6 {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (CoreArithmeticNs16 K dep)) (N Z : Submodule K (CoreArithmeticNs16 K dep)) (g z : ι' → CoreArithmeticNs16 K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ IsSubmoduleAbsLePred p dep K 1 c₁) (hg : ∀ i, g i ∈ IsSubmoduleAbsLePred p dep K 1 c₂)
    (IsConvexMeasureExistsPred82 : ∀ q : ι' → CoreArithmeticNs16 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * IsSubmoduleAbsLePred p dep K 1 c) (hz₁ : ∀ i, z i ∈ IsSubmoduleAbsLePred p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * IsSubmoduleAbsLePred p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := artin_galois_mem_of_submodule_prod_lem V N Z g hc hc₁ hc₂ hV hg IsConvexMeasureExistsPred82 Finset.univ z hz₁
    (fun i _ => hz i) (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  exact matrix_linear_mem_of_submodule_lem_152 le_rfl (le_of_eq (by ring)) h

end coreArithmeticDef_2934

section h_step_hyp_2124
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem artin_galois_prop_of_witt_mvpoly_lem_10 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    coeffDef_18 p K (m + 1) (β := β) den =
      IsPolynomialRingsExistsPred102 p _ K (rename Sum.inl (map (wittCoeffDef_14 K m) den)) := by
  rw [← witt_eq_of_mvpoly_lem_44 m Sum.inl den, coeff_eq_of_witt_lem_76, coeffDef_18, wittMvpolyPolyDef_6,
    MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, coe_eval₂Hom]

omit [Fact p.Prime] [CharP K p] in
theorem witt_mvpoly_poly_le_lem_4 {α β : Type} (n : ℕ) (a : α) :
    coeffDef_4 p K n (β := β) a = IsPolynomialRingsExistsPred102 p _ K (X (.inl a)) := by
  rw [coeffDef_4, IsPolynomialRingsExistsPred102, aeval_X]

end h_step_hyp_2124

theorem tot_deg_le_of_mvpoly_poly_lem_326 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
