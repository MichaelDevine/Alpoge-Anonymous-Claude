import Proofs.PolynomialRings.PolynomialRingsNs1992InjEq112
import Proofs.WittSubspace.WittSubspaceNs940AbsPred40

noncomputable section

namespace ExplicitBounds.MatrixLinearNs1664

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem coeff_eq_of_mvpoly_poly_lem_318 [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  have : CharP (CoreArithmeticNs16 K fun _ : ι => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoreArithmeticNs16 K fun _ : ι => n) p := ExpChar.prime Fact.out
  have h : (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoreArithmeticNs16 K fun _ : ι => n) p (n - 1)).comp
        (WittVector.constantCoeff.comp (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp [iterateFrobenius_def, IsPolynomialRingsExistsPred102]
  exact RingHom.congr_fun h F

private def primeDef_154 (m : ℕ) (l : ι) : ConvexMeasureNs106 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem coeff_eq_lem_88 (m : ℕ) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 = X (primeDef_154 m l) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem artin_galois_eq_lem_908 (m : ℕ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) = X (primeDef_154 m l) ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, coeff_eq_lem_88, Nat.add_sub_cancel]

private theorem artin_galois_eq_lem_9524 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * val_iff_lem_160 p (primeDef_154 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, primeDef_154, Nat.cast_pow, zero_add, pow_succ]
  field_simp

theorem coeff_mem_lem_30 (m : ℕ) {κ : Type} (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => m + 1)) (k : ℕ)
    (i : κ) (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ Arithmetic2.submoduleAbsDef_20 p K (m + 1) k r := by
  have hd : deg_ne_lem p (1 : κ → ℝ) (Finsupp.single (primeDef_154 m i) (p ^ m)) = 1 := by
    rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
    exact artin_galois_eq_lem_9524 m 1 i
  have hs : ∀ a ∈ (X (primeDef_154 m i) ^ p ^ m : CoreArithmeticNs16 K fun _ : κ => m + 1).support,
      a = Finsupp.single (primeDef_154 m i) (p ^ m) := fun a ha => by
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (primeDef_154 m i) ^ p ^ m,
    Submodule.mem_inf.2 ⟨supp_iff_lem_72.2 fun a ha => ?_, supp_iff_lem_50.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (primeDef_154 m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem tot_deg_mem_of_mvpoly_poly_lem (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K F ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine supp_iff_lem_50.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_12 (f := primeDef_154 m)
    (e := fun _ => p ^ m) (fun l => artin_galois_eq_lem_908 m l) hb
  have hw : deg_ne_lem p τ (PolynomialRingsNs1992.up (primeDef_154 m) (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialRingsNs1992.witt_subspace_eq_lem_2628 (fun l => artin_galois_eq_lem_9524 m τ l) a
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by exact_mod_cast le_totalDegree ha
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, t₀ * a l :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ ≤ t₀ * F.totalDegree := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle ht

theorem witt_subspace_eq_of_mvpoly_poly_lem_308 [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (wittDef_82 p K z) (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K F) =
      eval (fun l => (z l : K)) F := by
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [← AlgHom.comp_apply, IsPolynomialRingsExistsPred102, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [coeff_eq_lem_88, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  change WittVector.constantCoeff (z l : WittVector p K) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

theorem artin_galois_exists_lem_92 : WittSubspaceNs940.IsMvpolyPolyPrimeLePred22 := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => coeff_eq_of_mvpoly_poly_lem_318 (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => tot_deg_mem_of_mvpoly_poly_lem m F τ t₀ ht hτ, fun F z => witt_subspace_eq_of_mvpoly_poly_lem_308 m F z⟩
  rw [Nat.add_sub_cancel]
  exact coeff_mem_lem_30 m r k i hk

end ExplicitBounds.MatrixLinearNs1664
