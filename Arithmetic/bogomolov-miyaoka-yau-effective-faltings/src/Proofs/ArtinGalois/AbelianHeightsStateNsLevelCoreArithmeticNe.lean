import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace ArtinGaloisLevelNs

open Polynomial IntermediateField

section Level

variable {E L : Type} [Field E] [Field L] [Algebra E L]

theorem core_arithmetic_ne_zero_lem_480 {x : L} (hx : Transcendental E x) {n : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range n, c j ≠ 0) :
    ∑ j ∈ Finset.range n, algebraMap E L (c j) * x ^ j ≠ 0 := by
  obtain ⟨ideal_zmod_eventually_lem, hj0, hcj⟩ := hc
  intro h
  apply hx
  refine ⟨∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j, fun h0 => hcj ?_, ?_⟩
  · have := congrArg (fun P : E[X] => P.coeff ideal_zmod_eventually_lem) h0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, hj0] using this
  · simpa [map_sum] using h

@[reducible] def artinGaloisDef_722 (x : L) : Algebra E[X] E⟮x⟯ :=
  (aeval (AdjoinSimple.gen E x)).toRingHom.toAlgebra

attribute [local instance] artinGaloisDef_722

theorem mvpoly_poly_eq_lem_24 (x : L) (p : E[X]) :
    ((algebraMap E[X] E⟮x⟯ p : E⟮x⟯) : L) = aeval x p :=
  (aeval_algHom_apply (E⟮x⟯).val (AdjoinSimple.gen E x) p).symm

theorem artin_galois_mem_lem_4 {x : L} (hx : Transcendental E x) : IsFractionRing E[X] E⟮x⟯ := by
  have inj : Function.Injective (algebraMap E[X] E⟮x⟯) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    by_contra coeff_ne_zero_of_val_lem
    exact hx ⟨p, coeff_ne_zero_of_val_lem, by rw [← mvpoly_poly_eq_lem_24, hp]; rfl⟩
  have : FaithfulSMul E[X] E⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  refine IsFractionRing.of_field E[X] E⟮x⟯ fun z => ?_
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff E (z : L)).mp z.2
  refine ⟨r, s, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div, mvpoly_poly_eq_lem_24, mvpoly_poly_eq_lem_24]
  exact h

theorem nat_deg_ne_zero_of_coeff_lem {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) (F : E[X][X])
    (h0 : F.coeff 0 ≠ 0) {D : ℕ} (hD : ∀ i, (F.coeff i).natDegree ≤ D)
    (hF : F.eval₂ (aeval x).toRingHom y = 0) :
    ∃ p q : E[X], q ≠ 0 ∧ p.natDegree ≤ D ∧ q.natDegree ≤ D ∧ aeval x q * y = aeval x p := by
  have := artin_galois_mem_lem_4 hx
  set r : E⟮x⟯ := ⟨y, hy⟩ with h_step_hyp_7974
  have hr : aeval r F = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ F (algebraMap E[X] E⟮x⟯) (E⟮x⟯).val.toRingHom r
    have h2 : (E⟮x⟯).val.toRingHom.comp (algebraMap E[X] E⟮x⟯) = (aeval x).toRingHom :=
      RingHom.ext fun p => mvpoly_poly_eq_lem_24 x p
    rw [h2] at h1
    show (E⟮x⟯).val.toRingHom (aeval r F) = (E⟮x⟯).val.toRingHom 0
    rw [map_zero, aeval_def]
    exact h1.trans hF
  have hnum := num_dvd_of_is_root (A := E[X]) hr
  have hden := den_dvd_of_is_root (A := E[X]) hr
  have hF0 : F ≠ 0 := fun h => h0 (by simp [h])
  refine ⟨IsFractionRing.num E[X] r, IsFractionRing.den E[X] r,
    nonZeroDivisors.coe_ne_zero _, (natDegree_le_of_dvd hnum h0).trans (hD 0),
    (natDegree_le_of_dvd hden (leadingCoeff_ne_zero.mpr hF0)).trans (hD _), ?_⟩
  have h3 := IsFractionRing.mk'_num_den' E[X] r
  have hd : algebraMap E[X] E⟮x⟯ (IsFractionRing.den E[X] r) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den E[X] r).2
  rw [div_eq_iff hd] at h3
  have h4 := congrArg (fun z : E⟮x⟯ => (z : L)) h3
  simp only [IntermediateField.coe_mul, mvpoly_poly_eq_lem_24] at h4
  rw [mul_comm, h4]

theorem clear {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) :
    ∃ F : E[X][X], F.coeff 0 ≠ 0 ∧ F.eval₂ (aeval x).toRingHom y = 0 := by
  have := artin_galois_mem_lem_4 hx
  let : Algebra E[X] L := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower E[X] E⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (mvpoly_poly_eq_lem_24 x p).symm
  obtain ⟨G, hG, h_tendsto_hyp_40⟩ := (IsFractionRing.isAlgebraic_iff E[X] E⟮x⟯ L).mpr hy
  obtain ⟨H, hGH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  refine ⟨H, ?_, ?_⟩
  · rwa [map_zero, sub_zero, X_dvd_iff] at hH
  · rw [hGH, map_zero, sub_zero, map_mul, map_pow, aeval_X] at h_tendsto_hyp_40
    have := (mul_eq_zero.mp h_tendsto_hyp_40).resolve_left (pow_ne_zero _ hy0)
    rw [aeval_def] at this
    exact this

end Level

section Sums

variable {E L : Type} [Field E] [Field L] [Algebra E L]

def sum_eq_lem_2646 (D : ℕ) (c : ℕ → E) (x : L) : L :=
  ∑ j ∈ Finset.range (D + 1), algebraMap E L (c j) * x ^ j

def sum_eq_of_has_deriv_lem (d D : ℕ) (c : ℕ × ℕ → E) (x y : L) : L :=
  ∑ mvpolyPolyAbsDef_78 ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1), algebraMap E L (c mvpolyPolyAbsDef_78) * x ^ mvpolyPolyAbsDef_78.2 * y ^ mvpolyPolyAbsDef_78.1

theorem artin_galois_ne_zero_lem_608 {x : L} (hx : Transcendental E x) {D : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range (D + 1), c j ≠ 0) : sum_eq_lem_2646 D c x ≠ 0 :=
  core_arithmetic_ne_zero_lem_480 hx hc

theorem coeff_nat_deg_le_lem_98 (D : ℕ) (c : ℕ → E) (x : L) : sum_eq_lem_2646 D c x ∈ E⟮x⟯ :=
  sum_mem fun _ _ =>
    mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self E x) _)

theorem coeff_eq_of_nat_deg_lem_26 {D : ℕ} (p : E[X]) (hp : p.natDegree ≤ D) (x : L) :
    aeval x p = sum_eq_lem_2646 D (fun j => p.coeff j) x := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [sum_eq_lem_2646, Algebra.smul_def]

theorem artin_galois_exists_lem_546 {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) : ∃ (d D : ℕ) (c : ℕ × ℕ → E),
      (∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0) ∧ sum_eq_of_has_deriv_lem d D c x y = 0 := by
  obtain ⟨F, h0, hF⟩ := clear hx hy0 hy
  have hle : ∀ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).natDegree ≤
      (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree :=
    fun i hi => Finset.le_sup (f := fun i => (F.coeff i).natDegree) hi
  refine ⟨F.natDegree, (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree,
    fun mvpolyPolyAbsDef_78 => (F.coeff mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2, ⟨(F.coeff 0).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle 0 (by simp))),
      leadingCoeff_ne_zero.mpr h0⟩, ?_⟩
  rw [eval₂_eq_sum_range] at hF
  rw [← hF, sum_eq_of_has_deriv_lem, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_eq_of_nat_deg_lem_26 _ (hle i hi), sum_eq_lem_2646,
    Finset.sum_mul]

theorem artin_galois_exists_lem_794 {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) {d D : ℕ}
    {c : ℕ × ℕ → E} (h0 : ∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0)
    (hs : sum_eq_of_has_deriv_lem d D c x y = 0) : ∃ α β : ℕ → E,
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ sum_eq_lem_2646 D β x * y = sum_eq_lem_2646 D α x := by
  obtain ⟨ideal_zmod_eventually_lem, hj0, hc0⟩ := h0
  set s := Finset.range (d + 1) ×ˢ Finset.range (D + 1)
  set F : E[X][X] := ∑ mvpolyPolyAbsDef_78 ∈ s, Polynomial.C (monomial mvpolyPolyAbsDef_78.2 (c mvpolyPolyAbsDef_78)) * Polynomial.X ^ mvpolyPolyAbsDef_78.1 with h_step_hyp_26032
  have hcoeff : ∀ i, F.coeff i = ∑ mvpolyPolyAbsDef_78 ∈ s, if i = mvpolyPolyAbsDef_78.1 then monomial mvpolyPolyAbsDef_78.2 (c mvpolyPolyAbsDef_78) else 0 := by
    intro i
    simp only [h_step_hyp_26032, finsetSum_coeff, coeff_C_mul_X_pow]
  have hD : ∀ i, (F.coeff i).natDegree ≤ D := by
    intro i
    rw [hcoeff]
    refine natDegree_sum_le_of_forall_le _ _ fun mvpolyPolyAbsDef_78 hij => ?_
    split_ifs
    · exact (natDegree_monomial_le _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hij).2))
    · simp
  have hF0 : F.coeff 0 ≠ 0 := by
    intro h
    apply hc0
    have h' := congrArg (fun P : E[X] => P.coeff ideal_zmod_eventually_lem) h
    simp only [hcoeff, finsetSum_coeff, coeff_zero] at h'
    rw [Finset.sum_eq_single (0, ideal_zmod_eventually_lem)] at h'
    · simpa using h'
    · rintro ⟨i, j⟩ _ coeff_ne_zero_of_val_lem
      split_ifs with hi
      · subst hi
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => (coeff_ne_zero_of_val_lem (by simp only at h; rw [h])).elim
      · simp
    · intro hn
      exact absurd (Finset.mem_product.mpr ⟨by simp, hj0⟩) hn
  have h_eq_hyp_8116 : F.eval₂ (aeval x).toRingHom y = 0 := by
    rw [← hs, h_step_hyp_26032, eval₂_finsetSum, sum_eq_of_has_deriv_lem]
    refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 _ => ?_
    simp [aeval_monomial]
  obtain ⟨p, q, polynomial_rings_eq_lem_1442, hp, hq, h⟩ := nat_deg_ne_zero_of_coeff_lem hx hy F hF0 hD h_eq_hyp_8116
  refine ⟨fun j => p.coeff j, fun j => q.coeff j, ⟨q.natDegree,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hq), leadingCoeff_ne_zero.mpr polynomial_rings_eq_lem_1442⟩, ?_⟩
  rw [← coeff_eq_of_nat_deg_lem_26 q hq, ← coeff_eq_of_nat_deg_lem_26 p hp, h]

end Sums

section Limit

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
  [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}

theorem artin_galois_eventually_lem_4 {F : ℕ → Type} [∀ k, Field (F k)] {M : Type} [Field M]
    {f : (∀ k, F k) →+* M} (hf : IsSurjIffPred 𝒰 f) {w : ∀ k, F k} (h : f w ≠ 0) :
    ∀ᶠ k in 𝒰, w k ≠ 0 :=
  Ultrafilter.eventually_not.mpr fun h' => h ((hf.2 w).mpr h')

theorem artin_galois_eq_lem_4714 (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (D : ℕ) (c : ℕ → ∀ k, E k) (x : ∀ k, L k) :
    ℓ (fun k => sum_eq_lem_2646 D (fun j => c j k) (x k)) = sum_eq_lem_2646 D (fun j => e (c j)) (ℓ x) := by
  have : (fun k => sum_eq_lem_2646 D (fun j => c j k) (x k)) =
      ∑ j ∈ Finset.range (D + 1), (fun k => algebraMap (E k) (L k) (c j k)) * x ^ j := by
    funext k
    simp [sum_eq_lem_2646, Finset.sum_apply]
  rw [this, map_sum, sum_eq_lem_2646]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, hc]

theorem artin_galois_eq_lem_2988 (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (d D : ℕ) (c : ℕ × ℕ → ∀ k, E k) (x y : ∀ k, L k) :
    ℓ (fun k => sum_eq_of_has_deriv_lem d D (fun mvpolyPolyAbsDef_78 => c mvpolyPolyAbsDef_78 k) (x k) (y k)) =
      sum_eq_of_has_deriv_lem d D (fun mvpolyPolyAbsDef_78 => e (c mvpolyPolyAbsDef_78)) (ℓ x) (ℓ y) := by
  have : (fun k => sum_eq_of_has_deriv_lem d D (fun mvpolyPolyAbsDef_78 => c mvpolyPolyAbsDef_78 k) (x k) (y k)) =
      ∑ mvpolyPolyAbsDef_78 ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1),
        (fun k => algebraMap (E k) (L k) (c mvpolyPolyAbsDef_78 k)) * x ^ mvpolyPolyAbsDef_78.2 * y ^ mvpolyPolyAbsDef_78.1 := by
    funext k
    simp [sum_eq_of_has_deriv_lem, Finset.sum_apply]
  rw [this, map_sum, sum_eq_of_has_deriv_lem]
  refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hc]

theorem artin_galois_prop_lem_1856 (he : IsSurjIffPred 𝒰 e) (hℓ : IsSurjIffPred 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) : Transcendental K (ℓ x) := by
  rintro ⟨P, hP, hPx⟩
  set c : ℕ → ∀ k, E k := fun j => Function.surjInv he.1 (P.coeff j)
  have hce : ∀ j, e (c j) = P.coeff j := fun j => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => sum_eq_lem_2646 P.natDegree (fun j => c j k) (x k)) = 0 := by
    rw [artin_galois_eq_lem_4714 hc, ← hPx, coeff_eq_of_nat_deg_lem_26 P le_rfl]
    simp only [hce]
  have h2 : ∀ᶠ k in 𝒰, c P.natDegree k ≠ 0 :=
    artin_galois_eventually_lem_4 he (by rw [hce]; exact leadingCoeff_ne_zero.mpr hP)
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := (((hℓ.2 _).mp h1).and h2).exists
  exact artin_galois_ne_zero_lem_608 (hx k) ⟨P.natDegree, Finset.self_mem_range_succ _, core_arithmetic_eq_lem_1694⟩ schemes_curves_mem_lem_272

theorem artin_galois_mem_lem_672 (he : IsSurjIffPred 𝒰 e) (hℓ : IsSurjIffPred 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) (w : ∀ k, L k)
    (hw : ∀ k, w k ∈ (E k)⟮x k⟯) (halg : IsAlgebraic K⟮ℓ x⟯ (ℓ w)) : ℓ w ∈ K⟮ℓ x⟯ := by
  by_cases hw0 : ℓ w = 0
  · rw [hw0]
    exact zero_mem _
  have hxK := artin_galois_prop_lem_1856 he hℓ hc x hx
  obtain ⟨d, D, c, ⟨ideal_zmod_eventually_lem, hj0, hc0⟩, hs⟩ := artin_galois_exists_lem_546 hxK hw0 halg
  set a : ℕ × ℕ → ∀ k, E k := fun mvpolyPolyAbsDef_78 => Function.surjInv he.1 (c mvpolyPolyAbsDef_78)
  have hae : ∀ mvpolyPolyAbsDef_78, e (a mvpolyPolyAbsDef_78) = c mvpolyPolyAbsDef_78 := fun mvpolyPolyAbsDef_78 => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => sum_eq_of_has_deriv_lem d D (fun mvpolyPolyAbsDef_78 => a mvpolyPolyAbsDef_78 k) (x k) (w k)) = 0 := by
    rw [artin_galois_eq_lem_2988 hc]
    simpa only [hae] using hs
  have h2 : ∀ᶠ k in 𝒰, a (0, ideal_zmod_eventually_lem) k ≠ 0 := artin_galois_eventually_lem_4 he (by rw [hae]; exact hc0)
  have hS := ((hℓ.2 _).mp h1).and h2
  have hex : ∀ k, ∃ α β : ℕ → E k,
      (sum_eq_of_has_deriv_lem d D (fun mvpolyPolyAbsDef_78 => a mvpolyPolyAbsDef_78 k) (x k) (w k) = 0 ∧ a (0, ideal_zmod_eventually_lem) k ≠ 0) →
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ sum_eq_lem_2646 D β (x k) * w k = sum_eq_lem_2646 D α (x k) := by
    intro k
    by_cases hk : sum_eq_of_has_deriv_lem d D (fun mvpolyPolyAbsDef_78 => a mvpolyPolyAbsDef_78 k) (x k) (w k) = 0 ∧ a (0, ideal_zmod_eventually_lem) k ≠ 0
    · obtain ⟨α, β, h⟩ := artin_galois_exists_lem_794 (hx k) (hw k) ⟨ideal_zmod_eventually_lem, hj0, hk.2⟩ hk.1
      exact ⟨α, β, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose α β hαβ using hex
  have hS' : ∀ᶠ k in 𝒰, (∃ j ∈ Finset.range (D + 1), β k j ≠ 0) ∧
      sum_eq_lem_2646 D (β k) (x k) * w k = sum_eq_lem_2646 D (α k) (x k) := hS.mono fun k hk => hαβ k hk
  have hq : sum_eq_lem_2646 D (fun j => e (fun k => β k j)) (ℓ x) ≠ 0 := by
    refine artin_galois_ne_zero_lem_608 hxK ?_
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have hz : ∀ᶠ k in 𝒰, ∀ j ∈ Finset.range (D + 1), β k j = 0 :=
      (Filter.eventually_all_finset _).mpr fun j hj => (he.2 _).mp (core_arithmetic_eq_lem_7230 j hj)
    obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := (hS'.and hz).exists
    obtain ⟨j, hj, coeff_ne_zero_of_val_lem⟩ := schemes_curves_mem_lem_272.1
    exact coeff_ne_zero_of_val_lem (core_arithmetic_eq_lem_1694 j hj)
  have heq : sum_eq_lem_2646 D (fun j => e (fun k => β k j)) (ℓ x) * ℓ w =
      sum_eq_lem_2646 D (fun j => e (fun k => α k j)) (ℓ x) := by
    rw [← artin_galois_eq_lem_4714 hc D (fun j k => β k j), ← artin_galois_eq_lem_4714 hc D (fun j k => α k j), ← map_mul,
      ← sub_eq_zero, ← map_sub]
    exact (hℓ.2 _).mpr (hS'.mono fun k hk => sub_eq_zero.mpr hk.2)
  rw [mul_comm, ← eq_div_iff hq] at heq
  rw [heq]
  exact div_mem (coeff_nat_deg_le_lem_98 _ _ _) (coeff_nat_deg_le_lem_98 _ _ _)

end Limit

end ArtinGaloisLevelNs

theorem ArtinGaloisLevelNs : IsCoreArithmeticEqPred1228 := by
  intro _ 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc x hx
  exact ⟨Arithmetic2.SmoothCurve.AbelianHeightsStateNs.ArtinGaloisLevelNs.artin_galois_prop_lem_1856 he hℓ hc x hx,
    fun w hw halg =>
      Arithmetic2.SmoothCurve.AbelianHeightsStateNs.ArtinGaloisLevelNs.artin_galois_mem_lem_672 he hℓ hc x hx w hw halg⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
