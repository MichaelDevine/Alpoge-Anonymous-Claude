import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs1928

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finrank_le_lem_210 {N M P : Submodule k K} (hNM : N ≤ M) (h_le_hyp_6798 : M ≤ P) :
    Module.rank k (Quot P N) = Module.rank k (Quot P M) + Module.rank k (Quot M N) := by
  have hS : N.submoduleOf P ≤ M.submoduleOf P := fun x hx => hNM hx
  let g : Quot P N →ₗ[k] Quot P M := Submodule.factor hS
  let f : M →ₗ[k] Quot P N := (N.submoduleOf P).mkQ ∘ₗ Submodule.inclusion h_le_hyp_6798
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  have det_exists_lem_30 : LinearMap.ker f = N.submoduleOf M := by
    ext x
    show (N.submoduleOf P).mkQ (Submodule.inclusion h_le_hyp_6798 x) = 0 ↔ x ∈ N.submoduleOf M
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hrange : LinearMap.range f = LinearMap.ker g := by
    ext q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨x, hx⟩
      have h1 := (Submodule.Quotient.eq _).mp hx
      simp only [LinearMap.mem_ker, g]
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have h2 : ((p : K)) = (x : K) - ((Submodule.inclusion h_le_hyp_6798 x - p : P) : K) := by
        simp
      show (p : K) ∈ M
      rw [h2]
      exact M.sub_mem x.2 (hNM h1)
    · intro hp
      simp only [LinearMap.mem_ker, g] at hp
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hp
      exact ⟨⟨p, hp⟩, rfl⟩
  have e1 : Quot M N ≃ₗ[k] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ det_exists_lem_30.symm).trans f.quotKerEquivRange
  have h3 := LinearMap.rank_range_add_rank_ker g
  rw [LinearMap.range_eq_top.mpr hg, rank_top, ← hrange, ← e1.rank_eq] at h3
  exact h3.symm

theorem mvpoly_poly_finrank_exists_lem {M N : Submodule k K} (h : M ≤ N) : Module.rank k (Quot M N) = 0 := by
  have : Subsingleton (Quot M N) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact h (M.sub_mem a.2 b.2)
  exact rank_subsingleton' k _

theorem matrix_linear_eq_of_matrix_lem_188 (f : K →ₗ[k] K) (hf : Function.Injective f) {M N M' N' : Submodule k K}
    (hM : M.map f = M') (hN : N.map f = N') :
    Module.rank k (Quot M N) = Module.rank k (Quot M' N') := by
  subst hM hN
  let e := M.equivMapOfInjective f hf
  refine (Submodule.Quotient.equiv (N.submoduleOf M) ((N.map f).submoduleOf (M.map f)) e ?_).rank_eq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hw, hwy⟩ := y.2
    have hzw : z = w := hf (hzy.trans hwy.symm)
    subst hzw
    refine ⟨⟨z, hw⟩, hz, ?_⟩
    ext
    simp [e, hwy]

theorem artin_galois_eq_of_submodule_lem_12 (p p' : Submodule k K) :
    Module.rank k (Quot p (p ⊓ p')) = Module.rank k (Quot (p ⊔ p') p') := by
  refine ((Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotientInfEquivSupQuotient p p')).rank_eq
  ext x
  simp [Submodule.submoduleOf]

theorem artin_galois_eq_of_submodule_lem_2 {h_eq_hyp_7516 L : Submodule k K} (h : h_eq_hyp_7516 ≤ L) :
    Module.rank k L = Module.rank k (Quot L h_eq_hyp_7516) + Module.rank k h_eq_hyp_7516 := by
  rw [← (Submodule.submoduleOfEquivOfLe h).rank_eq]
  exact (Submodule.rank_quotient_add_rank _).symm

end ArtinGaloisNs1928

namespace ArtinGaloisNs1928

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_iff_of_submodule_lem_2 {B : Submodule k K} {u x : K} (hu : u ≠ 0) :
    x ∈ B.map (LinearMap.mulLeft k u) ↔ u⁻¹ * x ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [← mul_assoc, inv_mul_cancel₀ hu] using hb
  · intro h
    exact ⟨u⁻¹ * x, h, by simp [← mul_assoc, mul_inv_cancel₀ hu]⟩

theorem abs_mem_lem {t x : K} : x ∈ convex_measure_eq_lem_122 k t ↔ IsIntegral (Algebra.adjoin k {t}) x := by
  unfold convex_measure_eq_lem_122
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem witt_subspace_mem_lem_512 (t : K) : t ∈ convex_measure_eq_lem_122 k t :=
  abs_mem_lem.mpr (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
    (x := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩))

theorem matrix_linear_eq_lem_7640 {t : K} (matrix_linear_exists_lem_1318 : t ≠ 0) (m : ℕ) : IsSubmoduleCoeffWittLtPred k t m =
    (convex_measure_eq_lem_122 k t).toSubmodule ⊓ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  apply le_antisymm
  · rw [IsSubmoduleCoeffWittLtPred, Submodule.span_le]
    rintro f ⟨h1, h2⟩
    refine ⟨abs_mem_lem.mpr h1, (artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318)).mpr ?_⟩
    rw [← div_eq_inv_mul]
    exact abs_mem_lem.mpr h2
  · rintro f ⟨h1, h2⟩
    apply Submodule.subset_span
    refine ⟨abs_mem_lem.mp h1, ?_⟩
    rw [div_eq_inv_mul]
    exact abs_mem_lem.mp ((artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318)).mp h2)

section
variable {t : K} (matrix_linear_exists_lem_1318 : t ≠ 0)
include matrix_linear_exists_lem_1318

theorem submodule_mem_lem_72 {m : ℕ} {b x : K} (hb : b ∈ convex_measure_eq_lem_122 k t⁻¹)
    (hx : x ∈ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    b * x ∈ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  rw [artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318)] at hx ⊢
  rw [mul_left_comm]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem hb hx)

theorem mvpoly_poly_tot_deg_exists_lem_12 {m m' : ℕ} (h : m ≤ m') :
    (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
      (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m')) := by
  have hs : ∀ j : ℕ, (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ j)) ≤
      (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ (j + 1))) := by
    intro j x hx
    rw [artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318)] at hx ⊢
    have : (t ^ (j + 1))⁻¹ * x = t⁻¹ * ((t ^ j)⁻¹ * x) := by
      rw [pow_succ, mul_inv, mul_comm (t ^ j)⁻¹, mul_assoc]
    rw [this]
    exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (witt_subspace_mem_lem_512 _) hx)
  exact monotone_nat_of_le_succ hs h

theorem submodule_le_lem_58 (m : ℕ) : (convex_measure_eq_lem_122 k t⁻¹).toSubmodule ≤
    (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  intro x hx
  rw [artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318), ← inv_pow]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (pow_mem (witt_subspace_mem_lem_512 _) _) hx)

omit matrix_linear_exists_lem_1318 in
theorem submodule_le_lem_94 (m : ℕ) : (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
    (convex_measure_eq_lem_122 k t ⊔ convex_measure_eq_lem_122 k t⁻¹).toSubmodule := by
  rintro x ⟨b, hb, rfl⟩
  exact (Subalgebra.mem_toSubmodule _).mpr
    (mul_mem (pow_mem (Algebra.mem_sup_left (witt_subspace_mem_lem_512 t)) _) (Algebra.mem_sup_right hb))

theorem submodule_eq_lem_252 (n : ℕ) (hn : Module.rank k (Quot (convex_measure_eq_lem_122 k t⁻¹).toSubmodule
      ((convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n) (m : ℕ) :
    Module.rank k (Quot ((convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)))
      (convex_measure_eq_lem_122 k t⁻¹).toSubmodule) = ((m * n : ℕ) : Cardinal) := by
  induction m with
  | zero =>
    rw [mvpoly_poly_finrank_exists_lem]
    · simp
    · intro x hx
      rw [artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318)] at hx
      simpa using hx
  | succ m ih =>
    rw [finrank_le_lem_210 (submodule_le_lem_58 matrix_linear_exists_lem_1318 m) (mvpoly_poly_tot_deg_exists_lem_12 matrix_linear_exists_lem_1318 (Nat.le_succ m)), ih]
    have mvpoly_poly_coeff_eq_lem_106 : Module.rank k (Quot ((convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ (m + 1)))) ((convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ m)))) = n := by
      rw [← hn]
      symm
      refine matrix_linear_eq_of_matrix_lem_188 (LinearMap.mulLeft k (t ^ (m + 1))) ?_ rfl ?_
      · intro a b hab
        exact mul_left_cancel₀ (pow_ne_zero _ matrix_linear_exists_lem_1318) hab
      · ext x
        rw [artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318), artin_galois_iff_of_submodule_lem_2 (inv_ne_zero matrix_linear_exists_lem_1318),
          artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318)]
        have : t⁻¹⁻¹ * ((t ^ (m + 1))⁻¹ * x) = (t ^ m)⁻¹ * x := by
          rw [inv_inv, ← mul_assoc, pow_succ, mul_inv, mul_comm (t ^ m)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_mul]
        rw [this]
    rw [mvpoly_poly_coeff_eq_lem_106]
    push_cast
    ring

end

end ArtinGaloisNs1928

namespace ArtinGaloisNs1928

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem submodule_eq_lem_332 {t : K}
    (h2 : ∀ W : ValuationSubring K, Over k W → ((convex_measure_eq_lem_122 k t : Set K) ⊆ W ↔ t ∈ W))
    (h2' : ∀ W : ValuationSubring K, Over k W → ((convex_measure_eq_lem_122 k t⁻¹ : Set K) ⊆ W ↔ t⁻¹ ∈ W))
    (hPl : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f)
    (hc : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    (convex_measure_eq_lem_122 k t).toSubmodule ⊓ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule = k ∙ (1 : K) := by
  apply le_antisymm
  · rintro f ⟨h0, h1⟩
    have core_arithmetic_eq_lem_7230 : ∀ W : ValuationSubring K, Over k W → f ∈ W := by
      intro W hW
      rcases W.mem_or_inv_mem t with h | h
      · exact (h2 W hW).mpr h h0
      · exact (h2' W hW).mpr h h1
    obtain ⟨c, hc'⟩ := hc f ((hPl f).mp core_arithmetic_eq_lem_7230)
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, mul_one, hc']⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨one_mem (convex_measure_eq_lem_122 k t), one_mem (convex_measure_eq_lem_122 k t⁻¹)⟩

theorem convex_measure_eventually_of_cont_lem {t : K} (matrix_linear_exists_lem_1318 : t ≠ 0)
    [Module.Finite k (Quot (convex_measure_eq_lem_122 k t).toSubmodule
      ((convex_measure_eq_lem_122 k t).toSubmodule.map (LinearMap.mulLeft k t)))]
    (h3 : ∀ f, f ∈ convex_measure_eq_lem_122 k t ⊔ convex_measure_eq_lem_122 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ convex_measure_eq_lem_122 k t)
    (h_eq_hyp_9622 : ∀ f, f ∈ convex_measure_eq_lem_122 k t⁻¹ ⊔ convex_measure_eq_lem_122 k t⁻¹⁻¹ ↔ ∃ n : ℕ, t⁻¹ ^ n * f ∈ convex_measure_eq_lem_122 k t⁻¹) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → (convex_measure_eq_lem_122 k t ⊔ convex_measure_eq_lem_122 k t⁻¹).toSubmodule ≤
      (convex_measure_eq_lem_122 k t).toSubmodule ⊔
        (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := k) (M := Quot (convex_measure_eq_lem_122 k t).toSubmodule
      ((convex_measure_eq_lem_122 k t).toSubmodule.map (LinearMap.mulLeft k t)))
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (s i)
  have hM : ∀ i, ∃ n : ℕ,
      (y i : K) ∈ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ n)) := by
    intro i
    obtain ⟨n, hn⟩ := (h_eq_hyp_9622 (y i)).mp (by rw [inv_inv]; exact Algebra.mem_sup_right (y i).2)
    refine ⟨n, (artin_galois_iff_of_submodule_lem_2 (pow_ne_zero _ matrix_linear_exists_lem_1318)).mpr ?_⟩
    rw [← inv_pow]
    exact hn
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm => ?_⟩
  have hy' : ∀ i, (y i : K) ∈ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) :=
    fun i => mvpoly_poly_tot_deg_exists_lem_12 matrix_linear_exists_lem_1318 ((Finset.le_sup (Finset.mem_univ i)).trans hm) (hM i)
  have key : ∀ j : ℕ, ∀ x ∈ convex_measure_eq_lem_122 k t, t⁻¹ ^ j * x ∈ (convex_measure_eq_lem_122 k t).toSubmodule ⊔
      (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul]
      exact Submodule.mem_sup_left hx
    | succ j ih =>
      intro x hx
      have hx' : Submodule.Quotient.mk (p := ((convex_measure_eq_lem_122 k t).toSubmodule.map
          (LinearMap.mulLeft k t)).submoduleOf (convex_measure_eq_lem_122 k t).toSubmodule)
          (⟨x, hx⟩ : (convex_measure_eq_lem_122 k t).toSubmodule) ∈ span k (Set.range s) := by
        rw [hs]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
      have hdiff : (⟨x, hx⟩ : (convex_measure_eq_lem_122 k t).toSubmodule) - ∑ i, c i • y i ∈
          ((convex_measure_eq_lem_122 k t).toSubmodule.map (LinearMap.mulLeft k t)).submoduleOf
            (convex_measure_eq_lem_122 k t).toSubmodule := by
        rw [← Submodule.Quotient.eq, ← hc, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hy]
      obtain ⟨x1, hx1, h_step_hyp_34512⟩ := hdiff
      have hxe : x = ∑ i, c i • (y i : K) + t * x1 := by
        have h := h_step_hyp_34512
        simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul] at h
        linear_combination -h
      rw [hxe, mul_add, Finset.mul_sum]
      refine add_mem (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_)) ?_
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (submodule_mem_lem_72 matrix_linear_exists_lem_1318 (pow_mem (witt_subspace_mem_lem_512 _) _) (hy' i))
      · have : t⁻¹ ^ (j + 1) * (t * x1) = t⁻¹ ^ j * x1 := by
          rw [pow_succ, mul_assoc, ← mul_assoc t⁻¹ t x1, inv_mul_cancel₀ matrix_linear_exists_lem_1318, one_mul]
        rw [this]
        exact ih x1 hx1
  intro f hf
  obtain ⟨n, hn⟩ := (h3 f).mp hf
  have : f = t⁻¹ ^ n * (t ^ n * f) := by
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ matrix_linear_exists_lem_1318), one_mul]
  rw [this]
  exact key n _ hn

end ArtinGaloisNs1928

namespace ArtinGaloisNs1928

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem count_2 {t : K} (matrix_linear_exists_lem_1318 : t ≠ 0) (n : ℕ)
    (hn : Module.rank k (Quot (convex_measure_eq_lem_122 k t⁻¹).toSubmodule
      ((convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n)
    (h_le_hyp_4022 : Module.rank k ↥((convex_measure_eq_lem_122 k t).toSubmodule ⊓ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule) = 1)
    (m : ℕ) (hm : (convex_measure_eq_lem_122 k t ⊔ convex_measure_eq_lem_122 k t⁻¹).toSubmodule ≤
      (convex_measure_eq_lem_122 k t).toSubmodule ⊔ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    FiniteDimensional k (H (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹)) ∧
      finrank k (IsSubmoduleCoeffWittLtPred k t m) + finrank k (H (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹)) = m * n + 1 := by
  have h5 := submodule_eq_lem_252 matrix_linear_exists_lem_1318 n hn m
  have h_eq_hyp_9728 := submodule_le_lem_58 matrix_linear_exists_lem_1318 (k := k) m
  have h_abs_le_hyp_186 := submodule_le_lem_94 (k := k) (t := t) m
  rw [matrix_linear_eq_lem_7640 matrix_linear_exists_lem_1318 m]
  unfold H
  set constantZero := (convex_measure_eq_lem_122 k t).toSubmodule with hB0
  set WittSubspaceNs1172 := (convex_measure_eq_lem_122 k t⁻¹).toSubmodule with hB1
  set P := WittSubspaceNs1172.map (LinearMap.mulLeft k (t ^ m)) with hP
  have h_deg_ne_hyp : constantZero ≤ (convex_measure_eq_lem_122 k t ⊔ convex_measure_eq_lem_122 k t⁻¹).toSubmodule := fun x hx => Algebra.mem_sup_left hx
  have h_eq_hyp_8044 : WittSubspaceNs1172 ≤ (convex_measure_eq_lem_122 k t ⊔ convex_measure_eq_lem_122 k t⁻¹).toSubmodule :=
    fun x hx => Algebra.mem_sup_right hx
  have hsup : P ⊔ (constantZero ⊔ WittSubspaceNs1172) = (convex_measure_eq_lem_122 k t ⊔ convex_measure_eq_lem_122 k t⁻¹).toSubmodule :=
    le_antisymm (sup_le h_abs_le_hyp_186 (sup_le h_deg_ne_hyp h_eq_hyp_8044))
      (hm.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
  have absDef_164 : P ⊓ constantZero ⊔ WittSubspaceNs1172 = P ⊓ (constantZero ⊔ WittSubspaceNs1172) := inf_sup_assoc_of_le constantZero h_eq_hyp_9728
  have h1 := finrank_le_lem_210 (le_sup_right : WittSubspaceNs1172 ≤ P ⊓ constantZero ⊔ WittSubspaceNs1172) (sup_le inf_le_left h_eq_hyp_9728)
  have h2 := artin_galois_eq_of_submodule_lem_12 P (constantZero ⊔ WittSubspaceNs1172)
  rw [hsup] at h2
  have h3 := (artin_galois_eq_of_submodule_lem_12 (P ⊓ constantZero) WittSubspaceNs1172).symm
  have hinf : P ⊓ constantZero ⊓ WittSubspaceNs1172 = constantZero ⊓ WittSubspaceNs1172 := by
    rw [inf_assoc]
    exact inf_eq_right.mpr (inf_le_right.trans h_eq_hyp_9728)
  rw [hinf] at h3
  have h4 := artin_galois_eq_of_submodule_lem_2 (le_inf (inf_le_right.trans h_eq_hyp_9728) inf_le_left : constantZero ⊓ WittSubspaceNs1172 ≤ P ⊓ constantZero)
  rw [absDef_164] at h1
  rw [absDef_164] at h3
  rw [h5, h2, h3] at h1
  rw [h_le_hyp_4022] at h4
  have hlt := Cardinal.add_lt_aleph0_iff.mp (by rw [← h1]; exact Cardinal.natCast_lt_aleph0)
  have h_eq_hyp_2402 := Module.rank_lt_aleph0_iff.mp hlt.1
  have hQf := Module.rank_lt_aleph0_iff.mp hlt.2
  have h_step_hyp_39566 : FiniteDimensional k ↥(P ⊓ constantZero) := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [h4]
    exact Cardinal.add_lt_aleph0 hlt.2 Cardinal.one_lt_aleph0
  refine ⟨h_eq_hyp_2402, ?_⟩
  rw [inf_comm]
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h1
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h4
  norm_cast at h1 h4
  omega

end ArtinGaloisNs1928

theorem ArtinGaloisNs1928 : IsCoreArithmeticEqPred968 := by
  intro _ h_step_hyp_9082 h_step_hyp_3012 hPl k K _ _ _ _ h_step_hyp_31830 h_mem_hyp_2840 t ht
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hti : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨hfd, -, -⟩ := h_step_hyp_9082 k K h_step_hyp_31830
  have := hfd t ht
  obtain ⟨-, h2, h3, -, h5⟩ := h_step_hyp_3012 k K h_step_hyp_31830 t ht
  obtain ⟨-, h2', h_eq_hyp_9622, -, h_step_hyp_6076⟩ := h_step_hyp_3012 k K h_step_hyp_31830 t⁻¹ hti
  obtain ⟨-, hP2, -, -⟩ := hPl k K h_step_hyp_31830
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
  rw [hadj] at h_step_hyp_6076
  have hnpos : 0 < Module.finrank (IntermediateField.adjoin k {t}) K := Module.finrank_pos
  have := Module.finite_of_finrank_pos (h5 ▸ hnpos)
  have := Module.finite_of_finrank_pos (h_step_hyp_6076 ▸ hnpos)
  have hn : Module.rank k (Quot (convex_measure_eq_lem_122 k t⁻¹).toSubmodule
      ((convex_measure_eq_lem_122 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) =
      Module.finrank (IntermediateField.adjoin k {t}) K := by
    rw [← Module.finrank_eq_rank, h_step_hyp_6076]
  have h_le_hyp_4022 : Module.rank k ↥((convex_measure_eq_lem_122 k t).toSubmodule ⊓ (convex_measure_eq_lem_122 k t⁻¹).toSubmodule) = 1 := by
    rw [ArtinGaloisNs1928.submodule_eq_lem_332 h2 h2' hP2 h_mem_hyp_2840.2, ← Module.finrank_eq_rank,
      finrank_span_singleton one_ne_zero, Nat.cast_one]
  obtain ⟨m0, hm0⟩ := ArtinGaloisNs1928.convex_measure_eventually_of_cont_lem matrix_linear_exists_lem_1318 h3 h_eq_hyp_9622
  refine ⟨(ArtinGaloisNs1928.count_2 matrix_linear_exists_lem_1318 _ hn h_le_hyp_4022 m0 (hm0 m0 le_rfl)).1, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨m0, fun m hm => (ArtinGaloisNs1928.count_2 matrix_linear_exists_lem_1318 _ hn h_le_hyp_4022 m (hm0 m hm)).2⟩

end Arithmetic2.SmoothCurve
