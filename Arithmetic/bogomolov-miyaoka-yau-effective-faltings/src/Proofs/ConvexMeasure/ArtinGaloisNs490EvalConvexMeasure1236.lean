import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ConvexMeasureEvalNs

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem convex_measure_prop_lem_1236 (j : K →ₐ[k] k⸨X⸩) {φ f : K} (hφ : (j φ).order < 0)
    (hf : IsArtinGaloisExistsPred56 j f) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have hmem : f ∈
      (integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {φ})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hf V.1 (fun a => V.2 (Or.inl ⟨a, rfl⟩)) ⟨φ, V.2 (Or.inr rfl), hφ⟩
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

def IsTensorLiouvilleLtPred (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | IsArtinGaloisExistsPred56 j f}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  algebraMap_mem' a _ h1 _ := h1 a

theorem convex_measure_iff_lem_364 {j : K →ₐ[k] k⸨X⸩} {f : K} : f ∈ IsTensorLiouvilleLtPred j ↔ IsArtinGaloisExistsPred56 j f := Iff.rfl

theorem convex_measure_prop_lem_928 {j : K →ₐ[k] k⸨X⸩} {φ : K} (hφ : (j φ).order < 0) :
    φ ∉ (algebraMap k K).range := by
  rintro ⟨a, rfl⟩
  rw [AlgHom.commutes] at hφ
  have h : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
    exact LaurentSeries.algebraMap_apply (K := k) a
  by_cases ha : a = 0
  · simp [ha] at hφ
  · rw [h, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

theorem convex_measure_eq_lem_3214 [CharZero k] (e : IsMvpolyPolyDegLtPred4) (j : K →ₐ[k] k⸨X⸩) {g : ℕ}
    (hK : IsFinrankEventuallyPred k K g) {φ c : K} (hφ : (j φ).order < 0) (h_step_hyp_49866 : IsArtinGaloisExistsPred56 j φ) (hc : c ≠ 0)
    (matrix_linear_eq_lem_10524 : IsArtinGaloisExistsPred56 j c) : ∃ P : k[X], P ≠ 0 ∧ ∃ q : K, IsArtinGaloisExistsPred56 j q ∧ aeval φ P = c * q := by
  obtain ⟨matrix_linear_mem_lem_1702, hfd, -⟩ := hK.2 φ (convex_measure_prop_lem_928 hφ)
  obtain ⟨-, -, hint, -, -⟩ := e.closure k K φ matrix_linear_mem_lem_1702 hfd
  obtain ⟨r, hr, hr0, m, hm, h_le_hyp_10594⟩ := hint c⁻¹
  set n := m.natDegree
  have h1 : ∑ i ∈ Finset.range (n + 1), (m.coeff i : K) * (r * c⁻¹) ^ i = 0 := by
    rw [← h_le_hyp_10594, eval₂_eq_sum_range]; rfl
  have key : ∀ i < n, (m.coeff i : K) * (r * c⁻¹) ^ i * c ^ n =
      c * ((m.coeff i : K) * r ^ i * c ^ (n - 1 - i)) := by
    intro i hi
    have : c ^ n = c ^ i * c * c ^ (n - 1 - i) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this, mul_pow, inv_pow]; field_simp
  have last : (m.coeff n : K) * (r * c⁻¹) ^ n * c ^ n = r ^ n := by
    rw [hm.coeff_natDegree, OneMemClass.coe_one, mul_pow, inv_pow]; field_simp
  have h2 : r ^ n = c * -∑ i ∈ Finset.range n, (m.coeff i : K) * r ^ i * c ^ (n - 1 - i) := by
    have h3 := congrArg (· * c ^ n) h1
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_mul, zero_mul] at h3
    rw [last, Finset.sum_congr rfl (fun i hi => key i (Finset.mem_range.1 hi)),
      ← Finset.mul_sum] at h3
    linear_combination h3
  have hA : Algebra.adjoin k {φ} ≤ IsTensorLiouvilleLtPred j := Algebra.adjoin_le (Set.singleton_subset_iff.2 h_step_hyp_49866)
  refine ?_
  obtain ⟨P0, hP0⟩ := (AlgHom.mem_range _).1 (show r ∈ (aeval (R := k) φ).range by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval])
  refine ⟨P0 ^ n, ?_, _, ?_, by rw [map_pow, hP0, h2]⟩
  · intro h
    apply hr0
    rw [← hP0, pow_eq_zero_iff'.1 h |>.1, map_zero]
  · refine (convex_measure_iff_lem_364).1 (Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => ?_))
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hA (m.coeff i).2) ?_) ?_
    · exact Subalgebra.pow_mem _ (hA hr) _
    · exact Subalgebra.pow_mem _ matrix_linear_eq_lem_10524 _


theorem convex_measure_mem_lem_34 (j : K →ₐ[k] k⸨X⸩) {f : K} (hf : IsArtinGaloisExistsPred56 j f) : j f ∈ regularOff j :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

def sum_exists_lem_8 (j : K →ₐ[k] k⸨X⸩) : IsTensorLiouvilleLtPred j →ₐ[k] regularOff j :=
  (j.comp (IsTensorLiouvilleLtPred j).val).codRestrict (regularOff j) fun f => convex_measure_mem_lem_34 j f.2

def pull (j : K →ₐ[k] k⸨X⸩) (χ : regularOff j →+* ℂ) : IsTensorLiouvilleLtPred j →+* ℂ :=
  χ.comp (sum_exists_lem_8 j).toRingHom

theorem core_arithmetic_eq_lem_22726 (j : K →ₐ[k] k⸨X⸩) (χ : regularOff j →+* ℂ) {f : K} (hf : f ∈ IsTensorLiouvilleLtPred j) :
    pull j χ ⟨f, hf⟩ = χ ⟨j f, convex_measure_mem_lem_34 j hf⟩ := rfl

theorem submodule_eq_lem_244 (j : K →ₐ[k] k⸨X⸩) {σ : k →+* ℂ} (χ : regularOff j →+* ℂ)
    (hχ : χ.comp (algebraMap k (regularOff j)) = σ) :
    (pull j χ).comp (algebraMap k (IsTensorLiouvilleLtPred j)) = σ := by
  rw [← hχ]
  ext a
  simp only [pull, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem artin_galois_mem_of_mvpoly_poly_lem_72 {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k B) = σ) (b : B) (P : k[X]) :
    ε (aeval b P) = (P.map σ).eval (ε b) := by
  rw [aeval_def, hom_eval₂, hε, eval_map]

theorem convex_measure_eq_zero_lem_932 {j : K →ₐ[k] k⸨X⸩} (ε : IsTensorLiouvilleLtPred j →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k (IsTensorLiouvilleLtPred j)) = σ) {φ c q : K} (h_step_hyp_49866 : φ ∈ IsTensorLiouvilleLtPred j) (matrix_linear_eq_lem_10524 : c ∈ IsTensorLiouvilleLtPred j)
    (h_step_hyp_56282 : q ∈ IsTensorLiouvilleLtPred j) {P : k[X]} (hP : aeval φ P = c * q) (h : ε ⟨c, matrix_linear_eq_lem_10524⟩ = 0) :
    (P.map σ).eval (ε ⟨φ, h_step_hyp_49866⟩) = 0 := by
  have e : aeval (⟨φ, h_step_hyp_49866⟩ : IsTensorLiouvilleLtPred j) P = ⟨c, matrix_linear_eq_lem_10524⟩ * ⟨q, h_step_hyp_56282⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hP]
    exact Polynomial.aeval_subalgebra_coe P (IsTensorLiouvilleLtPred j) ⟨φ, h_step_hyp_49866⟩
  rw [← artin_galois_mem_of_mvpoly_poly_lem_72 ε hε, e, map_mul, h, zero_mul]

theorem deriv_eq_lem_108 :
    LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  ext n
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 (HahnSeries.single (1 : ℤ) (1 : k)) n
  simp only [Function.iterate_one] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · have : n + 1 ≠ 1 := by omega
    simp [this, hn]

theorem deriv_eq_lem_202 (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 sumDef_200 f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : sumDef_200 ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * sumDef_200) :
    D f * (2 * sumDef_200 * aeval x0 s ^ 2) = 2 * sumDef_200 * ((aeval x0 (derivative p) +
      aeval x0 (derivative q) * sumDef_200) * aeval x0 s - (aeval x0 p + aeval x0 q * sumDef_200) *
        aeval x0 (derivative s)) + aeval x0 q * aeval x0 (derivative G) * aeval x0 s := by
  have h1 := congrArg D hf
  have h2 := congrArg D hy
  simp only [Derivation.leibniz, Derivation.map_add, Derivation.map_aeval, hx, smul_eq_mul,
    mul_one] at h1
  simp only [Derivation.leibniz_pow, Derivation.map_aeval, hx, smul_eq_mul, nsmul_eq_mul,
    mul_one] at h2
  linear_combination (2 * sumDef_200 * aeval x0 s) * h1 + (aeval x0 q * aeval x0 s) * h2 -
    (2 * sumDef_200 * aeval x0 (derivative s)) * hf

section Eval
variable {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ} {c x : K} (hc : c ∈ B) (hcx : c * x ∈ B)

theorem sum_prod_le_lem_12 (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) :
    c ^ N * aeval x r = ∑ i ∈ Finset.range (N + 1),
      algebraMap k K (r.coeff i) * (c * x) ^ i * c ^ (N - i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Algebra.smul_def, mul_pow, ← pow_sub_mul_pow c hi']
  ring

include hc hcx in
theorem matrix_linear_mem_of_mvpoly_poly_lem_124 (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) : c ^ N * aeval x r ∈ B := by
  rw [sum_prod_le_lem_12 r hN]
  exact B.sum_mem fun i _ =>
    B.mul_mem (B.mul_mem (B.algebraMap_mem _) (B.pow_mem hcx _)) (B.pow_mem hc _)

theorem convex_measure_eq_of_nat_deg_lem_2 (hε : ε.comp (algebraMap k B) = σ) (r : k[X]) {N : ℕ}
    (hN : r.natDegree ≤ N) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    ε ⟨_, matrix_linear_mem_of_mvpoly_poly_lem_124 hc hcx r hN⟩ =
      ε ⟨c, hc⟩ ^ N * (r.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have he : (⟨_, matrix_linear_mem_of_mvpoly_poly_lem_124 hc hcx r hN⟩ : B) = ∑ i ∈ Finset.range (N + 1),
      algebraMap k B (r.coeff i) * (⟨_, hcx⟩ : B) ^ i * (⟨c, hc⟩ : B) ^ (N - i) := by
    apply Subtype.ext
    simp [sum_prod_le_lem_12 r hN]
  have hσ : ∀ a, ε (algebraMap k B a) = σ a := fun a => by rw [← hε]; rfl
  rw [he, eval_map, eval₂_eq_sum_range' σ (Nat.lt_succ_of_le hN), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_mul, map_pow, map_pow, hσ, div_pow, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hi']
  field_simp

include hc hcx in
theorem convex_measure_eq_lem_3462 (hε : ε.comp (algebraMap k B) = σ) {y : K} (h_mem_hyp_4048 : c * y ∈ B) {f : K}
    (hf : f ∈ B) {s p q : k[X]} (hfr : f * aeval x s = aeval x p + aeval x q * y)
    (h0 : ε ⟨c, hc⟩ ≠ 0) (hs : (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) ≠ 0) :
    ε ⟨f, hf⟩ = ((p.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) +
      (q.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) * (ε ⟨_, h_mem_hyp_4048⟩ / ε ⟨c, hc⟩)) /
        (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  set N := max s.natDegree (max p.natDegree q.natDegree)
  have hsN : s.natDegree ≤ N := le_max_left _ _
  have h_dvd_hyp_62 : p.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_dvd_hyp_110 : q.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have key : (⟨_, matrix_linear_mem_of_mvpoly_poly_lem_124 hc hcx s hsN⟩ : B) * ⟨f, hf⟩ * ⟨c, hc⟩ =
      ⟨c, hc⟩ * ⟨_, matrix_linear_mem_of_mvpoly_poly_lem_124 hc hcx p h_dvd_hyp_62⟩ +
        ⟨_, matrix_linear_mem_of_mvpoly_poly_lem_124 hc hcx q h_dvd_hyp_110⟩ * ⟨_, h_mem_hyp_4048⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    linear_combination (c ^ N * c) * hfr
  have h := congrArg ε key
  simp only [map_mul, map_add] at h
  rw [convex_measure_eq_of_nat_deg_lem_2 ε hc hcx hε s hsN h0, convex_measure_eq_of_nat_deg_lem_2 ε hc hcx hε p h_dvd_hyp_62 h0,
    convex_measure_eq_of_nat_deg_lem_2 ε hc hcx hε q h_dvd_hyp_110 h0] at h
  have hC : ε ⟨c, hc⟩ ^ N ≠ 0 := pow_ne_zero _ h0
  have hY : ε ⟨_, h_mem_hyp_4048⟩ = ε ⟨c, hc⟩ * (ε ⟨_, h_mem_hyp_4048⟩ / ε ⟨c, hc⟩) := (mul_div_cancel₀ _ h0).symm
  rw [hY] at h
  rw [eq_div_iff hs]
  apply mul_left_cancel₀ (mul_ne_zero hC h0)
  linear_combination h

include hc hcx in
theorem convex_measure_eq_of_nat_deg_lem (hε : ε.comp (algebraMap k B) = σ) {y : K} (h_mem_hyp_4048 : c * y ∈ B) {G : k[X]}
    (hy : y ^ 2 = aeval x G) (hG : 2 ≤ G.natDegree) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    (ε ⟨_, h_mem_hyp_4048⟩ / ε ⟨c, hc⟩) ^ 2 = (G.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have key : (⟨_, matrix_linear_mem_of_mvpoly_poly_lem_124 hc hcx G le_rfl⟩ : B) =
      ⟨_, h_mem_hyp_4048⟩ ^ 2 * ⟨c, hc⟩ ^ (G.natDegree - 2) := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hy]
    rw [← pow_sub_mul_pow c hG]
    ring
  have h := congrArg ε key
  rw [convex_measure_eq_of_nat_deg_lem_2 ε hc hcx hε G le_rfl h0, map_mul, map_pow, map_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero G.natDegree h0)
  rw [h, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hG, div_pow]
  field_simp

end Eval

section h_step_hyp_740

def mvpolyPolyDef_12 (i : Fin 4) (k : ℤ) : ℂ := ((3 * k + (i : ℕ) : ℤ) : ℂ)

def ideal_exists_lem (n : ℤ) : Set ℂ := {u | (n : ℝ) < u.re ∧ u.re < n + 1}

theorem convex_measure_eq_lem_6000 (n : ℤ) : IsOpen (ideal_exists_lem n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def IsArtinGaloisLtPred2 (u : ℂ) : Fin 4 × ℤ := (⟨(⌊u.re⌋ % 4).toNat, by omega⟩, ⌊u.re⌋ / 4)

theorem convex_measure_eq_lem_1498 {u : ℂ} {i : Fin 4} {k : ℤ} (hu : u ∈ ideal_exists_lem (4 * k + (i : ℕ))) : IsArtinGaloisLtPred2 u = (i, k) := by
  have hf : ⌊u.re⌋ = 4 * k + (i : ℕ) := by
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hu
    push_cast at h1 h2 ⊢
    exact ⟨h1.le, h2⟩
  have hi := i.2
  simp only [IsArtinGaloisLtPred2, hf, Prod.mk.injEq]
  constructor
  · ext; simp only; omega
  · omega

theorem convex_measure_iff_lem_58 {u : ℂ} {i : Fin 4} {k : ℤ} :
    u ∈ ideal_exists_lem (4 * k + (i : ℕ)) ↔ u - mvpolyPolyDef_12 i k ∈ ideal_exists_lem k := by
  simp only [ideal_exists_lem, mvpolyPolyDef_12, Set.mem_ofPred_eq, Complex.sub_re, Complex.intCast_re]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def abs_exists_lem_108 (U : Fin 4 → Set ℂ) (p : Fin 4 × ℤ) : Set ℂ :=
  ideal_exists_lem (4 * p.2 + (p.1 : ℕ)) ∩ (fun u => u - mvpolyPolyDef_12 p.1 p.2) ⁻¹' U p.1

def IsMatrixLePred24 (U : Fin 4 → Set ℂ) : Set ℂ := ⋃ p, abs_exists_lem_108 U p

def polynomial_rings_mem_lem_2 {β : Type} (F : Fin 4 → ℂ → β) (u : ℂ) : β := F (IsArtinGaloisLtPred2 u).1 (u - mvpolyPolyDef_12 (IsArtinGaloisLtPred2 u).1 (IsArtinGaloisLtPred2 u).2)

theorem convex_measure_mem_lem_402 {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) : IsOpen (IsMatrixLePred24 U) :=
  isOpen_iUnion fun p => (convex_measure_eq_lem_6000 _).inter ((hU p.1).preimage (by fun_prop))

theorem convex_measure_eq_of_zmod_lem_380 {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ ideal_exists_lem (4 * k + (i : ℕ))) : polynomial_rings_mem_lem_2 F u = F i (u - mvpolyPolyDef_12 i k) := by
  simp only [polynomial_rings_mem_lem_2, convex_measure_eq_lem_1498 hu]

theorem convex_measure_eq_lem_3722 {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ ideal_exists_lem (4 * k + (i : ℕ))) : polynomial_rings_mem_lem_2 F =ᶠ[nhds u] fun v => F i (v - mvpolyPolyDef_12 i k) :=
  Filter.eventually_of_mem ((convex_measure_eq_lem_6000 _).mem_nhds hu) fun _ core_arithmetic_eq_lem_15176 => convex_measure_eq_of_zmod_lem_380 F core_arithmetic_eq_lem_15176

theorem convex_measure_iff_lem_222 {U : Fin 4 → Set ℂ} {u : ℂ} :
    u ∈ IsMatrixLePred24 U ↔ ∃ (i : Fin 4) (k : ℤ), u ∈ ideal_exists_lem (4 * k + (i : ℕ)) ∧ u - mvpolyPolyDef_12 i k ∈ U i := by
  simp only [IsMatrixLePred24, abs_exists_lem_108, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Prod.exists]

theorem deriv_eq_lem_252 (Φ : Fin 4 → ℂ → ℂ) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ ideal_exists_lem (4 * k + (i : ℕ))) : deriv (polynomial_rings_mem_lem_2 Φ) u = deriv (Φ i) (u - mvpolyPolyDef_12 i k) := by
  rw [(convex_measure_eq_lem_3722 Φ hu).deriv_eq, deriv_comp_sub_const]

theorem diff_on_diff_prop_lem_16 {U : Fin 4 → Set ℂ} {Φ : Fin 4 → ℂ → ℂ} (hU : ∀ i, IsOpen (U i))
    (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) : DifferentiableOn ℂ (polynomial_rings_mem_lem_2 Φ) (IsMatrixLePred24 U) := by
  intro u hu
  obtain ⟨i, k, hs, hm⟩ := convex_measure_iff_lem_222.1 hu
  have hd : DifferentiableAt ℂ (fun v => Φ i (v - mvpolyPolyDef_12 i k)) u :=
    ((hΦ i _ hm).differentiableAt ((hU i).mem_nhds hm)).comp u (by fun_prop)
  exact (hd.congr_of_eventuallyEq (convex_measure_eq_lem_3722 Φ hs)).differentiableWithinAt

theorem measurable_prop_lem_16 {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    Measurable (polynomial_rings_mem_lem_2 h) := by
  have : polynomial_rings_mem_lem_2 h = (fun q : ℂ × ℤ =>
      h (IsArtinGaloisLtPred2 (q.2 : ℂ)).1 (q.1 - mvpolyPolyDef_12 (IsArtinGaloisLtPred2 (q.2 : ℂ)).1 (IsArtinGaloisLtPred2 (q.2 : ℂ)).2))
      ∘ fun u => (u, ⌊u.re⌋) := by
    funext u
    simp [polynomial_rings_mem_lem_2, IsArtinGaloisLtPred2]
  rw [this]
  refine Measurable.comp ?_ (measurable_id.prodMk (Int.measurable_floor.comp Complex.measurable_re))
  exact measurable_from_prod_countable_left fun n =>
    (hh (IsArtinGaloisLtPred2 (n : ℂ)).1).comp (measurable_id.sub_const (mvpolyPolyDef_12 (IsArtinGaloisLtPred2 (n : ℂ)).1 (IsArtinGaloisLtPred2 (n : ℂ)).2))

end h_step_hyp_740

section CoreArithmeticNs1634

theorem disjoint_abs_le_lem : Pairwise (Function.onFun Disjoint ideal_exists_lem) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

theorem matrix_linear_eq_lem_12658 (U : Fin 4 → Set ℂ) (i : Fin 4) (k : ℤ) :
    abs_exists_lem_108 U (i, k) = (fun u => u - mvpolyPolyDef_12 i k) ⁻¹' (ideal_exists_lem k ∩ U i) := by
  ext u
  simp only [abs_exists_lem_108, Set.mem_inter_iff, Set.mem_preimage, convex_measure_iff_lem_58]

theorem deriv_norm_le_of_measurable_lem {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) (Φ : Fin 4 → ℂ → ℂ)
    {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ u in IsMatrixLePred24 U, polynomial_rings_mem_lem_2 h u * ‖deriv (polynomial_rings_mem_lem_2 Φ) u‖ₑ ^ 2 ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  refine (lintegral_iUnion_le _ _).trans ?_
  have hp : ∀ p : Fin 4 × ℤ, ∫⁻ u in abs_exists_lem_108 U p, polynomial_rings_mem_lem_2 h u * ‖deriv (polynomial_rings_mem_lem_2 Φ) u‖ₑ ^ 2 =
      ∫⁻ z in ideal_exists_lem p.2 ∩ U p.1, h p.1 z * ‖deriv (Φ p.1) z‖ₑ ^ 2 := by
    rintro ⟨i, k⟩
    have hm : MeasurableSet (ideal_exists_lem k ∩ U i) := ((convex_measure_eq_lem_6000 k).inter (hU i)).measurableSet
    show _ = ∫⁻ z in ideal_exists_lem k ∩ U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2
    rw [← (measurePreserving_sub_right volume (mvpolyPolyDef_12 i k)).setLIntegral_comp_preimage hm
      (f := fun z => h i z * ‖deriv (Φ i) z‖ₑ ^ 2)
      ((hh i).mul ((measurable_deriv (Φ i)).enorm.pow_const 2)), ← matrix_linear_eq_lem_12658]
    refine setLIntegral_congr_fun ((matrix_linear_eq_lem_12658 U i k) ▸ hm.preimage (by fun_prop)) fun u hu => ?_
    rw [convex_measure_eq_of_zmod_lem_380 h hu.1, deriv_eq_lem_252 Φ hu.1]
  simp_rw [hp]
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [← lintegral_iUnion (fun k => ((convex_measure_eq_lem_6000 k).inter (hU i)).measurableSet)
    (fun m n hmn => (disjoint_abs_le_lem hmn).mono Set.inter_subset_left Set.inter_subset_left)]
  exact lintegral_mono_set (Set.iUnion_subset fun k => Set.inter_subset_right)

def polynomial_rings_exists_of_prime_lem : Set ℂ := {z | ∃ n : ℤ, z.re = n}

theorem convex_measure_eq_zero_lem_786 : volume polynomial_rings_exists_of_prime_lem = 0 := by
  have hl : polynomial_rings_exists_of_prime_lem = ⋃ n : ℤ, Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [polynomial_rings_exists_of_prime_lem]
  rw [hl, measure_iUnion_null_iff]
  intro n
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := {(n : ℝ)} ×ˢ Set.univ)
    ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' ({(n : ℝ)} ×ˢ Set.univ) =
      Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem convex_measure_eq_zero_of_diff_on_diff_lem_2 {U : Set ℂ} {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) :
    volume (Φ '' (U ∩ polynomial_rings_exists_of_prime_lem)) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    ((hΦ.mono Set.inter_subset_left).restrictScalars ℝ)
    (measure_mono_null Set.inter_subset_right convex_measure_eq_zero_lem_786)

theorem deriv_abs_ne_zero_lem_2 {U : Fin 4 → Set ℂ} (Φ : Fin 4 → ℂ → ℂ) (h : Fin 4 → ℂ → ℝ≥0∞) {T : ℂ}
    (hT : T ∉ ⋃ i, Φ i '' (U i ∩ polynomial_rings_exists_of_prime_lem)) :
    ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑' u : {u ∈ IsMatrixLePred24 U | polynomial_rings_mem_lem_2 Φ u = T ∧ deriv (polynomial_rings_mem_lem_2 Φ) u ≠ 0}, polynomial_rings_mem_lem_2 h u := by
  have hl : ∀ i (z : ℂ), z ∈ U i → Φ i z = T → z.re ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro i z hz h_eq_hyp_6356 ⟨n, hn⟩
    exact hT (Set.mem_iUnion.2 ⟨i, z, ⟨hz, n, hn.symm⟩, h_eq_hyp_6356⟩)
  have hs : ∀ i (z : ℂ), z ∈ U i → Φ i z = T →
      z + mvpolyPolyDef_12 i ⌊z.re⌋ ∈ ideal_exists_lem (4 * ⌊z.re⌋ + (i : ℕ)) := by
    intro i z hz h_eq_hyp_6356
    rw [convex_measure_iff_lem_58, add_sub_cancel_right]
    exact ⟨lt_of_le_of_ne (Int.floor_le z.re) fun e => hl i z hz h_eq_hyp_6356 ⟨_, e⟩,
      Int.lt_floor_add_one z.re⟩
  let e : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) →
      {u ∈ IsMatrixLePred24 U | polynomial_rings_mem_lem_2 Φ u = T ∧ deriv (polynomial_rings_mem_lem_2 Φ) u ≠ 0} := fun x =>
    ⟨x.2.1 + mvpolyPolyDef_12 x.1 ⌊x.2.1.re⌋, by
      obtain ⟨i, z, hz, h_eq_hyp_6356, hd⟩ := x
      have hm := hs i z hz h_eq_hyp_6356
      refine ⟨convex_measure_iff_lem_222.2 ⟨i, _, hm, by rwa [add_sub_cancel_right]⟩, ?_, ?_⟩
      · rw [convex_measure_eq_of_zmod_lem_380 Φ hm, add_sub_cancel_right, h_eq_hyp_6356]
      · rw [deriv_eq_lem_252 Φ hm, add_sub_cancel_right]; exact hd⟩
  have he : Function.Injective e := by
    rintro ⟨i, z, hz, h_eq_hyp_6356, hd⟩ ⟨i', z', hz', h_mem_hyp_532, hd'⟩ hee
    have hu : z + mvpolyPolyDef_12 i ⌊z.re⌋ = z' + mvpolyPolyDef_12 i' ⌊z'.re⌋ := congrArg Subtype.val hee
    have h1 := convex_measure_eq_lem_1498 (hs i z hz h_eq_hyp_6356)
    have h2 := convex_measure_eq_lem_1498 (hs i' z' hz' h_mem_hyp_532)
    rw [hu, h2] at h1
    obtain ⟨rfl, hk⟩ := Prod.mk.inj h1
    rw [hk] at hu
    exact Sigma.subtype_ext rfl (add_right_cancel hu)
  calc ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z
      = ∑' x : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), polynomial_rings_mem_lem_2 h (e x) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun z => ?_
        obtain ⟨z, hz, h_eq_hyp_6356, hd⟩ := z
        simp only [e]
        rw [convex_measure_eq_of_zmod_lem_380 h (hs i z hz h_eq_hyp_6356), add_sub_cancel_right]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he (fun u => polynomial_rings_mem_lem_2 h u.1)

theorem deriv_norm_ne_zero_of_diff_on_diff_lem (h_step_hyp_18198 : ConvexMeasureNs706) {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {Φ : Fin 4 → ℂ → ℂ} (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) {h : Fin 4 → ℂ → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) :
    ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  have hN : volume (⋃ i, Φ i '' (U i ∩ polynomial_rings_exists_of_prime_lem)) = 0 :=
    measure_iUnion_null fun i => convex_measure_eq_zero_of_diff_on_diff_lem_2 (hΦ i)
  calc _ ≤ ∫⁻ T, ∑' u : {u ∈ IsMatrixLePred24 U | polynomial_rings_mem_lem_2 Φ u = T ∧ deriv (polynomial_rings_mem_lem_2 Φ) u ≠ 0}, polynomial_rings_mem_lem_2 h u := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with T hT
        exact deriv_abs_ne_zero_lem_2 Φ h hT
    _ ≤ ∫⁻ u in IsMatrixLePred24 U, polynomial_rings_mem_lem_2 h u * ‖deriv (polynomial_rings_mem_lem_2 Φ) u‖ₑ ^ 2 :=
        h_step_hyp_18198 _ _ _ (convex_measure_mem_lem_402 hU) (diff_on_diff_prop_lem_16 hU hΦ) (measurable_prop_lem_16 hh)
    _ ≤ _ := deriv_norm_le_of_measurable_lem hU Φ hh

end CoreArithmeticNs1634

section IsNcardEventuallyPred

def IsConvexMeasureLtPred2 (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else -1

def IsConvexMeasureEqZeroPred8 (i : Fin 4) : ℂ :=
  (if (i : ℕ) < 2 then 1 else Complex.I) * (if (i : ℕ) % 2 = 0 then 1 else -1)

theorem convex_measure_lt_lem_46 (i : Fin 4) : IsConvexMeasureEqZeroPred8 i ^ 2 * IsConvexMeasureLtPred2 i = 1 := by
  fin_cases i <;> simp [IsConvexMeasureEqZeroPred8, IsConvexMeasureLtPred2]

def matrix_linear_le_of_matrix_lem_2 (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : ℂ := IsConvexMeasureEqZeroPred8 i * (IsConvexMeasureLtPred2 i * Gc.eval z) ^ (2⁻¹ : ℂ)

def matrix_linear_prop_of_mvpoly_poly_lem_2 (Gc : ℂ[X]) (i : Fin 4) : Set ℂ := {z | IsConvexMeasureLtPred2 i * Gc.eval z ∈ Complex.slitPlane}

theorem poly_eq_lem_88 (Gc : ℂ[X]) (i : Fin 4) : IsOpen (matrix_linear_prop_of_mvpoly_poly_lem_2 Gc i) :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul (Polynomial.continuous Gc))

theorem convex_measure_ne_zero_lem_42 (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : matrix_linear_le_of_matrix_lem_2 Gc i z ^ 2 = Gc.eval z := by
  rw [matrix_linear_le_of_matrix_lem_2, mul_pow, Complex.cpow_ofNat_inv_pow, ← mul_assoc, convex_measure_lt_lem_46, one_mul]

theorem convex_measure_ne_zero_lem_164 {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc i) : matrix_linear_le_of_matrix_lem_2 Gc i z ≠ 0 := by
  intro h
  have h2 := convex_measure_ne_zero_lem_42 Gc i z
  rw [h, zero_pow two_ne_zero] at h2
  have : IsConvexMeasureLtPred2 i * Gc.eval z = 0 := by rw [← h2, mul_zero]
  exact Complex.slitPlane_ne_zero hz this

theorem has_deriv_deriv_prop_lem_4 {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc i) :
    HasDerivAt (matrix_linear_le_of_matrix_lem_2 Gc i) ((derivative Gc).eval z / (2 * matrix_linear_le_of_matrix_lem_2 Gc i z)) z := by
  have hd : HasDerivAt (fun z => IsConvexMeasureLtPred2 i * Gc.eval z) (IsConvexMeasureLtPred2 i * (derivative Gc).eval z) z :=
    (Gc.hasDerivAt z).const_mul _
  have h := (hd.cpow_const (c := 2⁻¹) hz).const_mul (IsConvexMeasureEqZeroPred8 i)
  refine h.congr_deriv ?_
  have hb := convex_measure_ne_zero_lem_164 hz
  have hs : (IsConvexMeasureLtPred2 i * Gc.eval z) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h0; apply hb; rw [matrix_linear_le_of_matrix_lem_2, h0, mul_zero]
  have e1 : (IsConvexMeasureLtPred2 i * Gc.eval z) ^ ((2⁻¹ : ℂ) - 1) =
      ((IsConvexMeasureLtPred2 i * Gc.eval z) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [show (2⁻¹ : ℂ) - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  rw [e1, matrix_linear_le_of_matrix_lem_2]
  have hk := convex_measure_lt_lem_46 i
  have hbf : IsConvexMeasureEqZeroPred8 i ≠ 0 := by
    intro h0; rw [h0] at hk; simp at hk
  generalize (IsConvexMeasureLtPred2 i * Gc.eval z) ^ (2⁻¹ : ℂ) = r at hs ⊢
  calc IsConvexMeasureEqZeroPred8 i * (2⁻¹ * r⁻¹ * (IsConvexMeasureLtPred2 i * (derivative Gc).eval z))
      = (IsConvexMeasureEqZeroPred8 i ^ 2 * IsConvexMeasureLtPred2 i) * (derivative Gc).eval z / (2 * (IsConvexMeasureEqZeroPred8 i * r)) := by
        field_simp
    _ = _ := by rw [hk, one_mul]

theorem convex_measure_exists_lem_430 {Gc : ℂ[X]} {z w : ℂ} (hw : w ^ 2 = Gc.eval z) (h0 : w ≠ 0) :
    ∃ i, z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc i ∧ matrix_linear_le_of_matrix_lem_2 Gc i z = w := by
  have key : ∀ i, z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc i → matrix_linear_le_of_matrix_lem_2 Gc i z = w ∨ matrix_linear_le_of_matrix_lem_2 Gc i z = -w := by
    intro i _
    have h := convex_measure_ne_zero_lem_42 Gc i z
    rw [← hw] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : ∀ i : Fin 4, IsConvexMeasureEqZeroPred8 (i + 1 + 1 - 1 - 1) = IsConvexMeasureEqZeroPred8 i := fun i => by simp
  by_cases hs : Gc.eval z ∈ Complex.slitPlane
  · have h_deriv_hyp_28 : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc 0 := by simpa [matrix_linear_prop_of_mvpoly_poly_lem_2, IsConvexMeasureLtPred2] using hs
    have h_eq_hyp_8490 : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc 1 := by simpa [matrix_linear_prop_of_mvpoly_poly_lem_2, IsConvexMeasureLtPred2] using hs
    rcases key 0 h_deriv_hyp_28 with h | h
    · exact ⟨0, h_deriv_hyp_28, h⟩
    · refine ⟨1, h_eq_hyp_8490, ?_⟩
      have : matrix_linear_le_of_matrix_lem_2 Gc 1 z = -matrix_linear_le_of_matrix_lem_2 Gc 0 z := by simp [matrix_linear_le_of_matrix_lem_2, IsConvexMeasureEqZeroPred8, IsConvexMeasureLtPred2]
      rw [this, h, neg_neg]
  · have hG : Gc.eval z ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 h0
    have hs' : -Gc.eval z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simp only [not_or, not_lt, ne_eq, not_not] at hs
      left
      simp only [Complex.neg_re]
      have : (Gc.eval z).re ≠ 0 := fun core_arithmetic_eq_of_has_deriv_lem_2 => hG (Complex.ext core_arithmetic_eq_of_has_deriv_lem_2 hs.2)
      exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
    have h2' : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc 2 := by simpa [matrix_linear_prop_of_mvpoly_poly_lem_2, IsConvexMeasureLtPred2] using hs'
    have h_eq_hyp_9622 : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc 3 := by simpa [matrix_linear_prop_of_mvpoly_poly_lem_2, IsConvexMeasureLtPred2] using hs'
    rcases key 2 h2' with h | h
    · exact ⟨2, h2', h⟩
    · refine ⟨3, h_eq_hyp_9622, ?_⟩
      have : matrix_linear_le_of_matrix_lem_2 Gc 3 z = -matrix_linear_le_of_matrix_lem_2 Gc 2 z := by simp [matrix_linear_le_of_matrix_lem_2, IsConvexMeasureEqZeroPred8, IsConvexMeasureLtPred2]
      rw [this, h, neg_neg]

end IsNcardEventuallyPred

section WittSubspaceWeightsNs4

def derivDef_100 {R : Type} [CommRing R] (G Q S : R[X]) : R[X] :=
  2 * derivative Q * S * G - 2 * Q * derivative S * G + Q * derivative G * S

def derivDef_82 {R : Type} [CommRing R] (P S : R[X]) : R[X] := 2 * derivative P * S - 2 * P * derivative S

theorem convex_measure_eq_lem_2890 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (G Q S : R[X]) :
    (derivDef_100 G Q S).map f = derivDef_100 (G.map f) (Q.map f) (S.map f) := by
  simp [derivDef_100, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem convex_measure_eq_lem_1184 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P S : R[X]) :
    (derivDef_82 P S).map f = derivDef_82 (P.map f) (S.map f) := by
  simp [derivDef_82, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem poly_deriv_ne_zero_of_mvpoly_lem [CharZero k] {f : k⸨X⸩} (hf : f.order < 0) :
    LaurentSeries.derivative k f ≠ 0 := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by intro h; simp [h] at hf
  intro hd
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 f (f.order - 1)
  simp only [Function.iterate_one, hd, HahnSeries.coeff_zero] at h
  have hc : f.coeff f.order ≠ 0 := fun h0 => core_arithmetic_eq_zero_lem_46 (HahnSeries.coeff_order_eq_zero.1 h0)
  simp [descPochhammer_one] at h
  rcases h with h | h
  · omega
  · exact core_arithmetic_eq_zero_lem_46 h

theorem has_deriv_eq_lem_80 {Gc CoreArithmeticNs3006 IsAbsExistsPred382 Sc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 Gc i)
    (hS : Sc.eval z ≠ 0) :
    HasDerivAt (fun z => (CoreArithmeticNs3006.eval z + IsAbsExistsPred382.eval z * matrix_linear_le_of_matrix_lem_2 Gc i z) / Sc.eval z)
      (((derivDef_100 Gc IsAbsExistsPred382 Sc).eval z + (derivDef_82 CoreArithmeticNs3006 Sc).eval z * matrix_linear_le_of_matrix_lem_2 Gc i z) /
        (2 * matrix_linear_le_of_matrix_lem_2 Gc i z * Sc.eval z ^ 2)) z := by
  have h := ((CoreArithmeticNs3006.hasDerivAt z).add ((IsAbsExistsPred382.hasDerivAt z).mul (has_deriv_deriv_prop_lem_4 hz))).div
    (Sc.hasDerivAt z) hS
  refine h.congr_deriv ?_
  have hb := convex_measure_ne_zero_lem_164 hz
  have hsq := convex_measure_ne_zero_lem_42 Gc i z
  simp only [Pi.add_apply, Pi.mul_apply, derivDef_100, derivDef_82, eval_add, eval_sub, eval_mul, eval_ofNat]
  field_simp
  linear_combination
    (2 * (derivative IsAbsExistsPred382).eval z * Sc.eval z - 2 * IsAbsExistsPred382.eval z * (derivative Sc).eval z) * hsq

theorem convex_measure_eq_lem_1600 (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 sumDef_200 f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : sumDef_200 ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * sumDef_200) :
    D f * (2 * sumDef_200 * aeval x0 s ^ 2) = aeval x0 (derivDef_100 G q s) + aeval x0 (derivDef_82 p s) * sumDef_200 := by
  rw [deriv_eq_lem_202 D hx hy hf]
  simp only [derivDef_100, derivDef_82, map_sub, map_add, map_mul, map_ofNat]
  linear_combination (2 * aeval x0 (derivative q) * aeval x0 s -
    2 * aeval x0 q * aeval x0 (derivative s)) * hy

theorem core_arithmetic_eq_of_disjoint_lem {B : Subalgebra k K} {σ : k →+* ℂ} (ε₁ ε₂ : B →+* ℂ)
    (h₁ : ε₁.comp (algebraMap k B) = σ) (h₂ : ε₂.comp (algebraMap k B) = σ) {ι : Type}
    [Fintype ι] (φ D : B) (E : ι → B) (hφ : ε₁ φ = ε₂ φ) (hD : ε₁ D = ε₂ D) (hD0 : ε₁ D ≠ 0)
    (hE : ∀ l, ε₁ (E l) = ε₂ (E l))
    (h_mem_hyp_2074 : ∀ f : B, ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l) (f : B) :
    ε₁ f = ε₂ f := by
  obtain ⟨R, hR⟩ := h_mem_hyp_2074 f
  have e₁ := congrArg ε₁ hR
  have e₂ := congrArg ε₂ hR
  simp only [map_mul, map_sum, artin_galois_mem_of_mvpoly_poly_lem_72 ε₁ h₁, artin_galois_mem_of_mvpoly_poly_lem_72 ε₂ h₂] at e₁ e₂
  simp only [hφ, hE, ← e₂, hD] at e₁
  exact mul_left_cancel₀ (hD ▸ hD0) e₁

theorem sum_eq_lem_274 [CharZero k] (e : IsMvpolyPolyDegLtPred4) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : IsFinrankEventuallyPred k K g)
    (h_step_hyp_30238 : ∀ f : K, ∃ c ≠ 0, IsArtinGaloisExistsPred56 j c ∧ IsArtinGaloisExistsPred56 j (c * f)) {φ : K} (hφ : (j φ).order < 0) :
    ∃ (ι : Type) (_ : Fintype ι) (D : K) (E : ι → K), D ≠ 0 ∧ IsArtinGaloisExistsPred56 j D ∧
      (∀ l, IsArtinGaloisExistsPred56 j (E l)) ∧ ∀ f, IsArtinGaloisExistsPred56 j f → ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l := by
  classical
  obtain ⟨matrix_linear_mem_lem_1702, hfd, -⟩ := hK.2 φ (convex_measure_prop_lem_928 hφ)
  obtain ⟨hfin, -, -, -, -⟩ := e.closure k K φ matrix_linear_mem_lem_1702 hfd
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose d core_arithmetic_exists_lem_828 h_le_hyp_3500 matrix_linear_eq_lem_5466 using fun l : s => h_step_hyp_30238 (l.1 : K)
  refine ⟨s, inferInstance, ∏ l, d l, fun l => (∏ l, d l) * (l.1 : K),
    Finset.prod_ne_zero_iff.2 fun l _ => core_arithmetic_exists_lem_828 l, ?_, ?_, ?_⟩
  · exact (convex_measure_iff_lem_364).1 (Subalgebra.prod_mem _ fun l _ => h_le_hyp_3500 l)
  · intro l
    have : (∏ l, d l) * (l.1 : K) = (∏ l' ∈ Finset.univ.erase l, d l') * (d l * l.1) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]; ring
    show IsArtinGaloisExistsPred56 j ((∏ l, d l) * (l.1 : K))
    rw [this]
    exact (convex_measure_iff_lem_364).1 (Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun l' _ => h_le_hyp_3500 l') (matrix_linear_eq_lem_5466 l))
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin k {φ}) f := convex_measure_prop_lem_1236 j hφ hf
    have hm : (⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
        Submodule.span (Algebra.adjoin k {φ}) (s : Set _) := by rw [hs]; trivial
    obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hm
    have hr' : f = ∑ a ∈ s, (r a : K) * (a : K) := by
      rw [show f = ((⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) : K) from rfl, ← hr]
      simp [Algebra.smul_def]
    choose R hR using fun l : s => (AlgHom.mem_range _).1
      (show (r l : K) ∈ (aeval (R := k) φ).range by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (r l).2)
    refine ⟨R, ?_⟩
    rw [hr', Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hR l]; ring

theorem core_arithmetic_prop_lem_194 [CharZero k] (e : IsMvpolyPolyDegLtPred4) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : IsFinrankEventuallyPred k K g)
    {φ : K} (hφ : (j φ).order < 0) (h_step_hyp_49866 : IsArtinGaloisExistsPred56 j φ) (σ : k →+* ℂ) {u : K} (hu0 : u ≠ 0)
    (huo : IsArtinGaloisExistsPred56 j u) :
    {T : ℂ | ∃ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ ∧
      χ ⟨j φ, convex_measure_mem_lem_34 j h_step_hyp_49866⟩ = T ∧ pull j χ ⟨u, huo⟩ = 0}.Countable := by
  obtain ⟨P, hP0, q, h_step_hyp_56282, hP⟩ := convex_measure_eq_lem_3214 e j hK hφ h_step_hyp_49866 hu0 huo
  refine (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero (f := σ) hP0)).countable.mono ?_
  rintro T ⟨χ, hχ, rfl, h0⟩
  exact convex_measure_eq_zero_lem_932 (pull j χ) (submodule_eq_lem_244 j χ hχ) h_step_hyp_49866 huo h_step_hyp_56282 hP h0

theorem norm_le_lem_220 {p w d G : ℂ} (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 ≤ ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
  by_cases hd : d = 0
  · simp [hd]
  refine le_of_eq ?_
  calc ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 = ‖p ^ 2 * (w ^ 2)⁻¹‖ₑ := by
        rw [← enorm_pow, ← enorm_pow, ← enorm_mul]
        congr 1
        field_simp
    _ = ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
        rw [enorm_mul, enorm_pow, hw, enorm_inv (hw ▸ pow_ne_zero 2 hw0), div_eq_mul_inv]

theorem witt_subspace_eq_of_fin_place_lem_36 {h_step_hyp_35054 h_step_hyp_1494 h_step_hyp_15592 core_arithmetic_eq_zero_lem_70 MatrixLinearNs466 WittSubspaceWeightNs10 N2 w : ℂ} (artin_galois_eq_lem_3870 : h_step_hyp_15592 ≠ 0) (hS : MatrixLinearNs466 ≠ 0) (hw : w ≠ 0)
    (hd : h_step_hyp_35054 + h_step_hyp_1494 * w ≠ 0) (hp : WittSubspaceWeightNs10 + N2 * w ≠ 0) (hm : WittSubspaceWeightNs10 - N2 * w ≠ 0) :
    (h_step_hyp_35054 * (2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * WittSubspaceWeightNs10) + h_step_hyp_1494 * -(2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * N2) * w ^ 2 +
      (h_step_hyp_35054 * -(2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * N2) + h_step_hyp_1494 * (2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * WittSubspaceWeightNs10)) * w) /
        (h_step_hyp_15592 * (WittSubspaceWeightNs10 ^ 2 - N2 ^ 2 * w ^ 2)) / ((h_step_hyp_35054 + h_step_hyp_1494 * w) / h_step_hyp_15592) =
      core_arithmetic_eq_zero_lem_70 / (w * ((WittSubspaceWeightNs10 + N2 * w) / (2 * w * MatrixLinearNs466 ^ 2))) := by
  have e : h_step_hyp_35054 * (2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * WittSubspaceWeightNs10) + h_step_hyp_1494 * -(2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * N2) * w ^ 2 +
      (h_step_hyp_35054 * -(2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * N2) + h_step_hyp_1494 * (2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * WittSubspaceWeightNs10)) * w =
      2 * core_arithmetic_eq_zero_lem_70 * MatrixLinearNs466 ^ 2 * (h_step_hyp_35054 + h_step_hyp_1494 * w) * (WittSubspaceWeightNs10 - N2 * w) := by ring
  have e2 : WittSubspaceWeightNs10 ^ 2 - N2 ^ 2 * w ^ 2 = (WittSubspaceWeightNs10 + N2 * w) * (WittSubspaceWeightNs10 - N2 * w) := by ring
  have hm' : WittSubspaceWeightNs10 - w * N2 ≠ 0 := by rwa [mul_comm w]
  have hp' : WittSubspaceWeightNs10 + w * N2 ≠ 0 := by rwa [mul_comm w]
  rw [e, e2]
  field_simp

end WittSubspaceWeightsNs4

end ConvexMeasureEvalNs

theorem ConvexMeasureEvalNs : IsCoreArithmeticEqPred1552 := by
  intro e abs_eq_zero_lem_442 matrix_linear_prop_lem_2132 h_step_hyp_18198 k K _ _ _ _ g G p x y a b j hG hH hgen hat hp σ h_sum_hyp_258
  classical
  obtain ⟨h2, hsep, IsPolyCoeffNatDegLePred6, -⟩ := hG
  have h_lt_hyp_2122 : 0 < G.natDegree := by omega
  have val_fld_4718 : 2 ≤ G.natDegree := by omega
  have h_ne_zero_hyp_1506 : G ≠ 0 := fun h => by simp [h] at IsPolyCoeffNatDegLePred6
  obtain ⟨h_eq_hyp_6246, hy, -⟩ := id hH
  have hax : ∀ r : k[X], r ≠ 0 → aeval x r ≠ 0 := fun r hr h => h_eq_hyp_6246 ⟨r, hr, h⟩
  have hy0 : y ≠ 0 := by
    intro h; apply hax G h_ne_zero_hyp_1506; rw [← hy, h, zero_pow two_ne_zero]
  have ht : (j (x - algebraMap k K a)).order = 1 := by
    rw [map_sub, AlgHom.commutes, hat.1, add_sub_cancel_left]; simp
  obtain ⟨schemesCurvesDef_408, h_step_hyp_49866, hφ⟩ := e.val_fld_2594 k K g j hgen ⟨_, ht⟩
  obtain ⟨-, -, h_step_hyp_30238⟩ := e.card_le_of_prime_lem_16 k K g j hgen ⟨_, ht⟩
  obtain ⟨matrix_linear_eq_lem_8968, -⟩ := e.prime_abs_eq_lem k K g j hgen ⟨_, ht⟩
  obtain ⟨-, hind, hrep⟩ := matrix_linear_prop_lem_2132 k K G x y h2 hsep h_lt_hyp_2122 hH
  obtain ⟨c1, h_le_hyp_7092, h_step_hyp_52412, h_step_hyp_58266⟩ := h_step_hyp_30238 x
  obtain ⟨c2, h_step_hyp_37598, h_step_hyp_24498, h_step_hyp_16546⟩ := h_step_hyp_30238 y
  have hc0 : c1 * c2 ≠ 0 := mul_ne_zero h_le_hyp_7092 h_step_hyp_37598
  have matrix_linear_eq_lem_10524 : c1 * c2 ∈ ConvexMeasureEvalNs.IsTensorLiouvilleLtPred j := Subalgebra.mul_mem _ h_step_hyp_52412 h_step_hyp_24498
  have hcx : c1 * c2 * x ∈ ConvexMeasureEvalNs.IsTensorLiouvilleLtPred j := by
    rw [show c1 * c2 * x = c1 * x * c2 by ring]; exact Subalgebra.mul_mem _ h_step_hyp_58266 h_step_hyp_24498
  have h_mem_hyp_4048 : c1 * c2 * y ∈ ConvexMeasureEvalNs.IsTensorLiouvilleLtPred j := by
    rw [show c1 * c2 * y = c1 * (c2 * y) by ring]; exact Subalgebra.mul_mem _ h_step_hyp_52412 h_step_hyp_16546
  obtain ⟨⟨P, Q, S, hS0, h_step_hyp_18436⟩, -⟩ := hrep schemesCurvesDef_408
  obtain ⟨D, hD⟩ := abs_eq_zero_lem_442 k
  have h_coeff_ne_zero_hyp_14 : D (j x) = 1 := by
    rw [hat.1, map_add, D.map_algebraMap, zero_add, hD, ConvexMeasureEvalNs.deriv_eq_lem_108]
  have h_step_hyp_59288 : (j y) ^ 2 = aeval (j x) G := by rw [← map_pow, hy, aeval_algHom_apply]
  have h_step_hyp_37758 : j schemesCurvesDef_408 * aeval (j x) S = aeval (j x) P + aeval (j x) Q * j y := by
    simpa [← aeval_algHom_apply] using congrArg j h_step_hyp_18436
  have h_step_hyp_13790 := ConvexMeasureEvalNs.convex_measure_eq_lem_1600 D h_coeff_ne_zero_hyp_14 h_step_hyp_59288 h_step_hyp_37758
  set n1 := ConvexMeasureEvalNs.derivDef_100 G Q S with hn1
  set polynomial_rings_not_lem_24 := ConvexMeasureEvalNs.derivDef_82 P S with hn2
  set ν := aeval x n1 + aeval x polynomial_rings_not_lem_24 * y with hν
  have h_le_hyp_6772 : j ν = aeval (j x) n1 + aeval (j x) polynomial_rings_not_lem_24 * j y := by
    simp only [hν, map_add, map_mul, ← aeval_algHom_apply]
  have hS1 : aeval x S ≠ 0 := hax S hS0
  have h_mem_hyp_3684 : aeval (j x) S ≠ 0 := by rw [aeval_algHom_apply]; exact (map_ne_zero j).2 hS1
  have h_step_hyp_25694 : j y ≠ 0 := (map_ne_zero j).2 hy0
  have h_step_hyp_38230 : D (j schemesCurvesDef_408) ≠ 0 := by rw [hD]; exact ConvexMeasureEvalNs.poly_deriv_ne_zero_of_mvpoly_lem hφ
  have h_lt_hyp_468 : ν ≠ 0 := by
    intro h
    have h' : j ν = 0 := by rw [h, map_zero]
    rw [h_le_hyp_6772, ← h_step_hyp_13790] at h'
    have h_ne_zero_hyp_1294 : (2 : k⸨X⸩) ≠ 0 := by
      have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
    exact mul_ne_zero h_step_hyp_38230 (mul_ne_zero (mul_ne_zero h_ne_zero_hyp_1294 h_step_hyp_25694) (pow_ne_zero 2 h_mem_hyp_3684)) h'
  have hν' : aeval x n1 - aeval x polynomial_rings_not_lem_24 * y ≠ 0 := by
    intro h
    have h' := hind n1 (-polynomial_rings_not_lem_24) (by rw [map_neg]; linear_combination h)
    apply h_lt_hyp_468; rw [hν, h'.1, neg_eq_zero.1 h'.2]; simp
  set m := n1 ^ 2 - polynomial_rings_not_lem_24 ^ 2 * G with h_step_hyp_22828
  have hm : aeval x m = ν * (aeval x n1 - aeval x polynomial_rings_not_lem_24 * y) := by
    simp only [h_step_hyp_22828, hν, map_sub, map_mul, map_pow]; linear_combination (aeval x polynomial_rings_not_lem_24) ^ 2 * hy
  have hm0 : aeval x m ≠ 0 := by rw [hm]; exact mul_ne_zero h_lt_hyp_468 hν'
  set f := 2 * aeval x p * aeval x S ^ 2 / ν with h_step_hyp_24744
  have hfr : f * aeval x m = aeval x (2 * p * S ^ 2 * n1) +
      aeval x (-(2 * p * S ^ 2 * polynomial_rings_not_lem_24)) * y := by
    rw [hm, h_step_hyp_24744]; simp only [map_mul, map_neg, map_pow, map_ofNat]; field_simp; ring
  obtain ⟨d, core_arithmetic_exists_lem_828, h_le_hyp_3500, h_step_hyp_42232⟩ := h_step_hyp_30238 f
  obtain ⟨⟨pd, core_arithmetic_eq_lem_23704, sd, h_step_hyp_29814, hdr⟩, -⟩ := hrep d
  set A := 2 * p * S ^ 2 * n1 with hA
  set B := -(2 * p * S ^ 2 * polynomial_rings_not_lem_24) with hB
  have h_step_hyp_37244 : d * f * aeval x (sd * m) = aeval x (pd * A + core_arithmetic_eq_lem_23704 * B * G) +
      aeval x (pd * B + core_arithmetic_eq_lem_23704 * A) * y := by
    have e1 : d * f * aeval x (sd * m) = (d * aeval x sd) * (f * aeval x m) := by
      rw [map_mul]; ring
    rw [e1, hdr, hfr]
    simp only [map_add, map_mul]
    linear_combination (aeval x core_arithmetic_eq_lem_23704 * aeval x B) * hy
  have hφA : j schemesCurvesDef_408 ∈ regularOff j := ConvexMeasureEvalNs.convex_measure_mem_lem_34 j h_step_hyp_49866
  have h_sum_le_hyp_20 : j d ∈ regularOff j := ConvexMeasureEvalNs.convex_measure_mem_lem_34 j h_le_hyp_3500
  have h_step_hyp_17856 : j (d * f) ∈ regularOff j := ConvexMeasureEvalNs.convex_measure_mem_lem_34 j h_step_hyp_42232
  refine ⟨⟨j schemesCurvesDef_408, hφA⟩, ⟨j (d * f), h_step_hyp_17856⟩, ⟨j d, h_sum_le_hyp_20⟩, ?_, ?_, ?_⟩
  · intro h; exact core_arithmetic_exists_lem_828 ((map_eq_zero j).1 (congrArg Subtype.val h))
  · show j d * j (aeval x p / y) = j (d * f) * LaurentSeries.derivative k (j schemesCurvesDef_408) ^ 1
    rw [pow_one, ← hD]
    have coeff_ne_zero_of_val_lem : 2 * j y * aeval (j x) S ^ 2 ≠ 0 := by
      have h_ne_zero_hyp_1294 : (2 : k⸨X⸩) ≠ 0 := by
        have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
      exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_1294 h_step_hyp_25694) (pow_ne_zero 2 h_mem_hyp_3684)
    have h_step_hyp_45852 : D (j schemesCurvesDef_408) = j (ν / (2 * y * aeval x S ^ 2)) := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_ofNat, ← aeval_algHom_apply, eq_div_iff coeff_ne_zero_of_val_lem,
        h_le_hyp_6772]
      exact h_step_hyp_13790
    rw [h_step_hyp_45852, ← map_mul, ← map_mul]
    congr 1
    have h2K : (2 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap k K)).2 h2; rwa [map_ofNat] at this
    rw [h_step_hyp_24744]
    field_simp
  · have hex : ((2 : ℝ) / ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [hex, ENNReal.rpow_natCast]
    obtain ⟨ι, _, complexAnalyticDef_62, E, h_step_hyp_3130, h_step_hyp_37558, h_step_hyp_57148, h_mem_hyp_2074⟩ := ConvexMeasureEvalNs.sum_eq_lem_274 e j hgen h_step_hyp_30238 hφ
    obtain ⟨⟨coeffDef_22, h_step_hyp_62858, h_step_hyp_36044, h_step_hyp_28294, h_le_hyp_5952⟩, -⟩ := hrep complexAnalyticDef_62
    choose pE h_step_hyp_49130 artinGaloisDef_678 h_step_hyp_34826 h_step_hyp_59776 using fun l => (hrep (E l)).1
    set c := c1 * c2 with h_step_hyp_53444
    set Gc := G.map σ with h_cont_hyp_150
    set CoreArithmeticNs3006 := P.map σ with hPc
    set IsAbsExistsPred382 := Q.map σ with matrix_linear_eq_lem_12664
    set Sc := S.map σ with hSc
    set pc := p.map σ with hpc
    let U : Fin 4 → Set ℂ := fun i => ConvexMeasureEvalNs.matrix_linear_prop_of_mvpoly_poly_lem_2 Gc i ∩ {z | Sc.eval z ≠ 0}
    let Φ : Fin 4 → ℂ → ℂ := fun i z => (CoreArithmeticNs3006.eval z + IsAbsExistsPred382.eval z * ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2 Gc i z) / Sc.eval z
    let hh : Fin 4 → ℂ → ℝ≥0∞ := fun i z =>
      ‖pc.eval z / (ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2 Gc i z * deriv (Φ i) z)‖ₑ ^ 2
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      (ConvexMeasureEvalNs.poly_eq_lem_88 Gc i).inter (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
    have h_step_hyp_29972 : ∀ i, DifferentiableOn ℂ (Φ i) (U i) := fun i z hz =>
      (ConvexMeasureEvalNs.has_deriv_eq_lem_80 hz.1 hz.2).differentiableAt.differentiableWithinAt
    have h_step_hyp_53824 : ∀ i, Measurable (hh i) := fun i => by
      have h_step_hyp_47926 : Measurable (ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2 Gc i) := by
        unfold ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2
        exact measurable_const.mul
          ((measurable_const.mul (Polynomial.continuous Gc).measurable).pow_const _)
      exact ((Polynomial.continuous _).measurable.div
        (h_step_hyp_47926.mul (measurable_deriv _))).enorm.pow_const 2
    have h_step_hyp_34742 : ∀ r : k[X], c ^ r.natDegree * aeval x r ∈ ConvexMeasureEvalNs.IsTensorLiouvilleLtPred j := fun r =>
      ConvexMeasureEvalNs.matrix_linear_mem_of_mvpoly_poly_lem_124 matrix_linear_eq_lem_10524 hcx r le_rfl
    have h_step_hyp_12686 : ∀ r : k[X], r ≠ 0 → c ^ r.natDegree * aeval x r ≠ 0 := fun r hr =>
      mul_ne_zero (pow_ne_zero _ hc0) (hax r hr)
    have hmp : m ≠ 0 := fun h => hm0 (by rw [h, map_zero])
    let good : (regularOff j →+* ℂ) → Prop := fun χ =>
      ConvexMeasureEvalNs.pull j χ ⟨c, matrix_linear_eq_lem_10524⟩ ≠ 0 ∧ ConvexMeasureEvalNs.pull j χ ⟨c * y, h_mem_hyp_4048⟩ ≠ 0 ∧
      ConvexMeasureEvalNs.pull j χ ⟨_, h_step_hyp_34742 S⟩ ≠ 0 ∧ ConvexMeasureEvalNs.pull j χ ⟨_, h_step_hyp_34742 m⟩ ≠ 0 ∧
      ConvexMeasureEvalNs.pull j χ ⟨d, h_le_hyp_3500⟩ ≠ 0 ∧ ConvexMeasureEvalNs.pull j χ ⟨_, h_step_hyp_34742 sd⟩ ≠ 0 ∧
      ConvexMeasureEvalNs.pull j χ ⟨complexAnalyticDef_62, h_step_hyp_37558⟩ ≠ 0 ∧ ConvexMeasureEvalNs.pull j χ ⟨_, h_step_hyp_34742 h_step_hyp_36044⟩ ≠ 0 ∧
      ∀ l, ConvexMeasureEvalNs.pull j χ ⟨_, h_step_hyp_34742 (artinGaloisDef_678 l)⟩ ≠ 0
    let schemes_curves_prop_lem_1272 : Set ℂ := {T | ∃ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ ∧
      χ ⟨j schemesCurvesDef_408, hφA⟩ = T ∧ ¬ good χ}
    have h_step_hyp_23802 : schemes_curves_prop_lem_1272.Countable := by
      have Z := fun (u : K) (hu0 : u ≠ 0) (huo : IsArtinGaloisExistsPred56 j u) =>
        ConvexMeasureEvalNs.core_arithmetic_prop_lem_194 e j hgen hφ h_step_hyp_49866 σ hu0 huo
      refine (((((((((Z _ hc0 matrix_linear_eq_lem_10524).union (Z _ (mul_ne_zero hc0 hy0) h_mem_hyp_4048)).union
        (Z _ (h_step_hyp_12686 S hS0) (h_step_hyp_34742 S))).union (Z _ (h_step_hyp_12686 m hmp) (h_step_hyp_34742 m))).union
        (Z _ core_arithmetic_exists_lem_828 h_le_hyp_3500)).union (Z _ (h_step_hyp_12686 sd h_step_hyp_29814) (h_step_hyp_34742 sd))).union (Z _ h_step_hyp_3130 h_step_hyp_37558)).union
        (Z _ (h_step_hyp_12686 h_step_hyp_36044 h_step_hyp_28294) (h_step_hyp_34742 h_step_hyp_36044))).union
        (Set.countable_iUnion fun l => Z _ (h_step_hyp_12686 (artinGaloisDef_678 l) (h_step_hyp_34826 l)) (h_step_hyp_34742 (artinGaloisDef_678 l)))).mono ?_
      rintro T ⟨χ, h1, h2, hg⟩
      simp only [good, not_and_or, not_not, not_forall] at hg
      rcases hg with h | h | h | h | h | h | h | h | ⟨l, h⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))
      · exact Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))
      · exact Or.inl (Or.inr (⟨χ, h1, h2, h⟩))
      · exact Or.inr (Set.mem_iUnion.2 ⟨l, ⟨χ, h1, h2, h⟩⟩)
    have h_step_hyp_26934 : ∀ T, T ∉ schemes_curves_prop_lem_1272 → (∑' χ : {χ : regularOff j →+* ℂ //
        χ.comp (algebraMap k (regularOff j)) = σ ∧ χ ⟨j schemesCurvesDef_408, hφA⟩ = T},
          ‖χ.1 ⟨j (d * f), h_step_hyp_17856⟩ / χ.1 ⟨j d, h_sum_le_hyp_20⟩‖ₑ ^ 2) ≤
        ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
      intro T hT
      have h_step_hyp_58940 : ∀ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ →
          χ ⟨j schemesCurvesDef_408, hφA⟩ = T → good χ :=
        fun χ h1 h2 => by_contra fun hg => hT ⟨χ, h1, h2, hg⟩
      let zc : (regularOff j →+* ℂ) → ℂ := fun χ =>
        ConvexMeasureEvalNs.pull j χ ⟨c * x, hcx⟩ / ConvexMeasureEvalNs.pull j χ ⟨c, matrix_linear_eq_lem_10524⟩
      let cont_eq_lem_72 : (regularOff j →+* ℂ) → ℂ := fun χ =>
        ConvexMeasureEvalNs.pull j χ ⟨c * y, h_mem_hyp_4048⟩ / ConvexMeasureEvalNs.pull j χ ⟨c, matrix_linear_eq_lem_10524⟩
      have key : ∀ χ : {χ : regularOff j →+* ℂ //
          χ.comp (algebraMap k (regularOff j)) = σ ∧ χ ⟨j schemesCurvesDef_408, hφA⟩ = T},
          ∃ i : Fin 4, ∃ hz : zc χ.1 ∈ U i, Φ i (zc χ.1) = T ∧ deriv (Φ i) (zc χ.1) ≠ 0 ∧
            ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2 Gc i (zc χ.1) = cont_eq_lem_72 χ.1 ∧
            ‖χ.1 ⟨j (d * f), h_step_hyp_17856⟩ / χ.1 ⟨j d, h_sum_le_hyp_20⟩‖ₑ ^ 2 = hh i (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩
        obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10⟩ := h_step_hyp_58940 χ h1 h2
        have hε := ConvexMeasureEvalNs.submodule_eq_lem_244 j χ h1
        have core_arithmetic_exists_lem_718 := ConvexMeasureEvalNs.convex_measure_eq_of_nat_deg_lem (ConvexMeasureEvalNs.pull j χ) matrix_linear_eq_lem_10524 hcx hε h_mem_hyp_4048 hy val_fld_4718 g1
        have hw0 : cont_eq_lem_72 χ ≠ 0 := div_ne_zero g2 g1
        obtain ⟨i, hzi, h_step_hyp_47926⟩ := ConvexMeasureEvalNs.convex_measure_exists_lem_430 core_arithmetic_exists_lem_718 hw0
        have ev := fun r : k[X] =>
          ConvexMeasureEvalNs.convex_measure_eq_of_nat_deg_lem_2 (ConvexMeasureEvalNs.pull j χ) matrix_linear_eq_lem_10524 hcx hε r (le_refl r.natDegree) g1
        have h_step_hyp_45532 : Sc.eval (zc χ) ≠ 0 := by
          intro h0; apply coreArithmeticDef_2204; rw [ev S, h0, mul_zero]
        have h_norm_le_hyp_160 : (m.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply artin_galois_eq_lem_10278; rw [ev m, h0, mul_zero]
        have h_ne_zero_hyp_1778 : (sd.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply artin_galois_eq_lem_4184; rw [ev sd, h0, mul_zero]
        have h_step_hyp_53272 := ConvexMeasureEvalNs.convex_measure_eq_lem_3462 (ConvexMeasureEvalNs.pull j χ) matrix_linear_eq_lem_10524 hcx hε h_mem_hyp_4048 h_step_hyp_49866 h_step_hyp_18436 g1 h_step_hyp_45532
        have h_norm_lt_hyp_44 := ConvexMeasureEvalNs.convex_measure_eq_lem_3462 (ConvexMeasureEvalNs.pull j χ) matrix_linear_eq_lem_10524 hcx hε h_mem_hyp_4048 h_le_hyp_3500 hdr g1 h_ne_zero_hyp_1778
        have h_eq_hyp_7404 := ConvexMeasureEvalNs.convex_measure_eq_lem_3462 (ConvexMeasureEvalNs.pull j χ) matrix_linear_eq_lem_10524 hcx hε h_mem_hyp_4048 h_step_hyp_42232 h_step_hyp_37244 g1
          (by rw [Polynomial.map_mul, eval_mul]; exact mul_ne_zero h_ne_zero_hyp_1778 h_norm_le_hyp_160)
        have diff_deriv_eq_lem_12 := (ConvexMeasureEvalNs.has_deriv_eq_lem_80 (CoreArithmeticNs3006 := CoreArithmeticNs3006) (IsAbsExistsPred382 := IsAbsExistsPred382) hzi h_step_hyp_45532).deriv
        have hN : (m.map σ).eval (zc χ) = (ConvexMeasureEvalNs.derivDef_100 Gc IsAbsExistsPred382 Sc).eval (zc χ) ^ 2 -
            (ConvexMeasureEvalNs.derivDef_82 CoreArithmeticNs3006 Sc).eval (zc χ) ^ 2 * Gc.eval (zc χ) := by
          simp only [h_step_hyp_22828, hn1, hn2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            ConvexMeasureEvalNs.convex_measure_eq_lem_2890, ConvexMeasureEvalNs.convex_measure_eq_lem_1184, eval_sub, eval_mul, eval_pow]
          rfl
        have h_step_hyp_15458 : (ConvexMeasureEvalNs.derivDef_100 Gc IsAbsExistsPred382 Sc).eval (zc χ) +
            (ConvexMeasureEvalNs.derivDef_82 CoreArithmeticNs3006 Sc).eval (zc χ) * cont_eq_lem_72 χ ≠ 0 := by
          intro h0; apply h_norm_le_hyp_160; rw [hN, ← core_arithmetic_exists_lem_718]; linear_combination
            ((ConvexMeasureEvalNs.derivDef_100 Gc IsAbsExistsPred382 Sc).eval (zc χ) - (ConvexMeasureEvalNs.derivDef_82 CoreArithmeticNs3006 Sc).eval (zc χ) * cont_eq_lem_72 χ) * h0
        have h_step_hyp_18906 : (ConvexMeasureEvalNs.derivDef_100 Gc IsAbsExistsPred382 Sc).eval (zc χ) -
            (ConvexMeasureEvalNs.derivDef_82 CoreArithmeticNs3006 Sc).eval (zc χ) * cont_eq_lem_72 χ ≠ 0 := by
          intro h0; apply h_norm_le_hyp_160; rw [hN, ← core_arithmetic_exists_lem_718]; linear_combination
            ((ConvexMeasureEvalNs.derivDef_100 Gc IsAbsExistsPred382 Sc).eval (zc χ) + (ConvexMeasureEvalNs.derivDef_82 CoreArithmeticNs3006 Sc).eval (zc χ) * cont_eq_lem_72 χ) * h0
        have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
        refine ⟨i, ⟨hzi, h_step_hyp_45532⟩, ?_, ?_, h_step_hyp_47926, ?_⟩
        · show (CoreArithmeticNs3006.eval _ + IsAbsExistsPred382.eval _ * ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2 Gc i _) / Sc.eval _ = T
          rw [h_step_hyp_47926]
          exact h_step_hyp_53272.symm.trans h2
        · show deriv (fun z => (CoreArithmeticNs3006.eval z + IsAbsExistsPred382.eval z * ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2 Gc i z) / Sc.eval z)
            (zc χ) ≠ 0
          rw [diff_deriv_eq_lem_12, h_step_hyp_47926]
          exact div_ne_zero h_step_hyp_15458 (mul_ne_zero (mul_ne_zero h2C hw0) (pow_ne_zero 2 h_step_hyp_45532))
        · show ‖χ ⟨j (d * f), h_step_hyp_17856⟩ / χ ⟨j d, h_sum_le_hyp_20⟩‖ₑ ^ 2 = ‖pc.eval (zc χ) /
            (ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2 Gc i (zc χ) * deriv (fun z => (CoreArithmeticNs3006.eval z + IsAbsExistsPred382.eval z *
              ConvexMeasureEvalNs.matrix_linear_le_of_matrix_lem_2 Gc i z) / Sc.eval z) (zc χ))‖ₑ ^ 2
          congr 2
          have ha : χ ⟨j (d * f), h_step_hyp_17856⟩ = ConvexMeasureEvalNs.pull j χ ⟨d * f, h_step_hyp_42232⟩ := rfl
          have hb : χ ⟨j d, h_sum_le_hyp_20⟩ = ConvexMeasureEvalNs.pull j χ ⟨d, h_le_hyp_3500⟩ := rfl
          have hnum : (pd.map σ).eval (zc χ) + (core_arithmetic_eq_lem_23704.map σ).eval (zc χ) * cont_eq_lem_72 χ ≠ 0 := by
            intro h0; apply artin_galois_eq_lem_1364; rw [h_norm_lt_hyp_44, h0, zero_div]
          rw [ha, hb, h_eq_hyp_7404, h_norm_lt_hyp_44, diff_deriv_eq_lem_12, h_step_hyp_47926]
          have h_eq_hyp_2336 : cont_eq_lem_72 χ ^ 2 = (G.map σ).eval (zc χ) := core_arithmetic_exists_lem_718
          have h_step_hyp_5820 : (ConvexMeasureEvalNs.derivDef_100 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) +
              (ConvexMeasureEvalNs.derivDef_82 (P.map σ) (S.map σ)).eval (zc χ) * cont_eq_lem_72 χ ≠ 0 := h_step_hyp_15458
          have h_step_hyp_18982 : (ConvexMeasureEvalNs.derivDef_100 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) -
              (ConvexMeasureEvalNs.derivDef_82 (P.map σ) (S.map σ)).eval (zc χ) * cont_eq_lem_72 χ ≠ 0 := h_step_hyp_18906
          have h_step_hyp_7606 : (S.map σ).eval (zc χ) ≠ 0 := h_step_hyp_45532
          have h_step_hyp_8266 : (A.map σ).eval (zc χ) = 2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (ConvexMeasureEvalNs.derivDef_100 Gc IsAbsExistsPred382 Sc).eval (zc χ) := by
            rw [hA, hn1]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, eval_mul,
              eval_pow, eval_ofNat, ConvexMeasureEvalNs.convex_measure_eq_lem_2890]
            rfl
          have h_eq_hyp_3718 : (B.map σ).eval (zc χ) = -(2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (ConvexMeasureEvalNs.derivDef_82 CoreArithmeticNs3006 Sc).eval (zc χ)) := by
            rw [hB, hn2]
            simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_ofNat, eval_neg, eval_mul, eval_pow, eval_ofNat, ConvexMeasureEvalNs.convex_measure_eq_lem_1184]
            rfl
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
          have h_step_hyp_49202 : (ConvexMeasureEvalNs.derivDef_100 Gc IsAbsExistsPred382 Sc).eval (zc χ) ^ 2 -
              (ConvexMeasureEvalNs.derivDef_82 CoreArithmeticNs3006 Sc).eval (zc χ) ^ 2 * cont_eq_lem_72 χ ^ 2 ≠ 0 := by
            rw [core_arithmetic_exists_lem_718]; rwa [hN] at h_norm_le_hyp_160
          rw [h_step_hyp_8266, h_eq_hyp_3718, hN, ← h_eq_hyp_2336]
          exact ConvexMeasureEvalNs.witt_subspace_eq_of_fin_place_lem_36 h_ne_zero_hyp_1778 h_step_hyp_45532 hw0 hnum h_step_hyp_15458 h_step_hyp_18906
      have sumDef_264 : ∀ χ : {χ : regularOff j →+* ℂ //
          χ.comp (algebraMap k (regularOff j)) = σ ∧ χ ⟨j schemesCurvesDef_408, hφA⟩ = T},
          ∀ (u : K) (hu : u ∈ ConvexMeasureEvalNs.IsTensorLiouvilleLtPred j) (pu artin_galois_le_lem_2710 mvpoly_poly_ideal_mem_lem_34 : k[X]),
          u * aeval x mvpoly_poly_ideal_mem_lem_34 = aeval x pu + aeval x artin_galois_le_lem_2710 * y →
          ConvexMeasureEvalNs.pull j χ.1 ⟨_, h_step_hyp_34742 mvpoly_poly_ideal_mem_lem_34⟩ ≠ 0 →
          ConvexMeasureEvalNs.pull j χ.1 ⟨u, hu⟩ = ((pu.map σ).eval (zc χ.1) +
            (artin_galois_le_lem_2710.map σ).eval (zc χ.1) * cont_eq_lem_72 χ.1) / (mvpoly_poly_ideal_mem_lem_34.map σ).eval (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩ u hu pu artin_galois_le_lem_2710 mvpoly_poly_ideal_mem_lem_34 hr coeff_ne_zero_of_val_lem
        have hε := ConvexMeasureEvalNs.submodule_eq_lem_244 j χ h1
        have g1 := (h_step_hyp_58940 χ h1 h2).1
        have log_height_finrank_log_le_lem_8 : (mvpoly_poly_ideal_mem_lem_34.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply coeff_ne_zero_of_val_lem
          rw [ConvexMeasureEvalNs.convex_measure_eq_of_nat_deg_lem_2 (ConvexMeasureEvalNs.pull j χ) matrix_linear_eq_lem_10524 hcx hε mvpoly_poly_ideal_mem_lem_34 le_rfl g1, h0,
            mul_zero]
        exact ConvexMeasureEvalNs.convex_measure_eq_lem_3462 (ConvexMeasureEvalNs.pull j χ) matrix_linear_eq_lem_10524 hcx hε h_mem_hyp_4048 hu hr g1 log_height_finrank_log_le_lem_8
      choose ii hzi h_inj_hyp_114 hdi hwi hsum using key
      let emb : {χ : regularOff j →+* ℂ //
          χ.comp (algebraMap k (regularOff j)) = σ ∧ χ ⟨j schemesCurvesDef_408, hφA⟩ = T} →
          (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) :=
        fun χ => ⟨ii χ, zc χ.1, hzi χ, h_inj_hyp_114 χ, hdi χ⟩
      have h_eq_hyp_2418 : Function.Injective emb := by
        intro h_cont_hyp_200 h_ne_zero_hyp_962 h12
        have hi : ii h_cont_hyp_200 = ii h_ne_zero_hyp_962 := congrArg Sigma.fst h12
        have hz : zc h_cont_hyp_200.1 = zc h_ne_zero_hyp_962.1 :=
          congrArg (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => (s.2 : ℂ)) h12
        have hw : cont_eq_lem_72 h_cont_hyp_200.1 = cont_eq_lem_72 h_ne_zero_hyp_962.1 := by rw [← hwi h_cont_hyp_200, ← hwi h_ne_zero_hyp_962, hi, hz]
        obtain ⟨-, -, -, -, -, -, h_step_hyp_7642, h_step_hyp_44678, h_step_hyp_22450⟩ := h_step_hyp_58940 h_cont_hyp_200.1 h_cont_hyp_200.2.1 h_cont_hyp_200.2.2
        obtain ⟨-, -, -, -, -, -, -, h_step_hyp_13066, h_step_hyp_42488⟩ := h_step_hyp_58940 h_ne_zero_hyp_962.1 h_ne_zero_hyp_962.2.1 h_ne_zero_hyp_962.2.2
        have h_le_hyp_8424 := ConvexMeasureEvalNs.core_arithmetic_eq_of_disjoint_lem (ConvexMeasureEvalNs.pull j h_cont_hyp_200.1) (ConvexMeasureEvalNs.pull j h_ne_zero_hyp_962.1)
          (ConvexMeasureEvalNs.submodule_eq_lem_244 j h_cont_hyp_200.1 h_cont_hyp_200.2.1) (ConvexMeasureEvalNs.submodule_eq_lem_244 j h_ne_zero_hyp_962.1 h_ne_zero_hyp_962.2.1)
          ⟨schemesCurvesDef_408, h_step_hyp_49866⟩ ⟨complexAnalyticDef_62, h_step_hyp_37558⟩ (fun l => ⟨E l, h_step_hyp_57148 l⟩) (h_cont_hyp_200.2.2.trans h_ne_zero_hyp_962.2.2.symm)
          (by rw [sumDef_264 h_cont_hyp_200 complexAnalyticDef_62 h_step_hyp_37558 coeffDef_22 h_step_hyp_62858 h_step_hyp_36044 h_le_hyp_5952 h_step_hyp_44678, sumDef_264 h_ne_zero_hyp_962 complexAnalyticDef_62 h_step_hyp_37558 coeffDef_22 h_step_hyp_62858 h_step_hyp_36044 h_le_hyp_5952 h_step_hyp_13066, hz, hw])
          h_step_hyp_7642
          (fun l => by
            rw [sumDef_264 h_cont_hyp_200 (E l) (h_step_hyp_57148 l) (pE l) (h_step_hyp_49130 l) (artinGaloisDef_678 l) (h_step_hyp_59776 l) (h_step_hyp_22450 l),
              sumDef_264 h_ne_zero_hyp_962 (E l) (h_step_hyp_57148 l) (pE l) (h_step_hyp_49130 l) (artinGaloisDef_678 l) (h_step_hyp_59776 l) (h_step_hyp_42488 l), hz, hw])
          (fun f => by
            obtain ⟨R, hR⟩ := h_mem_hyp_2074 f.1 f.2
            refine ⟨R, Subtype.ext ?_⟩
            simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum,
              Polynomial.aeval_subalgebra_coe]
            exact hR)
        apply Subtype.ext
        ext v
        obtain ⟨f, hfo, hfv⟩ := (matrix_linear_eq_lem_8968 v.1).1 v.2
        have core_arithmetic_eq_lem_15176 : v = ⟨j f, ConvexMeasureEvalNs.convex_measure_mem_lem_34 j hfo⟩ := Subtype.ext hfv.symm
        rw [core_arithmetic_eq_lem_15176]
        exact h_le_hyp_8424 ⟨f, hfo⟩
      calc _ = ∑' χ, (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) =>
            hh s.1 s.2) (emb χ) := tsum_congr fun χ => hsum χ
        _ ≤ ∑' s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), hh s.1 s.2 :=
            ENNReal.tsum_comp_le_tsum_of_injective h_eq_hyp_2418
              (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => hh s.1 s.2)
        _ = _ := by rw [ENNReal.tsum_sigma', tsum_fintype]
    calc _ ≤ ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h_step_hyp_23802.measure_zero volume)] with T hT
          exact h_step_hyp_26934 T hT
      _ ≤ ∑ i, ∫⁻ z in U i, hh i z * ‖deriv (Φ i) z‖ₑ ^ 2 := ConvexMeasureEvalNs.deriv_norm_ne_zero_of_diff_on_diff_lem h_step_hyp_18198 hUo h_step_hyp_29972 h_step_hyp_53824
      _ ≤ ∑ _i : Fin 4, mass_2 pc Gc := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (setLIntegral_mono' (hUo i).measurableSet fun z hz => ?_).trans
            (setLIntegral_le_lintegral _ _)
          exact ConvexMeasureEvalNs.norm_le_lem_220 (ConvexMeasureEvalNs.convex_measure_ne_zero_lem_42 Gc i z) (ConvexMeasureEvalNs.convex_measure_ne_zero_lem_164 hz.1)
      _ = 4 * mass_2 pc Gc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ 1 := h_sum_hyp_258

end Arithmetic2.MilnorWood.ArtinGaloisNs490
