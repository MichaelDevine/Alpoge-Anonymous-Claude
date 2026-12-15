module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2180
open Polynomial IntermediateField
open Corollaries.Curves (LinearRecurrenceNs CombinatoricsGraphNs10)

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)

theorem matrix_linear_eq_lem_48 : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω

theorem artin_galois_eq_lem_6250 (c : k⟮𝓑.t⟯) (y : K) :
    Algebra.trace k⟮𝓑.t⟯ K ((c : K) * y) = c * Algebra.trace k⟮𝓑.t⟯ K y := by
  rw [← IntermediateField.algebraMap_apply, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem artin_galois_eq_lem_3434 (x : K) (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.dual l) = 𝓑.ω.repr x l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, LinearMap.map_smul, 𝓑.artin_galois_eq_lem_924, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

theorem artin_galois_ne_zero_lem_416 [CharZero k] : Algebra.trace k⟮𝓑.t⟯ K 1 ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := matrix_linear_eq_lem_48 𝓑
  rw [← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  intro h
  have h' : ((Module.finrank k⟮𝓑.t⟯ K : k⟮𝓑.t⟯) : K) = 0 := by rw [h]; rfl
  push_cast at h'
  exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') h'

theorem artin_galois_eq_zero_lem_776 [CharZero k] {y : K} (h : ∀ a, Algebra.trace k⟮𝓑.t⟯ K (y * 𝓑.ω a) = 0) : y = 0 := by
  have core_arithmetic_eq_lem_7230 : (Algebra.trace k⟮𝓑.t⟯ K).comp (LinearMap.mulLeft k⟮𝓑.t⟯ y) = 0 :=
    𝓑.ω.ext fun a => by simpa using h a
  by_contra hy
  have := LinearMap.congr_fun core_arithmetic_eq_lem_7230 y⁻¹
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_inv_cancel₀ hy, LinearMap.zero_apply] at this
  exact artin_galois_ne_zero_lem_416 𝓑 this

theorem sum_eq_lem_1464 [CharZero k] (x : K) :
    x = ∑ b, (Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) : K) * 𝓑.dual b := by
  rw [← sub_eq_zero]
  refine artin_galois_eq_zero_lem_776 𝓑 fun a => ?_
  have h_abs_hyp_36 : ∀ b, Algebra.trace k⟮𝓑.t⟯ K ((Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) : K) * 𝓑.dual b * 𝓑.ω a) =
      Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) * if a = b then 1 else 0 := fun b => by
    rw [mul_assoc, artin_galois_eq_lem_6250, mul_comm (𝓑.dual b), 𝓑.artin_galois_eq_lem_924]
  simp [sub_mul, Finset.sum_mul, h_abs_hyp_36]

theorem deg_exists_of_submodule_lem {x : K} (hx : x ∈ Submodule.span k (Set.range 𝓑.s)) (b : Fin (𝓑.m + 1)) :
    ∃ q ∈ degreeLT k (𝓑.d b - 1), (Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) : K) = aeval 𝓑.t q := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨l, j⟩, rfl⟩ := hy
    refine ⟨if l = b then X ^ (j : ℕ) else 0, ?_, ?_⟩
    · split_ifs with h
      · subst h
        rw [mem_degreeLT, degree_X_pow]
        exact_mod_cast j.2
      · exact Submodule.zero_mem _
    · have hy : 𝓑.s ⟨l, j⟩ * 𝓑.ω b =
          ((AdjoinSimple.gen k 𝓑.t ^ (j : ℕ) : k⟮𝓑.t⟯) : K) * (𝓑.ω b * 𝓑.dual l) := by
        simp only [CombinatoricsGraphNs10.s, IntermediateField.coe_pow, AdjoinSimple.coe_gen]
        ring
      rw [hy, artin_galois_eq_lem_6250, 𝓑.artin_galois_eq_lem_924]
      by_cases h : l = b
      · subst h
        simp
      · simp [h, Ne.symm h]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨q, hq, hq'⟩ := hy
    obtain ⟨r, hr, hr'⟩ := hz
    exact ⟨q + r, Submodule.add_mem _ hq hr, by simp [add_mul, hq', hr']⟩
  | smul c y _ hy =>
    obtain ⟨q, hq, hq'⟩ := hy
    refine ⟨c • q, Submodule.smul_mem _ c hq, ?_⟩
    rw [smul_mul_assoc, LinearMap.map_smul_of_tower, IntermediateField.coe_smul, hq', map_smul]

theorem submodule_mem_of_deg_lem [CharZero k] {x : K}
    (h : ∀ b, ∃ q ∈ degreeLT k (𝓑.d b - 1), (Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) : K) = aeval 𝓑.t q) :
    x ∈ Submodule.span k (Set.range 𝓑.s) := by
  rw [sum_eq_lem_1464 𝓑 x]
  refine Submodule.sum_mem _ fun b _ => ?_
  obtain ⟨q, hq, hq'⟩ := h b
  rw [hq', aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j < 𝓑.d b - 1
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, ⟨j, hj⟩⟩, rfl⟩)
  · rw [coeff_eq_zero_of_degree_lt, zero_smul, zero_mul]
    · exact Submodule.zero_mem _
    · exact lt_of_lt_of_le (mem_degreeLT.mp hq) (by exact_mod_cast not_lt.mp hj)

theorem nat_deg_eq_zero_of_submodule_lem [CharZero k] {s : K} (hs : s ∈ Submodule.span k (Set.range 𝓑.s))
    (primeSpectrumIdealPrimeDef : 𝓑.t * s ∈ Submodule.span k (Set.range 𝓑.s)) (a : Fin (𝓑.m + 1)) :
    ∃ q : k[X], (q = 0 ∨ q.natDegree + 3 ≤ 𝓑.d a) ∧
      (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω a) : K) = aeval 𝓑.t q := by
  obtain ⟨q, -, hq⟩ := deg_exists_of_submodule_lem 𝓑 hs a
  obtain ⟨q', h_step_hyp_2634, hq'⟩ := deg_exists_of_submodule_lem 𝓑 primeSpectrumIdealPrimeDef a
  refine ⟨q, ?_, hq⟩
  have heq : q' = X * q := by
    apply (transcendental_iff_injective.mp 𝓑.transcendental)
    rw [← hq', show 𝓑.t * s * 𝓑.ω a = ((AdjoinSimple.gen k 𝓑.t : k⟮𝓑.t⟯) : K) * (s * 𝓑.ω a) by
      rw [AdjoinSimple.coe_gen, mul_assoc], artin_galois_eq_lem_6250, IntermediateField.coe_mul, AdjoinSimple.coe_gen, hq,
      map_mul, aeval_X]
  by_cases h0 : q = 0
  · exact Or.inl h0
  · right
    rw [heq, mem_degreeLT] at h_step_hyp_2634
    have hX : X * q ≠ 0 := mul_ne_zero X_ne_zero h0
    have := (natDegree_lt_iff_degree_lt hX).mpr h_step_hyp_2634
    rw [natDegree_X_mul h0] at this
    omega

theorem submodule_mem_lem_294 [CharZero k] {s : K} (hs : s ∈ Submodule.span k (Set.range 𝓑.s))
    (primeSpectrumIdealPrimeDef : 𝓑.t * s ∈ Submodule.span k (Set.range 𝓑.s)) {l : Fin (𝓑.m + 1)} (hl : 𝓑.d l ≤ 1) :
    𝓑.ω l * s ∈ Submodule.span k (Set.range 𝓑.s) := by
  choose q hq hq' using nat_deg_eq_zero_of_submodule_lem 𝓑 hs primeSpectrumIdealPrimeDef
  refine submodule_mem_of_deg_lem 𝓑 fun b => ⟨∑ a, 𝓑.table l b a * q a, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a _ => ?_
    by_cases hT : 𝓑.table l b a = 0
    · rw [hT, zero_mul]
      exact Submodule.zero_mem _
    rcases hq a with h0 | IsPolyCoeffNatDegLePred6
    · rw [h0, mul_zero]
      exact Submodule.zero_mem _
    have hle := 𝓑.nat_deg_ne_zero_fld l b a hT
    rw [mem_degreeLT]
    refine degree_le_natDegree.trans_lt ?_
    have := natDegree_mul_le (p := 𝓑.table l b a) (q := q a)
    exact_mod_cast (show (𝓑.table l b a * q a).natDegree < 𝓑.d b - 1 by omega)
  · have hmul : 𝓑.ω l * s * 𝓑.ω b = s * (𝓑.ω l * 𝓑.ω b) := by ring
    rw [hmul, 𝓑.mul_eq, Finset.mul_sum, map_sum, IntermediateField.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← AdjoinSimple.coe_aeval_gen_apply, mul_left_comm, artin_galois_eq_lem_6250, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, hq' a, map_mul]

theorem artin_galois_mem_lem_636 {E : IntermediateField k K} (hF : k⟮𝓑.t⟯ ≤ E)
    (hω : ∀ l, 𝓑.d l ≤ 1 → 𝓑.ω l ∈ E) (h_sum_hyp_218 : ∀ l, ¬ 𝓑.d l ≤ 1 → 𝓑.dual l ∈ E) {z : K}
    (hz : ∀ y ∈ E, Algebra.trace k⟮𝓑.t⟯ K (z * y) = 0) : z ∈ E := by
  rw [← 𝓑.ω.sum_repr z]
  refine sum_mem fun a _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
  by_cases ha : 𝓑.d a ≤ 1
  · exact mul_mem (hF (𝓑.ω.repr z a).2) (hω a ha)
  · rw [← artin_galois_eq_lem_3434, hz _ (h_sum_hyp_218 a ha)]
    simp

theorem artin_galois_eq_lem_5030 [CharZero k] {E : IntermediateField k K} (hF : k⟮𝓑.t⟯ ≤ E)
    (h_step_hyp_7524 : ∀ z : K, (∀ y ∈ E, Algebra.trace k⟮𝓑.t⟯ K (z * y) = 0) → z ∈ E) : E = ⊤ := by
  have := matrix_linear_eq_lem_48 𝓑
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let L := extendScalars hF
  refine eq_top_iff.mpr fun x _ => ?_
  have hr : (Module.finrank L K : L) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap L K) h
    rw [map_natCast, map_zero] at h'
    exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') h'
  set p : L := (Module.finrank L K : L)⁻¹ * Algebra.trace L K x with hp
  have matrix_linear_mem_lem_1702 : Algebra.trace L K (x - algebraMap L K p) = 0 := by
    rw [map_sub, Algebra.trace_algebraMap, nsmul_eq_mul, hp, ← mul_assoc, mul_inv_cancel₀ hr, one_mul,
      sub_self]
  have hz : x - algebraMap L K p ∈ E := by
    refine h_step_hyp_7524 _ fun y hy => ?_
    have hyL : (x - algebraMap L K p) * y = (⟨y, (mem_extendScalars hF).mpr hy⟩ : L) • (x - algebraMap L K p) := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [← Algebra.trace_trace (S := L), hyL, LinearMap.map_smul, matrix_linear_mem_lem_1702, smul_zero, map_zero]
  have h_step_hyp_49208 : algebraMap L K p ∈ E := (mem_extendScalars hF).mp p.2
  simpa using add_mem hz h_step_hyp_49208

end Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2180

namespace Arithmetic2.CoreArithmeticNs3454
open IntermediateField
open Corollaries.Curves (CombinatoricsGraphNs10)

theorem artin_galois_eq_lem_6788 : ArtinGaloisNs2180 := by
  intro polynomial_rings_eq_of_mvpoly_poly_lem_560 matrix_eq_lem_1888 k K _ _ _ _ h_mem_hyp_2010 t s ht hs0 h_step_hyp_5618 h_step_hyp_41142 σ hσ h_step_hyp_3814
  obtain ⟨𝓑, rfl, hsmooth⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 k K h_mem_hyp_2010 t ht
  obtain ⟨hind, h_mem_hyp_2074, -, h_step_hyp_43076, -⟩ := matrix_eq_lem_1888 k K 𝓑
  have : FiniteDimensional k (Submodule.span k (Set.range 𝓑.s)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hle : Submodule.span k (Set.range σ) ≤ Submodule.span k (Set.range 𝓑.s) :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact h_mem_hyp_2074 _ (h_step_hyp_3814 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hσ, finrank_span_eq_card hind, Fintype.card_fin, h_step_hyp_43076 hsmooth])
  set E := adjoin k (insert 𝓑.t (Set.range σ))
  have h_submodule_mem_hyp_64 : ∀ x ∈ Submodule.span k (Set.range 𝓑.s), x ∈ E := by
    intro x hx
    rw [← heq] at hx
    refine (Submodule.span_le (p := Subalgebra.toSubmodule E.toSubalgebra)).mpr ?_ hx
    rintro _ ⟨a, rfl⟩
    exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
  have hF : k⟮𝓑.t⟯ ≤ E := adjoin_simple_le_iff.mpr (subset_adjoin _ _ (Set.mem_insert _ _))
  have h_le_hyp_566 : s ∈ Submodule.span k (Set.range 𝓑.s) := h_mem_hyp_2074 _ h_step_hyp_5618
  have h_submodule_mem_hyp_56 : 𝓑.t * s ∈ Submodule.span k (Set.range 𝓑.s) := h_mem_hyp_2074 _ h_step_hyp_41142
  have hω : ∀ l, 𝓑.d l ≤ 1 → 𝓑.ω l ∈ E := fun l hl => by
    have h := div_mem (h_submodule_mem_hyp_64 _ (ArtinGaloisNs2180.submodule_mem_lem_294 𝓑 h_le_hyp_566 h_submodule_mem_hyp_56 hl)) (h_submodule_mem_hyp_64 _ h_le_hyp_566)
    rwa [mul_div_cancel_right₀ _ hs0] at h
  have h_sum_hyp_218 : ∀ l, ¬ 𝓑.d l ≤ 1 → 𝓑.dual l ∈ E := fun l hl => by
    have h := h_submodule_mem_hyp_64 _ (h_mem_hyp_2074 _ (hsmooth ⟨l, ⟨0, by omega⟩⟩))
    simpa [CombinatoricsGraphNs10.s] using h
  exact ArtinGaloisNs2180.artin_galois_eq_lem_5030 𝓑 hF (fun z hz => ArtinGaloisNs2180.artin_galois_mem_lem_636 𝓑 hF hω h_sum_hyp_218 hz)

end Arithmetic2.CoreArithmeticNs3454
