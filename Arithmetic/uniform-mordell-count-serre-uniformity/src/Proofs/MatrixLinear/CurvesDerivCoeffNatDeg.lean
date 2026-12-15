module

public import Proofs.CoreArithmetic.CurvesCoreArithmeticEqPart5

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace MatrixLinearDerivNs

open Polynomial ArtinGaloisDualNs CoreArithmeticNs2262

section Deriv

variable {k L : Type} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L)

def coeffNatDegSumDef (q : L[X]) : L[X] := ∑ n ∈ Finset.range (q.natDegree + 1), monomial n (δ (q.coeff n))

theorem coeff_nat_deg_le_lem_92 (q : L[X]) (n : ℕ) : (coeffNatDegSumDef δ q).coeff n = δ (q.coeff n) := by
  rw [coeffNatDegSumDef, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), map_zero])]
  exact if_pos rfl

theorem coeff_nat_deg_eq_zero_lem_24 (q : L[X]) : (coeffNatDegSumDef δ q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_nat_deg_le_lem_92, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem deriv_sum_eq_of_mvpoly_poly_lem_2 {E : Type} [Field E] [Algebra k E] [Algebra L E] (D : Derivation k E E)
    (hD : ∀ c, D (algebraMap L E c) = algebraMap L E (δ c)) (u : E) (hu : D u = 0) (q : L[X]) :
    D (aeval u q) = aeval u (coeffNatDegSumDef δ q) := by
  rw [aeval_eq_sum_range, coeffNatDegSumDef, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hu, hD]
  simp [mul_comm]

end Deriv

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)

theorem poly_abs_eq_lem_10 (j : 𝓑.WittSubspaceNs16 ⊕ ι) (q : P.L[X]) :
    Y.pd j (aeval (Y.y 𝓑.t) q) = aeval (Y.y 𝓑.t) (coeffNatDegSumDef (P.pd j) q) :=
  deriv_sum_eq_of_mvpoly_poly_lem_2 (P.pd j) (Y.pd j) (Y.prop_fld_2092 j) _ (Y.prop_fld_666 j _) q

theorem matrix_linear_eq_lem_5644 (j : 𝓑.WittSubspaceNs16 ⊕ ι) (a : Fin (𝓑.m + 1) → P.L[X]) :
    Y.pd j (polynomial_rings_mem_lem_2 𝓑 Y.y a) = polynomial_rings_mem_lem_2 𝓑 Y.y (fun l => coeffNatDegSumDef (P.pd j) (a l)) := by
  simp only [polynomial_rings_mem_lem_2, map_sum, Derivation.leibniz, Y.prop_fld_666, poly_abs_eq_lem_10, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_zero, zero_add, mul_comm]

theorem deriv_supp_mem_of_mvpoly_poly_lem (j : 𝓑.WittSubspaceNs16 ⊕ ι) {f : Y.E} (hf : f ∈ MvpolyPolyStruct298 Y) : Y.pd j f ∈ MvpolyPolyStruct298 Y := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, (matrix_linear_eq_lem_5644 Y j a).symm⟩

def localRing (𝔭 : Ideal (MvpolyPolyStruct298 Y)) (h_step_hyp_14842 : 𝔭.IsPrime) : Subalgebra P.L Y.E where
  carrier := {f | ∃ s : MvpolyPolyStruct298 Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ MvpolyPolyStruct298 Y}
  mul_mem' := by
    rintro f g ⟨s, hs, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', h_step_hyp_14842.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : MvpolyPolyStruct298 Y) : Y.E) * (f * g) = (s * f) * (s' * g) := by push_cast; ring
    rw [e]
    exact mul_mem polynomial_rings_eq_of_mvpoly_poly_lem_1140 hsg
  add_mem' := by
    rintro f g ⟨s, hs, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', h_step_hyp_14842.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : MvpolyPolyStruct298 Y) : Y.E) * (f + g) = s' * (s * f) + s * (s' * g) := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem s'.2 polynomial_rings_eq_of_mvpoly_poly_lem_1140) (mul_mem s.2 hsg)
  algebraMap_mem' c := ⟨1, (Ideal.ne_top_iff_one _).1 h_step_hyp_14842.ne_top, by
    simp⟩

theorem norm_iff_lem_94 {𝔭 : Ideal (MvpolyPolyStruct298 Y)} {h_step_hyp_14842 : 𝔭.IsPrime} {f : Y.E} :
    f ∈ localRing Y 𝔭 h_step_hyp_14842 ↔ ∃ s : MvpolyPolyStruct298 Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ MvpolyPolyStruct298 Y := Iff.rfl

theorem ideal_prime_mem_lem_18 {𝔭 : Ideal (MvpolyPolyStruct298 Y)} (h_step_hyp_14842 : 𝔭.IsPrime) {f : Y.E} (hf : f ∈ MvpolyPolyStruct298 Y) :
    f ∈ localRing Y 𝔭 h_step_hyp_14842 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 h_step_hyp_14842.ne_top, by simpa using hf⟩

theorem matrix_linear_mem_of_ideal_prime_lem_4 (j : 𝓑.WittSubspaceNs16 ⊕ ι) {𝔭 : Ideal (MvpolyPolyStruct298 Y)} (h_step_hyp_14842 : 𝔭.IsPrime) {f : Y.E}
    (hf : f ∈ localRing Y 𝔭 h_step_hyp_14842) : Y.pd j f ∈ localRing Y 𝔭 h_step_hyp_14842 := by
  obtain ⟨s, hs, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := hf
  refine ⟨s * s, h_step_hyp_14842.mul_notMem hs hs, ?_⟩
  have e : ((s * s : MvpolyPolyStruct298 Y) : Y.E) * Y.pd j f =
      s * Y.pd j (s * f) - Y.pd j (s : Y.E) * (s * f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (deriv_supp_mem_of_mvpoly_poly_lem Y j polynomial_rings_eq_of_mvpoly_poly_lem_1140)) (mul_mem (deriv_supp_mem_of_mvpoly_poly_lem Y j s.2) polynomial_rings_eq_of_mvpoly_poly_lem_1140)

theorem matrix_linear_mem_of_ideal_prime_lem_6 {f : Y.E}
    (h : ∀ (𝔪 : Ideal (MvpolyPolyStruct298 Y)) (h_step_hyp_60104 : 𝔪.IsMaximal), f ∈ localRing Y 𝔪 h_step_hyp_60104.isPrime) : f ∈ MvpolyPolyStruct298 Y := by
  let I : Ideal (MvpolyPolyStruct298 Y) :=
    { carrier := {s | (s : Y.E) * f ∈ MvpolyPolyStruct298 Y}
      add_mem' := fun {a b} ha hb => by
        change ((a + b : MvpolyPolyStruct298 Y) : Y.E) * f ∈ MvpolyPolyStruct298 Y
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change ((0 : MvpolyPolyStruct298 Y) : Y.E) * f ∈ MvpolyPolyStruct298 Y; simp
      smul_mem' := fun c {a} ha => by
        change ((c * a : MvpolyPolyStruct298 Y) : Y.E) * f ∈ MvpolyPolyStruct298 Y
        push_cast; rw [mul_assoc]; exact mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have : (1 : MvpolyPolyStruct298 Y) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using this
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s, hs, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := h M hM
    exact absurd (hIM polynomial_rings_eq_of_mvpoly_poly_lem_1140) hs

theorem lin_indep_ne_lem {p q : 𝓑.WittSubspaceNs16 ⊕ ι} (h : p ≠ q) : P.x p 𝓑.t ≠ P.x q 𝓑.t := by
  intro he
  have h1 : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s u artin_galois_eq_lem_9628
    by_cases hu : u = 0
    · subst hu
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at artin_galois_eq_lem_9628
      exact ⟨artin_galois_eq_lem_9628, rfl⟩
    · refine absurd ?_ 𝓑.transcendental
      have : 𝓑.t = algebraMap k K (-(s / u)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at artin_galois_eq_lem_9628
        rw [map_neg, map_div₀, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ ((_root_.map_ne_zero _).2 hu),
          mul_comm, artin_galois_eq_lem_9628, zero_div]
      rw [this]
      exact isAlgebraic_algebraMap _
  have hli := P.independent p 2 _ h1
  have hmem : P.x p 𝓑.t ∈ P.core_arithmetic_prop_lem_12 ({p}ᶜ : Set (𝓑.WittSubspaceNs16 ⊕ ι)) := he ▸
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_compl_singleton_iff.2 (Ne.symm h)) ⟨_, rfl⟩)
  have hc : (P.x p ∘ ![(1 : K), 𝓑.t]) = ![P.x p 1, P.x p 𝓑.t] := by
    ext i; fin_cases i <;> rfl
  rw [hc, LinearIndependent.pair_iff] at hli
  have := (hli ⟨_, hmem⟩ (-1) (by
    change P.x p 𝓑.t * P.x p 1 + (-1 : P.L) * P.x p 𝓑.t = 0
    rw [map_one]; ring)).2
  exact absurd (congrArg Subtype.val this) (by simp)

theorem matrix_linear_ne_zero_lem_534 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.polynomial_rings_exists_lem_18 p = aeval (Y.y 𝓑.t) (X - C (P.x p 𝓑.t)) := by
  simp [ArtinGaloisDefsNs.polynomial_rings_exists_lem_18]

theorem combinatorics_graph_mem_of_prime_lem_14 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.polynomial_rings_exists_lem_18 p ∈ MvpolyPolyStruct298 Y := matrix_linear_ne_zero_lem_534 Y p ▸ artin_galois_mem_of_mvpoly_poly_lem_90 Y _

theorem matrix_linear_eq_lem_9774 (p q : 𝓑.WittSubspaceNs16 ⊕ ι) : value_2 Y q ⟨_, combinatorics_graph_mem_of_prime_lem_14 Y p⟩ = P.x q 𝓑.t - P.x p 𝓑.t := by
  have e : (⟨Y.polynomial_rings_exists_lem_18 p, combinatorics_graph_mem_of_prime_lem_14 Y p⟩ : MvpolyPolyStruct298 Y) = ⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (matrix_linear_ne_zero_lem_534 Y p)
  rw [e, value_2, core_arithmetic_eq_lem_22678]
  simp

def idealDef_268 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Ideal (MvpolyPolyStruct298 Y) := RingHom.ker (value_2 Y p)

theorem matrix_linear_iff_lem_162 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : (idealDef_268 Y p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap P.L _ c, by simp⟩

theorem inj_iff_lem_22 {p : 𝓑.WittSubspaceNs16 ⊕ ι} {b : MvpolyPolyStruct298 Y} : b ∈ idealDef_268 Y p ↔ value_2 Y p b = 0 :=
  RingHom.mem_ker

theorem inj_mem_lem_16 : Function.Injective (idealDef_268 Y) := by
  intro p q hpq
  by_contra h
  have hp : (⟨_, combinatorics_graph_mem_of_prime_lem_14 Y p⟩ : MvpolyPolyStruct298 Y) ∈ idealDef_268 Y p := by
    rw [inj_iff_lem_22, matrix_linear_eq_lem_9774, sub_self]
  rw [hpq, inj_iff_lem_22, matrix_linear_eq_lem_9774, sub_eq_zero] at hp
  exact lin_indep_ne_lem (Ne.symm h) hp

theorem matrix_linear_eq_lem_2698 {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A]
    (φ : K →ₐ[k] A) (r : P.L[X]) (a : Fin (𝓑.m + 1) → P.L[X]) :
    polynomial_rings_mem_lem_2 𝓑 φ (fun l => r * a l) = aeval (φ 𝓑.t) r * polynomial_rings_mem_lem_2 𝓑 φ a := by
  simp [polynomial_rings_mem_lem_2, Finset.mul_sum, mul_assoc]

def coreArithmeticDef_996 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.E := polynomial_rings_mem_lem_2 𝓑 Y.y (fun l => C (P.x p (𝓑.dual l)))

theorem matrix_linear_mem_lem_1324 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : coreArithmeticDef_996 Y p ∈ MvpolyPolyStruct298 Y := ⟨_, rfl⟩

theorem polynomial_rings_eq_lem_6998 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.kernel p = coreArithmeticDef_996 Y p / Y.polynomial_rings_exists_lem_18 p := by
  simp [ArtinGaloisDefsNs.kernel, coreArithmeticDef_996, polynomial_rings_mem_lem_2, Algebra.smul_def]

theorem matrix_linear_exists_lem_1178 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : value_2 Y p ⟨_, matrix_linear_mem_lem_1324 Y p⟩ = 1 := by
  refine (core_arithmetic_eq_lem_19872 Y (P.x p) (fun l => C (P.x p (𝓑.dual l))) (matrix_linear_mem_lem_1324 Y p)).trans ?_
  rw [polynomial_rings_mem_lem_2]
  simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, ← map_sum]
  rw [← map_one (P.x p), ← sum_eq_lem_2130 𝓑]
  simp only [map_sum, map_mul, mul_comm]

theorem matrix_linear_exists_lem_582 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (b : MvpolyPolyStruct298 Y) : ∃ c ∈ MvpolyPolyStruct298 Y,
    (b : Y.E) * coreArithmeticDef_996 Y p - algebraMap P.L Y.E (value_2 Y p b) * coreArithmeticDef_996 Y p = Y.polynomial_rings_exists_lem_18 p * c := by
  set a := combinatorics_graph_eq_of_finrank_lem Y b
  set E : Fin (𝓑.m + 1) → P.L[X] := fun l => C (P.x p (𝓑.dual l))
  set v := value_2 Y p b
  have core_arithmetic_eq_lem_15176 : v = polynomial_rings_mem_lem_2 𝓑 (P.x p) a := rfl
  set δ : Fin (𝓑.m + 1) → P.L[X] := artinGaloisDef_750 𝓑 a E - fun l => C v * E l
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ c, (δ c).IsRoot (P.x p 𝓑.t) := by
    intro c
    have ht : ∀ q : k[X], eval (P.x p 𝓑.t) (q.map (algebraMap k P.L)) = P.x p (aeval 𝓑.t q) := fun q => by
      rw [mvpoly_poly_eq_lem_6 𝓑 (L := P.L) (P.x p) q, coe_aeval_eq_eval]
    simp only [IsRoot, δ, Pi.sub_apply, eval_sub, eval_mul, eval_C, artinGaloisDef_750, eval_finset_sum, E, core_arithmetic_eq_lem_15176, polynomial_rings_mem_lem_2,
      coe_aeval_eq_eval, ht]
    rw [sub_eq_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← map_mul, sum_eq_lem_1052, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  refine ⟨polynomial_rings_mem_lem_2 𝓑 Y.y (fun c => δ c /ₘ (X - C (P.x p 𝓑.t))), ⟨_, rfl⟩, ?_⟩
  rw [matrix_linear_ne_zero_lem_534, ← matrix_linear_eq_lem_2698]
  simp_rw [mul_divByMonic_eq_iff_isRoot.2 (witt_subspace_prop_of_mvpoly_poly_lem_138 _)]
  rw [show δ = artinGaloisDef_750 𝓑 a E - fun l => C v * E l from rfl, convex_measure_eq_lem_164, ← matrix_linear_prop_of_matrix_det_lem_28, artin_galois_eq_lem_10614,
    show polynomial_rings_mem_lem_2 𝓑 Y.y a = b from artin_galois_eq_lem_5878 Y b]
  rfl

end MatrixLinearDerivNs
end Corollaries.Curves
