import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K F J : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [Fintype J] {t : Ω} {x : K} {y : F} {B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ} [IsAlgClosed K]
  {S₀ : Finset F} {S : J → Finset F}

omit [Algebra Ω F] in
theorem prod_mem_lem_310 (h : ∀ j, ArtinGaloisMemNs (S j)) (α : J →₀ ℕ) : CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) (core_arithmetic_eq_lem_154 K S₀ + core_arithmetic_eq_lem_154 K (∏ j, S j ^ α j)) :=
  fun V hV => by rw [core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, prod_eq_lem_54 h α V hV]

omit [Algebra Ω F] in
theorem artin_galois_mem_lem_662 (h₀ : ArtinGaloisMemNs S₀) (h : ∀ j, ArtinGaloisMemNs (S j)) (α : J →₀ ℕ) {V : ValuationSubring K} (hV : Over L Ω V) {s : F}
    (hs : s ∈ prods_2 S₀ S α) : s ∈ poly_eq_lem_2 F (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) V := by
  have n := ArtinGaloisMemNs.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun j _ => (h j).pow (α j)
  have := val_le_lem_96 (h₀.mul n) V hs
  rwa [artin_galois_eq_lem_6750 h₀ n, ← core_arithmetic_le_lem_6606, ← prod_mem_lem_310 h α V hV] at this

theorem artin_galois_eq_lem_10204 (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    prods_2 S₀ S (α + Finsupp.single j 1) = prods_2 S₀ S α * S j := by
  simp only [prods_2, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [Finset.prod_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

omit [IsAlgClosed K] in
theorem abs_lt_lem_486 (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    core_arithmetic_eq_of_matrix_lem_476 K S₀ S (α + Finsupp.single j 1) = core_arithmetic_eq_of_matrix_lem_476 K S₀ S α + core_arithmetic_eq_lem_154 K (S j) := by
  rw [core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_eq_of_matrix_lem_476, tensor_liouville_ne_zero_lem_24, sum_eq_lem_2514, add_assoc]

theorem artin_galois_prop_lem_2722 [MatrixLinearNs232 Ω F] (h_step_hyp_25424 : MatrixLinearNs1578) {E : ArtinGaloisNs28 K → SchemesCurvesNs8 Ω F} {l : ArtinGaloisNs28 K → Place Ω F → ArtinGaloisDefsNs6 L t → ℝ≥0}
    (hL : Loc y B E l) (h : ∀ j, ArtinGaloisNs1314 Ω S₀ (S j)) (j : J) (α : J →₀ ℕ) : MatrixLinearProductsNs L t y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) := by
  have n := ArtinGaloisMemNs.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun j _ => (h j).2.1.pow (α j)
  have s := prod_mem_lem_310 (L := L) (Ω := Ω) (K := K) (S₀ := S₀) (fun j => (h j).2.1) α
  have d := ((artin_galois_eq_lem_7160 (h j).1).add (artin_galois_eq_lem_7160 n)).congr s
  refine ⟨d, ?_⟩
  rw [hL.deg _ d, (hL.add _ _ _ (artin_galois_eq_lem_7160 (h j).1) (artin_galois_eq_lem_7160 n) s).1, (hL.cl _ (h j).1).1, (hL.cl _ n).1, SchemesCurvesNs8.witt_subspace_le_lem_1044]
  have h1 := ((h_step_hyp_25424 Ω F).1 _ n).2.1
  have h2 := (h j).2.2.2
  exact_mod_cast by omega

omit [Fintype J] in
theorem artin_galois_prop_lem_2770 {p : (J →₀ ℕ) → Prop} (h0 : p 0) (h : ∀ α j, p α → p (α + Finsupp.single j 1)) (α : J →₀ ℕ) :
    p α := by
  induction α using Finsupp.induction₂ with
  | zero => exact h0
  | add_single j n α _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih' => rw [Finsupp.single_add, ← add_assoc]; exact h _ j ih'

end

theorem artin_galois_eq_lem_6778 : CoreArithmeticNs2412 := by
  intro _ h_step_hyp_25424 h_step_hyp_26900 h_step_hyp_43898 h_le_hyp_4390 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_step_hyp_26900 L Ω K t x ht hx B hB F y hy
  have convexMeasureDef_254 : ∀ j, ArtinGaloisMemNs (S j) := fun j => (hW j).2.1
  choose a Z h_eq_hyp_4572 hmem using fun j => h_step_hyp_43898 L Ω K t x ht hx B hB F y hy E l hL (S j) (convexMeasureDef_254 j) (hW j).2.2.2.1 J S convexMeasureDef_254
  choose C hC using fun j => h_le_hyp_4390 L Ω K t x ht hx B hB F y hy E l hL S₀ (S j) (a j) (Z j) (hW j) (h_eq_hyp_4572 j)
  obtain ⟨C', hC'⟩ := (Set.finite_range fun j => C j + sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K S₀) (core_arithmetic_eq_lem_154 K (S j)) -
    sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K (S j)) (core_arithmetic_eq_lem_154 K (S j)) / 2).bddAbove
  refine ⟨C', fun j => ?_⟩
  obtain ⟨c, hc⟩ := (h_eq_hyp_4572 j).2.1
  refine ⟨c, a j, hc, fun α β hβ ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e := abs_lt_lem_486 (K := K) S₀ S α j
  rw [← hβ] at e
  obtain ⟨h1, h2⟩ := hC j _ _ _ (ArtinGaloisMemNs.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun j _ => (convexMeasureDef_254 j).pow (β j)) (artin_galois_prop_lem_2722 h_step_hyp_25424 hL hW j α)
    (fun V _ => by rw [e]) (prod_mem_lem_310 convexMeasureDef_254 β) ν ν' U U' hI hr hI' hm hH
  refine ⟨h1, ?_⟩
  have h3 := hmem j β
  have h4 := hC' ⟨j, rfl⟩
  have e' : core_arithmetic_eq_of_matrix_lem_476 K S₀ S α = core_arithmetic_eq_lem_154 K S₀ + mono (fun j => core_arithmetic_eq_lem_154 K (S j)) β - core_arithmetic_eq_lem_154 K (S j) := eq_sub_of_add_eq e.symm
  rw [e', core_arithmetic_eq_of_matrix_lem_476]
  generalize mono (fun j => core_arithmetic_eq_lem_154 K (S j)) β = R at h3 ⊢
  simp only [sum_eq_lem_42, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB.symm (core_arithmetic_eq_lem_154 K (S j)) R,
    hB.symm (core_arithmetic_eq_lem_154 K (S j)) (core_arithmetic_eq_lem_154 K S₀)] at h3 h4 ⊢
  linarith

end Arithmetic2.Parshin.MatrixLinearNs1896
