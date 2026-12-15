module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart9

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K]

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_sum_eq_lem_12 {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) (a : Fin (n + 1) × Fin (n - 1)) :
    ((∑ b, t b • polynomial_rings_prop_lem_984 k n b).coeff a.2.val).coeff a.1.val = t a := by
  simp only [finsetSum_coeff, coeff_smul, polynomial_rings_prop_lem_984, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    by_cases h2 : b.2.val = a.2.val
    · have h1 : b.1.val ≠ a.1.val := fun h1 => hb (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp only [h2, ↓reduceIte, coeff_monomial, h1, mul_zero]
    · simp [h2]
  · simp

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_sum_eq_zero_lem_2 {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) {m : ℕ}
    (hm : n - 1 ≤ m) : (∑ b, t b • polynomial_rings_prop_lem_984 k n b).coeff m = 0 := by
  simp only [finsetSum_coeff, coeff_smul, polynomial_rings_prop_lem_984, coeff_monomial]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : b.2.val ≠ m := by have := b.2.2; omega
  simp [this]

theorem ArtinGaloisNs1122.artin_galois_eq_zero_of_deriv_nat_deg_lem {x y : K} {G : k[X][Y]} {n : ℕ} (h : ArtinGaloisNs1122 x y G)
    (hn : G.natDegree = n) (t : Fin (n + 1) × Fin (n - 1) → k)
    (ht : G ∣ ∑ a, t a • polynomial_rings_eq_lem_1032 G (derivative G) (polynomial_rings_prop_lem_984 k n a)) : t = 0 := by
  set u := ∑ a, t a • polynomial_rings_prop_lem_984 k n a with hu
  have hpos : 0 < n := hn ▸ h.nat_deg_lt_lem
  have hsep : IsDerivCoeffExistsPred2 k x := artin_galois_prop_of_finrank_lem_14 h.transcendental h.artin_galois_eq_lem_5068
    (by rw [← h.natDegree_eq, hn]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hgy : aevalAeval x y (derivative G) ≠ 0 := h.deriv_iff_lem_8.2 hsep
  set d := matrixLinearDef_196 k x
  have core_arithmetic_eq_lem_3242 : d x = 1 := artin_galois_eq_lem_9070 hsep
  have core_arithmetic_exists_lem_828 : d ≠ 0 := fun e => by simp [e] at core_arithmetic_eq_lem_3242
  have hD : ∀ v, aevalAeval x y (polynomial_rings_eq_lem_660 G v) = aevalAeval x y (derivative G) * d (aevalAeval x y v) :=
    fun v => by
      have := deriv_eq_lem_636 d h.aeval_eq_zero v
      rwa [core_arithmetic_eq_lem_3242, mul_one] at this
  rw [← sum_mem_lem_1856] at ht
  have hw := h.polynomial_rings_iff_lem_186.2 ht
  simp only [polynomial_rings_eq_lem_1032, map_sub, map_mul, hD] at hw
  set gy := aevalAeval x y (derivative G)
  set e := aevalAeval x y u
  set f := e / gy
  have hef : e = f * gy := (div_mul_cancel₀ e hgy).symm
  have artin_galois_eq_lem_6832 : d f = 0 := by
    have hl : d e = d f * gy + f * d gy := by
      rw [hef, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h3 : gy ^ 3 * d f = 0 := by
      rw [hl] at hw
      rw [hef] at hw
      linear_combination hw
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hgy)
  obtain ⟨l, hl⟩ : f ∈ Set.range (algebraMap k K) := by
    by_contra hf
    exact schemes_curves_ne_zero_lem_158 core_arithmetic_exists_lem_828 (artin_galois_iff_lem_116.2 hf) artin_galois_eq_lem_6832
  have hz : u - C (C l) * derivative G = 0 := by
    refine h.artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_sum_eq_zero_lem_2 t (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · rw [map_sub, map_mul, aevalAeval_C, aeval_C, hl]
      exact sub_eq_zero.2 hef
  have h_ne_zero_hyp_608 : l = 0 := by
    have := congrArg (fun p => (p.coeff (n - 1)).coeff 0) hz
    simp only [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_sum_eq_zero_lem_2 t le_rfl,
      Nat.sub_add_cancel hpos] at this
    have hc : G.coeff n = 1 := hn ▸ h.monic.coeff_natDegree
    simpa [hc, Nat.cast_pred hpos, hpos.ne'] using this
  have hu0 : u = 0 := by simpa [h_ne_zero_hyp_608] using hz
  funext a
  rw [← coeff_sum_eq_lem_12 t a, ← hu, hu0]
  simp

end Arithmetic2.CurveReduction
