import Proofs.PolynomialRings.AnySectorPolynomialRingsNe

noncomputable section
namespace Arithmetic2.Deduction.AnySector
open MvPolynomial Arithmetic2.Deduction.BinaryValues Arithmetic2.Deduction.SectorPacking PolynomialRingsNs1854
  PolynomialRingsNs624

namespace PolynomialRingsNs2030

def combinatoricsGraphDef_410 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : BinaryPolynomial :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1132 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (combinatoricsGraphDef_410 φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [combinatoricsGraphDef_410, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem matrix_linear_eq_of_mvpoly_poly_lem_208 (g : BinaryPolynomial) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

theorem polynomial_rings_eq_lem_6166 (z : ℤ × ℤ) :
    (fun i => ((![(z.1 : ℚ), (z.2 : ℚ)] i : ℚ) : ℝ)) = ![(z.1 : ℝ), (z.2 : ℝ)] := by
  funext i
  fin_cases i <;> simp

def mvpolyPolyDef_698 (p : ArtinGaloisNs1844) (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  matrix_linear_prop_of_mvpoly_poly_lem_16 (((p.a : ℝ) * p.d - p.b * p.c) * p.d) (((p.a : ℝ) * p.d - p.b * p.c) * (p.d * k - p.b))
    (-(((p.a : ℝ) * p.d - p.b * p.c) * p.c)) (((p.a : ℝ) * p.d - p.b * p.c) * (p.a - p.c * k))

theorem polynomial_rings_eq_lem_5030 (p : ArtinGaloisNs1844) (k x y : ℕ) :
    (fun i => eval ![(x : ℝ), (y : ℝ)] (mvpolyPolyDef_698 p k i)) =
      ![((measurableDef_6 p k x y).1 : ℝ), ((measurableDef_6 p k x y).2 : ℝ)] := by
  funext i
  fin_cases i <;> simp [mvpolyPolyDef_698, measurableDef_6, polynomialRingsDef_84] <;> ring

theorem polynomial_rings_eq_lem_1090 (p : ArtinGaloisNs1844) (k : ℕ) (y : Fin 2 → ℝ) :
    (fun i => eval ![((p.a : ℝ) - k * p.c) * y 0 + ((p.b : ℝ) - k * p.d) * y 1,
      (p.c : ℝ) * y 0 + p.d * y 1] (mvpolyPolyDef_698 p k i)) = y := by
  funext i
  fin_cases i <;> simp [mvpolyPolyDef_698]
  · linear_combination y 0 * polynomial_rings_eq_lem_3166 (R := ℝ) p
  · linear_combination y 1 * polynomial_rings_eq_lem_3166 (R := ℝ) p

theorem matrix_linear_eq_zero_of_card_lem_4 (p : ArtinGaloisNs1844) (k : ℕ) (D : MvPolynomial (Fin 2) ℝ)
    (hD : ∀ x y : ℕ, eval ![((measurableDef_6 p k x y).1 : ℝ), ((measurableDef_6 p k x y).2 : ℝ)] D = 0) : D = 0 := by
  set E := aeval (mvpolyPolyDef_698 p k) D with hE
  have h_step_hyp_4904 : E = 0 := by
    set d := E.totalDegree
    refine eq_zero_of_eval_zero_at_prod_finset E
      ![(Finset.range (d + 1)).image (fun i : ℕ => (i : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => (j : ℝ))] ?_ ?_
    · intro i
      have hcard : ((Finset.range (d + 1)).image fun i : ℕ => (i : ℝ)).card = d + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree E 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        omega
      · have hle := degreeOf_le_totalDegree E 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · intro x hx
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![(i : ℝ), (j : ℝ)] := by
        funext m
        fin_cases m
        · simpa using hxi.symm
        · simpa using hxj.symm
      rw [hx', hE, polynomial_rings_eq_of_mvpoly_poly_lem_526, polynomial_rings_eq_lem_5030]
      exact hD i j
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero, ← polynomial_rings_eq_lem_1090 p k y, ← polynomial_rings_eq_of_mvpoly_poly_lem_526, ← hE, h_step_hyp_4904, map_zero]

end PolynomialRingsNs2030

open PolynomialRingsNs2030 in
theorem polynomial_rings_eq_lem_6434 : IsPolynomialRingsEqPred830 := by
  intro h_step_hyp_5954 val_fld_256 s t f hst hf
  have hS := h_step_hyp_5954 s t hst
  set S : Set (ℚ × ℚ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t} with h_step_hyp_43226
  have h_iff_hyp_16 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ↔ ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t := by
    intro z
    simp only [h_step_hyp_43226, Set.mem_ofPred_eq, Rat.cast_intCast]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := combinatoricsGraphDef_410 φ f with h_step_hyp_33128
  have zmodDef_48 : ∀ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t →
      (val F z : ℝ) = eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz
    obtain ⟨n, hn⟩ := hf.mapsTo hz
    simp only at hn
    rw [val, ev, h_step_hyp_33128, polynomial_rings_eq_of_mvpoly_poly_lem_1132, polynomial_rings_eq_lem_6166, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  obtain ⟨P, coeff_ne_zero_of_val_lem, h_step_hyp_36616⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P coeff_ne_zero_of_val_lem
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have h_step_hyp_37860 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have h_mem_hyp_1680 : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    refine matrix_linear_eq_zero_of_card_lem_4 p k _ fun x y => ?_
    have hz := (h_iff_hyp_16 _).1 ((h_step_hyp_36616 _).2 ⟨p, hpP, polynomial_rings_mem_lem_212 h_step_hyp_37860 x y⟩)
    have hm := matrix_linear_eq_of_mvpoly_poly_lem_208 F ![((measurableDef_6 p k x y).1 : ℚ), ((measurableDef_6 p k x y).2 : ℚ)]
    rw [polynomial_rings_eq_lem_6166] at hm
    rw [map_sub, hm, ← zmodDef_48 _ hz, val, ev, sub_self]
  have h_step_hyp_59884 : IsAbsMemPred18 F S := by
    refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hf.mapsTo ((h_iff_hyp_16 z).1 hz)
      refine ⟨n, ?_⟩
      have h := zmodDef_48 z ((h_iff_hyp_16 z).1 hz)
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · have h : eval ![(z.1 : ℝ), (z.2 : ℝ)] f = eval ![(w.1 : ℝ), (w.2 : ℝ)] f := by
        rw [← zmodDef_48 z ((h_iff_hyp_16 z).1 hz), ← zmodDef_48 w ((h_iff_hyp_16 w).1 hw), hzw]
      exact hf.injOn ((h_iff_hyp_16 z).1 hz) ((h_iff_hyp_16 w).1 hw) h
    · rintro y ⟨n, rfl⟩
      obtain ⟨z, hz, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨z, (h_iff_hyp_16 z).2 hz, ?_⟩
      have h := zmodDef_48 z hz
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [h_mem_hyp_1680, hm, val_fld_256 F S hS h_step_hyp_59884]

end Arithmetic2.Deduction.AnySector
