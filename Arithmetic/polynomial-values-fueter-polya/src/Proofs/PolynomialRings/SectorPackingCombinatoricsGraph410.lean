module
public import Proofs.PolynomialRings.SectorPacking

@[expose] public section

namespace Arithmetic2.Deduction.SectorPacking

open MvPolynomial Arithmetic2.Deduction.BinaryValues

private noncomputable def combinatoricsGraphDef_410 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : BinaryPolynomial :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1132 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (combinatoricsGraphDef_410 φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [combinatoricsGraphDef_410, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_208 (g : BinaryPolynomial) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

private theorem polynomial_rings_eq_lem_6166 (x y : ℕ) :
    (fun i => ((![(x : ℚ), (y : ℚ)] i : ℚ) : ℝ)) = ![(x : ℝ), (y : ℝ)] := by
  funext i
  fin_cases i <;> simp

private theorem poly_iff_lem_24 {α : ℝ} (hα : 0 < α) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α ↔
      ∃ a b : ℕ, z = ((a : ℤ), (b : ℤ)) ∧ (b : ℝ) ≤ α * a := by
  constructor
  · rintro ⟨h0, h1⟩
    simp only at h0 h1
    have h_deriv_hyp_28 : 0 ≤ z.2 := by exact_mod_cast h0
    have h_eq_hyp_8490 : (z.2 : ℝ) ≤ α * z.1 := by exact_mod_cast h1
    have h2 : 0 ≤ z.1 := by
      by_contra hneg
      have : (z.1 : ℝ) < 0 := by exact_mod_cast not_le.mp hneg
      have : (0 : ℝ) ≤ z.2 := by exact_mod_cast h_deriv_hyp_28
      nlinarith
    refine ⟨z.1.toNat, z.2.toNat, ?_, ?_⟩
    · ext <;> simp [h2, h_deriv_hyp_28]
    · have e1 : ((z.1.toNat : ℕ) : ℝ) = (z.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
      have e2 : ((z.2.toNat : ℕ) : ℝ) = (z.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h_deriv_hyp_28
      rw [e1, e2]
      exact h_eq_hyp_8490
  · rintro ⟨a, b, rfl, h⟩
    refine ⟨by simp, ?_⟩
    simpa using h

theorem polynomial_rings_eq_lem_6216 : IsPolynomialRingsEqPred1204 := by
  intro hD hA α f hα hf
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := combinatoricsGraphDef_410 φ f with h_step_hyp_33128
  have zmodDef_48 : ∀ a b : ℕ, (b : ℝ) ≤ α * a →
      (eval ![(a : ℚ), (b : ℚ)] F : ℝ) = eval ![(a : ℝ), (b : ℝ)] f := by
    intro a b hab
    obtain ⟨n, hn⟩ := hf.mapsTo (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
    simp only at hn
    rw [h_step_hyp_33128, polynomial_rings_eq_of_mvpoly_poly_lem_1132, polynomial_rings_eq_lem_6166, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  have h_mem_hyp_1680 : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    set D := f - map (algebraMap ℚ ℝ) F
    set d := D.totalDegree
    set N := ⌈(d : ℝ) / α⌉₊
    refine eq_zero_of_eval_zero_at_prod_finset D
      ![(Finset.range (d + 1)).image (fun i : ℕ => ((N + i : ℕ) : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => ((j : ℕ) : ℝ))] ?_ ?_
    · intro i
      have hcard : ∀ g : ℕ → ℝ, Function.Injective g → ((Finset.range (d + 1)).image g).card = d + 1 :=
        fun g hg => by rw [Finset.card_image_of_injective _ hg, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree D 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [hcard _ (fun u v h => by simpa using h)]
        omega
      · have hle := degreeOf_le_totalDegree D 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hcard _ (fun u v h => by simpa using h)]
        omega
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, hj, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![((N + i : ℕ) : ℝ), ((j : ℕ) : ℝ)] := by
        funext k
        fin_cases k
        · simpa using hxi.symm
        · simpa using hxj.symm
      have h_le_hyp_8252 : (j : ℝ) ≤ α * ((N + i : ℕ) : ℝ) := by
        have hj' : (j : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hN : (d : ℝ) / α ≤ N := Nat.le_ceil _
        have h_le_hyp_7720 : (d : ℝ) ≤ α * N := by
          rw [div_le_iff₀ hα] at hN
          linarith
        have : (N : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N i
        nlinarith
      have hm := matrix_linear_eq_of_mvpoly_poly_lem_208 F ![((N + i : ℕ) : ℚ), ((j : ℕ) : ℚ)]
      rw [polynomial_rings_eq_lem_6166] at hm
      rw [hx', map_sub, hm, zmodDef_48 _ _ h_le_hyp_8252, sub_self]
  have h_step_hyp_31460 : ∀ a b : ℕ, (b : ℝ) ≤ α * a →
      (val F ((a : ℤ), (b : ℤ)) : ℝ) = eval ![(a : ℝ), (b : ℝ)] f := by
    intro a b hab
    rw [← zmodDef_48 a b hab]
    simp [val, ev]
  have h_step_hyp_59884 : IsAbsLtPred32 F α := by
    refine ⟨hα, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, b, rfl, hab⟩ := (poly_iff_lem_24 hα z).mp hz
      obtain ⟨n, hn⟩ := hf.mapsTo (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
      refine ⟨n, ?_⟩
      have h := h_step_hyp_31460 a b hab
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · intro z hz w hw hzw
      obtain ⟨a, b, rfl, hab⟩ := (poly_iff_lem_24 hα z).mp hz
      obtain ⟨a', b', rfl, hab'⟩ := (poly_iff_lem_24 hα w).mp hw
      have h : eval ![(a : ℝ), (b : ℝ)] f = eval ![(a' : ℝ), (b' : ℝ)] f := by
        rw [← h_step_hyp_31460 a b hab, ← h_step_hyp_31460 a' b' hab', hzw]
      have he := hf.injOn (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
        (show ((a', b') : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab') h
      simp only [Prod.mk.injEq] at he
      rw [he.1, he.2]
    · rintro y ⟨n, rfl⟩
      obtain ⟨⟨a, b⟩, hab, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨((a : ℤ), (b : ℤ)), (poly_iff_lem_24 hα _).mpr ⟨a, b, rfl, hab⟩, ?_⟩
      have h := h_step_hyp_31460 a b hab
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  obtain ⟨h2, hq⟩ := hA F α h_step_hyp_59884 (hD F α h_step_hyp_59884)
  refine ⟨?_, hq⟩
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [h_mem_hyp_1680, hm, h2]

end Arithmetic2.Deduction.SectorPacking
