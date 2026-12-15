module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial

def polynomialRingsDef_442 (d : ℕ) : ℕ := 4 * d.factorial ^ 3

section
variable {d : ℕ}

def mvpolyPolyMvpolyDef_218 (u : Fin 3) (i : Fin d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  ![X (some (i, false)), 1 - X (some (i, false)), X (some (i, true))] u

def mvpolyPolySumDef_30 (b : LinearRecurrenceSymbolsNs d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  (∑ j ∈ Finset.range d.factorial, X none ^ (j * (b.sumDef_184 : ℕ)) * mvpolyPolyMvpolyDef_218 b.coord ((b.perm ^ j) b.start)) +
    if b.shift then 1 else 0

theorem polynomial_rings_eq_lem_4418 {K : Type} [Field K] (ζ : K) (x : Fin d → K) (u : Fin 3) (i : Fin d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (mvpolyPolyMvpolyDef_218 u i) =
      linearRecurrenceDef_50 u (x i) := by
  fin_cases u <;> simp [mvpolyPolyMvpolyDef_218, linearRecurrenceDef_50]

theorem polynomial_rings_eq_lem_704 {K : Type} [Field K] (ζ : K) (x : Fin d → K) (b : LinearRecurrenceSymbolsNs d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (mvpolyPolySumDef_30 b) =
      b.ArtinGaloisStruct12 ζ x := by
  cases h : b.shift <;> simp [mvpolyPolySumDef_30, LinearRecurrenceSymbolsNs.ArtinGaloisStruct12, h, polynomial_rings_eq_lem_4418]

theorem tot_deg_le_lem_18 (u : Fin 3) (i : Fin d) : (mvpolyPolyMvpolyDef_218 u i).totalDegree ≤ 1 := by
  fin_cases u
  · simp [mvpolyPolyMvpolyDef_218, totalDegree_X]
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · simp [mvpolyPolyMvpolyDef_218, totalDegree_X]

theorem mvpoly_poly_le_lem_236 (u : Fin 3) (i : Fin d) : mvpolyPolySuppDef_48 (mvpolyPolyMvpolyDef_218 u i) ≤ 2 := by
  have hX : ∀ v : Option (Fin d × Bool), mvpolyPolySuppDef_48 (X v : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := fun v => by
    rw [X, mvpoly_poly_supp_eq_zero_lem_6]; rfl
  fin_cases u
  · simp [mvpolyPolyMvpolyDef_218, hX]
  · show mvpolyPolySuppDef_48 (1 - X (some (i, false))) ≤ 2
    rw [sub_eq_add_neg]
    refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    rw [mvpoly_poly_supp_le_lem_90, mvpoly_poly_prod_le_lem_10, hX]
  · simp [mvpolyPolyMvpolyDef_218, hX]

theorem tot_deg_le_lem_58 (b : LinearRecurrenceSymbolsNs d) : (mvpolyPolySumDef_30 b).totalDegree ≤ d.factorial ^ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)) ?_)
  · have hj' : j < d.factorial := Finset.mem_range.1 hj
    have hk : (b.sumDef_184 : ℕ) < d.factorial := b.sumDef_184.2
    have hjk : j * (b.sumDef_184 : ℕ) < d.factorial * d.factorial := Nat.mul_lt_mul'' hj' hk
    refine (totalDegree_mul _ _).trans ?_
    have h1 := tot_deg_le_lem_18 b.coord ((b.perm ^ j) b.start)
    have h2 : (X none ^ (j * (b.sumDef_184 : ℕ)) : MvPolynomial (Option (Fin d × Bool)) ℤ).totalDegree ≤ j * (b.sumDef_184 : ℕ) :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    rw [sq]
    omega
  · split_ifs <;> simp

theorem mvpoly_poly_le_lem_314 (b : LinearRecurrenceSymbolsNs d) : mvpolyPolySuppDef_48 (mvpolyPolySumDef_30 b) ≤ 3 * d.factorial := by
  have hX : mvpolyPolySuppDef_48 (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := by rw [X, mvpoly_poly_supp_eq_zero_lem_6]; rfl
  have h_abs_hyp_36 : ∀ j, mvpolyPolySuppDef_48 (X none ^ (j * (b.sumDef_184 : ℕ)) * mvpolyPolyMvpolyDef_218 b.coord ((b.perm ^ j) b.start)) ≤ 2 := fun j =>
    (mvpoly_poly_le_lem_272 _ _).trans (by
      have := (mvpoly_poly_le_lem_182 (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) (j * (b.sumDef_184 : ℕ)))
      rw [hX, one_pow] at this
      nlinarith [mvpoly_poly_le_lem_236 b.coord ((b.perm ^ j) b.start)])
  have hsum : mvpolyPolySuppDef_48 (∑ j ∈ Finset.range d.factorial,
      X none ^ (j * (b.sumDef_184 : ℕ)) * mvpolyPolyMvpolyDef_218 b.coord ((b.perm ^ j) b.start)) ≤ 2 * d.factorial :=
    (sum_le_of_mvpoly_poly_lem_54 _ _).trans ((Finset.sum_le_sum fun j _ => h_abs_hyp_36 j).trans (by simp [mul_comm]))
  have hc : mvpolyPolySuppDef_48 (if b.shift then (1 : MvPolynomial (Option (Fin d × Bool)) ℤ) else 0) ≤ 1 := by
    split_ifs <;> simp [mvpoly_poly_prod_le_lem_10, mvpoly_poly_eq_zero_lem_252]
  have hpos := d.factorial_pos
  refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
  omega

theorem abs_le_lem_86 (n : ℕ) : 3 * n ≤ 2 ^ (2 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
  rw [pow_mul', sq]
  nlinarith [h2, Nat.le_mul_self n]

theorem polynomial_rings_eq_lem_1322 (b : LinearRecurrenceSymbolsNs d) : ConvexMeasurePermNs 2 (polynomialRingsDef_442 d) (mvpolyPolySumDef_30 b) := by
  have hpos := d.factorial_pos
  have h_step_hyp_36490 : d.factorial ^ 2 ≤ 4 * d.factorial ^ 3 := by
    rw [pow_succ]; nlinarith [Nat.zero_le (d.factorial ^ 2)]
  refine ⟨(tot_deg_le_lem_58 b).trans h_step_hyp_36490, (mvpoly_poly_le_lem_314 b).trans
    ((abs_le_lem_86 _).trans (Nat.pow_le_pow_right (by norm_num) ?_))⟩
  unfold polynomialRingsDef_442
  nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem polynomial_rings_eq_lem_1798 (b : LinearRecurrenceSymbolsNs d) : ConvexMeasurePermNs 2 (polynomialRingsDef_442 d) (mvpolyPolySumDef_30 b ^ d.factorial) := by
  have hpos := d.factorial_pos
  refine ⟨(totalDegree_pow _ _).trans ?_, (mvpoly_poly_le_lem_182 _ _).trans ?_⟩
  · have h := Nat.mul_le_mul_left d.factorial (tot_deg_le_lem_58 b)
    unfold polynomialRingsDef_442
    nlinarith [Nat.zero_le (d.factorial ^ 3)]
  · refine (Nat.pow_le_pow_left ((mvpoly_poly_le_lem_314 b).trans (abs_le_lem_86 _)) _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold polynomialRingsDef_442
    nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem ConvexMeasurePermNs.norm_prod_le_of_sum_lem {σ : Type} {P : MvPolynomial σ ℤ} {m n : ℕ} (h : ConvexMeasurePermNs 2 m P) (hmn : m ≤ n) :
    ConvexMeasurePermNs 2 n P :=
  ⟨h.1.trans hmn, h.2.trans (Nat.pow_le_pow_right (by norm_num) hmn)⟩

end

theorem polynomial_rings_eq_lem_4990 : WittSubspaceNs1156 IsMvpolyPolyExistsPred12 :=
  ⟨polynomialRingsDef_442, fun _ _ hG d b => ⟨mvpolyPolySumDef_30 b, mvpolyPolySumDef_30 b ^ d.factorial, (polynomial_rings_eq_lem_1322 b).norm_prod_le_of_sum_lem (hG d),
    (polynomial_rings_eq_lem_1798 b).norm_prod_le_of_sum_lem (hG d), fun K _ ζ x =>
      ⟨polynomial_rings_eq_lem_704 ζ x b, by rw [map_pow, polynomial_rings_eq_lem_704]; rfl⟩⟩⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
