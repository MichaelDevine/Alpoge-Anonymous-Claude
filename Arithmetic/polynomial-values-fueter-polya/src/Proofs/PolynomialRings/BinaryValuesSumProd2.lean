module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.BinaryValues

open MvPolynomial

namespace PolynomialRingsNs492

def sumProdDef_2 (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

def polynomialRingsDef_182 (f : BinaryPolynomial) (i j : ℕ) : ℚ := f.coeff (sumProdDef_2 i j)

lemma polynomial_rings_eq_lem_6212 (i j : ℕ) : sumProdDef_2 i j 0 = i := by simp [sumProdDef_2]

lemma polynomial_rings_eq_lem_628 (i j : ℕ) : sumProdDef_2 i j 1 = j := by simp [sumProdDef_2]

lemma supp_tot_deg_le_lem_6 (m : Fin 2 →₀ ℕ) : m = sumProdDef_2 (m 0) (m 1) := by
  ext k; fin_cases k <;> simp [sumProdDef_2]

lemma convex_measure_le_lem_1108 {f : BinaryPolynomial} (hf : f.totalDegree ≤ 2) {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ 2 := by
  have h := le_totalDegree hm
  have h2 : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_two]
  omega

lemma polynomial_rings_eq_of_tot_deg_lem_2 {f : BinaryPolynomial} (hf : f.totalDegree ≤ 2) (x : Fin 2 → ℚ) :
    eval x f = polynomialRingsDef_182 f 2 0 * x 0 ^ 2 + polynomialRingsDef_182 f 1 1 * (x 0 * x 1) + polynomialRingsDef_182 f 0 2 * x 1 ^ 2 +
      polynomialRingsDef_182 f 1 0 * x 0 + polynomialRingsDef_182 f 0 1 * x 1 + polynomialRingsDef_182 f 0 0 := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => sumProdDef_2 p.1 p.2) Set.univ := by
    intro p _ q _ h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp only [polynomial_rings_eq_lem_6212, polynomial_rings_eq_lem_628] at h0 h1
    exact Prod.ext h0 h1
  have hsub : f.support ⊆ ({(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)} : Finset (ℕ × ℕ)).image
      (fun p => sumProdDef_2 p.1 p.2) := by
    intro m hm
    have h := convex_measure_le_lem_1108 hf hm
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, (supp_tot_deg_le_lem_6 m).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [eval_eq', Finset.sum_subset hsub, Finset.sum_image (fun p _ q _ h => hinj trivial trivial h)]
  · simp [Fin.prod_univ_two, polynomialRingsDef_182, polynomial_rings_eq_lem_6212, polynomial_rings_eq_lem_628]
    ring
  · intro m _ hm
    rw [mem_support_iff, not_not] at hm
    simp [hm]

lemma deg_le_of_tot_deg_lem {f : BinaryPolynomial} (hf : f.totalDegree ≤ 2) (h : polynomialRingsDef_182 f 2 0 = 0) :
    f.degreeOf 0 ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  have h2 := convex_measure_le_lem_1108 hf hm
  by_contra hc
  rw [mem_support_iff] at hm
  apply hm
  rw [supp_tot_deg_le_lem_6 m, show m 0 = 2 by omega, show m 1 = 0 by omega]
  exact h

def wittSubspaceDef_454 (w : ℚ) : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial :=
  AlgEquiv.ofAlgHom (aeval ![C w * X 0 + X 1, X 0]) (aeval ![X 1, X 0 - C w * X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

lemma polynomial_rings_eq_lem_2820 (w : ℚ) (z : ℚ × ℚ) : CombinatoricsGraphNs350 (wittSubspaceDef_454 w) z = (w * z.1 + z.2, z.1) := by
  simp [CombinatoricsGraphNs350, wittSubspaceDef_454, ev]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1190 (w : ℚ) (f : BinaryPolynomial) (x : Fin 2 → ℚ) :
    eval x (wittSubspaceDef_454 w f) = eval ![w * x 0 + x 1, x 0] f := by
  have h1 : eval x (wittSubspaceDef_454 w f) = aeval x (aeval ![C w * X 0 + X 1, X 0] f) := rfl
  have h2 : (fun i => aeval x (![C w * X 0 + X 1, X 0] i)) = ![w * x 0 + x 1, x 0] := by
    funext i; fin_cases i <;> simp
  rw [h1, comp_aeval_apply, h2, aeval_eq_eval]


lemma deg_eq_zero_lem (a b g : ℚ) : (C a * X 1 ^ 2 + C b * X 1 + C g : BinaryPolynomial).degreeOf 0 = 0 := by
  have hX : (X 1 : BinaryPolynomial).degreeOf 0 = 0 := by simp [degreeOf_X]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) (by simp))
  · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
    simp [hX]
  · exact (degreeOf_C_mul_le _ _ _).trans hX.le

lemma deg_le_lem_68 (p q : BinaryPolynomial) (hp : p.degreeOf 0 = 0) (hq : q.degreeOf 0 = 0) :
    (X 0 * p + q).degreeOf 0 ≤ 1 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) (by omega))
  simp [hp]

lemma polynomial_rings_prop_of_tot_deg_lem_2 {f : BinaryPolynomial} {S : Set (ℚ × ℚ)} (hf : f.totalDegree ≤ 2) (hS : ArtinGaloisNs1314 S) (w : ℚ)
    (hw : polynomialRingsDef_182 f 2 0 * w ^ 2 + polynomialRingsDef_182 f 1 1 * w + polynomialRingsDef_182 f 0 2 = 0) : IsPrimeZmodLtPred8 f S := by
  refine ⟨wittSubspaceDef_454 w, 0, by simp [polynomial_rings_eq_lem_2820], ?_, ?_⟩
  · have heq : wittSubspaceDef_454 w f = X 0 * (C (2 * polynomialRingsDef_182 f 2 0 * w + polynomialRingsDef_182 f 1 1) * X 1 +
          C (polynomialRingsDef_182 f 1 0 * w + polynomialRingsDef_182 f 0 1)) +
        (C (polynomialRingsDef_182 f 2 0) * X 1 ^ 2 + C (polynomialRingsDef_182 f 1 0) * X 1 + C (polynomialRingsDef_182 f 0 0)) := by
      apply MvPolynomial.funext
      intro x
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1190, polynomial_rings_eq_of_tot_deg_lem_2 hf]
      simp
      linear_combination x 0 ^ 2 * hw
    rw [heq]
    apply deg_le_lem_68 _ _ _ (deg_eq_zero_lem _ _ _)
    have := deg_eq_zero_lem 0 (2 * polynomialRingsDef_182 f 2 0 * w + polynomialRingsDef_182 f 1 1)
      (polynomialRingsDef_182 f 1 0 * w + polynomialRingsDef_182 f 0 1)
    simpa using this
  · intro c hc
    obtain ⟨c', hc'⟩ := hS (|w| + 1)
    refine ⟨max c' c, fun t ht => ?_⟩
    have htc : c < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [polynomial_rings_eq_lem_2820]
    apply hc'
    · calc |w * t + c| ≤ |w * t| + |c| := abs_add_le _ _
        _ = |w| * t + c := by rw [abs_mul, abs_of_pos (hc.trans htc), abs_of_pos hc]
        _ ≤ (|w| + 1) * t := by nlinarith
    · exact lt_of_le_of_lt (le_max_left _ _) ht

lemma polynomial_rings_prop_of_tot_deg_lem_14 {f : BinaryPolynomial} (hf : f.totalDegree ≤ 2) (ha : polynomialRingsDef_182 f 2 0 ≠ 0)
    (hD : ¬ IsSquare (polynomialRingsDef_182 f 1 1 ^ 2 - 4 * polynomialRingsDef_182 f 2 0 * polynomialRingsDef_182 f 0 2)) : CoreArithmeticNs198 f := by
  set a := polynomialRingsDef_182 f 2 0 with ha'
  set b := polynomialRingsDef_182 f 1 1 with hb'
  set c := polynomialRingsDef_182 f 0 2 with hc'
  set d := polynomialRingsDef_182 f 1 0 with hd'
  set e := polynomialRingsDef_182 f 0 1 with matrix_linear_eq_zero_lem_1192
  set g := polynomialRingsDef_182 f 0 0 with hg'
  set D := b ^ 2 - 4 * a * c with h_step_hyp_8568
  have hD0 : D ≠ 0 := fun h => hD ⟨0, by rw [h]; ring⟩
  have hden : (D.den : ℚ) ≠ 0 := by positivity
  have hnum : (D.num : ℚ) = D * D.den := (Rat.mul_den_eq_num D).symm
  set L := 4 * a * e - 2 * b * d with hL
  right
  refine ⟨C (2 * a) * X 0 + C b * X 1 + C d, C (1 / (D.den : ℚ)) * (X 1 - C (L / (2 * D))),
    D.num * D.den, 1 / (4 * a), (4 * a * g - d ^ 2 + L ^ 2 / (4 * D)) / (4 * a), ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hD
    refine ⟨r / D.den, ?_⟩
    have hr' : (D.num : ℚ) * D.den = (r : ℚ) * r := by exact_mod_cast hr
    rw [hnum] at hr'
    field_simp
    linear_combination hr'
  · apply MvPolynomial.funext
    intro x
    rw [polynomial_rings_eq_of_tot_deg_lem_2 hf]
    simp only [map_add, map_mul, map_sub, eval_C, eval_X, map_pow]
    push_cast
    rw [hnum]
    field_simp
    rw [h_step_hyp_8568, hL]
    ring

end PolynomialRingsNs492

open PolynomialRingsNs492 in
theorem polyDef_34 : IsDegTotDegLePred := by
  intro f S hf hS
  by_cases ha : polynomialRingsDef_182 f 2 0 = 0
  · exact Or.inr (Or.inr (deg_le_of_tot_deg_lem hf ha))
  by_cases hD : IsSquare (polynomialRingsDef_182 f 1 1 ^ 2 - 4 * polynomialRingsDef_182 f 2 0 * polynomialRingsDef_182 f 0 2)
  · obtain ⟨r, hr⟩ := hD
    refine Or.inl (polynomial_rings_prop_of_tot_deg_lem_2 hf hS ((r - polynomialRingsDef_182 f 1 1) / (2 * polynomialRingsDef_182 f 2 0)) ?_)
    field_simp
    linear_combination (-1 : ℚ) * hr
  · exact Or.inr (Or.inl (polynomial_rings_prop_of_tot_deg_lem_14 hf ha hD))
end Arithmetic2.Deduction.BinaryValues
