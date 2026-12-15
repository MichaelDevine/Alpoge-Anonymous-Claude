module
public import Proofs.CoreArithmetic.CoreArithmeticNs3454CoreArithmeticStruct206

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454

open Polynomial IntermediateField

namespace CombinatoricsGraphNs348

theorem det_nat_deg_le_of_poly_matrix_lem_2 {R : Type*} [CommRing R] {k n : ℕ} (M : Matrix (Fin k) (Fin k) R[X])
    (h : ∀ i j, (M i j).natDegree ≤ n) : M.det.natDegree ≤ k * n := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, M (σ i) i).natDegree ≤ k * n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ => h _ _
      _ = k * n := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · simpa using mvpoly_poly_tot_deg_le_lem_206
  · simpa using mvpoly_poly_tot_deg_le_lem_206

theorem nat_deg_le_lem_180 {R : Type*} [CommRing R] {f g : R[X][X]} {n : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ n) (hg : ∀ i, (g.coeff i).natDegree ≤ n) (m d : ℕ)
    (i j : Fin (m + d)) : (sylvester f g m d i j).natDegree ≤ n := by
  induction j using Fin.addCases with
  | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs <;> simp [hg]
  | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs <;> simp [hf]

theorem deriv_coeff_nat_deg_le_lem_10 {R : Type*} [CommRing R] {G : R[X][X]} {n : ℕ}
    (hG : ∀ i, (G.coeff i).natDegree ≤ n) (i : ℕ) : ((derivative G).coeff i).natDegree ≤ n := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : R[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hG _

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem artin_galois_eq_lem_2492 (t : K) (p : F[X]) :
    algebraMap F⟮t⟯ K (aeval (AdjoinSimple.gen F t) p) = aeval t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem inj_prop_lem_74 {t : K} (ht : Transcendental F t) :
    Function.Injective (aeval (R := F) (AdjoinSimple.gen F t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp ht
  simpa [artin_galois_eq_lem_2492] using congrArg (algebraMap F⟮t⟯ K) hpq

theorem separable_prop_lem [CharZero F] {G : F[X][X]} {t y : K} (hG : Corollaries.Curves.IsModel G t y) :
    (G.map (aeval (AdjoinSimple.gen F t)).toRingHom).Separable := by
  set φ : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hinj : Function.Injective φ := inj_prop_lem_74 hG.transcendental
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval y (G.map φ) = 0 := by
    rw [aeval_def, eval₂_map]
    convert hG.root using 2
    exact RingHom.ext fun p => artin_galois_eq_lem_2492 t p
  have coeff_ne_zero_of_val_lem : G.map φ ≠ 0 := by
    intro h
    have := hG.natDegree_pos
    rw [← natDegree_map_eq_of_injective hinj, h, natDegree_zero] at this
    exact lt_irrefl _ this
  have hint : IsIntegral F⟮t⟯ y := IsAlgebraic.isIntegral ⟨_, coeff_ne_zero_of_val_lem, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hG.adjoin_eq
  have IsPolyCoeffNatDegLePred6 : (minpoly F⟮t⟯ y).natDegree = (G.map φ).natDegree := by
    rw [← adjoin.finrank hint, htop, finrank_top', natDegree_map_eq_of_injective hinj, hG.natDegree_eq]
  obtain ⟨q, hq⟩ := minpoly.dvd F⟮t⟯ y witt_subspace_prop_of_mvpoly_poly_lem_138
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    exact coeff_ne_zero_of_val_lem (by simpa using hq)
  have h_nat_deg_hyp_38 : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) polynomial_rings_eq_lem_1442] at this
    omega
  have hc : q.coeff 0 ≠ 0 := by
    intro h
    exact polynomial_rings_eq_lem_1442 (by rw [eq_C_of_natDegree_eq_zero h_nat_deg_hyp_38, h, map_zero])
  rw [hq, eq_C_of_natDegree_eq_zero h_nat_deg_hyp_38, Separable, derivative_mul, derivative_C, mul_zero, add_zero,
    isCoprime_mul_unit_right (isUnit_C.mpr (Ne.isUnit hc))]
  exact (minpoly.irreducible hint).separable

theorem nat_deg_ne_zero_of_mvpoly_poly_lem [CharZero F] {G : F[X][X]} {t y : K} (hG : Corollaries.Curves.IsModel G t y) :
    G.resultant (derivative G) ≠ 0 := by
  intro h
  set φ : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hinj : Function.Injective φ := inj_prop_lem_74 hG.transcendental
  have := resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree φ
  rw [h, map_zero, ← natDegree_map_eq_of_injective hinj G,
    ← natDegree_map_eq_of_injective hinj (derivative G), ← derivative_map] at this
  exact Polynomial.resultant_ne_zero _ _ (separable_prop_lem hG) this

theorem artin_galois_eq_zero_of_nat_deg_lem_4 {G : F[X][X]} (hm : G.natDegree ≠ 0) {a b : F} (h₁ : G.evalEval a b = 0)
    (h₂ : (derivative G).evalEval a b = 0) : (G.resultant (derivative G)).eval a = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ :=
    exists_mul_add_mul_eq_C_resultant G (derivative G) le_rfl le_rfl (Or.inl hm)
  have := congrArg (evalEval a b) hpq
  simp only [evalEval, eval_add, eval_mul, eval_C] at this h₁ h₂
  rw [← this, h₁, h₂, zero_mul, zero_mul, add_zero]

theorem matrix_linear_eq_lem_8080 (G : F[X][X]) (a b : F) : (G.map (evalRingHom a)).eval b = G.evalEval a b := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp [evalEval]

theorem matrix_linear_ne_zero_lem_60 {G : F[X][X]} (hprim : G.IsPrimitive) (a : F) :
    G.map (evalRingHom a) ≠ 0 := by
  intro h
  have hdvd : C (X - C a) ∣ G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [dvd_iff_isRoot]
    simpa [coeff_map] using congrArg (coeff · i) h
  exact not_isUnit_X_sub_C a (hprim _ hdvd)

end CombinatoricsGraphNs348

open CombinatoricsGraphNs348 in
theorem combinatorics_graph_eq_lem_1112 : CombinatoricsGraphNs348 := by
  intro F K _ _ _ _ G t y n hG IsPolyCoeffNatDegLePred6 hprim
  classical
  set R := G.resultant (derivative G)
  have hR : R ≠ 0 := nat_deg_ne_zero_of_mvpoly_poly_lem hG
  have hm := hG.natDegree_pos
  have hmn : G.natDegree ≤ n := IsPolyCoeffNatDegLePred6.1
  have h_deg_hyp_20 : R.natDegree ≤ (2 * n - 1) * n := by
    have hd : (derivative G).natDegree ≤ G.natDegree - 1 := natDegree_derivative_le G
    calc R.natDegree ≤ (G.natDegree + (derivative G).natDegree) * n :=
          det_nat_deg_le_of_poly_matrix_lem_2 _ (nat_deg_le_lem_180 IsPolyCoeffNatDegLePred6.2 (deriv_coeff_nat_deg_le_lem_10 IsPolyCoeffNatDegLePred6.2) _ _)
      _ ≤ (2 * n - 1) * n := Nat.mul_le_mul_right _ (by omega)
  set T : Finset (F × F) := R.roots.toFinset.biUnion fun a =>
    (G.map (evalRingHom a)).roots.toFinset.image (Prod.mk a)
  have hsub : {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0} ⊆ (T : Set (F × F)) := by
    rintro ⟨a, b⟩ ⟨h₁, h₂⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨a, ?_, Finset.mem_image.2 ⟨b, ?_, rfl⟩⟩
    · rw [Multiset.mem_toFinset, mem_roots hR]
      exact artin_galois_eq_zero_of_nat_deg_lem_4 hm.ne' h₁ h₂
    · rw [Multiset.mem_toFinset, mem_roots (matrix_linear_ne_zero_lem_60 hprim a), IsRoot, matrix_linear_eq_lem_8080]
      exact h₁
  have hcard : T.card ≤ n ^ 2 * (2 * n - 1) := by
    calc T.card ≤ ∑ a ∈ R.roots.toFinset, ((G.map (evalRingHom a)).roots.toFinset.image (Prod.mk a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ R.roots.toFinset, n := Finset.sum_le_sum fun a _ => Finset.card_image_le.trans
          ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hmn)))
      _ = R.roots.toFinset.card * n := by simp
      _ ≤ R.natDegree * n := Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' _))
      _ ≤ (2 * n - 1) * n * n := Nat.mul_le_mul_right _ h_deg_hyp_20
      _ = n ^ 2 * (2 * n - 1) := by ring
  calc _ ≤ (T : Set (F × F)).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) := by exact_mod_cast hcard
    _ = _ := by push_cast [ENat.natCast_sub]; rfl

end Arithmetic2.CoreArithmeticNs3454
