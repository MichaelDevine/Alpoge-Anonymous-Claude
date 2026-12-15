import Proofs.PolynomialRings.PolynomialRingsNs1282MatrixLinearEqPart2
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs1282
open MvPolynomial
open scoped Classical

theorem convex_measure_mem_lem_368 {P : Type} [PolynomialRingsNs10 P] {D : P → ℕ} (hD : ArtinGaloisNs2378 D) :
    ArtinGaloisNs2378 fun π => (Finset.range (D π + 1) ×ˢ Finset.range (D π + 1)).card := by
  simp only [Finset.card_product, Finset.card_range]
  exact (hD.add (ArtinGaloisNs2378.const 1)).mul (hD.add (ArtinGaloisNs2378.const 1))

theorem polynomial_rings_eq_lem_1974 {P : Type} [PolynomialRingsNs10 P] {D : P → ℕ} (hD : ArtinGaloisNs2378 D) :
    FewOptimal fun π => Fin (D π + 1) × Fin (D π + 1) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact (hD.add (ArtinGaloisNs2378.const 1)).mul (hD.add (ArtinGaloisNs2378.const 1))

theorem polynomial_rings_eq_lem_1138 (hT : ArtinGaloisStruct208) {Γ : ComplexAnalyticNs64} {D : Γ.P → ℕ} {y a} (hD : ArtinGaloisNs2378 D)
    (hy : PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y) (ha : PolynomialRingsNs1110 Γ (fun _ => Fin 2) a) :
    PolynomialRingsNs1346 Γ fun π x => eval (a π x) (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)) := by
  refine PolynomialRingsNs1346.congr (hT.sum (s := fun π => Finset.range (D π + 1) ×ˢ Finset.range (D π + 1))
    (φ := fun π x m => y π x m * a π x 0 ^ m.1 * a π x 1 ^ m.2) (convex_measure_mem_lem_368 hD) ?_)
    (fun π x => artin_galois_eq_lem_9922 _ _ _)
  intro Γ' ρ j hj
  have hj1 : ArtinGaloisNs2378 fun π => (j π).1 := (hD.comp ρ.core_arithmetic_prop_of_prime_lem_8).core_arithmetic_le_lem_78 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  have hj2 : ArtinGaloisNs2378 fun π => (j π).2 := (hD.comp ρ.core_arithmetic_prop_of_prime_lem_8).core_arithmetic_le_lem_78 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  exact hT.mul (hT.mul (hy.core_arithmetic_exists_lem_24 ρ j) (hT.pow (ha.core_arithmetic_exists_lem_24 ρ fun _ => 0) hj1)) (hT.pow (ha.core_arithmetic_exists_lem_24 ρ fun _ => 1) hj2)

theorem polynomial_rings_eq_lem_3290 (hL : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) {Γ : ComplexAnalyticNs64} {D : Γ.P → ℕ}
    {u : ∀ π, Γ.X π → Fin (D π + 1) × Fin (D π + 1) → ℂ}
    (hu : PolynomialRingsNs1110 Γ (fun π => Fin (D π + 1) × Fin (D π + 1)) u) :
    PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) fun π x => ext (D π) (u π x) := by
  apply PolynomialRingsNs1110.intro
  intro Γ' ρ j
  exact hT.ite (hL.pure fun π => (j π).1 ≤ D (ρ.par π) ∧ (j π).2 ≤ D (ρ.par π))
    (hu.core_arithmetic_exists_lem_24 ρ fun π => (⟨(j π).1 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨(j π).2 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) hT.zero

theorem polynomial_rings_exists_lem_304 (hT : ArtinGaloisStruct208) {Γ : ComplexAnalyticNs64} : PolynomialRingsNs1110 Γ (fun _ => Fin 2) fun _ _ _ => 0 :=
  PolynomialRingsNs1110.intro fun _ _ _ => hT.zero

theorem polynomial_rings_ne_lem_28 (hL : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) {Γ : ComplexAnalyticNs64} {D : Γ.P → ℕ} {y} (hD : ArtinGaloisNs2378 D)
    (hy : PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y) :
    PolynomialRingsNs30 Γ fun π x => ∃ t : Fin 2 → ℂ, eval t (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)) ≠ eval 0 (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)) := by
  refine hL.prop_fld_2224 fun Γ' ρ a ha => ?_
  exact hT.ne (polynomial_rings_eq_lem_1138 hT (hD.comp ρ.core_arithmetic_prop_of_prime_lem_8) (hy.pull ρ) ha) (polynomial_rings_eq_lem_1138 hT (hD.comp ρ.core_arithmetic_prop_of_prime_lem_8) (hy.pull ρ) (polynomial_rings_exists_lem_304 hT))

theorem tot_deg_le_lem_216 (hL : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) {Γ : ComplexAnalyticNs64} {D : Γ.P → ℕ} {y} (hD : ArtinGaloisNs2378 D)
    (hy : PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y) : PolynomialRingsNs30 Γ fun π x => (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)).totalDegree ≤ D π := by
  refine PolynomialRingsNs30.congr (hL.prop_fld_812 (R := fun π x w => D π < (w.1 : ℕ) + w.2 → y π x ((w.1 : ℕ), (w.2 : ℕ)) = 0)
    (polynomial_rings_eq_lem_1974 hD) fun Γ' ρ j => hL.imp
    (hL.pure fun π => D (ρ.par π) < ((j π).1 : ℕ) + (j π).2)
    (hT.eq (hy.core_arithmetic_exists_lem_24 ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ))) hT.zero)) fun π x => ?_
  rw [polynomial_rings_eq_zero_of_tot_deg_lem, Prod.forall]

theorem irred_tot_deg_le_lem (hL : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) {Γ : ComplexAnalyticNs64} {D : Γ.P → ℕ} {y} (hD : ArtinGaloisNs2378 D)
    (hy : PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y) :
    PolynomialRingsNs30 Γ fun π x => Irreducible (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)) ∧ (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)).totalDegree ≤ D π := by
  have hfac : PolynomialRingsNs30 Γ fun π x => ∃ u v : Fin (D π + 1) × Fin (D π + 1) → ℂ,
      (∃ t, eval t (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (ext (D π) u)) ≠ eval 0 (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (ext (D π) u))) ∧
      (∃ t, eval t (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (ext (D π) v)) ≠ eval 0 (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (ext (D π) v))) ∧
      ∀ t, eval t (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)) = eval t (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (ext (D π) u)) * eval t (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (ext (D π) v)) := by
    refine hL.prop_fld_2224 fun Γ' ρ u hu => ?_
    refine hL.prop_fld_2224 fun Γ'' ρ' v core_arithmetic_eq_lem_15176 => ?_
    have hD' := (hD.comp ρ.core_arithmetic_prop_of_prime_lem_8).comp ρ'.core_arithmetic_prop_of_prime_lem_8
    have hu' := polynomial_rings_eq_lem_3290 hL hT (hu.pull ρ')
    have hv' := polynomial_rings_eq_lem_3290 hL hT core_arithmetic_eq_lem_15176
    have hy' := (hy.pull ρ).pull ρ'
    refine hL.and (polynomial_rings_ne_lem_28 hL hT hD' hu') (hL.and (polynomial_rings_ne_lem_28 hL hT hD' hv') ?_)
    refine hL.prop_fld_1022 fun h_step_hyp_37258 h_step_hyp_6558 t ht => ?_
    have h_step_hyp_27502 := hD'.comp h_step_hyp_6558.core_arithmetic_prop_of_prime_lem_8
    exact hT.eq (polynomial_rings_eq_lem_1138 hT h_step_hyp_27502 (hy'.pull h_step_hyp_6558) ht)
      (hT.mul (polynomial_rings_eq_lem_1138 hT h_step_hyp_27502 (hu'.pull h_step_hyp_6558) ht) (polynomial_rings_eq_lem_1138 hT h_step_hyp_27502 (hv'.pull h_step_hyp_6558) ht))
  refine PolynomialRingsNs30.congr (hL.and (tot_deg_le_lem_216 hL hT hD hy) (hL.and (polynomial_rings_ne_lem_28 hL hT hD hy) (hL.not hfac)))
    fun π x => ?_
  constructor
  · rintro ⟨hi, hd⟩; exact ⟨hd, (polynomial_rings_eq_of_mvpoly_poly_lem_780 hd).1 hi⟩
  · rintro ⟨hd, hi⟩; exact ⟨(polynomial_rings_eq_of_mvpoly_poly_lem_780 hd).2 hi, hd⟩

end Arithmetic2.EffectiveForm.PolynomialRingsNs1282
