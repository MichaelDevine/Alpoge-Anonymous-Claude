import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
import Proofs.ArtinGalois.ArtinGaloisNs2840Matrix798
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial hiding funext
open IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polynomial_rings_le_lem_484 polynomial_rings_le_lem_1426)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (Lift PolynomialRingsNs1702 WittSubspacePointsNs4 opt tac_step_34)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

theorem polynomial_rings_exists_of_mvpoly_poly_lem_114 (hx : AlgebraicIndependent κ x) (a b : τ → MatrixLinearNs2040 κ 2) (m : τ → ℕ)
    (h : ∀ i, (a i).IsHomogeneous (m i) ∧ (b i).IsHomogeneous (m i) ∧ b i ≠ 0) (P : MvPolynomial τ κ) :
    ∃ (N D : MatrixLinearNs2040 κ 2) (n : ℕ), N.IsHomogeneous n ∧ D.IsHomogeneous n ∧ D ≠ 0 ∧
      aeval (fun i => aeval x (a i) / aeval x (b i)) P * aeval x D = aeval x N ∧
      ∀ y, eval y D ≠ 0 → eval (fun i => eval y (a i) / eval y (b i)) P * eval y D = eval y N := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, one_ne_zero, by simp, by simp⟩
  | add P Q p q =>
    obtain ⟨N, D, n, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := p
    obtain ⟨N', D', n', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := q
    refine ⟨N * D' + D * N', D * D', n + n', (a1.mul polynomial_rings_eq_lem_4406).add (a2.mul mvpoly_poly_eq_lem_1986), a2.mul polynomial_rings_eq_lem_4406, mul_ne_zero a3 polynomial_rings_eq_lem_3516, ?_, fun y z => ?_⟩
    · simp only [map_add, map_mul, ← polynomial_rings_le_lem_1128, ← polynomial_rings_exists_lem_690]; ring
    · rw [map_mul] at z
      simp only [map_add, map_mul, ← polynomial_rings_le_lem_1056 y (left_ne_zero_of_mul z), ← core_arithmetic_le_lem_4402 y (right_ne_zero_of_mul z)]; ring
  | mul_X P i p =>
    obtain ⟨N, D, n, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := p
    refine ⟨N * a i, D * b i, n + m i, a1.mul (h i).1, a2.mul (h i).2.1, mul_ne_zero a3 (h i).2.2, ?_, fun y z => ?_⟩
    · rw [map_mul, map_mul, map_mul, aeval_X, mul_mul_mul_comm, polynomial_rings_le_lem_1128, div_mul_cancel₀ _ ((map_ne_zero_iff _ hx).2 (h i).2.2)]
    · rw [map_mul] at z
      rw [map_mul, map_mul, map_mul, eval_X, mul_mul_mul_comm, polynomial_rings_le_lem_1056 y (left_ne_zero_of_mul z),
        div_mul_cancel₀ _ (right_ne_zero_of_mul z)]
theorem polynomial_rings_le_of_prime_prod_lem (hx : AlgebraicIndependent κ x) (a b E : Fin 3 → MatrixLinearNs2040 κ 2) (h0 : ∀ i, a i ≠ 0 ∧ Prime (E i) ∧ E i ∣ a i)
    (h : ∀ i j, (E i ∣ a j → i = j) ∧ ¬ E i ∣ b j) (n : Fin 3 → ℤ) (c : κ)
    (e : ∏ i, (aeval x (a i) / aeval x (b i)) ^ n i = algebraMap κ Ω c) (i) : n i ≤ 0 := not_lt.1 fun p => by
  have a0 : ∀ i, aeval x (a i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 (h0 i).1
  have matrix_linear_eq_lem_4104 : ∀ i, aeval x (b i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 fun z => (h i i).2 (z ▸ dvd_zero _)
  have c0 : c ≠ 0 := (map_ne_zero (algebraMap κ Ω)).1
    (e ▸ Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (div_ne_zero (a0 j) (matrix_linear_eq_lem_4104 j)))
  have : ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat = C c * ∏ j, a j ^ (-n j).toNat * b j ^ (n j).toNat := hx (by
    rw [map_mul, aeval_C, ← e, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := a0 j
    have := matrix_linear_eq_lem_4104 j
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (n j), zpow_sub₀ (div_ne_zero (a0 j) (matrix_linear_eq_lem_4104 j)), Int.toNat_sub_toNat_neg]
    simp only [map_mul, map_pow, zpow_natCast, div_pow]
    field_simp)
  have d1 : E i ∣ ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat :=
    ((dvd_pow (h0 i).2.2 (by omega : (n i).toNat ≠ 0)).mul_right _).trans
      (Finset.dvd_prod_of_mem (fun j => a j ^ (n j).toNat * b j ^ (-n j).toNat) (Finset.mem_univ i))
  rw [this] at d1
  obtain ⟨j, -, hj⟩ := ((h0 i).2.1.dvd_finsetProd_iff _).1 ((c0.isUnit.map C).dvd_mul_left.1 d1)
  have hj := ((h0 i).2.1.dvd_or_dvd hj).resolve_right fun z => (h i j).2 ((h0 i).2.1.dvd_of_dvd_pow z)
  obtain rfl := (h i j).1 ((h0 i).2.1.dvd_of_dvd_pow hj)
  rw [show (-n i).toNat = 0 by omega, pow_zero] at hj
  exact (h0 i).2.1.not_dvd_one hj
theorem prime_dvd_lem_12 {p : MatrixLinearNs2040 κ 2 → Prop} (h : ∀ G, G ≠ 0 → ∃ E, Prime E ∧ p E ∧ ¬ E ∣ G) :
    ∃ E : ℕ → MatrixLinearNs2040 κ 2, (∀ i, Prime (E i) ∧ p (E i)) ∧ ∀ i j, E i ∣ E j → i = j := by
  choose! IsCombinatoricsGraphLePred60 hn using h
  let G : ℕ → MatrixLinearNs2040 κ 2 := fun n => (fun g => g * IsCombinatoricsGraphLePred60 g)^[n] 1
  have s : ∀ n, G (n + 1) = G n * IsCombinatoricsGraphLePred60 (G n) := fun n => Function.iterate_succ_apply' _ n _
  have matrixLinearDef_936 : ∀ n, G n ≠ 0 := fun n => by
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => rw [s]; exact mul_ne_zero ih (hn _ ih).1.ne_zero
  have d : ∀ i j, i < j → ¬ IsCombinatoricsGraphLePred60 (G j) ∣ IsCombinatoricsGraphLePred60 (G i) := fun i j mvpolyPolyAbsDef_78 z => (hn _ (matrixLinearDef_936 j)).2.2 (z.trans (by
    clear z
    induction j, mvpolyPolyAbsDef_78 using Nat.le_induction with
    | base => rw [s]; exact dvd_mul_left _ _
    | succ j _ ih => rw [s]; exact ih.mul_right _))
  exact ⟨fun n => IsCombinatoricsGraphLePred60 (G n), fun i => ⟨(hn _ (matrixLinearDef_936 i)).1, (hn _ (matrixLinearDef_936 i)).2.1⟩, fun i j z => le_antisymm (not_lt.1 fun c => d _ _ c z)
    (not_lt.1 fun c => d _ _ c ((hn _ (matrixLinearDef_936 i)).1.associated_of_dvd (hn _ (matrixLinearDef_936 j)).1 z).symm.dvd)⟩
theorem polynomial_rings_prop_lem_1764 (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (x : Fin 3 → Ω),
    AlgebraicIndependent κ x ∧ ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := by
  haveI : Algebra.IsAlgebraic (MatrixLinearNs2040 κ 2) (MatrixLinearNs718 κ) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have := ((IsTranscendenceBasis.mvPolynomial (Fin 3) κ).algebraMap_comp (A := MatrixLinearNs718 κ)).algebraMap_comp
    (A := AlgebraicClosure (MatrixLinearNs718 κ))
  exact ⟨AlgebraicClosure (MatrixLinearNs718 κ), inferInstance, inferInstance, inferInstance, _, this.1, this.isAlgebraic_field.1⟩
theorem polynomial_rings_eq_lem_5008 [IsAlgClosed κ] (core_arithmetic_eq_of_prime_lem_4 : PrimeBijStruct) {f : ArtinGaloisNs82 κ 2} {A : MatrixLinearNs2040 κ 2} (p : MatrixLinearNs1334 f A) : MatrixLinearNs1334 f (f.pull A) :=
  ⟨(f.tot_deg_ne_zero_lem_4 p.1).1, fun E e1 e2 => by
    obtain ⟨E', c1, -, c2⟩ := (core_arithmetic_eq_of_prime_lem_4.1 κ 2 f).1 E e1
    obtain ⟨q, m, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := p.2 E' c1 ((c2 A).1 e2)
    refine ⟨q, 0 + 1 + m, witt_subspace_eq_lem_336, ?_⟩
    rw [ArtinGaloisNs82.abs_eq_lem_24, ArtinGaloisNs82.matrix_linear_eq_lem_8762, ArtinGaloisNs82.matrix_linear_eq_lem_7078, ArtinGaloisNs82.matrix_linear_eq_lem_8762, ArtinGaloisNs82.matrix_linear_eq_lem_4376, ArtinGaloisNs82.deriv_sum_eq_lem_24]
    exact (c2 _).2 core_arithmetic_exists_lem_182⟩
theorem polynomial_rings_not_of_card_lem {T : Type} [Fintype T] (W : IntermediateField κ Ω) (h : Algebra.trdeg κ W ≤ 2) (y : T → Ω)
    (a : Fintype.card T = 3) (b : ∀ t, y t ∈ W) : ¬ AlgebraicIndependent κ y := fun z => by
  have := (polynomial_rings_le_lem_484 W y z fun t => isAlgebraic_algebraMap (⟨_, b t⟩ : W)).trans h
  rw [Cardinal.mk_fintype, a] at this
  norm_cast at this
theorem polynomial_rings_le_lem_1826 (x0 : x 0 ≠ 0) : ∃ W : IntermediateField κ Ω, W ≤ adjoin κ (linear_recurrence_le_lem x) ∧ Algebra.trdeg κ W ≤ 2 ∧
    ∀ (a b : MatrixLinearNs2040 κ 2) n, a.IsHomogeneous n → b.IsHomogeneous n → aeval x a / aeval x b ∈ W := by
  obtain ⟨W, hW⟩ : ∃ W, W = adjoin κ (Set.range fun i : Fin 2 => x i.succ / x 0) := ⟨_, rfl⟩
  have abelianHeightsDef_260 : ∀ i, ((x 0)⁻¹ • x) i ∈ W := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show (x 0)⁻¹ * x 0 ∈ W
      rw [inv_mul_cancel₀ x0]
      exact W.one_mem
    · rw [hW]
      exact subset_adjoin _ _ ⟨i, div_eq_inv_mul _ _⟩
  have complexAnalyticDef_38 : ∀ a : MatrixLinearNs2040 κ 2, aeval ((x 0)⁻¹ • x) a ∈ W := fun a =>
    ArtinGaloisNs3042.polynomial_rings_mem_of_mvpoly_poly_lem_56 W.toSubfield.toSubring abelianHeightsDef_260 fun _ => W.algebraMap_mem _
  refine ⟨W, ?_, ?_, fun a b n p q => ?_⟩
  · rw [hW]
    exact adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, rfl⟩)
  · rw [hW]
    exact (polynomial_rings_le_lem_1426 _).trans (Cardinal.mk_range_le.trans_eq (by simp))
  · rw [← mul_div_mul_left _ _ (pow_ne_zero n (inv_ne_zero x0)), ← PolynomialRingsNs.matrix_linear_eq_lem_5798 p, ← PolynomialRingsNs.matrix_linear_eq_lem_5798 q]
    exact div_mem (complexAnalyticDef_38 a) (complexAnalyticDef_38 b)

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
