import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.MatrixLinear.PolynomialRingsNs884AbelianHeightsLt
import Proofs.MatrixLinear.MatrixLinearNs1076CoreArithmeticEq
import Proofs.WittSubspace.PolynomialRingsNs388Mem
set_option autoImplicit false

namespace CoreArithmeticNs1970.PolynomialRingsNs884
open Matrix NumberField MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs PolynomialRingsNs1172 Height Sum Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 MatrixLinearNs2554.PolynomialRingsNs388
export MatrixLinearNs2554.PolynomialRingsNs388 (deriv_sum_eq_of_coeff_lem poly_deriv_ne_zero_of_inf_place_finrank_lem matrixLinearDef_900 combinatorics_graph_le_of_fin_place_lem_2 mvpoly_poly_le_lem_86 coreArithmeticDef_2754 artin_galois_eq_lem_2998 poly_prop_of_coeff_lem_4 artin_galois_le_lem_2990)
open Fintype (card)
open Module (finrank)
open ArtinGaloisNs2890 (logHeightFinrankDef_2 log_height_eq_lem_22 finrank_le_lem_6)
noncomputable section
attribute [local irreducible] T
theorem discr_finrank_log_le_lem_12 (F : Type) [Field F] [NumberField F] : 0 ≤ ArtinGaloisNs2890.discrLogAbsDef_2 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
theorem matrix_linear_le_lem_14 {F : Type} [Field F] [NumberField F] {Δ : ℝ} (h : finrank ℚ F + ArtinGaloisNs2890.discrLogAbsDef_2 F ≤ Δ) : 1 ≤ Δ :=
  (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos) (discr_finrank_log_le_lem_12 F)).trans h
theorem artin_galois_exists_lem_598 : IsTotDegExistsPred4 := fun E₀ _ _ j K g Δ d l h => by
  let A := j.toRatAlgHom.fieldRange
  let k : K.F →+* ArtinGaloisStruct462 := algebraMap K.F ArtinGaloisStruct462
  have : FiniteDimensional ℚ A := (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ k.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField k.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField ↥(k.toRatAlgHom.fieldRange ⊔ A) := {}
  have m : ∀ a, k a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_left (b := A) ⟨a, rfl⟩
  have m' : ∀ a, j a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_right (b := A) ⟨a, rfl⟩
  letI : Algebra K.F ↥(k.toRatAlgHom.fieldRange ⊔ A) := (k.codRestrict _ m).toAlgebra
  obtain ⟨a, b⟩ := MatrixLinearNs1076.log_height_log_le_lem_8 (K := K.F) (j.codRestrict _ m') (top_unique ((abs_eq_lem_14 k A fun _ => rfl).ge.trans (Submodule.span_mono (by
    rintro _ ⟨⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩))))
  have G : ∀ j, Le j (T 0 g) g := fun _ => .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  have c : g * g + g ≤ T 2 g := tensorLiouvilleDef_134 2 0 (((G 0).mul (G 0)).add (G 1))
  exact ⟨⟨k.toRatAlgHom.fieldRange ⊔ A, inferInstance⟩, m', fun x hx => m ⟨x, hx⟩, (MatrixLinearNs1076.matrix_linear_prop_of_mvpoly_poly_lem_16 a b d l (discr_finrank_log_le_lem_12 K.F) h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (zero_le_one.trans (matrix_linear_le_lem_14 h)))⟩
theorem poly_deriv_ne_zero_of_inf_place_nat_deg_lem {F : Type} [Field F] [NumberField F] {g b N : ℕ} {a : F} (d : (minpoly ℚ a).natDegree ≤ g) (matrix_linear_eq_lem_4104 : 0 < b) (i : IsIntegral ℤ (N * a))
    (h : ∀ v : InfinitePlace F, v (N * a) ≤ b) : ∃ P : Polynomial ℤ, P.natDegree ≤ g ∧ (∀ k, (P.coeff k).natAbs ≤ 2 ^ (b * g + g)) ∧
      Polynomial.aeval (N * a) P = 0 ∧ Polynomial.aeval (N * a) P.derivative ≠ 0 := by
  obtain ⟨A, _, _, f, z, r, e⟩ : ∃ (A : Type) (_ : Field A) (_ : NumberField A) (f : A →+* F) (z : A), finrank ℚ A ≤ g ∧ f z = a :=
    ⟨IntermediateField.adjoin ℚ {a}, inferInstance, inferInstance, algebraMap _ F, IntermediateField.AdjoinSimple.gen ℚ a,
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a)).trans_le d, rfl⟩
  replace e : N * a = f.toIntAlgHom (N * z) := by rw [map_mul, map_natCast, ← e]; rfl
  rw [e] at i h ⊢
  letI := f.toAlgebra
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := poly_deriv_ne_zero_of_inf_place_finrank_lem (z := N * z) r matrix_linear_eq_lem_4104 ((isIntegral_algHom_iff f.toIntAlgHom f.injective).1 i) fun v => by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
    exact h w
  exact ⟨P, p1, p2, by rw [Polynomial.aeval_algHom_apply, core_arithmetic_ne_zero_lem_70, map_zero], by
    rw [Polynomial.aeval_algHom_apply]; exact (map_ne_zero_iff _ f.injective).2 matrix_linear_le_lem_512⟩
theorem absZmodZmodDef_6 : MvpolyPolyInfPlaceStruct := fun E Λ B _ _ _ _ n g mu y u H Δ N c dl d MatrixLinearNs996 IsValLePred12 hm bu H0 hy ne v j core_arithmetic_eq_lem_15176 hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 MatrixLinearNs996
  have finrank_log_ne_zero_of_inf_place_lem : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have polynomial_rings_eq_lem_7108 : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, finrank_log_ne_zero_of_inf_place_lem, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 using fun l => poly_deriv_ne_zero_of_inf_place_nat_deg_lem (d l) (mul_pos MatrixLinearNs996 MatrixLinearNs996) (hm l).1 (polynomial_rings_eq_lem_7108 l)
  obtain ⟨𝓔, hE, matrixMatrixDef_250⟩ := artin_galois_le_lem_2990 g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 h)
  obtain ⟨ρ, abelianHeightsDef_526, r1, t, r2, matrix_linear_le_lem_238⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, Bounded2 (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => mvpoly_poly_le_lem_86 (poly_prop_of_coeff_lem_4 (artin_galois_eq_lem_2998 (coreArithmeticDef_2754 (g := g) (IsValLePred12.trans Nat.lt_two_pow_self.le))
      ((matrixLinearDef_486 _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (tensorLiouvilleDef_134 4 0 ((((G 0 IsValLePred12).mul (G 0 IsValLePred12)).add ((G 0 le_rfl).add (.abelian_heights_le_lem_14 (a := 4)))).mul (.mono ((G 0 le_rfl).add (.abelian_heights_le_lem_14 (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ core_arithmetic_ne_zero_lem_70 l), _, fun l => mul_ne_zero (matrix_linear_le_lem_512 l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [deriv_sum_eq_of_coeff_lem, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at core_arithmetic_eq_lem_15176 hj
  obtain rfl : (fun b => matrixDetDef_4 (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((matrixMatrixDef_250 (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact tensorLiouvilleDef_134 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => mvpoly_poly_le_lem_86 (abelianHeightsDef_526 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨mvpoly_poly_le_lem_86 (bu _ _) (core_arithmetic_le_lem_3080 4 g), coreArithmeticDef_2754 (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [matrix_linear_le_lem_238, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, matrix_linear_le_lem_238]⟩
    (fun k => by simp [core_arithmetic_eq_lem_15176]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ => ne ⟨Q, q0, mvpoly_poly_le_lem_86 witt_subspace_eq_lem_336 (core_arithmetic_le_lem_1264 hE), by rwa [hx] at core_arithmetic_exists_lem_182⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := finrank_le_lem_6 E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := MatrixLinearNs2554.PolynomialRingsNs388.val_mem_lem (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos MatrixLinearNs996 MatrixLinearNs996) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [finrank_log_ne_zero_of_inf_place_lem, MatrixLinearNs996, n1]⟩, (), by simpa using polynomial_rings_eq_lem_7108 l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using fin_place_abs_eventually_lem p N⟩, (), by simpa using combinatorics_graph_le_of_fin_place_lem_2 p (hm l).1⟩
    rw [log_height_eq_lem_22 _ n0, logHeightFinrankDef_2.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (matrixLinearDef_900 (Nat.cast_pos.2 (mul_pos MatrixLinearNs996 MatrixLinearNs996))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .coreArithmeticDef_56 (core_arithmetic_le_lem_5026 18 h)
    tensorLiouvilleDef_134 5 18 (((a 3 IsValLePred12).mul (a 3 IsValLePred12)).add (((Le.coreArithmeticDef_56 hE).mul (Le.coreArithmeticDef_56 hE).core_arithmetic_eq_lem_178).mul .abelian_heights_le_lem_14))
  have D1 := matrix_linear_le_lem_14 dl
  have h3 : ((N * N : ℕ) : ℝ) + (𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 : ℕ) * Δ ≤ (T 30 g : ℕ) * Δ :=
    (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) D1) le_rfl).trans ((add_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_add _ _).ge.trans (Nat.cast_le.2 h2)) (zero_le_one.trans D1)))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((PolynomialRingsNs1172.B.CoreArithmeticNs2084.monoAbsDef _).trans (mul_le_mul_of_nonneg_left
    dl (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl h3)) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((core_arithmetic_le_lem_5026 4 cs).trans (Nat.le_succ _)))
end
end CoreArithmeticNs1970.PolynomialRingsNs884
