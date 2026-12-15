import Proofs.PolynomialRings.BMvpolyPolyEqPart2
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PolynomialRingsNs1172.B
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 Z
open Arithmetic2.V (CoreArithmeticNs62)
open Fintype (card)
namespace Z
theorem polynomial_rings_eq_lem_822 {τ A : Type} [CommRing A] (t : τ → A) (i : τ) : AlgOfSize 2 t (t i) :=
  ⟨X none - X (some i), sub_ne_zero.2 (X_injective.ne (by simp)), polynomial_rings_eq_lem_468 (mvpoly_poly_eq_lem_126 _) (mvpoly_poly_eq_lem_126 _), by simp⟩
theorem polynomial_rings_prop_lem_392 {τ A B : Type} [Finite τ] [CommRing A] [CommRing B] (f : A →+* B) {g} {t : τ → A} {a} (h : AlgOfSize g t a) :
    AlgOfSize g (f ∘ t) (f a) := let ⟨H, a, b, c⟩ := h; ⟨H, a, b, by rw [← polynomial_rings_eq_lem_2456, ← mvpoly_poly_supp_le_lem_98, c, map_zero]⟩
variable {F K ι π : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Fintype ι] [Fintype π] {S : Finset ι} {g G : ℕ}
theorem lift (x₀ : ι ⊕ π → F) (ρ : ι → MvPolynomial (Option S) ℤ)
    (r : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (pderiv none (ρ i)) ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι ⊕ π → K) (z : CoreArithmeticNs62 K F), MatrixLinearNs82 z ∧ (∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) ∧
      (∀ i ∉ S, aeval (fun o : Option S => o.elim (x (.inl i)) fun t : S => x (.inl t)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id) := by
  classical
  have artin_galois_le_lem_2234 : ∀ (p : Empty → F) (f : Option S → ι ⊕ π) P, subst p (rename (.inr ∘ f) P) = aeval (fun o => X (f o)) P :=
    fun p f P => aeval_rename _ _ _
  obtain ⟨K, _, inst, x, z, lc, -, v, s, i, -⟩ := core_arithmetic_eq_lem_24738 ℚ F Empty (ι ⊕ π) ⟨⊤, (Rat.castHom F).comp (Subring.subtype _)⟩ Empty.elim
    (S.disjSum Finset.univ) (Sum.elim (fun i => rename (.inr ∘ fun o : Option S => .inl (o.elim i Subtype.val)) (ρ i)) 0) x₀
    (fun k => k.elim) Subfield.closure_univ (by
      refine ⟨?_, fun v p q => funext fun i => if m : i ∈ S.disjSum Finset.univ then p i m else ?_⟩
      · rintro (i | i) m
        · simp only [Sum.elim_inl, artin_galois_le_lem_2234, mvpoly_poly_eq_lem_1206]
          exact (congrArg (aeval · (ρ i)) (polynomial_rings_eq_lem_2456 (x₀ ∘ .inl) i Subtype.val)).trans (r i)
        · simp at m
      · rcases i with i | i
        · have := q _ m
          simp only [Sum.elim_inl, artin_galois_le_lem_2234] at this
          exact schemes_curves_prop_of_mvpoly_poly_lem S x₀ v i _ (d i) p this
        · simp at m)
  have := algebraRat.charZero K
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  refine ⟨K, _, this, x, z, lc, v, fun i m => ?_, i.comp (fun t : S ⊕ π => ⟨Sum.map Subtype.val id t, by rcases t with t | t <;> simp⟩)
    fun _ _ h => Subtype.val_injective.sumMap Function.injective_id (congrArg Subtype.val h)⟩
  have := s (.inl i) (by simpa using m)
  simp only [Sum.elim_inl, aeval_rename] at this
  exact (congrArg (aeval · (ρ i)) (polynomial_rings_eq_lem_2456 (x ∘ .inl) i Subtype.val)).symm.trans this
theorem polynomial_rings_mem_lem_620 {x : ι → K} {x₀ : ι → F} {z : CoreArithmeticNs62 K F} (lc : MatrixLinearNs82 z) (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) {ε : π → ι}
    (CoreArithmeticNs1898 : ConvexMeasureNs1988 G (x ∘ ε) x) (e : ¬ Exceptional (T 8 G) (x₀ ∘ ε)) {a} (h : QuotOfSize G x a) : a ∈ z.A := by
  obtain ⟨p, q, -, sumProdDef_16, n, o⟩ := h
  let x' : ι → z.A := fun i => ⟨x i, (v i).1⟩
  have polynomial_rings_le_lem_1280 : ∀ P : MvPolynomial ι ℤ, ((aeval x' P : z.A) : K) = aeval x P := fun P => mvpoly_poly_supp_le_lem_98 z.A.subtype x' P
  have polynomial_rings_eq_lem_1228 : ∀ a : z.A, z.val a = z.φ a := fun a => dif_pos a.2
  obtain ⟨μ, m0, coreArithmeticDef_2492, polynomial_rings_mem_lem_312⟩ := mvpoly_poly_exists_of_ideal_prime_lem K _ _ G _ x (aeval x q) CoreArithmeticNs1898 ⟨q, 1, sumProdDef_16, mvpoly_poly_eq_lem_1986, by simp, by simp⟩
  rw [← inv_mul_cancel_left₀ n a, o, ← polynomial_rings_le_lem_1280 p]
  rw [← polynomial_rings_le_lem_1280 q] at n polynomial_rings_mem_lem_312 ⊢
  refine mul_mem (lc _ (aeval x' q).2 fun h => e ?_) (aeval x' p).2
  obtain ⟨j, ideal_zmod_eventually_lem, sum_eq_lem_1946⟩ := coeff_exists_of_mvpoly_poly_lem_32 z.φ (t := x' ∘ ε) m0 n polynomial_rings_mem_lem_312 ((polynomial_rings_eq_lem_1228 _).symm.trans h)
  exact ⟨_, ideal_zmod_eventually_lem, inj_coeff_le_of_mvpoly_poly_lem coreArithmeticDef_2492 j, by rwa [show x₀ ∘ ε = z.φ ∘ x' ∘ ε from funext fun t => (v _).2.symm.trans (polynomial_rings_eq_lem_1228 (x' _))]⟩
theorem push {L : Type} [Field L] (φ : K →+* L) (z : CoreArithmeticNs62 K F) : ∃ z' : CoreArithmeticNs62 L F, ∀ a ∈ z.A, φ a ∈ z'.A ∧ z'.val (φ a) = z.val a := by
  refine ⟨⟨z.A.map φ, z.φ.comp (z.A.equivMapOfInjective φ φ.injective).symm.toRingHom⟩, fun a m => ⟨⟨a, m, rfl⟩, ?_⟩⟩
  unfold CoreArithmeticNs62.val
  rw [dif_pos ⟨a, m, rfl⟩, dif_pos m]
  exact congrArg z.φ ((z.A.equivMapOfInjective φ φ.injective).symm_apply_apply ⟨a, m⟩)
theorem lin_indep_exists_lem {x : ι ⊕ π → K} (i : AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id)) (c : 2 * (card ι + card π) ≤ g) (l : 2 ≤ g)
    (A : ∀ i, AlgOfSize g (fun t : S => x (.inl t)) (x (.inl i))) : ConvexMeasureNs1988 g (x ∘ Sum.map (Subtype.val : S → ι) id) x := by
  have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
  refine ⟨i, by rw [Fintype.card_sum, Fintype.card_sum]; omega, ?_⟩
  rintro (i | p)
  · obtain ⟨H, a, b, c⟩ := A i
    exact IsSumPrimeExistsPred2 (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
      ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ le_rfl
  · exact polynomial_rings_le_lem_1924 (polynomial_rings_eq_lem_822 (x ∘ Sum.map (Subtype.val : S → ι) id) (.inr p)) l
end Z
theorem polynomial_rings_eq_lem_3536 (convex_measure_eq_lem_564 : MvpolyPolyDerivStruct24) : ArtinGaloisStruct8 := by
  intro F ι π _ _ _ _ c S y k G hk hG a e
  classical
  have matrix_exists_lem_38 := core_arithmetic_le_lem_3080 2 k
  have matrixLinearDef_164 : 65536 ≤ T 2 k := core_arithmetic_le_lem_6122 2 k
  choose ρ b r d using fun i => convex_measure_eq_lem_564 F S _ (c i) k (fun h => e (IsSumPrimeExistsPred2 Sum.inl_injective h (core_arithmetic_le_lem_5026 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ := lift (Sum.elim c y) ρ r d
  have E : ∀ {A : Type} (x : ι ⊕ π → A), Sum.elim (fun t : S => (x ∘ .inl) t) (x ∘ .inr) = x ∘ Sum.map (Subtype.val : S → ι) id :=
    fun x => funext (by rintro (_ | _) <;> rfl)
  have h2 : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have A : ∀ i, AlgOfSize (T 2 k) (fun t : S => x (.inl t)) (x (.inl i)) := fun i => if m : i ∈ S then
    polynomial_rings_le_lem_1924 (polynomial_rings_eq_lem_822 (fun t : S => x (.inl t)) ⟨i, m⟩) (by omega) else ⟨ρ i, fun o => d i (by simp [o]),
      mvpoly_poly_eq_lem_672 (b i) (tensorLiouvilleDef_134 1 1 (Le.mul (j := 0) (.coreArithmeticDef_56 h2) (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 1 k)))), s i m⟩
  obtain ⟨L, _, _, _, φ, -⟩ := tac_step_34 K
  obtain ⟨z', hz⟩ := push φ z
  have coeffDef_70 := fun i => (hz _ (v i).1).2.trans (v i).2
  refine ⟨⟨L, (φ ∘ x) ∘ .inl, (φ ∘ x) ∘ .inr, z', ?_, fun i => polynomial_rings_prop_lem_392 φ (A i),
    ⟨fun i => coeffDef_70 (.inl i), fun p => coeffDef_70 (.inr p)⟩, ?_⟩⟩ <;> rw [Sum.elim_comp_inl_inr]
  · rw [E]
    exact lin_indep_exists_lem (mvpoly_poly_abs_eq_lem_42 φ i) (by omega) (by omega) fun i => polynomial_rings_prop_lem_392 φ (A i)
  · rintro a ⟨p, q, bp, sumProdDef_16, n, o⟩
    rw [← mvpoly_poly_supp_le_lem_98, ← mvpoly_poly_supp_le_lem_98] at o
    rw [← mvpoly_poly_supp_le_lem_98] at n
    rw [← inv_mul_cancel_left₀ n a, o, ← map_inv₀, ← map_mul]
    rw [map_ne_zero] at n
    exact (hz _ (polynomial_rings_mem_lem_620 lc v (lin_indep_exists_lem i (by omega) (by omega) fun i => polynomial_rings_le_lem_1924 (A i) hG)
      (fun h => e (polynomial_rings_le_lem_1924 ((E (Sum.elim c y)).symm ▸ h :) (core_arithmetic_le_lem_3260 (by omega) le_rfl))) ⟨p, q, bp, sumProdDef_16, n, mul_inv_cancel_left₀ n _⟩)).1

end PolynomialRingsNs1172.B
