import Proofs.PolynomialRings.LinearRecurrenceNs164CombinatoricsGraphNs978

set_option autoImplicit false
noncomputable section
namespace PureShimura.LinearRecurrenceNs164
open MvPolynomial Set MatrixLinearNs2372.CoreArithmeticNs3602
open MatrixLinearNs2372.F hiding Closed2 Subvariety dim defect Optimal chains_2
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94)

def AbsStruct48 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ, ArtinGaloisNs80 X θ 𝒯 → Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ →
  AbelianHeightsNs6 X θ sp CoreArithmeticNs2664 → ∀ V, MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) V → (∃ c k : ℕ, ∀ S, CombinatoricsGraphNs978 PolynomialRingsNs272 V S → ∀ d, ∀ x ∈ S, PolynomialRingsDegreesNs ⊥ d (θ x) → ∃ N ≤ c * d ^ k, CoreArithmeticNs2664 S N) →
    {S | CombinatoricsGraphNs978 PolynomialRingsNs272 V S}.Finite
theorem artin_galois_exists_lem_488 : Countable AlgebraicNumbers ∧ IsAlgClosed AlgebraicNumbers := ⟨((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)⟩

section
variable {A κ : Type} [Fintype κ] {X V W S : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {PolynomialRingsNs272 : Set A → Prop} {sp : A → Set A}
  {CoreArithmeticNs2664 : Set A → ℕ → Prop} {ζ : ℂ} {σ : ℂ ≃+* ℂ} {p q : A} (p2 : BinaryPolynomial) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (m : ArtinGaloisNs80 X θ 𝒯) (s : Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ)
include p2 core_arithmetic_ne_zero_lem_70 m s
theorem gen {K : Subfield ℂ} (k : Countable K ∧ IsAlgClosed K) (h : PolynomialRingsNs272 S) : ∃ p ∈ S, core_arithmetic_eq_lem_236 X θ K p = S ∧ sp p = S := by
  obtain ⟨p, u, l⟩ := (p2 _ _ X θ 𝒯 m).1 S K (s.sub S h).1 (countable_coe_iff.1 k.1)
  have x := (linear_recurrence_iff_lem_94.1 (s.sub S h).1.1).1 u
  have b := ((core_arithmetic_ne_zero_lem_70 _ _ X θ 𝒯 _ _ _ _ m s).2.1 K k.2 p x).1
  have d : sp p ⊆ S := (s.least p x).2 ⟨h, u⟩
  exact ⟨p, u, (b.trans d).antisymm l, d.antisymm (l.trans b)⟩
theorem artin_galois_eq_lem_7226 (s2 : IsMvpolyPolyCoeffExistsPred8) (linear_recurrence_eq_lem_500 : CoreArithmeticNs234) (t : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ X, PolynomialRingsDegreesNs (Subfield.closure (t : Set ℂ)) d (θ p) →
    ∃ x ∈ sp p, PolynomialRingsDegreesNs ⊥ (e * d) (θ x) := by
  refine (s2 t).imp fun e he d p x g => ?_
  obtain ⟨c₀, c : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨T, t1, t2⟩ := m.polynomial_rings_prop_of_mvpoly_poly_lem_412 p x
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := he κ _ c₀ d (map AlgebraicNumbers.subtype (∏ i ∈ T, MvPolynomial.X i)) (div_self c) (polynomial_rings_eq_lem_3490 g (mvpoly_poly_iff_lem_160 c))
    (fun μ => by rw [coeff_map]; exact Subtype.prop _) (by
      simpa [linear_recurrence_le_lem, Finset.prod_eq_zero_iff, c] using t2)
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, rfl⟩ := (((linear_recurrence_eq_lem_500 _ _ X θ 𝒯 m).2 c₀).2 _ (le_trans (vanishingIdeal_anti_mono (image_mono fun τ h => ⟨h.1.1, h.2⟩))
    (((p2 _ _ X θ 𝒯 m).2 (s.sub X s.top).2 AlgebraicNumbers artin_galois_exists_lem_488.2 p x).2 c₀ c).1.le)).1 y core_arithmetic_le_lem_1694 ⟨T, t1, by simpa using y2⟩
  refine ⟨z, ((core_arithmetic_ne_zero_lem_70 _ _ X θ 𝒯 _ _ _ _ m s).2.1 AlgebraicNumbers artin_galois_exists_lem_488.2 p x).1 ⟨matrix_linear_mem_lem_1776.1, ?_⟩, polynomial_rings_eq_lem_3490 h_val_hyp_172 (matrix_linear_eq_lem_3008 (mvpoly_poly_iff_lem_160 matrix_linear_ne_zero_lem_38))⟩
  rintro _ ⟨k, P, a, b, rfl⟩ w
  exact matrix_linear_mem_lem_1776.2 P (Ideal.subset_span ⟨b, (polynomial_rings_iff_of_mvpoly_poly_lem_18 (mvpoly_poly_iff_lem_160 c) a).2 w⟩) k a
variable (n1 : WittSubspaceWeightNs10) (tr : ArtinGaloisNs3102) (tensorKronecker : ArtinGaloisStruct496)
include n1 tr tensorKronecker
theorem schemes_curves_eq_lem_1926 (z : σ ζ = ζ) (h : PolynomialRingsNs272 S) : PolynomialRingsNs272 (IsAbsExistsPred156 (ArtinGaloisNs4 X θ σ) S) ∧ MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) (IsAbsExistsPred156 (ArtinGaloisNs4 X θ σ) S) = MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) S := by
  obtain ⟨p, u, e1, e2⟩ := gen p2 core_arithmetic_ne_zero_lem_70 m s artin_galois_exists_lem_488 h
  obtain ⟨q, c, d⟩ := s.galois_mem_lem_4 σ z p ((linear_recurrence_iff_lem_94.1 (s.sub S h).1.1).1 u)
  obtain ⟨-, -, -, t1, t2⟩ := (tr _ _ _ _ ((core_arithmetic_ne_zero_lem_70 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ z).1).2 S (s.sub S h).1.1
  have matrix_linear_le_lem_2088 : MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) (IsAbsExistsPred156 (ArtinGaloisNs4 X θ σ) S) = MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) S := congrArg sSup t2
  have w := (s.least q c.2.1).1.1
  refine ⟨(prime_spectrum_fin_place_log_height_ne_zero_lem n1 (tensorKronecker _ _ X θ 𝒯 m).1 (t1 (s.sub S h).1) (s.sub _ w).1 ?_ (by rw [d, e2, matrix_linear_le_lem_2088])).symm ▸ w, matrix_linear_le_lem_2088⟩
  rintro y ⟨x, a, b⟩
  exact ((core_arithmetic_ne_zero_lem_70 _ _ X θ 𝒯 _ _ _ _ m s).2.1 AlgebraicNumbers artin_galois_exists_lem_488.2 q c.2.1).1 (coeff_mem_lem_164 c b (e1.ge a))
theorem schemes_curves_prop_lem_910 {K : Set ℂ} (v : MatrixLinearNs2372.F.Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ K) V) (z : ζ ∈ K) (k : ∀ y ∈ K, σ y = y) (c : ArtinGaloisNs4 X θ σ p q)
    (h : CombinatoricsGraphNs978 PolynomialRingsNs272 V (sp p)) : CombinatoricsGraphNs978 PolynomialRingsNs272 V (sp q) := by
  have artin_galois_le_lem_2234 : ∀ {σ : ℂ ≃+* ℂ}, (∀ y ∈ K, σ y = y) → ∀ T ⊆ V, IsAbsExistsPred156 (ArtinGaloisNs4 X θ σ) T ⊆ V := fun {σ} k T l y ⟨x, a, b⟩ =>
    (((((core_arithmetic_ne_zero_lem_70 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 x y b).2 K k).2 V v).1.1 (l a)
  have k' : ∀ y ∈ K, σ.symm y = y := fun y a => σ.symm_apply_eq.2 (k y a).symm
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := schemes_curves_eq_lem_1926 p2 core_arithmetic_ne_zero_lem_70 m s n1 tr tensorKronecker (k ζ z) h.1.1
  rw [prime_spectrum_fin_place_log_height_ne_zero_lem n1 (tensorKronecker _ _ X θ 𝒯 m).1 (s.sub _ (s.least q c.2.1).1.1).1 (s.sub _ core_arithmetic_le_lem_4728).1
    ((s.least q c.2.1).2 ⟨core_arithmetic_le_lem_4728, p, (s.least p c.1).1.2, c⟩)
    (core_arithmetic_le_lem_2850.trans (((core_arithmetic_ne_zero_lem_70 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 p q c).1.symm).le]
  refine ⟨⟨core_arithmetic_le_lem_4728, artin_galois_le_lem_2234 k _ h.1.2⟩, fun T t l y a => ?_⟩
  obtain ⟨x, b, -⟩ := s.galois_mem_lem_4 _ (k' ζ z) y ((linear_recurrence_iff_lem_94.1 v).1 (t.2 a))
  refine ⟨x, h.2 ⟨(schemes_curves_eq_lem_1926 p2 core_arithmetic_ne_zero_lem_70 m s n1 tr tensorKronecker (k' ζ z) t.1).1, artin_galois_le_lem_2234 k' _ t.2⟩ (fun x' u => ?_) ⟨y, a, b⟩, artin_galois_eq_lem_7434 b⟩
  obtain ⟨y', b', -⟩ := s.galois_mem_lem_4 σ (k ζ z) x' ((linear_recurrence_iff_lem_94.1 v).1 (h.1.2 u))
  exact ⟨y', l ⟨x', u, b'⟩, artin_galois_eq_lem_7434 b'⟩
theorem core_arithmetic_iff_lem_736 (a2 : IsAbsExistsPred170) (o : AbelianHeightsNs6 X θ sp CoreArithmeticNs2664) {E : Subfield ℂ} (ce : Countable E) (z : ζ ∈ E) (v : MatrixLinearNs2372.F.Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ E) V)
    (w : MatrixLinearNs2372.F.Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ E) W) {c k : ℕ} (h : ∀ d, ∀ p ∈ X, CombinatoricsGraphNs978 PolynomialRingsNs272 V (sp p) → PolynomialRingsDegreesNs E d (θ p) → ∃ N ≤ c * d ^ k, CoreArithmeticNs2664 (sp p) N) :
    {S | ∃ p ∈ W, (∀ c₀ c, IsAlgebraic E (linear_recurrence_le_lem θ c₀ p c)) ∧ ¬ CoreArithmeticNs78 X θ sp W p ∧ CombinatoricsGraphNs978 PolynomialRingsNs272 V (sp p) ∧ S = sp p}.Finite := by
  classical
  obtain ⟨C, hC⟩ := o W (polynomial_rings_subset_lem_18 (polynomial_rings_le_lem_676 θ (subset_univ _)) w) ((k + 1 + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  obtain ⟨D, hD⟩ := core_arithmetic_lt_lem_330 C c k
  refine ((finite_le_nat (c * D ^ k)).biUnion fun N _ => s.fin N).subset ?_
  rintro _ ⟨p, u, al, IsAbsExistsPred342, IsMatrixLinearLePred76, rfl⟩
  have x := (linear_recurrence_iff_lem_94.1 w).1 u
  obtain ⟨d, σ, e, d1, d2, d3⟩ := (a2 E ce).2.2 κ (θ p) (m.ne p x) al
  choose q hq dq using fun i => s.galois_mem_lem_4 (σ i) (e i ζ z) p x
  have t := fun i => ((((core_arithmetic_ne_zero_lem_70 _ _ X θ 𝒯 _ _ _ _ m s).2.2 _ (e i ζ z)).2 p _ (hq i)).2 E (e i)).2 W w
  have inj : ∀ i j, ConvexMeasureNs1122 (θ (q i)) (θ (q j)) → i = j := fun i j a =>
    d3 i j (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_12252 (hq i).2.2 a) (matrix_linear_eq_lem_3008 (hq j).2.2))
  have : d ≤ D := hD d (not_lt.1 fun l => by
    obtain ⟨_, a, b⟩ := hC _ (c * d ^ k + 1) (Finset.univ.image q) (Nat.le_add_left 1 _) (Finset.forall_mem_image.2 fun i _ =>
      ⟨(t i).1.1 u, dq i, (h d _ (hq i).2.1 (schemes_curves_prop_lem_910 p2 core_arithmetic_ne_zero_lem_70 m s n1 tr tensorKronecker v z (e i) (hq i) IsMatrixLinearLePred76) (polynomial_rings_eq_lem_3490 (d1 i) (hq i).2.2)).imp
        fun N a => ⟨a.1.trans (Nat.le_succ _), a.2⟩⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun j _ a => congrArg q (inj i j a)) (by
        rwa [Finset.card_image_of_injective _ fun i j a => inj i j ⟨1, one_ne_zero, by rw [a, one_smul]⟩, Finset.card_univ,
          Fintype.card_fin])
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    exact IsAbsExistsPred342 ((t i).2 b))
  obtain ⟨N, a, b⟩ := h D p x IsMatrixLinearLePred76 (d2.imp fun L a => ⟨a.1, a.2.1.trans this, a.2.2⟩)
  exact mem_biUnion a ⟨IsMatrixLinearLePred76.1.1, b⟩
end

theorem schemes_curves_prop_lem_188 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (a2 : IsAbsExistsPred170) (s2 : IsMvpolyPolyCoeffExistsPred8) (n1 : WittSubspaceWeightNs10) (tr : ArtinGaloisNs3102) (linear_recurrence_eq_lem_500 : CoreArithmeticNs234) (tensorKronecker : ArtinGaloisStruct496) (linear_recurrence_eq_lem_320 : PolynomialRingsNs1298) (p2 : BinaryPolynomial) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (matrix_linear_eq_lem_10522 : ArtinGaloisNs2836) :
    AbsStruct48 := by
  intro A κ _ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ m s o V v ⟨c, k, h⟩
  classical
  have n := (tensorKronecker A κ X θ 𝒯 m).1
  have MatrixLinearNs1854 := core_arithmetic_ne_zero_lem_70 _ _ X θ 𝒯 _ _ _ _ m s
  obtain ⟨r, hr⟩ := ((linear_recurrence_eq_lem_320 A κ X θ).1 V v).1
  let E₀ : Subfield ℂ := Subfield.closure ((insert ζ r : Finset ℂ) : Set ℂ)
  have : Countable E₀ := card_eq_lem_462 _
  let K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield
  have IsCoreArithmeticLePred110 : Countable K ∧ IsAlgClosed K := ⟨core_arithmetic_prop_lem_3812 E₀, core_arithmetic_prop_lem_2574 E₀⟩
  have mvpolyPolyDef_862 : (E₀ : Set ℂ) ⊆ K := fun x a => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, a⟩ : E₀))
  have v0 : MatrixLinearNs2372.F.Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ E₀) V := polynomial_rings_subset_lem_18 (polynomial_rings_le_lem_676 θ (Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))) hr
  have z0 : ζ ∈ E₀ := Subfield.subset_closure (by simp)
  have BinaryPolynomial := (p2 A κ X θ 𝒯 m).2 (s.sub X s.top).2 K IsCoreArithmeticLePred110.2
  choose t ht using (artinGaloisDef_260 K IsCoreArithmeticLePred110.1).2
  let E : ℕ → Subfield ℂ := fun w => Subfield.closure ((insert ζ r ∪ Finset.univ.image (t w) : Finset ℂ) : Set ℂ)
  have e0 : ∀ w, E₀ ≤ E w := fun w => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have core_arithmetic_eq_lem_17194 : ∀ w i, t w i ∈ E w := fun w i => Subfield.subset_closure (by simp)
  choose e he using artin_galois_eq_lem_7226 p2 core_arithmetic_ne_zero_lem_70 m s s2 linear_recurrence_eq_lem_500
  refine ((finite_Iic (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) X)).biUnion fun w _ => finite_iUnion fun c₀ : κ => finite_iUnion fun j : Fin w → κ =>
    core_arithmetic_iff_lem_736 p2 core_arithmetic_ne_zero_lem_70 m s n1 tr tensorKronecker a2 o (E := E w) (card_eq_lem_462 _) (e0 w z0) (polynomial_rings_subset_lem_18 (polynomial_rings_le_lem_676 θ (e0 w)) v0)
      (abs_le_lem_6 (polynomial_rings_subset_lem_18 (polynomial_rings_le_lem_676 θ (e0 w)) v0) c₀ j (core_arithmetic_eq_lem_17194 w)) (c := c * e _ ^ k) (k := k) fun d p x a g =>
        let ⟨y, core_arithmetic_le_lem_1694, y2⟩ := he _ d p x g
        (h _ a _ y core_arithmetic_le_lem_1694 y2).imp fun N b => ⟨b.1.trans_eq (by rw [mul_pow, mul_assoc]), b.2⟩).subset fun S a => ?_
  obtain ⟨p, u, e1, e2⟩ := gen p2 core_arithmetic_ne_zero_lem_70 m s IsCoreArithmeticLePred110 a.1.1
  have x := (linear_recurrence_iff_lem_94.1 v).1 (a.1.2 u)
  obtain ⟨c₀, hc : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨j, hj⟩ := (((BinaryPolynomial p x).2 c₀ hc).2 (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) S)).1 (by rw [e1])
  obtain ⟨σ, σ1, σ2⟩ := (a2 K IsCoreArithmeticLePred110.1).1 _ (linear_recurrence_le_lem θ c₀ p ∘ j) (t _) hj (ht _)
  obtain ⟨q, val_lt_lem_128, -⟩ := s.galois_mem_lem_4 σ (σ1 ζ (mvpolyPolyDef_862 z0)) p x
  have lq : core_arithmetic_eq_lem_236 X θ K q = S := (((MatrixLinearNs1854.2.2 σ (σ1 ζ (mvpolyPolyDef_862 z0))).2 p q val_lt_lem_128).2 K σ1).1.trans e1
  obtain ⟨-, x', b, matrix_linear_eq_lem_4104, matrix_linear_eq_lem_9940⟩ := val_lt_lem_128
  have hc' : θ q c₀ ≠ 0 := by rw [matrix_linear_eq_lem_9940]; exact mul_ne_zero matrix_linear_eq_lem_4104 ((map_ne_zero σ).2 hc)
  have convexMeasureDef_126 : linear_recurrence_le_lem θ c₀ q ∘ j = t _ := funext fun i => by
    rw [← σ2]
    simp only [linear_recurrence_le_lem, matrix_linear_eq_lem_9940, map_div₀, Function.comp_apply]
    exact mul_div_mul_left _ _ matrix_linear_eq_lem_4104
  have qs : q ∈ S := lq.le ⟨x', fun _ _ h => h⟩
  have sq : sp q = S := ((s.least q x').2 ⟨a.1.1, qs⟩).antisymm (lq.ge.trans (MatrixLinearNs1854.2.1 K IsCoreArithmeticLePred110.2 q x').1)
  have al : ∀ c, linear_recurrence_le_lem θ c₀ q c ∈ algebraicClosure (E (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) S)) ℂ := fun c =>
    core_arithmetic_mem_lem_456 (t _)
      (fun k b => core_arithmetic_prop_lem_2166 (e0 _) (mem_algebraicClosure_iff.1 b)) (core_arithmetic_eq_lem_17194 _) (ht _) _ fun i => by
      have := (((BinaryPolynomial q x').2 c₀ hc').2 (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) S + 1)).2 ⟨Fin.cons c j, by rw [Fin.comp_cons, convexMeasureDef_126]; exact i⟩
      rw [lq] at this
      omega
  refine mem_biUnion (x := MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) S) ((n1 _ _ _ n).2.2.2.1 _ _ (a.1.2.trans (linear_recurrence_iff_lem_94.1 v).1)) (mem_iUnion.2 ⟨c₀,
    mem_iUnion.2 ⟨j, q, ⟨a.1.2 qs, fun i => by rw [← convexMeasureDef_126]; exact (div_mul_cancel₀ _ hc').symm⟩, fun c₁ c => ?_, ?_,
      sq.symm ▸ a, sq.symm⟩⟩)
  · rw [show linear_recurrence_le_lem θ c₁ q c = linear_recurrence_le_lem θ c₀ q c / linear_recurrence_le_lem θ c₀ q c₁ from (div_div_div_cancel_right₀ hc' _ _).symm]
    exact mem_algebraicClosure_iff.1 (div_mem (al c) (al c₁))
  · rw [← convexMeasureDef_126]
    subst lq
    exact matrix_linear_eq_lem_10522 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ m s K IsCoreArithmeticLePred110.1 IsCoreArithmeticLePred110.2 V (polynomial_rings_subset_lem_18 (polynomial_rings_le_lem_676 θ mvpolyPolyDef_862) v0) q x' (abs_exists_lem_112 n1 n MatrixLinearNs1854.1 a) c₀ j hc' (convexMeasureDef_126 ▸ ht _)
end PureShimura.LinearRecurrenceNs164
