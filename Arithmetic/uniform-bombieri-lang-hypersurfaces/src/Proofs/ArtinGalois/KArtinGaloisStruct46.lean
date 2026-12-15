import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964 MatrixLinearNs360.EffectiveForm
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace MatrixLinearNs2212.K
namespace ArtinGaloisNs1484

theorem ArtinGaloisStruct46 (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω), Nonempty (L →ₐ[k] Ω) ∧ Nonempty (L' →ₐ[k] Ω) := by
  have : Nontrivial (TensorProduct k L L') :=
    (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := L) (B := L') (algebraMap k L').injective).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k L L')
  let _ : Field (TensorProduct k L L' ⧸ m) := Ideal.Quotient.field m
  let π := (IsScalarTower.toAlgHom k _ (AlgebraicClosure (TensorProduct k L L' ⧸ m))).comp (Ideal.Quotient.mkₐ k m)
  exact ⟨AlgebraicClosure (TensorProduct k L L' ⧸ m), inferInstance, inferInstance, inferInstance,
    ⟨π.comp Algebra.TensorProduct.includeLeft⟩, ⟨π.comp Algebra.TensorProduct.includeRight⟩⟩

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (L L' : Type) [Field L] [Field L'] [Algebra ArtinGaloisStruct462 L] [Algebra ArtinGaloisStruct462 L'] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω)
    (_ : IsAlgClosed Ω), Uncountable Ω ∧ Nonempty (L →ₐ[ArtinGaloisStruct462] Ω) ∧ Nonempty (L' →ₐ[ArtinGaloisStruct462] Ω) := by
  let _ : Algebra ArtinGaloisStruct462 ℂ := (IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  obtain ⟨F, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := ArtinGaloisStruct46 ArtinGaloisStruct462 L L'
  obtain ⟨Ω, _, _, _, ⟨j⟩, ⟨j'⟩⟩ := ArtinGaloisStruct46 ArtinGaloisStruct462 F ℂ
  exact ⟨Ω, inferInstance, inferInstance, inferInstance,
    (j'.toRingHom.injective.comp Complex.ofReal_injective).uncountable, ⟨j.comp f⟩, ⟨j.comp f'⟩⟩

theorem prod_le_lem_50 (a : ArtinGaloisStruct462) : ∀ᶠ R in Filter.atTop, MatrixLinearNs1586 R a := by
  obtain ⟨p, o, e⟩ : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ ArtinGaloisStruct462).2 (Algebra.IsAlgebraic.isAlgebraic a)
  let H : MvPolynomial Unit ℤ := p.toMvPolynomial ()
  filter_upwards [Filter.eventually_ge_atTop H.totalDegree, Filter.eventually_ge_atTop (∑ m ∈ H.support, (H.coeff m).natAbs)] with R a b
  exact ⟨H, fun h => o (Polynomial.toMvPolynomial_injective () (h.trans (map_zero _).symm)), ⟨a, b.trans Nat.lt_two_pow_self.le⟩,
    (aeval_toMvPolynomial _ _ _).trans e⟩

variable {σ κ F Ω : Type} [Field F] [Algebra ArtinGaloisStruct462 F] [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {g : ℕ}
theorem supp_coeff_eventually_of_mvpoly_poly_lem (P : MvPolynomial σ ArtinGaloisStruct462) : ∀ᶠ R in Filter.atTop, PolynomialRingsNs8 R P := by
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree, prod_le_lem_50 0,
    (Filter.eventually_all_finset P.support).2 fun m _ => prod_le_lem_50 (P.coeff m)] with R a b c
  refine ⟨a, fun m => ?_⟩
  by_cases h : m ∈ P.support
  · exact c m h
  · rwa [notMem_support_iff.1 h]

def ArtinGaloisNs3170 (g : ℕ) (a : σ → Ω) (b : Ω) : Prop := ∃ P : MvPolynomial (σ ⊕ Unit) ArtinGaloisStruct462, PolynomialRingsNs8 g P ∧
  aeval (Sum.elim a fun _ => b) P = 0 ∧ ∃ t, aeval (Sum.elim a fun _ => t) P ≠ 0

theorem ArtinGaloisNs3170.computable_eq_lem_14 [IsAlgClosed F] (h : F →ₐ[ArtinGaloisStruct462] Ω) {z : σ → F} {b : Ω} (r : ArtinGaloisNs3170 g (h ∘ z) b) : ∃ c, h c = b := by
  obtain ⟨P, -, e, t, n⟩ := r
  let s : MvPolynomial (σ ⊕ Unit) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] Polynomial F := aeval (Sum.elim (Polynomial.C ∘ z) fun _ => Polynomial.X)
  have k : ∀ t, Polynomial.aevalTower h t (s P) = aeval (Sum.elim (h ∘ z) fun _ => t) P := fun t =>
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower h t).comp s) (by rintro (i | i) <;> simp [s])) P
  let _ := h.toRingHom.toAlgebra
  have i : IsAlgebraic F b := ⟨s P, fun o => n (by rw [← k, o, map_zero]), (k b).trans e⟩
  exact minpoly.mem_range_of_degree_eq_one F b (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible i.isIntegral))

theorem ArtinGaloisNs3170.small (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (o : 1 ≤ g) {a : Empty → Ω} {b : Ω} (r : ArtinGaloisNs3170 g a b) : ∃ c, MatrixLinearNs1586 (U 1 g) c ∧ algebraMap ArtinGaloisStruct462 Ω c = b := by
  obtain rfl : a = Algebra.ofId ArtinGaloisStruct462 Ω ∘ Empty.elim := funext (·.elim)
  obtain ⟨c, rfl⟩ := r.computable_eq_lem_14 _
  obtain ⟨P, p, e, t, n⟩ := r
  have i : Function.Injective fun _ : Empty ⊕ Unit => () := by rintro (a | a) (b | b) _ <;> first | rfl | contradiction
  refine ⟨c, (matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 Unit Empty g (by simpa)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => n ?_, p.core_arithmetic_eq_lem_22754 o i, ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, CoreArithmeticNs3798.map (Algebra.ofId ArtinGaloisStruct462 Ω) _ P p, ← e]
    congr 2
    funext l
    rcases l with l | l
    exacts [l.elim, rfl]

theorem core_arithmetic_prop_lem_12 (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) [Fintype σ] (o : card σ + 2 ≤ g) {P Q : MvPolynomial σ ArtinGaloisStruct462} (p : PolynomialRingsNs8 g P) (q : PolynomialRingsNs8 g Q) : PolynomialRingsNs8 (U 2 g) (P - Q) := by
  have l := core_arithmetic_le_lem_1462 1 g
  have a := ((matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 σ (Fin 2) g (by simpa)).2.1 ![C ((-1 : ℤ) : ArtinGaloisStruct462), Q]
    (Fin.forall_fin_two.2 ⟨mvpoly_poly_le_lem_318 (by omega) (artin_galois_le_lem_1626 (by simp; omega)), q⟩)).2
  have b := ((matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 σ (Fin 2) (U 1 g) (by simp; omega)).2.1 ![P, _] (Fin.forall_fin_two.2 ⟨p.mono l, a⟩)).1
  rw [core_arithmetic_le_lem_4544] at b
  simpa [sub_eq_add_neg] using b

variable [IsAlgClosed Ω] (artinGaloisDef_1474 : PolynomialRingsNs2020)
include artinGaloisDef_1474
theorem up {P : MvPolynomial σ ArtinGaloisStruct462} (p : PolynomialRingsNs8 g P) : PureShimuraBounds.PolynomialRingsNs8 (U 1 g) (map (algebraMap ArtinGaloisStruct462 Ω) P) :=
  ⟨by simpa [totalDegree, support_map_of_injective _ (algebraMap ArtinGaloisStruct462 Ω).injective] using p.1.trans (core_arithmetic_le_lem_1462 1 g), fun m => by
    rw [coeff_map]; exact (artinGaloisDef_1474 Ω Empty Empty g (by simp) ‹_›).2.2.2.2.1 _ (p.2 m)⟩

theorem ideal_prime_eq_zero_lem {P : MvPolynomial σ Ω} (p : PureShimuraBounds.PolynomialRingsNs8 g P) : ∃ Q, PolynomialRingsNs8 (U 1 g) Q ∧ map (algebraMap ArtinGaloisStruct462 Ω) Q = P := by
  have i := (algebraMap ArtinGaloisStruct462 Ω).injective
  have l := core_arithmetic_le_lem_4548 0 g
  choose c n e using fun m => (artinGaloisDef_1474 Ω Empty Empty g (by simp) ‹_›).2.2.2.1 _ (p.2 m)
  obtain ⟨Q, rfl⟩ : ∃ Q, map (algebraMap ArtinGaloisStruct462 Ω) Q = P :=
    ⟨∑ m ∈ P.support, monomial m (c m), by simp only [map_sum, map_monomial, e, support_sum_monomial_coeff]⟩
  refine ⟨Q, ⟨?_, fun m => ?_⟩, rfl⟩
  · simpa [totalDegree, support_map_of_injective _ i] using p.1.trans (core_arithmetic_le_lem_1462 1 g)
  · rw [← i ((e m).trans (coeff_map _ _ _))]
    exact (n m).mono (by simp at l; omega)

section
variable {T : PureShimuraBounds.CoreArithmeticNs1748 Ω} {α : Type} [PureShimuraBounds.MatrixLinearNs44 Ω α] {w w' : T.W} {a a' : α}
omit artinGaloisDef_1474 [IsAlgClosed Ω] in
theorem witt_subspace_eq_lem_746 (a : α) (P) : PureShimuraBounds.ev a (map (algebraMap ArtinGaloisStruct462 Ω) P) = aeval (PureShimuraBounds.MatrixLinearNs44.e (K := Ω) a) P := eval_map _ _ _

theorem artin_galois_iff_lem_524 (h : PureShimuraBounds.Eqv T (U 1 g) w a w' a') (P Q) (p : PolynomialRingsNs8 g P) (q : PolynomialRingsNs8 g Q) :
    T.r w (aeval (PureShimuraBounds.MatrixLinearNs44.e a) P) (aeval (PureShimuraBounds.MatrixLinearNs44.e a) Q) ↔ T.r w' (aeval (PureShimuraBounds.MatrixLinearNs44.e a') P) (aeval (PureShimuraBounds.MatrixLinearNs44.e a') Q) := by
  simpa only [witt_subspace_eq_lem_746] using h _ _ (up artinGaloisDef_1474 p) (up artinGaloisDef_1474 q)

theorem core_arithmetic_prop_lem_1686 (h : ∀ P Q, PolynomialRingsNs8 (U 1 g) P → PolynomialRingsNs8 (U 1 g) Q → (T.r w (aeval (PureShimuraBounds.MatrixLinearNs44.e a) P) (aeval (PureShimuraBounds.MatrixLinearNs44.e a) Q) ↔
    T.r w' (aeval (PureShimuraBounds.MatrixLinearNs44.e a') P) (aeval (PureShimuraBounds.MatrixLinearNs44.e a') Q))) : PureShimuraBounds.Eqv T g w a w' a' := fun P Q p q => by
  obtain ⟨P', p', rfl⟩ := ideal_prime_eq_zero_lem artinGaloisDef_1474 p
  obtain ⟨Q', q', rfl⟩ := ideal_prime_eq_zero_lem artinGaloisDef_1474 q
  simpa only [witt_subspace_eq_lem_746] using h P' Q' p' q'

theorem artin_galois_eq_lem_7314 {w w'} (h : PureShimuraBounds.Eqv (artinGaloisDef_1038 Ω) (U 2 g) w a w' a') : CoreArithmeticNs3798 g (PureShimuraBounds.MatrixLinearNs44.e (K := Ω) a) (PureShimuraBounds.MatrixLinearNs44.e (K := Ω) a') := fun P p => by
  have l := core_arithmetic_le_lem_4548 0 g
  have := artin_galois_iff_lem_524 artinGaloisDef_1474 (g := U 1 g) (by rwa [core_arithmetic_le_lem_4544]) P 0 (p.mono (core_arithmetic_le_lem_1462 1 g)) (mvpoly_poly_le_lem_204 (by simp at l; omega))
  rw [map_zero, map_zero] at this
  exact this
end

def IsPolynomialRingsEqPred490 (Ω σ : Type) : Type := σ → Ω
instance [Fintype σ] : PureShimuraBounds.MatrixLinearNs44 Ω (IsPolynomialRingsEqPred490 Ω σ) := ⟨σ, Equiv.refl _⟩

variable [Fintype σ] [Fintype κ] (c : card σ + card κ ≤ g)
include c
theorem artin_galois_exists_lem_956 {O O' : ValuationSubring Ω} {z z' : σ → Ω} (w : κ → Ω) (o : O ≠ ⊤) (o' : O' ≠ ⊤) (h : LinearRecurrenceNs128 (U 3 g) O z O' z') :
    ∃ w', LinearRecurrenceNs128 g O (Sum.elim z w) O' (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 1 g := core_arithmetic_le_lem_4548 0 g
  obtain ⟨w', e⟩ := (artinGaloisDef_1474 Ω σ κ g c ‹_›).2.1 (IsPolynomialRingsEqPred490 Ω σ) (IsPolynomialRingsEqPred490 Ω κ) (U 1 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) ⟨O, o⟩ z ⟨O', o'⟩ z' (core_arithmetic_prop_lem_1686 artinGaloisDef_1474 (h.norm_sum_le_lem (MatrixLinearNs192 (core_arithmetic_le_lem_3202 le_rfl)))) w
  exact ⟨w', artin_galois_iff_lem_524 artinGaloisDef_1474 e⟩

theorem artin_galois_le_lem_1430 (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) {z z' : σ → Ω} (w : κ → Ω) (h : CoreArithmeticNs3798 (U 6 g) z z') : ∃ w' : κ → Ω, CoreArithmeticNs3798 g (Sum.elim z w) (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 2 g := core_arithmetic_le_lem_4548 1 g
  have l' : g + 65536 ≤ U 4 g := core_arithmetic_le_lem_4548 3 g
  have m : U 1 (PureShimuraBounds.A 1 (U 2 g)) ≤ U 4 g := MatrixLinearNs192 (core_arithmetic_le_lem_3202 le_rfl)
  obtain ⟨w', e⟩ := (artinGaloisDef_1474 Ω σ κ g c ‹_›).1 (IsPolynomialRingsEqPred490 Ω σ) (IsPolynomialRingsEqPred490 Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) () z () z' (core_arithmetic_prop_lem_1686 artinGaloisDef_1474 fun P Q p q => by
      have := h (P - Q) ((core_arithmetic_prop_lem_12 (σ := σ) matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) (p.mono m) (q.mono m)).mono (MatrixLinearNs192 le_rfl))
      rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
      exact this) w
  exact ⟨w', artin_galois_eq_lem_7314 artinGaloisDef_1474 e⟩

theorem coeff_nat_deg_sum_iff_lem [Uncountable Ω] {S : Set (σ ⊕ κ → Ω)} (d : CoreArithmeticNs2824 g S) {a : σ → Ω} {b : κ → Ω} (h : Sum.elim a b ∈ S) :
    (∃ b', Sum.elim a b' ∈ S ∧ ∀ j, ArtinGaloisNs3170 (U 5 g) a (b' j)) ∧
      ({b' | Sum.elim a b' ∈ S}.Countable → (∀ j, ArtinGaloisNs3170 (U 5 g) a (b j)) ∧ {b' | Sum.elim a b' ∈ S}.ncard ≤ U 4 g) := by
  have l : g + 65536 ≤ U 2 g := core_arithmetic_le_lem_4548 1 g
  have r : ∀ b : κ → Ω, PureShimuraBounds.ArtinGaloisNs2632 Ω (α := IsPolynomialRingsEqPred490 Ω σ) (β := IsPolynomialRingsEqPred490 Ω κ) (PureShimuraBounds.A 2 (U 2 g)) a b → ∀ j, ArtinGaloisNs3170 (U 5 g) a (b j) := fun b t j => by
    obtain ⟨P, p, e, t, n⟩ := t j
    obtain ⟨Q, q, rfl⟩ := ideal_prime_eq_zero_lem artinGaloisDef_1474 p
    rw [witt_subspace_eq_lem_746] at e n
    exact ⟨Q, q.mono (MatrixLinearNs192 (core_arithmetic_le_lem_3202 le_rfl)), e, t, n⟩
  obtain ⟨⟨b', m, t⟩, u⟩ := (artinGaloisDef_1474 Ω σ κ g c ‹_›).2.2.1 ‹_› (IsPolynomialRingsEqPred490 Ω σ) (IsPolynomialRingsEqPred490 Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) (fun _ x => Sum.elim x.1 x.2 ∈ S) (fun _ x _ y e => d _ _ (artin_galois_eq_lem_7314 artinGaloisDef_1474 e)) () a b h
  exact ⟨⟨b', m, r b' t⟩, fun k => ⟨r b (u k).1, (u k).2.trans (core_arithmetic_le_lem_3202 le_rfl)⟩⟩

omit c [IsAlgClosed Ω] artinGaloisDef_1474 [Fintype σ] in
theorem abs_exists_lem_196 {S : Set (σ → Ω)} (d : CoreArithmeticNs2824 g S) : CoreArithmeticNs2824 (g + 1) {x : Empty ⊕ σ → Ω | x ∘ Sum.inr ∈ S} := fun x y e => d _ _ fun P p => by
  simpa only [aeval_rename] using e _ ((p.mono g.le_succ).core_arithmetic_eq_lem_22754 (by omega) Sum.inr_injective)

omit c [IsAlgClosed Ω] in
theorem IsConvexMeasureExistsPred2 (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (c : card σ ≤ g) (z : σ → Ω) : ∃ a : σ → ArtinGaloisStruct462, (∀ i, MatrixLinearNs1586 (U 7 g) (a i)) ∧ CoreArithmeticNs3798 g z a := by
  obtain ⟨Ω', _, _, _, _, ⟨f⟩, -⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 Ω Ω
  have l : g + 65536 ≤ U 1 g := core_arithmetic_le_lem_4548 0 g
  obtain ⟨b, m, r⟩ := (coeff_nat_deg_sum_iff_lem artinGaloisDef_1474 (σ := Empty) (κ := σ) (by simp; omega) (abs_exists_lem_196 (S := {x : σ → Ω' | CoreArithmeticNs3798 g z x}) fun _ _ e h => CoreArithmeticNs3798.trans h e)
    (a := Empty.elim) (b := f ∘ z) (CoreArithmeticNs3798.map f z)).1
  choose a n e using fun j => (r j).small matrix_linear_eq_of_mvpoly_poly_lem_274 ((Nat.le_add_left 1 g).trans (core_arithmetic_le_lem_1462 _ _))
  obtain rfl : b = Algebra.ofId ArtinGaloisStruct462 Ω' ∘ a := (funext e).symm
  exact ⟨a, fun i => (n i).mono (MatrixLinearNs192 (MatrixLinearNs192 (b := 1) (c := 6) (by omega))), CoreArithmeticNs3798.trans m (CoreArithmeticNs3798.map _ a).symm⟩

end ArtinGaloisNs1484
open ArtinGaloisNs1484
theorem artin_galois_le_lem_1664 (artinGaloisDef_1474 : PolynomialRingsNs2020) (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) : MatrixLinearNs502 := fun F σ κ _ _ _ _ g c _ => by
  have l : g + 65536 ≤ U 1 g := core_arithmetic_le_lem_4548 0 g
  refine ⟨fun L _ _ z z' w h => ?_, fun z => (IsConvexMeasureExistsPred2 artinGaloisDef_1474 matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) z).imp fun _ p => ⟨fun i => (p.1 i).mono core_arithmetic_le_lem_1444, p.2⟩,
    fun S d artin_galois_mem_lem_526 => ?_, fun O O' z z' w o o' h => artin_galois_exists_lem_956 artinGaloisDef_1474 c w o o' (h.norm_sum_le_lem core_arithmetic_le_lem_1444)⟩
  · obtain ⟨Ω, _, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 L F
    obtain ⟨b, e⟩ := artin_galois_le_lem_1430 artinGaloisDef_1474 c matrix_linear_eq_of_mvpoly_poly_lem_274 (f ∘ w) (((CoreArithmeticNs3798.map f z).symm.trans (h.norm_sum_le_lem core_arithmetic_le_lem_1444)).trans (CoreArithmeticNs3798.map f' z'))
    obtain ⟨b', m, r⟩ := (coeff_nat_deg_sum_iff_lem artinGaloisDef_1474 c (S := {x | CoreArithmeticNs3798 g (Sum.elim (f ∘ z) (f ∘ w)) x}) (fun _ _ e h => CoreArithmeticNs3798.trans h e) e).1
    choose w' k using fun j => (r j).computable_eq_lem_14 f'
    obtain rfl : b' = f' ∘ w' := (funext k).symm
    refine ⟨w', ((CoreArithmeticNs3798.map f _).trans ?_).trans (CoreArithmeticNs3798.map f' _).symm⟩
    rw [Sum.comp_elim, Sum.comp_elim]
    exact m
  · obtain ⟨Ω, _, _, _, _, -⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisStruct462 ArtinGaloisStruct462
    let j := Algebra.ofId ArtinGaloisStruct462 Ω
    have i : Function.Injective fun a : σ → ArtinGaloisStruct462 => j ∘ a := j.toRingHom.injective.comp_left
    have e : {b : σ → Ω | ∃ a ∈ S, CoreArithmeticNs3798 g a b} = (fun a => j ∘ a) '' S := by
      refine Set.Subset.antisymm (fun b ⟨a, m, s⟩ => ?_) (by rintro _ ⟨a, m, rfl⟩; exact ⟨a, m, CoreArithmeticNs3798.map j a⟩)
      obtain ⟨R, r, t⟩ := ((Filter.eventually_ge_atTop g).and ((Filter.eventually_all_finite artin_galois_mem_lem_526).2 fun a _ =>
        Filter.eventually_all.2 fun i => supp_coeff_eventually_of_mvpoly_poly_lem (X i - C (a i)))).exists
      obtain ⟨a', -, s'⟩ := IsConvexMeasureExistsPred2 artinGaloisDef_1474 matrix_linear_eq_of_mvpoly_poly_lem_274 (g := R) (by omega) b
      have m' := d _ _ (s.trans (s'.norm_sum_le_lem r)) m
      refine ⟨a', m', funext fun i => ?_⟩
      have := (s' _ (t a' m' i)).2 (by simp)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
      exact this.symm
    have k := fun a (m : a ∈ S) => (coeff_nat_deg_sum_iff_lem artinGaloisDef_1474 (σ := Empty) (κ := σ) (by simp; omega) (abs_exists_lem_196 (S := {b : σ → Ω | ∃ a ∈ S, CoreArithmeticNs3798 g a b})
      fun _ _ e ⟨a, m, h⟩ => ⟨a, m, h.trans e⟩) (a := Empty.elim) (b := j ∘ a) ⟨a, m, CoreArithmeticNs3798.map j a⟩).2
        (show {b : σ → Ω | ∃ a ∈ S, CoreArithmeticNs3798 g a b}.Countable from e ▸ (artin_galois_mem_lem_526.image _).countable)
    refine ⟨?_, fun a m x => ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, m⟩
      · simp
      · rw [← Set.ncard_image_of_injective S i, ← e]
        exact (k a m).2.trans (MatrixLinearNs192 (b := 1) (by omega))
    · obtain ⟨b, n, h⟩ := ((k a m).1 x).small matrix_linear_eq_of_mvpoly_poly_lem_274 ((Nat.le_add_left 1 g).trans (core_arithmetic_le_lem_1462 _ _))
      rw [← j.toRingHom.injective h]
      exact n.mono (MatrixLinearNs192 (MatrixLinearNs192 (b := 1) (c := 6) (by omega)))

end MatrixLinearNs2212.K
