import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.PolynomialRings.KCoreArithmeticExists

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1906
open Matrix MvPolynomial K K.P PolynomialRingsNs274
variable {c : Sc} {τ τ' ι U U' : Type} [Fintype τ] [Fintype τ'] [CommRing U] [CommRing U'] {υ : τ → U} {a b : U} {i j k R : ℕ}

attribute [local irreducible] tensorPower
omit [Fintype τ] in
theorem matrix_linear_eq_lem_1060 {f : MvPolynomial τ ℤ} (p : PolynomialRingsNs8 R f) (l : 2 ≤ R) (t : τ) : PolynomialRingsNs8 (tensorPower^[4] R) (pderiv t f) := by
  classical
  refine ⟨le_trans (Finset.sup_le fun m h => le_trans ?_ (le_totalDegree (s := m + Finsupp.single t 1)
    (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv f m ▸ mem_support_iff.1 h))))) (p.1.trans (polynomial_rings_le_lem_384 4 _)), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  rw [coeff_pderiv]
  by_cases o : m + Finsupp.single t 1 ∈ f.support
  · have := (monomial_le_degreeOf t o).trans ((degreeOf_le_totalDegree f t).trans p.1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact card_sum_le_lem_134 (p.2 _) (polynomial_rings_le_of_abs_lem_8 (K := ℤ) (c := m t + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega)) l
  · rw [notMem_support_iff.1 o, zero_mul]; exact polynomial_rings_le_lem_102 ((by omega : 1 ≤ R).trans (polynomial_rings_le_lem_384 4 _))
class ConvexMeasureSitesNs (c : Sc) (υ : τ → U) (a : U) (j : outParam ℕ) : Prop where
  n : Fintype.card τ ≤ c.convex_measure_le_lem_54 j
  h : ∃ f : MvPolynomial τ ℤ, PolynomialRingsNs8 (c.convex_measure_le_lem_54 j) f ∧ a = aeval υ f
namespace ConvexMeasureSitesNs
theorem up (h : ConvexMeasureSitesNs c υ a i) (l : i ≤ j := by omega) : ConvexMeasureSitesNs c υ a j := ⟨h.n.trans (c.up l), h.h.imp fun _ q => ⟨polynomial_rings_eq_lem_1320 q.1 (c.up l), q.2⟩⟩
theorem convexMeasureDef_16 (k : ℕ) [h : ConvexMeasureSitesNs c υ a j] (l : j ≤ k := by decide) : ConvexMeasureSitesNs c υ a k := h.up l
theorem polynomialRingsDef_42 [h : CoreArithmeticNs1070 c (Fintype.card τ) k] (t : τ) : ConvexMeasureSitesNs c υ (υ t) k := ⟨h.le, X t, mvpoly_poly_eq_lem_2430 (IsCoreArithmeticEqPred2 (c.abs_lt_lem_418 k)) t, (aeval_X _ _).symm⟩
section
variable [CoreArithmeticNs1070 c (Fintype.card τ) k]
instance int {z : ℤ} [h : CoreArithmeticNs1070 c z.natAbs i] : ConvexMeasureSitesNs c υ (z : U) (max k i) := ⟨absDef c _ _, C z, mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (K := ℤ)
  ((Int.natCast_natAbs z).ge.trans (Int.ofNat_le.2 (absDef c _ _))) (IsCoreArithmeticEqPred2 (c.abs_lt_lem_418 _))), by simp⟩
instance polynomial_rings_eq_of_mvpoly_poly_lem_4 {n : ℕ} [h : CoreArithmeticNs1070 c n i] : ConvexMeasureSitesNs c υ (n : U) (max k i) := Int.cast_natCast (R := U) n ▸ int (z := n) (h := h)
instance mvpoly_poly_eq_lem_20 : ConvexMeasureSitesNs c υ (0 : U) (max k 0) := Nat.cast_zero (R := U) ▸ polynomial_rings_eq_of_mvpoly_poly_lem_4 (h := ⟨Nat.zero_le _⟩)
instance mvpoly_poly_eq_lem : ConvexMeasureSitesNs c υ (1 : U) (max k 0) := Nat.cast_one (R := U) ▸ polynomial_rings_eq_of_mvpoly_poly_lem_4 (h := ⟨IsCoreArithmeticEqPred2 c.matrix_linear_mem_of_mvpoly_poly_lem_134⟩)
instance absDef_436 : ConvexMeasureSitesNs c υ (2 : U) (max k 0) := polynomial_rings_eq_of_mvpoly_poly_lem_4 (n := 2) (h := ⟨IsCoreArithmeticEqPred2 c.matrix_linear_mem_of_mvpoly_poly_lem_134⟩)
variable {t : Finset ι} {f : ι → U} [CoreArithmeticNs1070 c t.card i]
theorem core_arithmetic_prop_lem_8 (h : ∀ x ∈ t, ConvexMeasureSitesNs c υ (f x) j) : ConvexMeasureSitesNs c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨absDef c _ _, ∑ x ∈ t, g x, polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (absDef c _ _) p) (c.matrix_linear_le_lem_32 _ 4), by rw [map_sum]; exact Finset.sum_congr rfl e⟩
theorem sum_prod_mem_of_mvpoly_poly_lem (h : ∀ x ∈ t, ConvexMeasureSitesNs c υ (f x) j) : ConvexMeasureSitesNs c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨absDef c _ _, ∏ x ∈ t, g x, polynomial_rings_eq_lem_1320 (card_prod_mem_lem_46 (absDef c _ _) (absDef c _ _) p) (c.matrix_linear_le_lem_32 _ 8), by rw [map_prod]; exact Finset.prod_congr rfl e⟩
instance [h : ∀ x, ConvexMeasureSitesNs c υ (f x) j] : ConvexMeasureSitesNs c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := core_arithmetic_prop_lem_8 fun x _ => h x
instance [h : ∀ x, ConvexMeasureSitesNs c υ (f x) j] : ConvexMeasureSitesNs c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := sum_prod_mem_of_mvpoly_poly_lem fun x _ => h x
end
section
variable [h : ConvexMeasureSitesNs c υ a i] [h' : ConvexMeasureSitesNs c υ b j]
instance computable_eq_lem_50 {p : Prop} {_ : Decidable p} : ConvexMeasureSitesNs c υ (if p then a else b) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance add : ConvexMeasureSitesNs c υ (a + b) (max i j + 1) := by
  have : CoreArithmeticNs1070 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : ConvexMeasureSitesNs c υ (∑ x : Bool, if x then a else b) _).up
instance mul : ConvexMeasureSitesNs c υ (a * b) (max i j + 1) := by
  have : CoreArithmeticNs1070 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : ConvexMeasureSitesNs c υ (∏ x : Bool, if x then a else b) _).up
omit h' in
instance mvpoly_poly_eq_lem_14 : ConvexMeasureSitesNs c υ (-a) (i + 1) := by
  have : CoreArithmeticNs1070 c (Fintype.card τ) i := ⟨h.n⟩
  have : CoreArithmeticNs1070 c (-1 : ℤ).natAbs 0 := ⟨IsCoreArithmeticEqPred2 c.matrix_linear_mem_of_mvpoly_poly_lem_134 (k := 1)⟩
  simpa using (inferInstance : ConvexMeasureSitesNs c υ ((-1 : ℤ) * a) _).up
omit h' in
instance pow {n : ℕ} [CoreArithmeticNs1070 c n j] : ConvexMeasureSitesNs c υ (a ^ n) (max i j + 1) := by
  have : CoreArithmeticNs1070 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : ConvexMeasureSitesNs c υ (∏ _ ∈ Finset.range n, a) _).up
instance core_arithmetic_prop_lem_12 : ConvexMeasureSitesNs c υ (a - b) (max i (j + 1) + 1) := (sub_eq_add_neg a b).symm ▸ inferInstance
end
section
variable [CoreArithmeticNs1070 c (Fintype.card τ) k] {n : ℕ} [CoreArithmeticNs1070 c n i] {M : Matrix (Fin n) (Fin n) U} [h : ∀ p q, ConvexMeasureSitesNs c υ (M p q) j]
instance det : ConvexMeasureSitesNs c υ M.det (max k (max i j) + 3) := by
  have : CoreArithmeticNs1070 c (Fintype.card (Equiv.Perm (Fin n))) (i + 1) := CoreArithmeticNs1070.polynomial_rings_eq_lem_78 Fintype.card_perm
  have (e : ℤˣ) : CoreArithmeticNs1070 c (e : ℤ).natAbs 0 := ⟨(Int.units_natAbs e).trans_le (IsCoreArithmeticEqPred2 c.matrix_linear_mem_of_mvpoly_poly_lem_134)⟩
  rw [det_apply']
  exact up inferInstance
instance matrix_linear_eventually_lem_2 {p q} : ConvexMeasureSitesNs c υ (M.adjugate p q) (max k (max i j) + 3) := by
  have (u v : Fin n) : ConvexMeasureSitesNs c υ (M.updateRow q (Pi.single p 1) u v) (max k j) := by
    rw [updateRow_apply, Pi.single_apply]; exact up inferInstance
  rw [adjugate_apply]
  exact up inferInstance
end
variable {x : τ' → U'} {a' : U'} (ψ : U' →+* U) [n : CoreArithmeticNs1070 c (Fintype.card τ) j] (h : ConvexMeasureSitesNs c x a' j) (h' : ∀ t, ConvexMeasureSitesNs c υ (ψ (x t)) j)
include h h'
theorem ev : ConvexMeasureSitesNs c υ (ψ a') (j + 1) := by
  obtain ⟨f, p, rfl⟩ := h.h
  choose g q e using fun t => (h' t).h
  refine ⟨absDef c _ _, bind₁ g f, polynomial_rings_eq_lem_1320 (polynomial_rings_prop_of_mvpoly_poly_lem_34 n.le h.n (IsCoreArithmeticEqPred2 (c.abs_lt_lem_418 j)) q p) (c.matrix_linear_le_lem_32 _ 28), ?_⟩
  rw [aeval_bind₁, ← funext e]
  exact comp_aeval_apply x ψ.toIntAlgHom f
theorem deriv_sum_eq_of_coeff_lem (d : Derivation ℤ U U) (hd : ∀ t, ConvexMeasureSitesNs c υ (d (ψ (x t))) j) : ConvexMeasureSitesNs c υ (d (ψ a')) (j + 4) := by
  classical
  obtain ⟨f, p, rfl⟩ := h.h
  have e (f : MvPolynomial τ' ℤ) : d (ψ (aeval x f)) = ∑ t, ψ (aeval x (pderiv t f)) * d (ψ (x t)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
    | mul_X p i u =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, u, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc, pderiv_X, Pi.single_apply]
      simp [apply_ite]
  have (t : τ') : ConvexMeasureSitesNs c υ (ψ (aeval x (pderiv t f))) (j + 1 + 1) := ev ψ (n := ⟨absDef c _ _⟩) ⟨h.n.trans c.up, _,
    polynomial_rings_eq_lem_1320 (matrix_linear_eq_lem_1060 p (IsCoreArithmeticEqPred2 (c.abs_lt_lem_418 j)) t) (c.matrix_linear_le_lem_32 _ 4), rfl⟩ fun t => (h' t).up
  have : CoreArithmeticNs1070 c (Fintype.card τ') j := ⟨h.n⟩
  rw [e]
  exact up inferInstance
omit n h h'
theorem matrix_linear_le_lem_4 [n : CoreArithmeticNs1070 c (Fintype.card τ) j] [CoreArithmeticNs1070 c R 0] {f : MvPolynomial τ ℤ} (h : MatrixLinearNs466 R f) : ConvexMeasureSitesNs c υ (aeval υ f) j :=
  ⟨n.le, f, ⟨h.1.trans (absDef c _ _), fun m => polynomial_rings_le_of_abs_lem_8 (K := ℤ) ((h.2 m).trans (Int.ofNat_le.2 (absDef c _ _))) (IsCoreArithmeticEqPred2 (c.abs_lt_lem_418 _))⟩, rfl⟩
theorem linearRecurrenceDef (h : ConvexMeasureSitesNs c υ a j) : MatrixLinearNs2678 (c.convex_measure_le_lem_54 (j + 1)) υ a := h.h.imp fun f q => ⟨⟨q.1.1.trans c.up, fun m => by
  have := (CoreArithmeticNs186.norm_le_lem_130 _ _ (coeff_ne_zero_lem_18 (Int.castRingHom ℂ) (q.1.2 m))).1
  rw [eq_intCast, Complex.norm_intCast] at this
  exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (absDef c (c.convex_measure_le_lem_54 j + 1) _))⟩, q.2⟩
theorem toC (h : ConvexMeasureSitesNs c υ a j) : ∃ f : MvPolynomial τ ℂ, PolynomialRingsNs8 (c.convex_measure_le_lem_54 j) f ∧ ∀ ψ : U →+* ℂ, ψ a = eval (ψ ∘ υ) f := by
  obtain ⟨f, p, rfl⟩ := h.h
  exact ⟨f.map (Int.castRingHom ℂ), ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m => by
    rw [coeff_map]; exact coeff_ne_zero_lem_18 _ (p.2 m)⟩, fun ψ => (comp_aeval_apply υ ψ.toIntAlgHom f).trans (eval₂_eq_eval_map _ _ _)⟩
end ConvexMeasureSitesNs

theorem measurableDef_6 (polyIdealPrimeDef : CardStruct106) {α : Type} [MatrixLinearNs44 ℂ α] (g : ContainsSpecialLinear R) (n : diff_deriv_eq_lem ℂ α ≤ R) (n' : Fintype.card τ ≤ R) {S : α × (τ → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 R S)
    {a : α} {b : MvPolynomial τ ℂ} (matrix_linear_eq_lem_4104 : b ≠ 0) (hb : ∀ x, eval x b ≠ 0 → S (a, x)) :
    ∃ x : τ → ℕ, (∀ t, x t ≤ A 4 R) ∧ S (a, Nat.cast ∘ x) := by
  classical
  by_contra! o
  have e := ((polyIdealPrimeDef α τ R (¬S ·) a g n n' fun _ _ _ _ e k u => k (h _ _ _ _ (matrix_linear_le_lem_556 e) u)).2 _ (Set.mem_insert _ _)).1
  refine matrix_linear_eq_lem_4104 ((Ideal.span_le (I := ⊥)).2 (fun f q => eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => (Finset.range (A 4 R + 1)).image Nat.cast) (fun t => ?_) fun x u => ?_) (e.le fun x u => by_contra fun v => u (hb x v)))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree f t).trans q.2)
  · choose y v w using fun t => Finset.mem_image.1 (u t)
    obtain rfl : Nat.cast ∘ y = x := funext w
    exact q.1 _ (o y fun t => Finset.mem_range_succ_iff.1 (v t))
theorem combinatorics_graph_prop_lem_1254 (polyIdealPrimeDef : CardStruct106) (g : ContainsSpecialLinear R) (h : CoreArithmeticNs2170 R υ) {e : U} (he : IsIdempotentElem e) :
    CoreArithmeticNs2170 (A 20 R) (algebraMap U (Localization.Away e) ∘ υ) := by
  classical
  obtain ⟨n, top, supp_coeff_eq_lem_16⟩ := h
  have l := matrix_linear_le_lem_576 10 R
  refine ⟨n.trans (matrix_linear_le_lem_576 _ _), by
    rw [Set.range_comp, ← RingHom.map_closure, top, ← RingHom.range_eq_map, RingHom.range_eq_top]
    exact IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he, ?_⟩
  obtain ⟨H, rfl⟩ : ∃ H : MvPolynomial τ ℤ, aeval υ H = e := (Subring.closure_le (t := (aeval (R := ℤ) υ).toRingHom.range)).2
    (Set.range_subset_iff.2 fun t => ⟨X t, aeval_X _ _⟩) (top.ge trivial)
  have v (x : U →+* ℂ) : aeval (x ∘ υ) (H.map (algebraMap ℤ ℂ)) = x (aeval υ H) :=
    (aeval_map_algebraMap ℂ _ _).trans (comp_aeval_apply υ x.toIntAlgHom H).symm
  generalize H.map (algebraMap ℤ ℂ) = G, aeval υ H = e at v he ⊢
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : (τ → ℂ) → Prop, Z = fun ξ => ∃ x : U →+* ℂ, ξ = x ∘ υ := ⟨_, rfl⟩
  have matrix_linear_mem_of_submodule_matrix_lem_32 : IsArtinGaloisEqPred1512 (A 10 R) fun p : Unit × (τ → ℂ) => Z p.2 := by
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g) (Fintype.card τ) 0 := ⟨n⟩
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 g) (IsConvexMeasureExistsPred82 ▸ supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 R Z)).comp
    exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 g) 10
  subst IsConvexMeasureExistsPred82
  rintro _ _ _ ξ E ⟨y, rfl⟩
  let x := y.comp (algebraMap U _)
  have x1 : x e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit ((IsLocalization.Away.algebraMap_isUnit e).map y)).1 (he.map x)
  obtain ⟨x', rfl⟩ := matrix_linear_eq_lem_5486 supp_coeff_eq_lem_16 (matrix_linear_le_lem_576 20 R) _ _ _ _ E ⟨x, rfl⟩
  have := RingHom.ker_isPrime (aeval (R := ℂ) (x ∘ υ))
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ {ξ | ∃ x : U →+* ℂ, ξ = x ∘ υ})
    (J := RingHom.ker (aeval (R := ℂ) (x ∘ υ))) fun f u => u _ ⟨x, rfl⟩
  have z := matrix_linear_eq_lem_5486 (polynomial_rings_mem_of_mvpoly_poly_lem_78 ((g.trans l).trans (matrix_linear_le_lem_576 9 _)) ((n.trans l).trans (matrix_linear_le_lem_576 9 _)) (((polyIdealPrimeDef Unit τ _ _ () (g.trans l) (Nat.zero_le _)
    (n.trans l) matrix_linear_mem_of_submodule_matrix_lem_32).2 q (.inr witt_subspace_eq_lem_336)).2 (·.elim))) (le_refl (A 20 R)) _ _ _ _ E core_arithmetic_exists_lem_182
  have core_arithmetic_le_lem_5742 : x' e = 1 := by
    refine ((witt_subspace_eq_lem_336.1.1.mem_or_mem (witt_subspace_eq_lem_336.1.2 (show G * (G - 1) ∈ _ from ?_))).elim (fun u => absurd ((v x).symm.trans (core_arithmetic_exists_lem_182 u)) (by simp [x1]))
      fun u => by simpa only [map_sub, map_one, v, sub_eq_zero] using z _ u)
    rintro _ ⟨w, rfl⟩
    rw [map_mul, map_sub, map_one, v, mul_sub, mul_one, ← map_mul, he, sub_self]
  exact ⟨IsLocalization.Away.lift e (core_arithmetic_le_lem_5742 ▸ isUnit_one), funext fun t => (IsLocalization.Away.lift_eq _ _ _).symm⟩

end PureShimuraBounds.C.PolynomialRingsNs1906
