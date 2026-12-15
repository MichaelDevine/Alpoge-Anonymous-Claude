import Proofs.ArtinGalois.KMvpolyPoly1420
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {E : IntermediateField ℚ ArtinGaloisStruct462}
def core_arithmetic_eq_lem_154 (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid ArtinGaloisStruct462 Ω).closure s
theorem matrix_linear_iff_lem_780 {s : Set Ω} {a : Ω} : a ∈ core_arithmetic_eq_lem_154 s ↔ IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 s) a := by
  rw [core_arithmetic_eq_lem_154, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem polynomial_rings_iff_lem_288 (s : Set Ω) : s ⊆ core_arithmetic_eq_lem_154 s := Matroid.subset_closure _ _ (subset_univ _)
theorem artin_galois_subset_lem_14 {s t : Set Ω} (h : s ⊆ core_arithmetic_eq_lem_154 t) : core_arithmetic_eq_lem_154 s ⊆ core_arithmetic_eq_lem_154 t := Matroid.closure_subset_closure_of_subset_closure h
theorem matrix_linear_subset_lem_88 {s t : Set Ω} (h : s ⊆ t) : core_arithmetic_eq_lem_154 s ⊆ core_arithmetic_eq_lem_154 t := artin_galois_subset_lem_14 (h.trans (polynomial_rings_iff_lem_288 t))
theorem matrix_linear_subset_lem_32 {s : Set Ω} {a : Ω} (h : a ∈ IntermediateField.adjoin ArtinGaloisStruct462 s) : a ∈ core_arithmetic_eq_lem_154 s :=
  matrix_linear_iff_lem_780.2 (IntermediateField.isAlgebraic_adjoin_iff.1
    (isAlgebraic_algebraMap (⟨a, h⟩ : IntermediateField.adjoin ArtinGaloisStruct462 s)))
theorem card_ncard_le_lem_4 {z : ι → Ω} {z' : κ → Ω} (h : range z ⊆ core_arithmetic_eq_lem_154 (range z')) : artinGaloisDef_56 ArtinGaloisStruct462 z ≤ artinGaloisDef_56 ArtinGaloisStruct462 z' :=
  (Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)
theorem core_arithmetic_mem_of_abs_lem_10 [Fintype ι] (z : ι → Ω) : (range z).encard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp)
theorem card_ncard_iff_lem [Fintype ι] (z : ι → Ω) : artinGaloisDef_56 ArtinGaloisStruct462 z ≤ Fintype.card ι := (Matroid.eRk_le_encard _ _).trans (core_arithmetic_mem_of_abs_lem_10 z)
theorem ncard_iff_lem {ξ : Fin N → Ω} : CoreArithmeticNs146 ξ ↔ (N : ℕ∞) ≤ artinGaloisDef_56 ArtinGaloisStruct462 ξ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [artinGaloisDef_56, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard, ← image_univ,
      h.injective.encard_image]; simp
  · have a := core_arithmetic_mem_of_abs_lem_10 ξ
    have b := Matroid.eRk_le_encard (AlgebraicIndependent.matroid ArtinGaloisStruct462 Ω) (range ξ)
    rw [Fintype.card_fin] at a
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq ?_))
      (AlgebraicIndependent.matroid_indep_iff.1
        ((Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range ξ)).2 (b.antisymm (a.trans h))))
    rw [image_univ, a.antisymm (h.trans b)]; simp
theorem artin_galois_subset_lem_12 {ξ : Fin N → Ω} (h : CoreArithmeticNs146 ξ) {z : ι → Ω} (k : range ξ ⊆ range z) (r : artinGaloisDef_56 ArtinGaloisStruct462 z ≤ N) :
    range z ⊆ core_arithmetic_eq_lem_154 (range ξ) := fun a ha => by_contra fun n => by
  have := (Matroid.eRk_insert_eq_add_one (M := AlgebraicIndependent.matroid ArtinGaloisStruct462 Ω) ⟨trivial, n⟩).ge.trans
    ((Matroid.eRk_mono _ (insert_subset ha k)).trans r)
  have := (add_le_add (ncard_iff_lem.1 h) le_rfl).trans this
  norm_cast at this; omega
theorem artin_galois_prop_lem_362 {Ω' : Type} [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : polyIdealPrimeDef ArtinGaloisStruct462 z' ≤ polyIdealPrimeDef ArtinGaloisStruct462 z) (e : κ → ι)
    (k : CoreArithmeticNs146 (z ∘ e)) : CoreArithmeticNs146 (z' ∘ e) := algebraicIndependent_iff.2 fun p hp => algebraicIndependent_iff.1 k p
  ((aeval_rename e z p).symm.trans (h ((aeval_rename e z' p).trans hp)))
theorem polynomial_rings_mem_of_mvpoly_poly_lem_102 {F : IntermediateField ArtinGaloisStruct462 Ω} {a : ι → Ω} (h : ∀ i, a i ∈ F) (p : MvPolynomial ι ArtinGaloisStruct462) : aeval a p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem mvpoly_poly_abs_ne_zero_lem_6 {F : IntermediateField ArtinGaloisStruct462 Ω} {a : Fin N → Ω} (h : ∀ i, a i ∈ F) (f j n) : ∀ l, abelian_heights_le_lem_94 f j a n l ∈ F := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun l => div_mem (by rw [← ideal_eq_zero_lem_10]; exact polynomial_rings_mem_of_mvpoly_poly_lem_102 ih _) (by rw [den, ← ideal_eq_zero_lem_10]; exact polynomial_rings_mem_of_mvpoly_poly_lem_102 ih _)
theorem mvpoly_poly_le_lem_130 {z : ι → Ω} {a : ι → ArtinGaloisStruct462} (h : polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a) {q : MvPolynomial ι ArtinGaloisStruct462} (k : eval a q ≠ 0) :
    aeval z q ≠ 0 := fun e => k (h e)
theorem card_tot_deg_le_of_mvpoly_poly_lem_12 {J : Type} (s : Finset J) {q : J → MvPolynomial ι ArtinGaloisStruct462} {d : ℕ} (h : ∀ j ∈ s, (q j).totalDegree ≤ d) :
    (∏ j ∈ s, q j).totalDegree ≤ s.card * d := (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

structure CoreArithmeticNs226 (O : ValuationSubring Ω) (r : Ω → ArtinGaloisStruct462) : Prop where
  matrix_linear_eventually_lem_124 : Over ArtinGaloisStruct462 O
  red : ArtinGaloisNs1788 ArtinGaloisStruct462 O r
theorem mvpoly_poly_exists_lem_142 {z : ι → Ω} {a : ι → ArtinGaloisStruct462} (h : polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a) : ∃ O r, CoreArithmeticNs226 O r ∧ (∀ i, z i ∈ O) ∧ r ∘ z = a := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι ArtinGaloisStruct462 →+* Ω, ∀ p, φ p = aeval z p :=
    ⟨(aeval z : MvPolynomial ι ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] Ω).toRingHom, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : φ.range →+* ArtinGaloisStruct462, ∀ p, g (φ.rangeRestrict p) = eval a p :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨eval a, fun p hp =>
      h ((hφ p).symm.trans (congrArg Subtype.val hp))⟩, fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
  obtain ⟨O, hO, ρ, h1, h2⟩ := ArtinGaloisNs3042.val_iff_lem_320 φ.range g
  have k : ∀ p x, aeval z p = x → ∃ hx : x ∈ O, ρ ⟨x, hx⟩ = eval a p := fun p x e => by
    rw [← hφ] at e; subst e
    exact ⟨hO ⟨p, rfl⟩, (h1 (φ.rangeRestrict p)).trans (hg p)⟩
  choose matrix_linear_eventually_lem_124 linear_recurrence_eq_lem_486 using fun c => k (C c) _ (aeval_C z c)
  choose m linear_recurrence_eq_lem_500 using fun i => k (X i) _ (aeval_X z i)
  refine ⟨O, fun x => if hx : x ∈ O then ρ ⟨x, hx⟩ else 0, ⟨matrix_linear_eventually_lem_124, artin_galois_prop_of_val_lem_36 matrix_linear_eventually_lem_124 ρ
    (fun c => (linear_recurrence_eq_lem_486 c).trans (eval_C c)) h2 fun _ hx => dif_pos hx⟩, m, funext fun i => ?_⟩
  rw [Function.comp_apply, dif_pos (m i), linear_recurrence_eq_lem_500, eval_X]
namespace CoreArithmeticNs226
variable {O : ValuationSubring Ω} {r : Ω → ArtinGaloisStruct462} (P : CoreArithmeticNs226 O r) {z : ι → Ω}
include P
theorem ev (h : ∀ i, z i ∈ O) (q : MvPolynomial ι ArtinGaloisStruct462) : eval (r ∘ z) q = r (aeval z q) := P.red.aeval P.matrix_linear_eventually_lem_124 h q
theorem mvpoly_poly_eq_lem_20 : r 0 = 0 := by simpa using P.red.const 0
theorem polyIdealPrimeDef (h : ∀ i, z i ∈ O) : polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 (r ∘ z) := fun q hq =>
  (P.ev h q).trans (by rw [show aeval z q = 0 from hq, P.mvpoly_poly_eq_lem_20])
theorem artin_galois_le_lem_664 {ξ η : Fin N → Ω} (h : ∀ i, ξ i ∈ O) (k : ∀ i, η i ∈ O) :
    ArtinGaloisNs3042.polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ ArtinGaloisNs3042.polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim (r ∘ ξ) (r ∘ η)) :=
  Sum.comp_elim r ξ η ▸ P.polyIdealPrimeDef (by rintro (i | i); exacts [h i, k i])
theorem mvpoly_poly_lin_indep_le_lem [Fintype ι] (h : ∀ i, z i ∈ O) {D : ℕ} {a : Ω} (k : CoreArithmeticNs1650 ArtinGaloisStruct462 z D a) : a ∈ O := by
  have := k O P.matrix_linear_eventually_lem_124
  rwa [max_eq_left (show valDef_34 O z ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (h i)), one_pow,
    O.valuation_le_one_iff] at this
theorem tensor_liouville_prop_lem_2 {a b : Ω} (h : a ∈ O) (k : r a ≠ 0) (m : a * b ∈ O) : b ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, ((O.valuation_le_one_iff a).2 h).antisymm (not_lt.1 (mt (P.red.zero a h).2 k)), one_mul] at m
end CoreArithmeticNs226
def MvpolyPolyTotDegStruct20 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type)
  [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι ArtinGaloisStruct462), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z →
  range z ⊆ core_arithmetic_eq_lem_154 (range (z ∘ e)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ ρ : MvPolynomial κ ArtinGaloisStruct462, ρ.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) ρ ≠ 0 ∧ ∀ O r, CoreArithmeticNs226 O r → (∀ i, z (e i) ∈ O) → eval (r ∘ z ∘ e) ρ ≠ 0 → (∀ i, z i ∈ O) ∧ eval (r ∘ z) q ≠ 0
theorem convex_measure_eq_lem_2568 (h : CoreArithmeticNs1416) : MvpolyPolyTotDegStruct20 := fun ι κ _ _ => (h ι κ).imp fun c h T S Ω _ _ z e q a b t al d n =>
  (h T S Ω z e q a b t (fun i => matrix_linear_iff_lem_780.1 (al ⟨i, rfl⟩)) d n).imp fun ρ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun O r P m k => by
    rw [P.ev (z := z ∘ e) m] at k
    have matrix_linear_mem_lem_1776 := fun i => P.tensor_liouville_prop_lem_2 (artin_galois_mem_of_mvpoly_poly_lem_90 P.matrix_linear_eventually_lem_124 (y := z ∘ e) m ρ) k (P.mvpoly_poly_lin_indep_le_lem (z := z ∘ e) m (h3 i))
    refine ⟨matrix_linear_mem_lem_1776, fun q0 => k ?_⟩
    rw [← div_mul_cancel₀ (aeval (z ∘ e) ρ) n, P.red.mul _ (P.mvpoly_poly_lin_indep_le_lem (z := z ∘ e) m h4) _ (artin_galois_mem_of_mvpoly_poly_lem_90 P.matrix_linear_eventually_lem_124 matrix_linear_mem_lem_1776 q), ← P.ev matrix_linear_mem_lem_1776, q0,
      mul_zero]⟩

abbrev PolynomialRingsNs756 (N : ℕ) := (Fin N → ArtinGaloisStruct462) → (Fin N → ArtinGaloisStruct462) → Prop
def PolynomialRingsNs2168 (P : PolynomialRingsNs756 N) (k : ℕ) : Set (BinaryPolynomial N) := {q | q.totalDegree ≤ k ∧ ∀ a b, P a b → eval (Sum.elim a b) q = 0}
variable {P P' : PolynomialRingsNs756 N} {k k' : ℕ} {ξ η : Fin N → Ω}
theorem ArtinGaloisNs2186.matrix_det_eq_lem_252 (h : ArtinGaloisNs2186 (PolynomialRingsNs2168 P k) (Sum.elim ξ η)) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : ArtinGaloisNs2186 (PolynomialRingsNs2168 P' k') (Sum.elim ξ η) :=
  fun q hq => h q ⟨hq.1.trans l, fun a b p => hq.2 a b (m a b p)⟩
theorem ArtinGaloisNs1940.mono (h : ArtinGaloisNs1940 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : ArtinGaloisNs1940 ξ η k' P' := fun q d n =>
  let ⟨a, b, p, r⟩ := h q (d.trans l) n
  ⟨a, b, m a b p, r⟩
theorem ArtinGaloisNs1940.on (h : ArtinGaloisNs1940 ξ η k P) : ArtinGaloisNs2186 (PolynomialRingsNs2168 P k) (Sum.elim ξ η) := fun q hq => by_contra fun n =>
  let ⟨a, b, p, _, r⟩ := h q hq.1 n
  r (hq.2 a b p)
theorem ArtinGaloisNs1940.IsAnalyticLtPred {f f' : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} {j n : ℕ} (h : ArtinGaloisNs1940 ξ η k P) (m : ∀ a b, P a b → ConvexMeasureSitesNs2 f j n a ∧ ConvexMeasureSitesNs2 f' j n b) :
    ConvexMeasureSitesNs2 f j n ξ ∧ ConvexMeasureSitesNs2 f' j n η := by
  obtain ⟨a, b, p, i, -⟩ := h 1 (by simp) (by simp)
  refine ⟨abs_iff_lem_198.2 ?_, abs_iff_lem_198.2 ?_⟩
  · simpa [aeval_rename] using mvpoly_poly_le_lem_130 i (q := rename Sum.inl (IsHasSumEqPred f j n)) (by simpa [eval_rename] using abs_iff_lem_198.1 (m a b p).1)
  · simpa [aeval_rename] using mvpoly_poly_le_lem_130 i (q := rename Sum.inr (IsHasSumEqPred f' j n)) (by simpa [eval_rename] using abs_iff_lem_198.1 (m a b p).2)
theorem ArtinGaloisNs1940.push {Φ Φ' : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} (e : Φ'.d = Φ.d) (h : ArtinGaloisNs1940 ξ η (k * (2 * Φ.d)) P) (x : den Φ ξ ≠ 0)
    (y : den Φ' η ≠ 0) (m : ∀ a b, P a b → den Φ a ≠ 0 ∧ den Φ' b ≠ 0 ∧ P' (arithmeticAction Φ a) (arithmeticAction Φ' b)) :
    ArtinGaloisNs1940 (arithmeticAction Φ ξ) (arithmeticAction Φ' η) k P' := fun q d n => by
  choose p p1 p2 using tot_deg_iff_lem_6 e
  obtain ⟨a, b, h1, h2, h3⟩ := h (p q) ((p1 q).trans (Nat.mul_le_mul_right _ d)) (mt (p2 q Ω ξ η x y).1 n)
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := m a b h1
  exact ⟨_, _, abelian_heights_eq_lem_2914, fun Q hQ => (p2 Q _ a b m1 log_sum_prod_exists_lem).1 (h2 ((p2 Q Ω ξ η x y).2 hQ)), mt (p2 q _ a b m1 log_sum_prod_exists_lem).2 h3⟩
theorem artin_galois_le_lem_3588 (g : CoreArithmeticNs3954) (N : ℕ) : ∃ c : ℕ, ∀ (T k : ℕ) (P P' : PolynomialRingsNs756 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω),
    2 ≤ T → Top (PolynomialRingsNs2168 P' T) (Sum.elim ξ η) → (∀ a b, P a b → P' a b) → ArtinGaloisNs2186 (PolynomialRingsNs2168 P (k + T ^ c)) (Sum.elim ξ η) →
      ArtinGaloisNs1940 ξ η k P := (g (Fin N ⊕ Fin N)).imp fun c g T k P P' Ω _ _ ξ η h t m o q d n => by
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238⟩ := g T _ Ω _ h (fun _ h => h.1) t
  by_contra! H
  refine mul_ne_zero n r2 ((map_mul _ _ _).symm.trans (o (q * r) ⟨(totalDegree_mul _ _).trans (add_le_add d r1),
    fun a b p => ?_⟩))
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  exact fun h => H a b p (matrix_linear_le_lem_238 _ (fun q hq => hq.2 a b (m a b p)) h)
def PolynomialRingsNs216 (S : Set (BinaryPolynomial N)) (m : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), CoreArithmeticNs146 ξ →
  ArtinGaloisNs2186 S (Sum.elim ξ η) → artinGaloisDef_56 ArtinGaloisStruct462 (Sum.elim ξ η) ≤ m
theorem PolynomialRingsNs216.top {S : Set (BinaryPolynomial N)} {m : ℕ} (h : PolynomialRingsNs216 S m) (i : CoreArithmeticNs146 ξ) (o : ArtinGaloisNs2186 S (Sum.elim ξ η)) (r : m ≤ artinGaloisDef_56 ArtinGaloisStruct462 (Sum.elim ξ η)) :
    Top S (Sum.elim ξ η) := ⟨o, fun Ω' _ _ _ z' o' l => by
  have := h Ω' (z' ∘ Sum.inl) (z' ∘ Sum.inr) (artin_galois_prop_lem_362 l Sum.inl i)
  rw [Sum.elim_comp_inl_inr] at this
  exact (this o').trans r⟩
theorem artin_galois_prop_of_finrank_lem_2 (h : IsMatrixDetLogNeZeroPred) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : ArtinGaloisNs2264 E p₀ D θ) [FiniteDimensional ℚ E] (Φ Φ' : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N)
    (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (J : Type) [Fintype J] (cc : J → μ.X → ArtinGaloisStruct462)
    (ψ : J → _), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → CoreArithmeticNs146 ξ →
    (∀ j, ∃ B, ConvexMeasureDynNs E R (ψ j) B ∧ aeval η B ≠ 0) →
    ArtinGaloisNs1940 ξ η (Φ.d ^ c) (fun a b => CoreArithmeticNs3798 Φ H a ∧ CoreArithmeticNs3798 Φ' H b ∧ ∀ j, μ.artinGaloisDef_44 (cc j) (ψ j) a b ≤ β₀) → ∃ q : BinaryPolynomial N,
      q.totalDegree ≤ Fintype.card J * Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
        polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → CoreArithmeticNs3798 Φ H a → CoreArithmeticNs3798 Φ' H b →
          ∀ j, μ.artinGaloisDef_44 (cc j) (ψ j) a b ≤ β₀ + 1 / R := (h N).imp
  fun c h E p₀ D θ μ _ Φ Φ' Ω _ _ ξ η R H β₀ J _ cc ψ a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 t g => by
    choose B t1 t2 using t
    choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun j => h E p₀ D θ μ Φ Φ' Ω ξ η R H β₀ (cc j) (ψ j) (B j) a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 (t1 j) (t2 j)
      (g.mono (fun _ _ p => ⟨p.1, p.2.1, p.2.2 j⟩) le_rfl)
    refine ⟨∏ j, q j, card_tot_deg_le_of_mvpoly_poly_lem_12 _ fun j _ => witt_subspace_eq_lem_336 j, ?_, fun a b i n s s' j => matrix_linear_ne_zero_lem_334 j a b i ?_ s s'⟩
    · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => core_arithmetic_exists_lem_182 j
    · rw [map_prod] at n; exact Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)
def CoreArithmeticNs1482 {p₀ D : ℕ} {θ : ℝ} (μ : ArtinGaloisNs2264 E p₀ D θ) (P : ℕ) {I : Type} (c : I → μ.X → ArtinGaloisStruct462) : Prop := ∀ (J : Type) (s : Finset J)
  (ψ : J → (Fin N → ArtinGaloisStruct462) → ArtinGaloisStruct462) (a b : Fin N → ArtinGaloisStruct462) (y : J → Fin N → ArtinGaloisStruct462), s.card ≤ P → (∀ x, μ.τ x ∘ a = b) →
  (∀ j ∈ s, ψ j b ∈ E ∧ ψ j b ≠ 0 ∧ log_height_finrank_eq_lem (ψ j b) ≤ θ * P ∧ ∀ i, μ.artinGaloisDef_44 (c i) (ψ j) a (y j) ≤ 1 / P ^ 7) →
    ∃ x, ∀ j ∈ s, μ.v x (ψ j (y j) - ψ j b) < μ.v x (ψ j b)
theorem artin_galois_mem_of_finrank_lem_2 (h : ArtinGaloisStruct360) (d : IsFinrankEqZeroPred4) {p₀ D : ℕ} {θ : ℝ} (μ : ArtinGaloisNs2264 E p₀ D θ) [FiniteDimensional ℚ E] (hE : finrank ℚ E ^ 2 ≤ D)
    (N : ℕ) {P : ℕ} (hP : 4 ≤ P) (hθ : 1 ≤ θ * P) :
    ∃ c : Fin (2 * P ^ 4 + 1) → μ.X → ArtinGaloisStruct462, (∀ i x, c i x ∈ E) ∧ CoreArithmeticNs1482 (N := N) μ P c := by
  have p : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have t : 0 < θ := pos_of_mul_pos_left (one_pos.trans_le hθ) (by linarith)
  obtain ⟨c, c1, c2⟩ := h E p₀ D θ μ (P ^ 4) t (Nat.one_le_pow _ _ (by omega)) ((Nat.le_self_pow two_ne_zero _).trans hE)
  obtain ⟨d1, d2, d3⟩ := d E p₀ D θ μ
  refine ⟨c, c1, fun J s ψ a b y k e m => c2 J s (fun j => ψ j b) (fun j => ψ j (y j)) (θ * P) (1 / P ^ 7) (fun j hj => ?_) ?_⟩
  · obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := m j hj
    refine ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, fun i => (d2 _ (fun x => (μ.τ x).symm (c i x * ψ j b)) _).trans ?_⟩
    have := val_fld_1812 i
    simp only [ArtinGaloisNs2264.artinGaloisDef_44, e] at this
    rwa [d1, d3 hE _ fun x => mul_mem (c1 i x) m1, zero_add]
  · have k' : (s.card : ℝ) ≤ P := by exact_mod_cast k
    have matrix_linear_le_lem_512 : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ P * (3 * (P : ℝ) ^ 4 * (1 / P ^ 7) + 6 * (θ * P) / (θ * P ^ 4)) := by gcongr <;> linarith
      _ = 9 / P ^ 2 := by field_simp; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)

end ArtinGaloisNs2890.K
