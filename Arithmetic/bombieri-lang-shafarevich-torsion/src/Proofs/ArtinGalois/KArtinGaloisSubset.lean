import Proofs.ArtinGalois.KCoreArithmeticEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
theorem artin_galois_subset_lem_20 (dom : MatrixLinearNs1186) [IsAlgClosed Ω] {f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} {j n : ℕ} {a : Fin N → Ω} (h : ConvexMeasureSitesNs2 f j n a) :
    range a ⊆ core_arithmetic_eq_lem_154 (range (abelian_heights_le_lem_94 f j a n)) := by
  rintro _ ⟨l, rfl⟩; exact matrix_linear_iff_lem_780.2 (h.mvpoly_poly_tot_deg_ne_zero_lem.2 ▸ dom N _ Ω a h.mvpoly_poly_tot_deg_ne_zero_lem.1 l)
theorem artin_galois_subset_lem_4 {ξ η val_fld_48 η' : Fin N → Ω} (a : range ξ ⊆ core_arithmetic_eq_lem_154 (range val_fld_48)) (b : range η ⊆ core_arithmetic_eq_lem_154 (range η')) :
    range (Sum.elim ξ η) ⊆ core_arithmetic_eq_lem_154 (range (Sum.elim val_fld_48 η')) := by
  rw [Sum.elim_range, Sum.elim_range]
  exact union_subset (a.trans (matrix_linear_subset_lem_88 subset_union_left)) (b.trans (matrix_linear_subset_lem_88 subset_union_right))
theorem artin_galois_mem_lem_420 (fix : ArtinGaloisStruct484) [IsAlgClosed Ω] (F : IntermediateField ArtinGaloisStruct462 Ω) {g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} {x y : Fin N → Ω}
    (H : ∀ y', y' ≠ y → polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim x y') = polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim x y) → arithmeticAction g y' ≠ arithmeticAction g y) (m1 : ∀ l, x l ∈ F)
    (log_sum_prod_exists_lem : ∀ l, arithmeticAction g y l ∈ F) {l} (al : IsAlgebraic F (y l)) : y l ∈ F := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 F).injective
  obtain ⟨u, hu⟩ := fix F Ω _ al fun τ => by_contra fun n => by
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[ArtinGaloisStruct462] Ω, ∀ a, φ a = τ a := ⟨(τ.restrictScalars ArtinGaloisStruct462).toAlgHom, fun _ => rfl⟩
    have e : ∀ a ∈ F, φ a = a := fun a ha => (hφ a).trans (τ.commutes ⟨a, ha⟩)
    refine H (φ ∘ y) (fun k => n ((hφ _).symm.trans (congrFun k l))) ?_ (funext fun s => .trans ?_ (e _ (log_sum_prod_exists_lem s)))
    · rw [← ideal_mem_lem_218 φ (Sum.elim x y), Sum.comp_elim, show φ ∘ x = x from funext fun s => e _ (m1 s)]
    · simp only [arithmeticAction, den, ← ideal_eq_zero_lem_10, schemes_curves_eq_of_mvpoly_poly_lem, map_div₀]
  exact hu ▸ u.2
theorem artin_galois_ne_lem_2 (deg : IsArtinGaloisExistsPred578) (dom : MatrixLinearNs1186) (fix : ArtinGaloisStruct484) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (f f' : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N)
    (j a : ℕ) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), 2 ≤ T → PolynomialRingsLemmasNs S T → ConvexMeasureSitesNs2 f j a ξ →
    ConvexMeasureSitesNs2 f' j a η → Top S (Sum.elim (abelian_heights_le_lem_94 f j ξ a) (abelian_heights_le_lem_94 f' j η a)) → N < artinGaloisDef_56 ArtinGaloisStruct462 (Sum.elim (abelian_heights_le_lem_94 f j ξ a) (abelian_heights_le_lem_94 f' j η a)) →
    T ^ c < (mvpoly_poly_tot_deg_ne_zero_lem f' j a).d → ∃ i < a, ∃ η' : Fin N → Ω, η' ≠ abelian_heights_le_lem_94 f' j η i ∧
      polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim (abelian_heights_le_lem_94 f j ξ i) η') = polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim (abelian_heights_le_lem_94 f j ξ i) (abelian_heights_le_lem_94 f' j η i)) ∧
      arithmeticAction (f' (j + i)) η' = arithmeticAction (f' (j + i)) (abelian_heights_le_lem_94 f' j η i) := (deg N).imp fun c deg T S f f' j a Ω _ _ _ ξ η h d o o' t r lt => by
  by_contra! H
  have IsMatrixLinearLePred76 : ∀ {x : Fin N → Ω} l, x l ∈ IntermediateField.adjoin ArtinGaloisStruct462 (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inr ⟨l, rfl⟩)
  have h_step_hyp_62088 : ∀ {x : Fin N → Ω} l, ξ l ∈ IntermediateField.adjoin ArtinGaloisStruct462 (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inl ⟨l, rfl⟩)
  have step : ∀ i < a, ∀ l, abelian_heights_le_lem_94 f' j η i l ∈ IntermediateField.adjoin ArtinGaloisStruct462 (range ξ ∪ range (abelian_heights_le_lem_94 f' j η (i + 1))) := by
    exact fun i hi l => artin_galois_mem_lem_420 fix _ (H i hi) (mvpoly_poly_abs_ne_zero_lem_6 h_step_hyp_62088 f j i) IsMatrixLinearLePred76 (IntermediateField.isAlgebraic_adjoin_iff.2
      (matrix_linear_iff_lem_780.1 (matrix_linear_subset_lem_88 subset_union_right (matrix_linear_iff_lem_780.2 (dom N _ Ω _ (o' i hi) l)))))
  have all : ∀ t ≤ a, ∀ l, η l ∈ IntermediateField.adjoin ArtinGaloisStruct462 (range ξ ∪ range (abelian_heights_le_lem_94 f' j η t)) := fun t => by
    induction t with
    | zero => exact fun _ => IsMatrixLinearLePred76
    | succ t ih => exact fun ht l => IntermediateField.adjoin_le_iff.2 (union_subset (range_subset_iff.2 h_step_hyp_62088)
        (range_subset_iff.2 (step t ht))) (ih (by omega) l)
  refine lt.not_ge (deg T S _ Ω (abelian_heights_le_lem_94 f j ξ a) η (IntermediateField.adjoin ArtinGaloisStruct462 (range ξ)) h d o'.mvpoly_poly_tot_deg_ne_zero_lem.1 (o'.mvpoly_poly_tot_deg_ne_zero_lem.2 ▸ t)
    (mvpoly_poly_abs_ne_zero_lem_6 (fun l => IntermediateField.subset_adjoin _ _ (mem_range_self l)) f j a)
    (fun x hx => matrix_linear_iff_lem_780.1 (artin_galois_subset_lem_14 (artin_galois_subset_lem_20 dom o) (matrix_linear_subset_lem_32 hx))) ?_ ?_)
  · rw [o'.mvpoly_poly_tot_deg_ne_zero_lem.2, ← IntermediateField.adjoin_union]; exact all a le_rfl
  · rw [o'.mvpoly_poly_tot_deg_ne_zero_lem.2]
    by_contra! k
    refine r.not_ge ((card_ncard_le_lem_4 (z' := abelian_heights_le_lem_94 f j ξ a) ?_).trans (by simpa using card_ncard_iff_lem (abelian_heights_le_lem_94 f j ξ a)))
    rw [Sum.elim_range]
    exact union_subset (polynomial_rings_iff_lem_288 _) (range_subset_iff.2 fun l => matrix_linear_iff_lem_780.2 (k l))
def rel (g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (l : Fin N) : MvPolynomial ((Fin N ⊕ Fin N) ⊕ Fin N) ArtinGaloisStruct462 :=
  rename (Sum.inl ∘ Sum.inr) (polynomialRingsDef_188 g l.succ) * rename Sum.inr (polynomialRingsDef_188 g 0) -
    rename (Sum.inl ∘ Sum.inr) (polynomialRingsDef_188 g 0) * rename Sum.inr (polynomialRingsDef_188 g l.succ)
theorem artin_galois_iff_lem_188 {g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (a : den g (z ∘ Sum.inl ∘ Sum.inr) ≠ 0)
    (b : den g (z ∘ Sum.inr) ≠ 0) : (∀ l, aeval z (rel g l) = 0) ↔ arithmeticAction g (z ∘ Sum.inl ∘ Sum.inr) = arithmeticAction g (z ∘ Sum.inr) := by
  simp only [rel, map_sub, map_mul, aeval_rename, ideal_eq_zero_lem_10, funext_iff, arithmeticAction, div_eq_div_iff a b, sub_eq_zero]
  exact forall_congr' fun l => Eq.congr_right (mul_comm _ _)
theorem artin_galois_ne_zero_lem_238 {ι Ω' : Type} [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : polyIdealPrimeDef ArtinGaloisStruct462 z' ≤ polyIdealPrimeDef ArtinGaloisStruct462 z)
    (e : Fin N → ι) {g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} (k : den g (z ∘ e) ≠ 0) : den g (z' ∘ e) ≠ 0 := by
  rw [den, ← ideal_eq_zero_lem_10, ← aeval_rename] at k ⊢
  exact fun n => k (h n)
theorem artin_galois_le_lem_384 {ι κ Ω' : Type} [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : polyIdealPrimeDef ArtinGaloisStruct462 z' ≤ polyIdealPrimeDef ArtinGaloisStruct462 z)
    (e : κ → ι) : polyIdealPrimeDef ArtinGaloisStruct462 (z' ∘ e) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (z ∘ e) := fun q hq =>
  (aeval_rename e z q).symm.trans (h ((aeval_rename e z' q).trans hq))
theorem artin_galois_subset_lem_26 (dom : MatrixLinearNs1186) [IsAlgClosed Ω] {g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (b : den g (z ∘ Sum.inr) ≠ 0)
    (e : arithmeticAction g (z ∘ Sum.inl ∘ Sum.inr) = arithmeticAction g (z ∘ Sum.inr)) : range z ⊆ core_arithmetic_eq_lem_154 (range (z ∘ Sum.inl)) := by
  rintro _ ⟨i | l, rfl⟩
  · exact polynomial_rings_iff_lem_288 _ ⟨i, rfl⟩
  · exact artin_galois_subset_lem_14 (range_subset_iff.2 fun s => matrix_linear_subset_lem_32 (e ▸ mvpoly_poly_abs_ne_zero_lem_6 (a := z ∘ Sum.inl ∘ Sum.inr)
      (fun s => IntermediateField.subset_adjoin _ _ (mem_range_self (f := z ∘ Sum.inl) (.inr s))) (fun _ => g) 0 1 s)) (matrix_linear_iff_lem_780.2 (dom N g Ω _ b l))
theorem tot_deg_ne_zero_lem (int : MvpolyPolyTotDegStruct20) (dom : MatrixLinearNs1186) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type)
    [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (ξ η η' : Fin N → Ω) (q : BinaryPolynomial N), 2 ≤ T → PolynomialRingsLemmasNs S T →
    q.totalDegree + 2 * g.d ≤ T → Top S (Sum.elim ξ η) → den g η ≠ 0 → η' ≠ η →
    polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η') = polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) → arithmeticAction g η' = arithmeticAction g η → aeval (Sum.elim ξ η) q ≠ 0 → ∃ ρ : BinaryPolynomial N,
      ρ.totalDegree ≤ T ^ c ∧ aeval (Sum.elim ξ η) ρ ≠ 0 ∧ ∀ a b, polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) →
        eval (Sum.elim a b) ρ ≠ 0 → den g b ≠ 0 → ∃ b', b' ≠ b ∧ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b') ∧
          eval (Sum.elim a b') q ≠ 0 ∧ den g b' ≠ 0 ∧ arithmeticAction g b = arithmeticAction g b' :=
  (int ((Fin N ⊕ Fin N) ⊕ Fin N) (Fin N ⊕ Fin N)).imp fun c int T S g Ω _ _ _ ξ η η' q h d dq t y ne i e n => by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  have y' : den g η' ≠ 0 := artin_galois_ne_zero_lem_238 i.le Sum.inr y
  have ev : ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] (x y y' : Fin N → K), aeval (Sum.elim (Sum.elim x y) y')
      (rename (Sum.map Sum.inl id) q * rename Sum.inr (polynomialRingsDef_188 g 0) * (X (.inr l) - X (.inl (.inr l)))) =
        aeval (Sum.elim x y') q * den g y' * (y' l - y l) := fun K _ _ x y y' => by
    simp [aeval_rename, Sum.elim_comp_map, ideal_eq_zero_lem_10, den]
  have abelianHeightsDef_526 := (artin_galois_iff_lem_188 (z := Sum.elim (Sum.elim ξ η) η') y y').2 e.symm
  obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := int T (rename Sum.inl '' S ∪ range (rel g)) Ω (Sum.elim (Sum.elim ξ η) η') Sum.inl _ h (by
      rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩)
      · exact (totalDegree_rename_le _ _).trans (d p hp)
      · exact (totalDegree_sub _ _).trans ((max_le (tot_deg_le_lem_20 (tot_deg_le_lem_70 _ _) (tot_deg_le_lem_70 _ _) _ _)
          (tot_deg_le_lem_20 (tot_deg_le_lem_70 _ _) (tot_deg_le_lem_70 _ _) _ _)).trans (by omega)))
    ⟨by rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩); exacts [(aeval_rename _ _ _).trans (t.1 p hp), abelianHeightsDef_526 s], fun Ω' _ _ _ z o k =>
      (card_ncard_le_lem_4 (artin_galois_subset_lem_26 dom (artin_galois_ne_zero_lem_238 k Sum.inr y') ((artin_galois_iff_lem_188 (artin_galois_ne_zero_lem_238 k (Sum.inl ∘ Sum.inr) y) (artin_galois_ne_zero_lem_238 k Sum.inr y')).1
        fun s => o _ (.inr ⟨s, rfl⟩)))).trans ((t.2 Ω' _ (fun p hp => (aeval_rename _ _ _).symm.trans
          (o _ (.inl ⟨p, hp, rfl⟩))) (artin_galois_le_lem_384 k Sum.inl)).trans (card_ncard_le_lem_4 ((range_comp_subset_range Sum.inl (Sum.elim (Sum.elim ξ η) η')).trans (polynomial_rings_iff_lem_288 _))))⟩
    (artin_galois_subset_lem_26 dom (z := Sum.elim (Sum.elim ξ η) η') y' e.symm) (le_trans ((totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ q) ((totalDegree_rename_le _ _).trans (tot_deg_le_lem_70 g 0))))
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)))) (by have := g.d_pos; omega))
    ((ev Ω ξ η η').trans_ne (mul_ne_zero (mul_ne_zero (fun k => n (i.le k)) y') (sub_ne_zero.2 hl)))
  refine ⟨ρ, r1, r2, fun a b j k cont_sum_eq_lem_2 => ?_⟩
  obtain ⟨O, r, P, m, e'⟩ := mvpoly_poly_exists_lem_142 j
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_le_lem_238 O r P m (by rwa [← e'] at k)
  have matrix_linear_mem_lem_616 := P.polyIdealPrimeDef matrix_linear_mem_lem_1776
  have matrix_linear_eq_lem_13958 : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  rw [Sum.comp_elim, e'] at matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
  have polynomialRingsDef_754 := (ev ArtinGaloisStruct462 a b (r ∘ η')).symm.trans_ne matrix_linear_ne_zero_lem_38
  have h_step_hyp_15942 := right_ne_zero_of_mul (left_ne_zero_of_mul polynomialRingsDef_754)
  exact ⟨r ∘ η', fun k => right_ne_zero_of_mul polynomialRingsDef_754 (by rw [k, sub_self]), i ▸ matrix_linear_eq_lem_13958 ▸ P.artin_galois_le_lem_664 (fun s => m (.inl s)) fun s => matrix_linear_mem_lem_1776 (.inr s),
    left_ne_zero_of_mul (left_ne_zero_of_mul polynomialRingsDef_754), h_step_hyp_15942, (artin_galois_iff_lem_188 (z := Sum.elim (Sum.elim a b) (r ∘ η')) cont_sum_eq_lem_2 h_step_hyp_15942).1 fun s => matrix_linear_mem_lem_616 (abelianHeightsDef_526 s)⟩

end ArtinGaloisNs2890.K
