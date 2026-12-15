import Proofs.PolynomialRings.KPolynomialRingsLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
variable {N : ℕ} {ι Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {E : IntermediateField ℚ ArtinGaloisStruct462}
def SchemesCurvesNs450 (E : IntermediateField ℚ ArtinGaloisStruct462) (g : Ω ≃+* Ω) : Prop := ∀ c ∈ E, g (algebraMap ArtinGaloisStruct462 Ω c) = algebraMap ArtinGaloisStruct462 Ω c
theorem ArtinGaloisNs1956.polynomial_rings_eq_lem_90 {P : PolynomialRingsNs756 N} {k : ℕ} {ξ η : Fin N → Ω} (hP : ∀ a b, P a b → ∀ l, a l ∈ E ∧ b l ∈ E) {g : Ω ≃+* Ω} (hg : SchemesCurvesNs450 E g)
    (h : ArtinGaloisNs1956 P k ξ η) : ArtinGaloisNs1956 P k (g ∘ ξ) (g ∘ η) := by
  obtain ⟨g₀, e⟩ : ∃ g₀ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462, ∀ c, algebraMap ArtinGaloisStruct462 Ω (g₀ c) = g.symm (algebraMap ArtinGaloisStruct462 Ω c) := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 Ω).injective
    haveI : IsScalarTower ℚ ArtinGaloisStruct462 Ω := .of_algebraMap_eq' (RingHom.ext_rat _ _)
    let g' : Ω ≃ₐ[ℚ] Ω := { g.symm with commutes' := fun q => by simp }
    exact ⟨g'.restrictNormal ArtinGaloisStruct462, g'.restrictNormal_commutes ArtinGaloisStruct462⟩
  have ev : ∀ {ι : Type} (z : ι → Ω) (q : MvPolynomial ι ArtinGaloisStruct462), aeval (g ∘ z) q = g (aeval z (map g₀ q)) := fun z q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q a b => simp [a, b]
    | mul_X p i a => simp [a]
  have i : ∀ x : Fin N → Ω, CoreArithmeticNs146 x → CoreArithmeticNs146 (g ∘ x) := fun x h => algebraicIndependent_iff.2 fun q hq =>
    map_injective g₀ g₀.injective ((algebraicIndependent_iff.1 h _ (by simpa [ev] using hq)).trans (map_zero _).symm)
  refine ⟨i _ h.1, i _ h.2.1, fun q hq => ?_⟩
  rw [← Sum.comp_elim, ev, h.2.2 _ ⟨(Finset.sup_mono (support_map_subset _ _)).trans hq.1, fun a b p => ?_⟩, map_zero]
  have : g₀ ∘ Sum.elim a b = Sum.elim a b := funext fun s => (algebraMap ArtinGaloisStruct462 Ω).injective
    ((e _).trans (g.symm_apply_eq.2 (hg _ (by rcases s with l | l; exacts [(hP a b p l).1, (hP a b p l).2])).symm))
  rw [← this, eval_map, ← eval₂_comp, hq.2 a b p, map_zero]
theorem artin_galois_mem_lem_684 (fix : ArtinGaloisStruct484) [IsAlgClosed Ω] {x : ι → Ω} {s : Ω} (al : IsAlgebraic (IntermediateField.adjoin ArtinGaloisStruct462 (range x)) s)
    (h : ∀ g : Ω ≃+* Ω, SchemesCurvesNs450 E g → g ∘ x = x → g s = s) : s ∈ IntermediateField.adjoin ArtinGaloisStruct462 (range x) := by
  haveI := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (range x))).injective
  obtain ⟨u, hu⟩ := fix _ Ω _ al fun τ => h τ.toRingEquiv (fun c _ => τ.commutes (algebraMap ArtinGaloisStruct462 _ c))
    (funext fun l => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (mem_range_self l)⟩)
  exact hu ▸ u.2
theorem artin_galois_prop_of_mvpoly_poly_lem_138 [Fintype ι] (z : ι → Ω) {p : MvPolynomial ι ArtinGaloisStruct462} {D : ℕ} (h : p.totalDegree ≤ D) :
    CoreArithmeticNs1650 ArtinGaloisStruct462 z D (aeval z p) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine O.valuation.map_sum_le fun m hm => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (b := max 1 (valDef_34 O z)) (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i))
      (Finset.mem_univ i))) _))).trans ?_
  rw [one_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hm).trans h)
theorem val_exists_lem (int : CoreArithmeticNs1416) (fix : ArtinGaloisStruct484) (artin_galois_exists_lem_598 : IsTotDegExistsPred4) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (E : IntermediateField ℚ ArtinGaloisStruct462)
    (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (ξ h_eq_hyp_66 : Fin N → Ω) (C : Finset (Fin N → Ω)) (l : Fin N), 2 ≤ T →
    PolynomialRingsLemmasNs S T → PolynomialRingsNs216 S N → CoreArithmeticNs146 ξ → h_eq_hyp_66 ∈ C → C.card ≤ T → (∀ η ∈ C, CoreArithmeticNs146 η ∧ ArtinGaloisNs2186 S (Sum.elim ξ η)) →
    (∀ g : Ω ≃+* Ω, SchemesCurvesNs450 E g → g ∘ h_eq_hyp_66 ∈ C → ∀ η ∈ C, g ∘ η ∈ C) → ∃ A B : PolynomialRingsNs244 N, ArtinGaloisNs2824 E A ∧ ArtinGaloisNs2824 E B ∧ B ≠ 0 ∧
      A.totalDegree ≤ T ^ c ∧ B.totalDegree ≤ T ^ c ∧ ∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A := by
  classical
  obtain ⟨c, int⟩ := int (Fin 4 × Fin N) (Fin N)
  refine ⟨c + 2, fun T S E Ω _ _ _ ξ h_eq_hyp_66 C l h d core_arithmetic_eq_lem_15176 i m cd hC st => ?_⟩
  obtain ⟨i0, artin_galois_eq_lem_252⟩ := hC _ m
  have eq : ∀ g : Ω ≃+* Ω, SchemesCurvesNs450 E g → g ∘ h_eq_hyp_66 ∈ C → g (∑ η ∈ C, (h_eq_hyp_66 l - η l)) = ∑ η ∈ C, (g (h_eq_hyp_66 l) - η l) := fun g a b => by
    have j : Function.Injective fun η : Fin N → Ω => g ∘ η := g.injective.comp_left
    have := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (st g a b)) (Finset.card_image_of_injective C j).ge
    conv_rhs => rw [← this, Finset.sum_image j.injOn]
    simp
  have fx : ∀ g : Ω ≃+* Ω, SchemesCurvesNs450 E g → g ∘ h_eq_hyp_66 = h_eq_hyp_66 → g (∑ η ∈ C, (h_eq_hyp_66 l - η l)) = ∑ η ∈ C, (h_eq_hyp_66 l - η l) := fun g a b => by
    rw [eq g a (b.symm ▸ m), show g (h_eq_hyp_66 l) = h_eq_hyp_66 l from congrFun b l]
  have : ∀ η ∈ C, ∃ r : PolynomialRingsNs244 N, r.totalDegree ≤ T ^ c ∧ aeval h_eq_hyp_66 r ≠ 0 ∧ CoreArithmeticNs1650 ArtinGaloisStruct462 h_eq_hyp_66 (T ^ c) (aeval h_eq_hyp_66 r * (h_eq_hyp_66 l - η l)) := by
    intro η hη
    have o : ArtinGaloisNs2186 (PolynomialRingsNs136 S) (polynomialRingsDef_754 ξ h_eq_hyp_66 ξ η) := polynomial_rings_iff_lem_458.2 ⟨artin_galois_eq_lem_252, artin_galois_eq_lem_252, (hC η hη).2⟩
    have j := polynomial_rings_le_lem_910 i i0 i (hC η hη).1
    obtain ⟨r, r1, r2, matrix_linear_le_lem_238, -⟩ := int T _ Ω _ (Prod.mk 1) 1 h (tot_deg_abs_lt_lem d) (polynomial_rings_le_lem_1808 core_arithmetic_eq_lem_15176 j o)
      (fun s => matrix_linear_iff_lem_780.1 (polynomial_rings_subset_lem_10 core_arithmetic_eq_lem_15176 j o 1 ⟨s, rfl⟩)) (by simp) (by simp)
    exact ⟨r, r1, r2, fun O hO => by rw [mul_sub]; exact O.valuation.map_sub_le (matrix_linear_le_lem_238 (1, l) O hO) (matrix_linear_le_lem_238 (3, l) O hO)⟩
  choose! r r1 r2 matrix_linear_le_lem_238 using this
  have al : ∀ η ∈ C, IsIntegral (IntermediateField.adjoin ArtinGaloisStruct462 (range h_eq_hyp_66)) (η l) := fun η hη =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (matrix_linear_iff_lem_780.1 (((core_arithmetic_eq_lem_15176.eq i (hC η hη).1 (hC η hη).2).trans
      (core_arithmetic_eq_lem_15176.eq i i0 artin_galois_eq_lem_252).symm).le (polynomial_rings_iff_lem_288 _ ⟨l, rfl⟩)))).isIntegral
  have dp : ∀ s ⊆ C, (∏ η ∈ s, r η).totalDegree ≤ T ^ (c + 1) := fun s hs => (card_tot_deg_le_of_mvpoly_poly_lem_12 s fun η hη => r1 η (hs hη)).trans
    (core_arithmetic_eq_lem_826 h ((Finset.card_le_card hs).trans (cd.trans (pow_one T).ge)) le_rfl (by omega))
  obtain ⟨A, a1, a2⟩ := mvpoly_poly_le_of_val_lem i0 (e := T ^ (c + 1) + T ^ c) (mul_mem (polynomial_rings_mem_of_mvpoly_poly_lem_102 (fun l =>
    IntermediateField.subset_adjoin _ _ (mem_range_self l)) (∏ η ∈ C, r η)) (artin_galois_mem_lem_684 fix
      (IsIntegral.sum _ fun η hη => (al _ m).sub (al η hη)).isAlgebraic fx)) fun O hO => by
    rw [Finset.mul_sum]
    refine O.valuation.map_sum_le fun η hη => ?_
    rw [← Finset.prod_erase_mul C r hη, map_mul (aeval h_eq_hyp_66), mul_assoc, map_mul, pow_add]
    exact mul_le_mul' (artin_galois_prop_of_mvpoly_poly_lem_138 h_eq_hyp_66 (dp _ (C.erase_subset η)) O hO) (matrix_linear_le_lem_238 η hη O hO)
  obtain ⟨A', B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := artin_galois_exists_lem_598 N E Ω h_eq_hyp_66 _ A _ (T ^ (c + 2)) i0
    (Finset.prod_ne_zero_iff.2 fun η hη => polynomial_rings_exists_of_mvpoly_poly_lem_62 (r2 η hη)) (a1.trans (core_arithmetic_eq_lem_15122 h le_rfl le_rfl (by omega)))
    ((dp C subset_rfl).trans (polynomial_rings_le_lem_388 h (by omega))) a2.symm fun g a b => fx g a (funext b)
  refine ⟨A', B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, fun η₁ hη => ?_⟩
  have z : ∀ x : Fin N → Ω, CoreArithmeticNs146 x → polyIdealPrimeDef ArtinGaloisStruct462 x = ⊥ := fun x k => (RingHom.injective_iff_ker_eq_bot _).1 k
  obtain ⟨τ, rfl⟩ := polynomial_rings_eq_lem_90 ((z _ i0).trans (z _ (hC _ hη).1).symm)
  have := congrArg τ val_fld_2500
  rw [map_mul, show τ (∑ η ∈ C, (h_eq_hyp_66 l - η l)) = _ from eq τ.toRingEquiv (fun c _ => τ.commutes c) hη] at this
  exact (congrArg (· * _) (schemes_curves_eq_of_mvpoly_poly_lem τ.toAlgHom h_eq_hyp_66 B')).trans (this.trans (schemes_curves_eq_of_mvpoly_poly_lem τ.toAlgHom h_eq_hyp_66 A').symm)
theorem CoreArithmeticNs226.core_arithmetic_prop_lem_8 {O : ValuationSubring Ω} {r : Ω → ArtinGaloisStruct462} (P : CoreArithmeticNs226 O r) {J : Type} (s : Finset J) {u : Ω} {t : J → Ω} (h : u ∈ O)
    (k : ∀ j ∈ s, t j ∈ O) : r (∑ j ∈ s, (u - t j)) = ∑ j ∈ s, (r u - r (t j)) := by
  induction s using Finset.cons_induction with
  | empty => exact P.mvpoly_poly_eq_lem_20
  | cons j s _ ih =>
    rw [Finset.forall_mem_cons] at k
    have := P.red.add _ (sub_mem h k.1) _ k.1
    rw [sub_add_cancel] at this
    rw [Finset.sum_cons, Finset.sum_cons, P.red.add _ (sub_mem h k.1) _ (sum_mem fun j m => sub_mem h (k.2 j m)), ih k.2,
      eq_sub_of_add_eq this.symm]
theorem fin (int : MvpolyPolyTotDegStruct20) (hq : PolynomialRingsStruct318) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : ArtinGaloisNs2264 E p₀ D θ) (P T : ℕ) (I : Type) (cc : I → μ.X → ArtinGaloisStruct462)
    (S : Set (BinaryPolynomial N)) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (ξ h_eq_hyp_66 : Fin N → Ω) (C : Finset (Fin N → Ω))
    (l : Fin N) (A B : PolynomialRingsNs244 N) (Dg : PolynomialRingsNs756 N) (H : ℝ), 2 ≤ T → PolynomialRingsLemmasNs S T → PolynomialRingsNs216 S N → CoreArithmeticNs146 ξ → h_eq_hyp_66 ∈ C → C.card ≤ T → C.card ≤ P →
    C.card ≤ p₀ → C.card * (2 * H + 2) ≤ θ * P → CoreArithmeticNs1482 (N := N) μ P cc → ArtinGaloisNs2824 E A → ArtinGaloisNs2824 E B → A.totalDegree ≤ T →
    (∀ a b, Dg a b → (∀ x, μ.τ x ∘ a = b) ∧ ∀ l, b l ∈ E) → ArtinGaloisNs1940 ξ h_eq_hyp_66 (T ^ c) Dg →
    (∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A) → (∀ η ∈ C, CoreArithmeticNs146 η ∧ ArtinGaloisNs2186 S (Sum.elim ξ η) ∧
      CoreArithmeticStepNs2 ξ η T fun a b => eval b B ≠ 0 ∧ ((∃ b₀, Dg a b₀) → computable_eq_lem_34 b ≤ H ∧
        ∀ i, μ.artinGaloisDef_44 (cc i) (fun y => eval y A / eval y B) a b ≤ 1 / P ^ 7)) → A = 0 := by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + 2, fun E p₀ D θ μ P T I cc S Ω _ _ _ ξ h_eq_hyp_66 C l A B Dg H h d core_arithmetic_eq_lem_15176 i m c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 core_arithmetic_ne_zero_lem_632 h_step_hyp_42044 h_step_hyp_28960 dA dg g e hC =>
    by_contra fun n => ?_⟩
  have : ∀ η ∈ C, ∃ ρ : PolynomialRingsNs244 N, ρ.totalDegree ≤ T ^ c ∧ aeval ξ ρ ≠ 0 ∧ ∀ O r, CoreArithmeticNs226 O r → (∀ l, ξ l ∈ O) → eval (r ∘ ξ) ρ ≠ 0 →
      (∀ l, η l ∈ O) ∧ eval (r ∘ η) B ≠ 0 ∧ ((∃ b₀, Dg (r ∘ ξ) b₀) → computable_eq_lem_34 (r ∘ η) ≤ H ∧
        ∀ i, μ.artinGaloisDef_44 (cc i) (fun y => eval y A / eval y B) (r ∘ ξ) (r ∘ η) ≤ 1 / P ^ 7) := fun η hη => by
    obtain ⟨-, o, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := hC η hη
    obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := int T S Ω _ Sum.inl q h d (core_arithmetic_eq_lem_15176.polynomial_rings_eq_lem_882 i o) (artin_galois_subset_lem_12 i (matrix_linear_iff_lem_120 ξ η) (core_arithmetic_eq_lem_15176 Ω ξ η i o)) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    refine ⟨ρ, r1, r2, fun O r P a b => ?_⟩
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_le_lem_238 O r P a b
    rw [Sum.comp_elim] at matrix_linear_ne_zero_lem_38
    exact ⟨fun l => matrix_linear_mem_lem_1776 (.inr l), matrix_linear_ne_zero_lem_334 _ _ (P.artin_galois_le_lem_664 a fun l => matrix_linear_mem_lem_1776 (.inr l)) matrix_linear_ne_zero_lem_38⟩
  choose! ρ r1 r2 matrix_linear_le_lem_238 using this
  obtain ⟨a, b, p, j, k⟩ := g (rename Sum.inl (∏ η ∈ C, ρ η) * rename Sum.inr A) ((totalDegree_mul _ _).trans (core_arithmetic_eq_lem_15122 h
    ((totalDegree_rename_le _ _).trans ((card_tot_deg_le_of_mvpoly_poly_lem_12 C r1).trans (core_arithmetic_eq_lem_826 h (c1.trans (pow_one T).ge) le_rfl le_rfl)))
    ((totalDegree_rename_le _ _).trans (dA.trans (pow_one T).ge)) (by omega))) (by
      rw [map_mul, aeval_rename, aeval_rename, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 r2) (mt (algebraicIndependent_iff.1 (hC _ m).1 A) n))
  obtain ⟨O, r, Q, z, e'⟩ := mvpoly_poly_exists_lem_142 j
  obtain rfl : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  obtain rfl : r ∘ h_eq_hyp_66 = b := congrArg (· ∘ Sum.inr) e'
  rw [map_mul, eval_rename, eval_rename, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at k
  have y := fun η hη => matrix_linear_le_lem_238 η hη O r Q (fun l => z (.inl l)) (k.1 η hη)
  have mvpolyPolyIdealDef_138 : ∀ η₁ ∈ C, eval (r ∘ η₁) A / eval (r ∘ η₁) B = ∑ η ∈ C, (r (η₁ l) - r (η l)) := fun η₁ hη => by
    rw [div_eq_iff (y _ hη).2.1, Q.ev (y _ hη).1, Q.ev (y _ hη).1, ← e _ hη, Q.red.mul _ (artin_galois_mem_of_mvpoly_poly_lem_90 Q.matrix_linear_eventually_lem_124 (y _ hη).1 B) _
      (sum_mem fun η a => sub_mem ((y _ hη).1 l) ((y η a).1 l)), Q.core_arithmetic_prop_lem_8 C ((y _ hη).1 l) fun η a => (y η a).1 l, mul_comm]
  have hh : ∀ η ∈ C, log_height_finrank_eq_lem (r (η l)) ≤ H := fun η a => ((hq.2.1 N _).2.1 l).trans ((y η a).2.2 ⟨_, p⟩).1
  obtain ⟨x, hx⟩ := core_arithmetic_ne_zero_lem_632 _ C (fun _ y => eval y A / eval y B) _ _ (fun η => r ∘ η) c2 (dg _ _ p).1 fun η a =>
    ⟨div_mem (mvpoly_poly_supp_le_lem_8 h_step_hyp_42044 (dg _ _ p).2) (mvpoly_poly_supp_le_lem_8 h_step_hyp_28960 (dg _ _ p).2), div_ne_zero k.2 (y _ m).2.1,
      ((congrArg log_height_finrank_eq_lem (mvpolyPolyIdealDef_138 _ m)).trans_le (hq.2.2 _ C _ _ H (hh _ m) hh)).trans combinatoricsGraphDef_634, ((y η a).2.2 ⟨_, p⟩).2⟩
  obtain ⟨η, a, b⟩ := (μ.sum_le_lem_288 x).finset_image_add_of_nonempty
    (fun η => eval (r ∘ η) A / eval (r ∘ η) B - eval (r ∘ h_eq_hyp_66) A / eval (r ∘ h_eq_hyp_66) B) ⟨_, m⟩
  refine (b.trans_lt (hx η a)).ne ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl mvpolyPolyIdealDef_138]
  simp [← Finset.mul_sum, μ.int x _ (Finset.card_pos.2 ⟨_, m⟩) matrix_linear_eq_lem_12938]
theorem artin_galois_exists_lem_24 {f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} {L W i t : ℕ} {U : ℝ} (s : ArtinGaloisNs818 f L W U) (hi : i ≤ L)
    (matrix_linear_eventually_lem_124 : ∀ j < L, ∀ l, ArtinGaloisNs2824 E ((f j).F l)) {ψ} {B : PolynomialRingsNs244 N} (h : ConvexMeasureDynNs E (W ^ t) ψ B) {b : Fin N → ArtinGaloisStruct462} (o : ConvexMeasureSitesNs2 f 0 i b)
    (n : eval (abelian_heights_le_lem_94 f 0 b i) B ≠ 0) : ∃ B', ConvexMeasureDynNs E (W ^ (t + 3 * i + 1)) (fun y => ψ (abelian_heights_le_lem_94 f 0 y i)) B' ∧ B' ≠ 0 := by
  obtain ⟨A, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := h
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := tot_deg_ne_zero_lem_10 (mvpoly_poly_tot_deg_ne_zero_lem f 0 i) A a3
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := tot_deg_ne_zero_lem_10 (mvpoly_poly_tot_deg_ne_zero_lem f 0 i) B polynomial_rings_le_lem_1128
  have v : ∀ j < i, ∀ l, ArtinGaloisNs2824 E ((f (0 + j)).F l) := fun j _ => matrix_linear_eventually_lem_124 _ (by omega)
  have d : ∀ p : PolynomialRingsNs244 N, p.totalDegree ≤ W ^ t * (mvpoly_poly_tot_deg_ne_zero_lem f 0 i).d → (p * IsHasSumEqPred f 0 i).totalDegree ≤ W ^ (t + 3 * i + 1) := fun p k =>
    (totalDegree_mul _ _).trans (core_arithmetic_eq_lem_15122 s.two (k.trans (core_arithmetic_eq_lem_826 s.two le_rfl (s.abs_le_lem_1524 (by omega)).2 le_rfl))
      (s.tot_deg_le_lem_228 (by omega)) (by omega))
  refine ⟨q * IsHasSumEqPred f 0 i, ⟨p * IsHasSumEqPred f 0 i, (mvpolyPolyDef_1420 E _).mul_mem (p2 E a1 (abs_lt_lem_502 v)) (artin_galois_eq_lem_9224 v),
    (mvpolyPolyDef_1420 E _).mul_mem (core_arithmetic_exists_lem_182 E a2 (abs_lt_lem_502 v)) (artin_galois_eq_lem_9224 v), d p p1, d q witt_subspace_eq_lem_336, fun y k => ?_⟩,
    mul_ne_zero (polynomial_rings_exists_of_mvpoly_poly_lem_62 ((matrix_linear_ne_zero_lem_334 _ b o.mvpoly_poly_tot_deg_ne_zero_lem.1).trans_ne (mul_ne_zero (pow_ne_zero _ o.mvpoly_poly_tot_deg_ne_zero_lem.1) (o.mvpoly_poly_tot_deg_ne_zero_lem.2 ▸ n)))) (polynomial_rings_exists_of_mvpoly_poly_lem_62 (abs_iff_lem_198.1 o))⟩
  rw [map_mul, mul_ne_zero_iff] at k
  have o := (abs_iff_lem_198.2 k.2).mvpoly_poly_tot_deg_ne_zero_lem
  have e1 : eval y p = _ * eval _ A := core_arithmetic_ne_zero_lem_70 _ y o.1
  have e2 : eval y q = _ * eval _ B := matrix_linear_ne_zero_lem_334 _ y o.1
  rw [map_mul, map_mul, mul_div_mul_right _ _ k.2, e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ o.1), o.2]
  exact polynomial_rings_le_lem_1056 _ (o.2 ▸ right_ne_zero_of_mul (e2 ▸ k.1))

end ArtinGaloisNs2890.K
