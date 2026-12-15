import Proofs.PolynomialRings.CombinatoricsGraphNs334PolynomialRingsLe
import Proofs.AbelianHeights.CombinatoricsGraphNs334CoeffLeMvpoly

namespace CombinatoricsGraphNs334

open MvPolynomial Height Module

private theorem matrix_linear_eq_lem_136 {τ : Type} [Fintype τ] {P : MvPolynomial τ ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (c : ℂ)
    (x : τ → ℂ) : eval (fun o => c * x o) P = c ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ o, d o = n := by
    by_contra h
    exact mem_support_iff.1 hd (hP.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem coeff_eq_of_mvpoly_poly_lem_212 {K κ : Type} [Field K] [Fintype κ] {P : MvPolynomial (Option κ) K} {n : ℕ}
    (hP : P.IsHomogeneous n) (u : K) :
    eval (fun o => o.elim u fun _ => 0) P = P.coeff (Finsupp.single none n) * u ^ n := by
  classical
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single none n)]
  · simp
  · intro d hd coeff_ne_zero_of_val_lem
    obtain ⟨k, hk⟩ : ∃ k, d (some k) ≠ 0 := by
      by_contra! h
      refine mem_support_iff.1 hd (hP.coeff_eq_zero fun e => coeff_ne_zero_of_val_lem ?_)
      rw [Finsupp.degree_eq_sum, Fintype.sum_option] at e
      ext o
      cases o <;> simp_all
    rw [Finset.prod_eq_zero (Finset.mem_univ (some k)) (by simp [hk]), mul_zero]
  · intro h
    rw [notMem_support_iff.1 h, zero_mul]

section
variable {L K κ J : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Fintype κ] [Fintype J]

private theorem core_arithmetic_eq_lem_266 (i : L →+* ℂ) {S : Set ℂ} (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ R : Polynomial L, R ≠ 0 ∧ R.eval₂ i x = 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : L →+* K) (j : K →+* ℂ), (∀ x, j (f x) = i x) ∧
      S ⊆ Set.range j := by
  let _ : Algebra L ℂ := i.toAlgebra
  have := hS.to_subtype
  have : FiniteDimensional L (IntermediateField.adjoin L S) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => IsAlgebraic.isIntegral (h x hx)
  exact ⟨IntermediateField.adjoin L S, inferInstance, NumberField.of_module_finite L _, algebraMap L _,
    (IntermediateField.adjoin L S).subtype, fun _ => rfl,
    fun x hx => ⟨⟨x, IntermediateField.subset_adjoin L S hx⟩, rfl⟩⟩

private theorem log_height_finrank_le_lem_38 (f : L →+* K) {u : J → L} {w : κ → L} {c : ℝ}
    (h : logHeight (fun j => f (u j)) ≤ logHeight (fun k => f (w k)) + c * finrank ℚ K) :
    logHeight u ≤ logHeight w + c * finrank ℚ L := by
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right h2, add_div, LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24, LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24, mul_div_cancel_right₀ _ h2.ne'] at h
  rwa [← div_le_div_iff_of_pos_right h1, add_div, mul_div_cancel_right₀ _ h1.ne']

omit [NumberField L] [NumberField K] in
private theorem CombinatoricsGraphNs712.map (f : L →+* K) {n : ℕ} {z : L} (h : CombinatoricsGraphNs712 n z) : CombinatoricsGraphNs712 n (f z) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine ⟨l.map f, by simpa using h1, fun ζ hζ => ?_, (map_multiset_sum f l).symm⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hζ
  exact MonoidHom.isOfFinOrder f.toMonoidHom (h2 x hx)

private theorem convex_measure_prop_lem_20 (i : L →+* ℂ) {α : Type} [Finite α] {z : α → ℂ} {b : ℕ} (hz : ∀ a, CombinatoricsGraphNs712 b (z a)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : L →+* K) (j : K →+* ℂ) (x : α → K),
      (∀ y, j (f y) = i y) ∧ ∀ a, j (x a) = z a ∧ CombinatoricsGraphNs712 b (x a) := by
  choose l h1 h2 h3 using hz
  obtain ⟨K, _, _, f, j, hf, hj⟩ := core_arithmetic_eq_lem_266 i (S := ⋃ a, {ζ | ζ ∈ l a})
    (Set.finite_iUnion fun a => (l a).finite_toSet) fun x hx => by
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
      obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (h2 a x ha)
      exact ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hm 1, by simp [e]⟩
  have e : ∀ a, ∀ ζ ∈ l a, j (Function.invFun j ζ) = ζ := fun a ζ hζ =>
    Function.invFun_eq (hj (Set.mem_iUnion.2 ⟨a, hζ⟩))
  refine ⟨K, inferInstance, inferInstance, f, j, fun a => ((l a).map (Function.invFun j)).sum, hf, fun a =>
    ⟨?_, _, by simpa using h1 a, fun ζ hζ => ?_, rfl⟩⟩
  · rw [map_multiset_sum, Multiset.map_map, ← h3]
    exact congrArg _ ((Multiset.map_congr rfl (e a)).trans (Multiset.map_id' _))
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hζ
    refine (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 ?_
    exact (e a y hy).symm ▸ h2 a y hy

private theorem log_height_finrank_le_of_mvpoly_poly_lem_12 (i : L →+* ℂ) {P : J → MvPolynomial (Option κ) L} {n l b B : ℕ}
    (matrix_eq_zero_lem_168 : Fintype.card J ≤ B) (hP : ∀ j, (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ j d, CombinatoricsGraphNs712 b ((P j).coeff d)) {u : J → L} {w : κ → L} {t : ℂ}
    (h : ∀ j, eval₂ i (fun o => o.elim (i (u j)) fun k => t * i (w k)) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ L := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  obtain ⟨j₀, prop_fld_236⟩ := Function.ne_iff.1 hu
  let R : Polynomial L := eval₂ Polynomial.C
    (fun o => o.elim (Polynomial.C (u j₀)) fun k => Polynomial.X * Polynomial.C (w k)) (P j₀)
  have hR : ∀ s : ℂ, R.eval₂ i s = eval₂ i (fun o => o.elim (i (u j₀)) fun k => s * i (w k)) (P j₀) := fun s => by
    rw [← Polynomial.coe_eval₂RingHom, eval₂_comp_left]
    congr 1
    · ext x
      simp
    · funext o
      cases o <;> simp only [Function.comp, Option.elim, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
  have h0 : R.eval₂ i 0 ≠ 0 := by
    rw [hR, ← eval_map]
    simp only [zero_mul]
    rw [coeff_eq_of_mvpoly_poly_lem_212 ((hP j₀).map i), coeff_map]
    exact mul_ne_zero ((map_ne_zero i).2 (hn j₀)) (pow_ne_zero _ ((map_ne_zero i).2 prop_fld_236))
  have ht : R.eval₂ i t = 0 := (hR t).trans (h j₀)
  obtain ⟨K, _, _, f, e, hf, he⟩ := core_arithmetic_eq_lem_266 i (Set.finite_singleton t) fun x hx =>
    ⟨R, fun h => h0 (by rw [h, Polynomial.eval₂_zero]), hx ▸ ht⟩
  obtain ⟨s, rfl⟩ := he rfl
  have hs : s ≠ 0 := fun h => h0 (by rwa [h, map_zero] at ht)
  refine log_height_finrank_le_lem_38 f ?_
  rw [← logHeight_smul_eq_logHeight (fun k => f (w k)) hs]
  refine log_height_prop_of_mvpoly_poly_lem (P := fun j => map f (P j)) matrix_eq_zero_lem_168 (fun j => (hP j).map f)
    (fun j => by simpa [coeff_map] using hn j) (fun j => (Finset.card_le_card (support_map_subset f _)).trans (hl j))
    (fun v j d => by simpa [coeff_map] using ((hb j d).map f).combinatorics_graph_le_lem_3038 v) fun j => e.injective ?_
  rw [map_zero, ← h j, eval_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext hf
  · funext o
    cases o <;> simp [hf]

end

theorem log_height_le_of_mvpoly_poly_lem_2 {L κ J : Type} [Field L] [NumberField L] [Fintype κ] [Fintype J] (i : L →+* ℂ)
    {P : J → MvPolynomial (Option κ) ℂ} {n l b B : ℕ} (matrix_eq_zero_lem_168 : Fintype.card J ≤ B) (hP : ∀ j, (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ j d, CombinatoricsGraphNs712 b ((P j).coeff d)) {u : J → L} {w : κ → L} {t : ℂ}
    (h : ∀ j, eval (fun o => o.elim (i (u j)) fun k => t * i (w k)) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ L := by
  classical
  obtain ⟨K, _, _, f, e, x, hf, hx⟩ := convex_measure_prop_lem_20 i (α := Σ j, (P j).support) (z := fun a => (P a.1).coeff a.2)
    fun a => hb a.1 a.2
  have lift : ∀ j, ∃ Q : MvPolynomial (Option κ) K, map e Q = P j := fun j =>
    mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨_, (hx ⟨j, d, hd⟩).1⟩
  choose Q hQ using lift
  have hc : ∀ j d, e ((Q j).coeff d) = (P j).coeff d := fun j d => by rw [← hQ, coeff_map]
  refine log_height_finrank_le_lem_38 f (log_height_finrank_le_of_mvpoly_poly_lem_12 e (P := Q) (n := n) (t := t) matrix_eq_zero_lem_168
    (fun j => .of_map e.injective (hQ j ▸ hP j)) (fun j h => hn j (by rw [← hc, h, map_zero]))
    (fun j => by rw [← support_map_of_injective _ e.injective, hQ]; exact hl j) (fun j d => ?_) fun j => ?_)
  · by_cases hd : d ∈ (P j).support
    · rw [e.injective ((hc j d).trans (hx ⟨j, d, hd⟩).1.symm)]
      exact (hx ⟨j, d, hd⟩).2
    · rw [e.injective ((hc j d).trans ((notMem_support_iff.1 hd).trans (map_zero e).symm))]
      exact .mvpoly_poly_eq_lem_20
  · simp only [← eval_map, hQ, hf]
    exact h j

theorem card_le_lem_950 (h : IsMvpolyPolyCoeffExistsPred38) : IsLogHeightFinrankCardNeZeroPred := by
  intro σ ι S κ J _ _ _ _ _ B X y f hκ matrix_eq_zero_lem_168 hy hf L _ _ i u w p hp α β hα hu hw
  have hτ : Fintype.card (Option κ) ≤ B + 1 := by simpa using hκ
  choose G h1 h2 h3 using fun j => h σ ι S κ B X y (f j) hy (hf j)
  choose Q linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 using fun j => X.mvpoly_poly_coeff_ne_zero_lem_6 ⟨p, hp⟩ (fun o : Option κ => o.elim (f j) y) hτ
    (P := G j) (h1 j) (h3 j) (e := Finsupp.single none (abelianHeightsDef_650 B)) (h2 j)
  rw [abelianHeightsDef_44]
  refine log_height_le_of_mvpoly_poly_lem_2 i (t := β / α) matrix_eq_zero_lem_168 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (fun j => card_supp_le_of_mvpoly_poly_lem_30 hτ (linear_recurrence_eq_lem_486 j)) linear_recurrence_eq_lem_320 fun j => ?_
  refine mul_left_cancel₀ (pow_ne_zero (abelianHeightsDef_650 B) hα) ?_
  rw [← matrix_linear_eq_lem_136 (linear_recurrence_eq_lem_486 j), mul_zero, ← linear_recurrence_eq_lem_844 j p hp]
  refine congrArg (fun x => eval x (Q j)) (funext fun o => ?_)
  cases o with
  | none => exact (congrFun hu j).symm
  | some k =>
    refine Eq.trans ?_ (congrFun hw k).symm
    simp only [Option.elim, Pi.smul_apply, Function.comp, smul_eq_mul]
    field_simp

theorem computable_eq_lem_1332 : Computable abelianHeightsDef_44 := by
  have hD : Computable abelianHeightsDef_650 := by
    unfold abelianHeightsDef_650
    fun_prop
  have hL : ∀ D : ℕ → ℕ, Computable D → Computable fun B => (D B + 1) ^ (B + 1) := fun D _ => by fun_prop
  have hS : ∀ D E : ℕ → ℕ, Computable D → Computable E → Computable fun B =>
      E B + (2 * (B ^ 2 * D B + 2) ^ (2 * B * D B) * (E B + 1)) ^ 3 ^ E B * B := fun D E _ _ => by fun_prop
  exact hS _ _ hD (hL _ hD)

end CombinatoricsGraphNs334
