module
public import Proofs.PolynomialRings.PolynomialRingsNs796ArtinGalois3028
public import Proofs.PolynomialRings.PolynomialRingsNs796WittSubspaceMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs796ValuesPolynomialRingsEq
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs796

namespace PolynomialRingsNs796

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {β K : Type} [Field K] [CharZero K] {y : β → K} (hy : AlgebraicIndependent ℚ y)
    {f : MvPolynomial β ℤ} (hf : f ≠ 0) : aeval y f ≠ 0 := by
  intro h
  have h' : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) f) = 0 := by rw [aeval_map_algebraMap]; exact h
  exact hf (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    ((hy.eq_zero_of_aeval_eq_zero _ h').trans (map_zero _).symm))

theorem artin_galois_prop_lem_1890 {β K : Type} [Field K] [CharZero K] {y : β → K} {a : K} {n : ℕ}
    (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize n y a) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_ne_zero_hyp_280, -, hz⟩ := h
  have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option β => o.elim a y) := fun hi =>
    polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hi h_ne_zero_hyp_280 hz
  rw [hy.option_iff_transcendental, Transcendental, not_not] at hnot
  exact IntermediateField.isAlgebraic_adjoin_iff.2 hnot

theorem witt_poly_coeff_eq_lem_2 {β h_step_hyp_21342 E Ω : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Algebra E Ω] (W : h_step_hyp_21342 → Ω)
    (p : h_step_hyp_21342 → E) (e : β → h_step_hyp_21342) (y : β → Ω) (q : β → E) (hy : ∀ b, y b = W (e b)) (hq : ∀ b, q b = p (e b))
    (hind : AlgebraicIndependent ℚ y) {a : Ω} {n N : ℕ} (hnN : n ≤ N)
    (matrix_linear_mem_lem_1702 : ∀ h : MvPolynomial h_step_hyp_21342 ℤ, Bounded2 N h → aeval W h ≠ 0 → aeval p h ≠ 0) (ha : AlgOfSize n y a) :
    ∃ P : Polynomial (MvPolynomial β E), P.eval₂ (aeval y).toRingHom a = 0 ∧ aeval q P.leadingCoeff ≠ 0 := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := ha
  set CoreArithmeticNs2170 := optionEquivLeft ℤ β H
  refine ⟨CoreArithmeticNs2170.map (MvPolynomial.map (Int.castRingHom E)), (polynomial_rings_eq_of_mvpoly_poly_lem_666 H a y).trans h_step_hyp_24646, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom E) : MvPolynomial β ℤ →+* MvPolynomial β E) :=
    MvPolynomial.map_injective _ (Int.cast_injective)
  rw [Polynomial.leadingCoeff_map_of_injective hinj, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_ne_zero_hyp_500 : CoreArithmeticNs2170.leadingCoeff ≠ 0 := fun h =>
    h_ne_zero_hyp_280 ((optionEquivLeft ℤ β).injective ((Polynomial.leadingCoeff_eq_zero.1 h).trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_51478, -⟩ := combinatorics_graph_eq_lem_6106 β h_step_hyp_21342 n N 0 0
  have hb : Bounded2 n CoreArithmeticNs2170.leadingCoeff := (h_step_hyp_51478 H h_step_hyp_60686).2 _
  have h_le_hyp_5800 : Bounded2 N CoreArithmeticNs2170.leadingCoeff := (combinatorics_graph_eq_lem_6106 β h_step_hyp_21342 n N CoreArithmeticNs2170.leadingCoeff 0).1 hnN hb
  obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := combinatorics_graph_eq_lem_6106 β h_step_hyp_21342 N N CoreArithmeticNs2170.leadingCoeff CoreArithmeticNs2170.leadingCoeff
  have h_eq_hyp_1750 : W ∘ e = y := funext fun b => (hy b).symm
  have hpe : p ∘ e = q := funext fun b => (hq b).symm
  have h1 := matrix_linear_mem_lem_1702 (rename e CoreArithmeticNs2170.leadingCoeff) (h_eq_hyp_9790 h_le_hyp_5800 e) (by
    rw [aeval_rename, h_eq_hyp_1750]; exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hind h_ne_zero_hyp_500)
  rwa [aeval_rename, hpe] at h1

theorem artin_galois_prop_lem_2274 {α β K : Type} [CommRing K] {y₁ : α → K} {y₂ : β → K} {a : K} {n : ℕ}
    (h : AlgOfSize n y₁ a) : AlgOfSize n (Sum.elim y₁ y₂) a := by
  obtain ⟨H, h_ne_zero_hyp_280, hb, hz⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := combinatorics_graph_eq_lem_6106 (Option α) (Option (α ⊕ β)) n n H H
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => h_ne_zero_hyp_280 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), h_eq_hyp_9790 hb _, ?_⟩
  have e : (fun o : Option (α ⊕ β) => o.elim a (Sum.elim y₁ y₂)) ∘ Option.map Sum.inl =
      fun o : Option α => o.elim a y₁ := by
    funext o; cases o <;> rfl
  rw [aeval_rename, e]
  exact hz

theorem deriv_eq_of_mvpoly_poly_lem_18 {β L : Type} [Field L] [CharZero L] [Fintype β] [DecidableEq β] (D : Derivation ℚ L L)
    (P : MvPolynomial (Option β) ℤ) (a : L) (y : β → L) (b : β) (hD : ∀ s, D (y s) = if s = b then 1 else 0)
    (hP : aeval (fun o : Option β => o.elim a y) P = 0)
    (h0 : aeval (fun o : Option β => o.elim a y) (pderiv none P) ≠ 0) :
    D a = -aeval (fun o : Option β => o.elim a y) (pderiv (some b) P) /
      aeval (fun o : Option β => o.elim a y) (pderiv none P) := by
  have h := MatrixLinearNs1930.mvpoly_poly_eq_lem_6 (D.restrictScalars ℤ) (fun o : Option β => o.elim a y) P
  rw [hP, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, Derivation.restrictScalars_apply, hD, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [eq_div_iff h0]
  linear_combination (-1 : L) * h

end PolynomialRingsNs796

theorem artin_galois_eq_lem_226 : PolynomialRingsNs796 := by
  intro G G' hG h_step_hyp_15982 hL g γ ι E _ _ _ _ _ _ _ c x hcard
  classical
  obtain ⟨⟨-, -, h_step_hyp_33998, -, h_step_hyp_23118, -, h_step_hyp_55670, -⟩, -⟩ := h_step_hyp_15982
  obtain ⟨hlt, -, -, core_arithmetic_le_of_exp_norm_lem, -⟩ := core_arithmetic_eq_lem_4820 G hG
  obtain ⟨m₀, Ω, _, _, _, W', T', hgm, h_measurable_hyp_90, mvpoly_poly_submodule_exists_lem_6, h_le_hyp_12414, log_height_finrank_log_le_lem_8, matrix_linear_mem_lem_1702⟩ :=
    hL g (γ ⊕ ι) E (Sum.elim c x) (by rw [Fintype.card_sum]; omega)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_eq_hyp_6362 : ∀ k ≤ 48, G^[k] (G (m₀ + 1)) ≤ G^[50] m₀ := by
    intro k hk
    have e1 : G^[k] (G (m₀ + 1)) = G^[k + 1] (m₀ + 1) := (Function.iterate_succ_apply G k (m₀ + 1)).symm
    have e2 : G^[k + 1] (G m₀) = G^[k + 2] m₀ := (Function.iterate_succ_apply G (k + 1) m₀).symm
    rw [e1]
    calc G^[k + 1] (m₀ + 1) ≤ G^[k + 1] (G m₀) := core_arithmetic_le_of_exp_norm_lem _ _ _ _ le_rfl (hlt m₀)
      _ = G^[k + 2] m₀ := e2
      _ ≤ G^[50] m₀ := core_arithmetic_le_of_exp_norm_lem _ _ _ _ (by omega) le_rfl
  have h_le_hyp_4164 : g ≤ G (m₀ + 1) := le_trans hgm (le_trans (Nat.le_succ m₀) (hlt (m₀ + 1)).le)
  obtain ⟨N, hN⟩ : ∃ N, G^[50] m₀ = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, G (m₀ + 1) = m := ⟨_, rfl⟩
  rw [hN] at h_measurable_hyp_90 matrix_linear_mem_lem_1702 h_eq_hyp_6362
  rw [hm] at h_eq_hyp_6362 h_le_hyp_4164
  have hmN : ∀ k ≤ 48, G^[k] m ≤ N := h_eq_hyp_6362
  have hmm : ∀ k, m ≤ G^[k] m := fun k => core_arithmetic_le_of_exp_norm_lem 0 k m m (Nat.zero_le k) le_rfl
  have h_le_hyp_1760 : ∀ b, 2 * b ≤ G b := fun b => le_trans
    (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 0 < b + 2) (by omega : 2 ≤ b + 2))) (hG.2 b)
  have h_le_hyp_7332 : 2 * G m ≤ N := le_trans (h_le_hyp_1760 (G m)) (hmN 2 (by omega))
  obtain ⟨U, T, h_step_hyp_46874, h_step_hyp_41288, h_step_hyp_26820⟩ := sum_exists_lem (fun j => W' (.inl j)) (fun i => W' (.inr i))
  set v' : U ⊕ T → Ω := Sum.elim (fun u : U => W' (.inl u)) fun t : T => W' (.inr t) with hv'
  let e : U ⊕ T → γ ⊕ ι := Sum.elim (fun u => .inl u) fun t => .inr t
  have h_eq_hyp_7886 : ∀ s, v' s = W' (e s) := by rintro (s | s) <;> rfl
  have h_le_hyp_5604 : AlgebraicIndependent E v' := h_step_hyp_46874.extendScalars E
  have hvU : AlgebraicIndependent ℚ (fun u : U => W' (.inl u)) := h_step_hyp_46874.comp Sum.inl Sum.inl_injective
  have h_card_eq_hyp_72 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have h_finrank_hyp_70 : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have h_card_le_hyp_270 : T'.card ≤ Fintype.card γ + Fintype.card ι := by
    have := Finset.card_le_univ T'; rwa [Fintype.card_sum] at this
  let B : ArtinGaloisNs758 := { K := Ω, τ := T', y := fun t => W' t, indep := h_le_hyp_12414.1.restrictScalars (algebraMap ℚ E).injective }
  have h_step_hyp_48492 : ∀ j, AlgOfSize m (fun u : U => W' (.inl u)) (W' (.inl j)) := by
    intro j
    rw [← hm]
    refine h_step_hyp_33998 B (m₀ + 1) (Option U) (fun o => o.elim (W' (.inl j)) fun u : U => W' (.inl u)) ⟨?_, ?_, ?_⟩ ?_
    · show Fintype.card T' ≤ m₀ + 1
      rw [Fintype.card_coe]; omega
    · rw [Fintype.card_option, Fintype.card_coe]; omega
    · rintro (_ | u) <;> exact artin_galois_prop_lem_3028 (Nat.le_succ _) (log_height_finrank_log_le_lem_8 _)
    · rw [hvU.option_iff_transcendental, Transcendental, not_not]; exact h_step_hyp_41288 j
  have h_step_hyp_20212 : ∀ i, AlgOfSize m v' (W' i) := by
    rintro (j | i)
    · exact artin_galois_prop_lem_2274 (h_step_hyp_48492 j)
    · rw [← hm]
      refine h_step_hyp_33998 B (m₀ + 1) (Option (U ⊕ T)) (fun o => o.elim (W' (.inr i)) v') ⟨?_, ?_, ?_⟩ ?_
      · show Fintype.card T' ≤ m₀ + 1
        rw [Fintype.card_coe]; omega
      · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
      · rintro (_ | s)
        · exact artin_galois_prop_lem_3028 (Nat.le_succ _) (log_height_finrank_log_le_lem_8 _)
        · show AlgOfSize (m₀ + 1) (fun t : T' => W' t) (v' s)
          rw [h_eq_hyp_7886]; exact artin_galois_prop_lem_3028 (Nat.le_succ _) (log_height_finrank_log_le_lem_8 _)
      · rw [h_step_hyp_46874.option_iff_transcendental, Transcendental, not_not]; exact h_step_hyp_26820 i
  have hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W' (.inl u)).toRingHom (W' (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0 := fun j =>
    witt_poly_coeff_eq_lem_2 W' (Sum.elim c x) (fun u : U => .inl u) _ _ (fun _ => rfl) (fun _ => rfl) hvU (hmN 0 (by omega))
      matrix_linear_mem_lem_1702 (h_step_hyp_48492 j)
  have hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval v').toRingHom (W' (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0 := fun i =>
    witt_poly_coeff_eq_lem_2 W' (Sum.elim c x) e v' _ h_eq_hyp_7886 (by rintro (s | s) <;> rfl) h_step_hyp_46874 (hmN 0 (by omega)) matrix_linear_mem_lem_1702 (h_step_hyp_20212 (.inr i))
  obtain ⟨K₀, _, _, h_poly_hyp_58, h_step_hyp_50514, hadj, h_step_hyp_25164, h_step_hyp_51864⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_364 W' c x U T h_le_hyp_5604 mvpoly_poly_submodule_exists_lem_6 hinl hinr
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  set w : γ ⊕ ι → K₀ := Sum.elim (fun j => algebraMap E K₀ (c j)) h_poly_hyp_58 with hw
  let F := gen W'
  let W : γ ⊕ ι → F := fun i => ⟨W' i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have h_analytic_hyp_30 : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, algebraMap F Ω (aeval W f) = aeval W' f := fun f =>
    (witt_subspace_eq_of_mvpoly_poly_lem_132 (algebraMap F Ω) W f).symm
  have h_prod_ne_zero_hyp_6 : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, aeval W f ≠ 0 → aeval W' f ≠ 0 := fun f hf h0 =>
    hf ((algebraMap F Ω).injective ((h_analytic_hyp_30 f).trans (h0.trans (map_zero _).symm)))
  have hgen : gen W = ⊤ := by
    have mvpoly_poly_coeff_eq_lem_106 : (gen W).map F.val = F := by
      show (IntermediateField.adjoin ℚ (Set.range W)).map F.val = IntermediateField.adjoin ℚ (Set.range W')
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← IntermediateField.comap_map F.val (gen W), mvpoly_poly_coeff_eq_lem_106]
    exact eq_top_iff.2 fun y _ => y.2
  set v : U ⊕ T → F := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t) with h_step_hyp_52626
  have h_eq_hyp_9068 : algebraMap F Ω ∘ v = v' := by funext s; rcases s with s | s <;> rfl
  have core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ F Ω) (by
      have hc : ⇑(IsScalarTower.toAlgHom ℚ F Ω) ∘ v = v' := by
        funext s; rcases s with s | s <;> rfl
      rw [hc]; exact h_step_hyp_46874)
  have h_step_hyp_40906 : AlgebraicIndependent ℚ (fun u : U => W (.inl u)) := core_arithmetic_eq_lem_15176.comp Sum.inl Sum.inl_injective
  have hsize : ∀ i, AlgOfSize m v (W i) := fun i =>
    combinatorics_graph_prop_lem_1130 (algebraMap F Ω) (algebraMap F Ω).injective (by rw [h_eq_hyp_9068]; exact h_step_hyp_20212 i)
  have h_step_hyp_49448 : ∀ j, AlgOfSize m (fun u : U => W (.inl u)) (W (.inl j)) := fun j =>
    combinatorics_graph_prop_lem_1130 (algebraMap F Ω) (algebraMap F Ω).injective (h_step_hyp_48492 j)
  choose D hD using fun t : T => MatrixLinearNs1930.matrix_linear_eq_lem_168 (E := ℚ) (C := F) (K := F) core_arithmetic_eq_lem_15176
    (Sum.elim (fun _ : U => (0 : F)) fun t' : T => if t = t' then 1 else 0)
  choose D₀ h_eq_hyp_3386 using fun t : T => MatrixLinearNs1930.matrix_linear_eq_lem_168 (E := E) (C := K₀) (K := K₀) h_step_hyp_25164.1
    (fun t' : T => if t = t' then (1 : K₀) else 0)
  have h_step_hyp_60838 : ∀ t j, D t (W (.inl j)) = 0 := by
    intro t j
    refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D t) (S := Set.range fun u : U => W (.inl u)) ?_
      (artin_galois_prop_lem_1890 h_step_hyp_40906 (h_step_hyp_49448 j))
    rintro _ ⟨u, rfl⟩
    exact hD t (.inl u)
  have hspec : Specialises W w := by
    intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← h_analytic_hyp_30, hf, map_zero]
    have h2 := h_step_hyp_50514 _ h1
    rwa [aeval_map_algebraMap] at h2
  obtain ⟨z, h_step_hyp_57614, h_step_hyp_12788⟩ := mvpoly_poly_ne_zero_lem_8 W w hspec
  have hnz : ∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 N h → aeval W h ≠ 0 → aeval w h ≠ 0 := fun h hb hW hw0 =>
    matrix_linear_mem_lem_1702 h hb (h_prod_ne_zero_hyp_6 h hW) (polynomial_rings_eq_zero_of_mvpoly_poly_lem_262 c h_poly_hyp_58 x h_step_hyp_51864 h hw0)
  have h_le_hyp_14420 : ∀ i, W i ∈ z.A ∧ z.val (W i) = w i := by
    intro i
    have := h_step_hyp_57614 (X i) 1 (by simp)
    simpa using this
  have hquot : ∀ (a : F) (p q : MvPolynomial (γ ⊕ ι) ℤ), Bounded2 N p → Bounded2 N q → aeval W q ≠ 0 →
      aeval W q * a = aeval W p → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := by
    intro a p q hp hq polynomial_rings_eq_lem_1442 hqa
    have ha : a = aeval W p / aeval W q := by rw [eq_div_iff polynomial_rings_eq_lem_1442, mul_comm]; exact hqa
    obtain ⟨hmem, zmodDef_48⟩ := h_step_hyp_57614 p q (hnz q hq polynomial_rings_eq_lem_1442)
    refine ⟨by rw [ha]; exact hmem, fun ha0 => ?_⟩
    have hp0 : aeval W p ≠ 0 := fun h0 => ha0 (by rw [ha, h0, zero_div])
    rw [ha, zmodDef_48]
    exact div_ne_zero (hnz p hp hp0) (hnz q hq polynomial_rings_eq_lem_1442)
  let B' : ArtinGaloisNs758 := { K := F, τ := U ⊕ T, y := v, indep := core_arithmetic_eq_lem_15176 }
  have h_le_hyp_5800 : ∀ k ≤ 48, ∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 (G^[k] m) h → Bounded2 N h := fun k hk h hb =>
    (combinatorics_graph_eq_lem_6106 _ Unit _ _ h h).1 (hmN k hk) hb
  have h_eq_hyp_1154 : ∀ t i, D t (W i) ∈ z.A ∧ z.val (D t (W i)) = D₀ t (w i) := by
    intro t i
    obtain ⟨P, hPb, hP, h0⟩ := h_step_hyp_55670 B' m (W i) (hsize i)
    let matrixLinearDef_166 : Option (U ⊕ T) → γ ⊕ ι := fun o => o.elim i e
    have h_eq_hyp_9790 : ∀ {L : Type} [CommRing L] (Z : γ ⊕ ι → L) (Q : MvPolynomial (Option (U ⊕ T)) ℤ),
        aeval Z (rename matrixLinearDef_166 Q) = aeval (fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s)) Q := by
      intro L _ Z Q
      have hc : Z ∘ matrixLinearDef_166 = fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s) := by
        funext o; cases o <;> rfl
      rw [aeval_rename, hc]
    have hyv : (fun o : Option (U ⊕ T) => o.elim (W i) v) = fun o => o.elim (W i) fun s => W (e s) := by
      funext o; rcases o with _ | s | s <;> rfl
    have hP' : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) P = 0 := by rw [← hyv]; exact hP
    have h_deriv_hyp_28 : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) (pderiv none P) ≠ 0 := by
      rw [← hyv]; exact h0
    have hb2 : ∀ o, Bounded2 N (rename matrixLinearDef_166 (pderiv o P)) := by
      intro o
      obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := combinatorics_graph_eq_lem_6106 (Option (U ⊕ T)) (γ ⊕ ι) (G m) (G m) P P
      obtain ⟨hmono, -, -, -, -, -, -, -, -, h_step_hyp_5746, -⟩ :=
        combinatorics_graph_eq_lem_6106 (Option (U ⊕ T)) (γ ⊕ ι) N N (pderiv o P) (pderiv o P)
      exact h_step_hyp_5746 ((combinatorics_graph_eq_lem_6106 (Option (U ⊕ T)) Unit (2 * G m) N (pderiv o P) 0).1 h_le_hyp_7332 (hpd hPb o)) matrixLinearDef_166
    have h_le_hyp_6564 := deriv_eq_of_mvpoly_poly_lem_18 (D t) P (W i) (fun s => W (e s)) (.inr t) (by
      rintro (u | t')
      · show D t (v (.inl u)) = _
        rw [hD t (.inl u)]
        simp
      · refine (hD t (.inr t')).trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP' h_deriv_hyp_28
    have hB0 : aeval W (rename matrixLinearDef_166 (pderiv none P)) ≠ 0 := by rw [h_eq_hyp_9790]; exact h_deriv_hyp_28
    have h_step_hyp_6494 : D t (W i) = aeval W (-rename matrixLinearDef_166 (pderiv (some (.inr t)) P)) / aeval W (rename matrixLinearDef_166 (pderiv none P)) := by
      rw [h_le_hyp_6564, map_neg, h_eq_hyp_9790, h_eq_hyp_9790]
    obtain ⟨hmem, zmodDef_48⟩ := h_step_hyp_57614 _ _ (hnz _ (hb2 none) hB0)
    refine ⟨by rw [h_step_hyp_6494]; exact hmem, ?_⟩
    have hP0 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) P = 0 := by
      rw [← h_eq_hyp_9790]; exact hspec _ (by rw [h_eq_hyp_9790]; exact hP')
    have h_step_hyp_49946 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) (pderiv none P) ≠ 0 := by
      rw [← h_eq_hyp_9790]; exact hnz _ (hb2 none) hB0
    have hK0 := deriv_eq_of_mvpoly_poly_lem_18 ((D₀ t).restrictScalars ℚ) P (w i) (fun s => w (e s)) (.inr t) (by
      rintro (u | t')
      · show D₀ t (algebraMap E K₀ (c u)) = _
        rw [Derivation.map_algebraMap]
        simp
      · refine (h_eq_hyp_3386 t t').trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP0 h_step_hyp_49946
    rw [h_step_hyp_6494, zmodDef_48]
    rw [Derivation.restrictScalars_apply] at hK0
    rw [hK0, map_neg, h_eq_hyp_9790, h_eq_hyp_9790]
  refine ⟨m, F, K₀, inferInstance, inferInstance, inferInstance, inferInstance, W, U, T, h_poly_hyp_58, D, D₀, z, ?_⟩
  refine ⟨h_le_hyp_4164, ?_, hgen, core_arithmetic_eq_lem_15176, hsize, fun t => ⟨h_step_hyp_60838 t, fun t' => hD t (.inr t')⟩, ?_, ?_, hadj, h_step_hyp_25164, h_step_hyp_51864,
    fun j => (h_le_hyp_14420 (.inl j)).2, fun l => (h_le_hyp_14420 (.inr l)).2, fun t a ha => h_step_hyp_12788 (D t) ((D₀ t).restrictScalars ℚ)
      (fun i => h_eq_hyp_1154 t i) a ha, ?_⟩
  · calc G^[30] m ≤ N := hmN 30 (by omega)
      _ ≤ G' g := h_measurable_hyp_90
  · intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← h_analytic_hyp_30, hf, map_zero]
    have h2 := mvpoly_poly_submodule_exists_lem_6 _ h1
    rwa [aeval_map_algebraMap] at h2
  · intro h hb hW
    exact matrix_linear_mem_lem_1702 h (h_le_hyp_5800 30 (by omega) h hb) (h_prod_ne_zero_hyp_6 h hW)
  · intro a ha
    obtain ⟨p, q, hp, hq, polynomial_rings_eq_lem_1442, hqa⟩ := h_step_hyp_23118 B' (G^[25] m) (γ ⊕ ι) W a
      ⟨by show Fintype.card (U ⊕ T) ≤ _; rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          exact le_trans (by omega) (le_trans h_le_hyp_4164 (hmm 25)),
        by rw [Fintype.card_sum]; exact le_trans (by omega) (le_trans h_le_hyp_4164 (hmm 25)),
        fun l => artin_galois_prop_lem_3028 (hmm 25) (hsize l)⟩ ha (by rw [hgen]; exact IntermediateField.mem_top)
    have h_step_hyp_21236 : G (G^[25] m) = G^[26] m := (Function.iterate_succ_apply' G 25 m).symm
    rw [h_step_hyp_21236] at hp hq
    exact hquot a p q (h_le_hyp_5800 26 (by omega) p hp) (h_le_hyp_5800 26 (by omega) q hq) polynomial_rings_eq_lem_1442 hqa

end Corollaries.LogCotangent
