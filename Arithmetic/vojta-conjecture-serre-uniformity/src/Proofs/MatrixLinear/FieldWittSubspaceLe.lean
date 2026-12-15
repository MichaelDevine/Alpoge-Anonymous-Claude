module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.ArtinGaloisNs3096

private theorem witt_subspace_le_lem_1242 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b := by
  have := witt_subspace_le_lem_1242 hG b; nlinarith

private theorem witt_subspace_le_lem_294 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (combinatorics_graph_le_lem_1332 hG _))

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨by simp [totalDegree_X], ?_⟩, by simp⟩
  simp [support_X]

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 1 := by
  refine ⟨X none - C 1, fun h => ?_, ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X]), ?_⟩, by simp⟩
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · classical
    have hsub : (X none - C 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {(Finsupp.single (none : Option τ) 1 : Option τ →₀ ℕ), 0} := by
      refine (MvPolynomial.support_sub (Option τ) _ _).trans ?_
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · simp_all [support_X]
      · have h' := mem_support_iff.mp h
        rw [coeff_C] at h'
        split_ifs at h' with h''
        · simp [← h'']
        · exact absurd rfl h'
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_sub, coeff_sub, coeff_C, coeff_C,
      coeff_X, coeff_X]
    simp [eq_comm (a := (0 : Option τ →₀ ℕ))]

private theorem polynomial_rings_prop_lem_1226 {g g' : ℕ} (hg : g ≤ g') {X : PolynomialRingsNs44} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized2 g X y c w) : Sized2 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hg, fun j => artin_galois_prop_lem_3028 hg (hS.size.1 j),
    fun l => artin_galois_prop_lem_3028 hg (hS.size.2.1 l), fun i => artin_galois_prop_lem_3028 hg (hS.size.2.2 i)⟩

private theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by simp [CoreArithmeticNs62.val, hx]

private theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hx', polynomial_rings_eq_lem_4206 z (z.A.mul_mem hx hx'), ← map_mul]; rfl

private theorem tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]; exact map_one z.φ

private theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]; exact map_zero z.φ

private theorem polynomial_rings_ne_zero_lem_4 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := artin_galois_mem_lem_24 z hx hx'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
  exact one_ne_zero this

private theorem matrix_linear_eq_lem_8170 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : abelianHeightsDef_608 d u = MatrixLinearNs2526.matrixDetDef_90 d u := by
  unfold abelianHeightsDef_608 MatrixLinearNs2526.matrixDetDef_90
  rw [← Matrix.det_transpose]; rfl


private theorem matrix_linear_prop_lem_662 {K : Type} [Field K] [CharZero K] {m s : ℕ} (a : Fin m → K) (T : Fin s → K)
    (h : IsTranscendenceBasis ℚ (Sum.elim a T)) : IsTranscendenceBasis (gen a) T := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hi : AlgebraicIndependent ℚ (Sum.elim T a) := by
    have := h.1.comp (Equiv.sumComm _ _) (Equiv.injective _)
    convert this using 1
    funext x; cases x <;> rfl
  have hind := (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have halg := h.isAlgebraic
  rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin] at halg
  exact halg

private theorem matrix_linear_prop_lem_1036 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} [Fintype ι]
    (v : ι → K) (core_arithmetic_eq_lem_15176 : gen v = ⊤) : (⊤ : IntermediateField κ K).FG := by
  classical
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hle : gen v ≤ (IntermediateField.adjoin κ (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact IntermediateField.subset_adjoin κ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ l)))
  have hx : x ∈ gen v := core_arithmetic_eq_lem_15176 ▸ IntermediateField.mem_top
  exact (IntermediateField.mem_restrictScalars _).mp (hle hx)

private theorem submodule_mem_lem_320 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (X : PolynomialRingsNs44) (E : Derivation ℚ X.K X.K)
    (hE : MatrixLinearNs2526.IsPolynomialRingsEqZeroPred8 X.κ E) : E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem matrix_linear_prop_lem_1616 {G : ℕ → ℕ} (hD : IsPolynomialRingsEqPred1040 G) {g h : ℕ} {X : PolynomialRingsNs44} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized2 g X y c w) (hgh : 2 * g ≤ h)
    {m : ℕ} (j : Fin m → γ) (hj : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) (d : Derivation ℚ X.K X.K)
    (hdc : ∀ b, AlgOfSize h y (d (c (j b)))) (h_step_hyp_60940 : ∀ i, AlgOfSize h y (d (X.T i))) (x : X.K)
    (hx : AlgOfSize h y x) : AlgOfSize (G h) y (d x) := by
  classical
  have hm : m ≤ Fintype.card γ := by
    have hinj : Function.Injective (c ∘ j) := hj.1.injective.comp Sum.inl_injective
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp hinj)
  have hle : gen (c ∘ j) ≤ X.κ := by
    rw [hS.base]; exact IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let X' : PolynomialRingsNs44 :=
    { K := X.K, κ := gen (c ∘ j),
      val_fld_5326 := ⟨Finset.univ.image (c ∘ j), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := matrix_linear_prop_lem_1036 _ _ hS.top, s := X.s, T := X.T, basis := matrix_linear_prop_lem_662 _ _ hj, D := X.D,
      vertical := fun i x hx => X.vertical i x (hle hx), dual := X.dual }
  have hS' : Sized2 h X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hS.indep
      base := rfl
      top := by
        refine eq_top_iff.mpr ?_
        show ⊤ ≤ gen (Sum.elim (c ∘ j) (Sum.elim c w))
        rw [← hS.top]
        exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have := hS.card_le
        show Fintype.card τ + Fintype.card (Fin m) + Fintype.card (γ ⊕ ι) + X.s ≤ h
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega
      size := ⟨fun b => artin_galois_prop_lem_3028 (by omega) (hS.size.1 _),
        fun l => by
          rcases l with l | l
          exacts [artin_galois_prop_lem_3028 (by omega) (hS.size.1 l), artin_galois_prop_lem_3028 (by omega) (hS.size.2.1 l)],
        fun i => artin_galois_prop_lem_3028 (by omega) (hS.size.2.2 i)⟩ }
  exact hD h X' τ (Fin m) (γ ⊕ ι) y (c ∘ j) (Sum.elim c w) d hS' hdc h_step_hyp_60940 x hx

set_option maxHeartbeats 1000000 in
theorem abs_eq_lem_274 : IsPolynomialRingsEqPred14 := by
  intro choice h_step_hyp_19878 minor ext G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 hD hR g X τ γ μ _ _ _ y c w hS K₀ _ _ hK₀ ι n deriv_sum_eq_of_coeff_lem T₀ hT B _ u hnB hu hlj
  classical
  have hG := hL.1
  have h_le_hyp_14222 : ∀ b, b ≤ G b := fun b => (Nat.le_add_right _ 2).trans (combinatorics_graph_le_lem_1332 hG b)
  have hfin : ∀ i ≤ 98, G^[i] (g + 2) ≤ G' g := fun i hi =>
    (hG.1.iterate i (combinatorics_graph_le_lem_1332 hG g)).trans <| by
      rw [← Function.iterate_succ_apply]
      exact (witt_subspace_le_lem_294 hG g (by omega : i + 1 ≤ 99)).trans (hL.2 g)
  have hs := hS.card_le
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · have h1 : 1 ≤ G' g := le_trans (by rw [Function.iterate_zero_apply]; omega) (hfin 0 (by omega))
    refine ⟨1, ∅, {1}, ⟨?_, ?_⟩, by simp, by simp,
      fun F _ z _ => ⟨by rw [tensor_liouville_eq_zero_lem_2]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
    · rw [Finset.card_singleton]; exact h1
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact artin_galois_prop_lem_3028 h1 (polynomial_rings_prop_lem_778 y)
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := choice X γ c hS.base K₀ hK₀ ι n deriv_sum_eq_of_coeff_lem T₀ hT
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350
  let E : ArtinGaloisNs758 := ⟨X.K, τ, y, hS.indep⟩
  have hmul : ∀ {h : ℕ} {a b : X.K}, AlgOfSize h y a → AlgOfSize h y b → AlgOfSize (G h) y (a * b) :=
    fun ha hb => (h_mem_hyp_2498 E _ _ _ ha hb).2.1
  have hinv : ∀ {h : ℕ} {a : X.K}, AlgOfSize h y a → AlgOfSize (G h) y a⁻¹ :=
    fun ha => (h_mem_hyp_2498 E _ _ _ ha ha).2.2.2.1
  have diff_det_eq_of_matrix_lem_6 : ∀ {h : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ X.K), Fintype.card κ ≤ h →
      (∀ a b, AlgOfSize h y (M a b)) → AlgOfSize (G h) y M.det :=
    fun M hc hM => (h_step_hyp_56674 E _ _).2 M hc hM
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {h h' : ℕ} {a : X.K}, h ≤ h' → AlgOfSize h y a → AlgOfSize h' y a :=
    fun hh ha => artin_galois_prop_lem_3028 hh ha
  have h0 : ∀ {h : ℕ}, 1 ≤ h → AlgOfSize h y (0 : X.K) := fun hh => artin_galois_prop_lem_3028 hh (matrix_linear_le_lem_1434 y)
  have h1 : ∀ {h : ℕ}, 1 ≤ h → AlgOfSize h y (1 : X.K) := fun hh => artin_galois_prop_lem_3028 hh (polynomial_rings_prop_lem_778 y)
  have c1 := h_le_hyp_14222 (g + 2)
  have c2 := h_le_hyp_14222 (G (g + 2))
  have matrix_linear_eq_lem_12938 := h_le_hyp_14222 (G (G (g + 2)))
  have combinatoricsGraphDef_634 := h_le_hyp_14222 (G (G (G (g + 2))))
  have combinatoricsGraphDef_290 := h_le_hyp_14222 (G (G (G (G (g + 2)))))
  have polynomial_rings_prop_lem_1164 := h_le_hyp_14222 (G (G (G (G (G (g + 2))))))
  have matrix_linear_prop_lem_1382 := h_le_hyp_14222 (G (G (G (G (G (G (g + 2)))))))
  have matrix_linear_prop_lem_1058 := h_le_hyp_14222 (G (G (G (G (G (G (G (g + 2))))))))
  have hS₁ : Sized2 (g + 2) X y c w := polynomial_rings_prop_lem_1226 (by omega) hS
  have h_coeff_ne_zero_hyp_14 : ∀ i x, AlgOfSize (g + 2) y x → AlgOfSize (G (g + 2)) y (X.D i x) := by
    intro i x hx
    refine hD (g + 2) X τ γ μ y c w (X.D i) hS₁ (fun j' => ?_) (fun i' => ?_) x hx
    · rw [X.vertical i _ (by rw [hS.base]; exact IntermediateField.subset_adjoin _ _ ⟨j', rfl⟩)]
      exact h0 (by omega)
    · rw [X.dual]; split_ifs
      exacts [h1 (by omega), h0 (by omega)]
  have h2g : 2 * (g + 2) ≤ G (g + 2) := by have := witt_subspace_le_lem_1242 hG (g + 2); nlinarith
  have h_step_hyp_14206 : ∀ a x, AlgOfSize (G (g + 2)) y x → AlgOfSize (G (G (g + 2))) y (δ a x) := by
    intro a x hx
    refine matrix_linear_prop_lem_1616 hD hS₁ h2g j hbasis (δ a) (fun b => ?_) (fun i => ?_) x hx
    · rcases (hδ a).2.2 b with h | h <;> rw [h]
      exacts [h0 (by omega), h1 (by omega)]
    · rw [(hδ a).2.1 i]; exact h0 (by omega)
  have diff_deriv_eq_lem_12 : ∀ (q : Fin k ⊕ Fin X.s) x, AlgOfSize (g + 2) y x →
      AlgOfSize (G (G (g + 2))) y (Sum.elim δ X.D q x) := by
    rintro (q | q) x hx
    · exact h_step_hyp_14206 q x (mvpoly_poly_ideal_exists_lem_42 (by omega) hx)
    · exact mvpoly_poly_ideal_exists_lem_42 (by omega) (h_coeff_ne_zero_hyp_14 q x hx)
  have core_arithmetic_eq_lem_15176 : ∀ a i, AlgOfSize (g + 2) y (ι (u a i)) := fun a i => mvpoly_poly_ideal_exists_lem_42 (by omega) (hu a i)
  have h_step_hyp_1538 : ∀ q a i, AlgOfSize (G (G (G (G (g + 2))))) y (Sum.elim δ X.D q (ι (u a i)) / ι (u a i)) := by
    intro q a i
    rw [div_eq_mul_inv]
    exact hmul (mvpoly_poly_ideal_exists_lem_42 (by omega) (diff_deriv_eq_lem_12 q _ (core_arithmetic_eq_lem_15176 a i))) (hinv (mvpoly_poly_ideal_exists_lem_42 (by omega) (core_arithmetic_eq_lem_15176 a i)))
  have hn : k + X.s = n := by simpa using Fintype.card_congr e
  have h_step_hyp_22058 : ∀ a (B' : Fin X.s → Fin k ⊕ Fin X.s),
      AlgOfSize (G (G (G (G (G (g + 2)))))) y (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B')) :=
    fun a B' => diff_det_eq_of_matrix_lem_6 _ (by simp; omega) fun i i' => h_step_hyp_1538 (.inr i') a (e (B' i))
  have h_step_hyp_31388 : ∀ a, AlgOfSize (G (G (G (G (G (g + 2)))))) y (MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a ∘ e)) :=
    fun a => diff_det_eq_of_matrix_lem_6 _ (by simp; omega) fun i i' => h_step_hyp_1538 i' a (e i)
  have h_eventually_hyp_128 : ∀ a, MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a ∘ e) = ψ * ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) :=
    fun a => by rw [matrix_linear_eq_lem_8170]; exact hcon (u a)
  have h_eq_hyp_4880 : ∀ a B' B₀, AlgOfSize (G (G (G (G (G (G (G (g + 2)))))))) y
      (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B' B₀
    rw [div_eq_mul_inv]; exact hmul (mvpoly_poly_ideal_exists_lem_42 (by omega) (h_step_hyp_22058 a B')) (hinv (h_step_hyp_22058 a B₀))
  have hρ : ∀ a B₀, AlgOfSize (G (G (G (G (G (G (G (g + 2)))))))) y
      (MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B₀
    rw [div_eq_mul_inv]; exact hmul (mvpoly_poly_ideal_exists_lem_42 (by omega) (h_step_hyp_31388 a)) (hinv (h_step_hyp_22058 a B₀))
  have hψs : AlgOfSize (G (G (G (G (G (G (G (g + 2)))))))) y ψ := by
    have h_step_hyp_62084 : ψ = MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a₀ ∘ e) * (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a₀)))⁻¹ := by
      rw [h_eventually_hyp_128, mul_assoc, mul_inv_cancel₀ ((map_ne_zero ι).mpr (hlj a₀).1), mul_one]
    rw [h_step_hyp_62084]; exact hmul (mvpoly_poly_ideal_exists_lem_42 (by omega) (h_step_hyp_31388 a₀)) (hinv (mvpoly_poly_ideal_exists_lem_42 (by omega) (hlj a₀).2))
  have deriv_coeff_nat_deg_le_lem_6 : n ^ X.s ≤ G (g + 2) :=
    (Nat.pow_le_pow_left (show n ≤ g + 2 by omega) _).trans
      (((Nat.pow_le_pow_right (by omega) (show X.s ≤ g + 2 by omega)).trans (hG.2 g)).trans
        (hG.1 (show g ≤ g + 2 by omega)))
  have h_le_hyp_8554 : ∀ p : B × (Fin X.s → Fin k ⊕ Fin X.s), ∃ S : Finset X.K, FewOptimal (G (G (G (G (G (G (G (G (g + 2))))))))) y S ∧ (∀ x ∈ S, x ∈ X.κ) ∧
      (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ≠ 0 → ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 X.K F),
        (∀ x ∈ S, x ∈ z.A) →
        (∀ B', MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ B') / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A) →
        MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A →
        ∀ (v : AbsoluteValue F ℝ) (r : ℝ), 1 ≤ r → (∀ x ∈ S, v (z.val x) ≤ r) →
        (∀ B', v (z.val (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ B') /
          MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ 1) →
        v (z.val (MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ (G (G (G (G (G (G (G (G (g + 2))))))))) * r ∧
        (IsNonarchimedean v → v (z.val (MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ r)) := by
    rintro ⟨a, B₀⟩
    by_cases h0 : MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀) = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun h => absurd h0 h⟩
    have hint := h_step_hyp_19878 X.K X.κ X.fg k X.s δ X.D (fun q => (hδ q).1) (fun E' h_exp_le_hyp_114 => submodule_mem_lem_320 ext X E' h_exp_le_hyp_114)
      (ι ∘ u a ∘ e) B₀ h0
    rw [hS.base] at hint
    have hcf : Fintype.card (Fin X.s → Fin k ⊕ Fin X.s) ≤ G (G (G (G (G (G (G (g + 2))))))) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]; omega
    obtain ⟨S, h_finite_hyp_88, h_step_hyp_9288, h_nat_deg_hyp_62⟩ := hR E (G (G (G (G (G (G (G (g + 2)))))))) γ (Fin X.s → Fin k ⊕ Fin X.s) c
      (fun B' => MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀))
      (MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀))
      ⟨show Fintype.card τ ≤ _ by omega, by omega, fun l => mvpoly_poly_ideal_exists_lem_42 (by omega) (hS.size.1 l)⟩
      ⟨show Fintype.card τ ≤ _ by omega, hcf, fun B' => h_eq_hyp_4880 a B' B₀⟩ (hρ a B₀) hint
    refine ⟨S, h_finite_hyp_88, fun x hx => hS.base ▸ h_step_hyp_9288 x hx, ?_⟩
    intro _ F _ z hSA hyA h_le_hyp_9082 v r hr h_eq_hyp_9568 hyv
    exact h_nat_deg_hyp_62 F z hSA hyA h_le_hyp_9082 v r hr h_eq_hyp_9568 hyv
  choose Sf h_finite_hyp_88 h_step_hyp_9288 h_nat_deg_hyp_62 using h_le_hyp_8554
  have hP : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (g + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]
    have hsq := witt_subspace_le_lem_1242 hG (G (g + 2))
    have : Fintype.card B * n ^ X.s ≤ G (g + 2) * G (g + 2) := Nat.mul_le_mul (by omega) deriv_coeff_nat_deg_le_lem_6
    nlinarith
  let S := Finset.univ.biUnion Sf
  let I₀ : Finset X.K := {ψ, ψ⁻¹} ∪ Finset.univ.image fun a => ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a))
  let I₁ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ p.2)
  let I₂ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u p.1 ∘ e ∘ p.2))⁻¹
  have h_card_le_hyp_104 : S.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) * (G (G (G (G (G (G (G (G (g + 2))))))))) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => (h_finite_hyp_88 p).1).trans (by simp))
  have hI₀ : I₀.card ≤ 2 + Fintype.card B :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have hI₁ : I₁.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hI₂ : I₂.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hcard : (S ∪ I₀ ∪ I₁ ∪ I₂).card ≤ G (G (G (G (G (G (G (G (G (g + 2))))))))) := by
    have e1 := Finset.card_union_le (S ∪ I₀ ∪ I₁) I₂
    have e2 := Finset.card_union_le (S ∪ I₀) I₁
    have matrix_linear_eq_lem_9940 := Finset.card_union_le S I₀
    have hsq := witt_subspace_le_lem_1242 hG (G (G (G (G (G (G (G (G (g + 2)))))))))
    have h_eq_hyp_5400 : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have h_card_le_hyp_130 : Fintype.card B ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have := Nat.mul_le_mul_right (G (G (G (G (G (G (G (G (g + 2))))))))) h_eq_hyp_5400
    nlinarith
  have matrix_linear_eq_lem_12148 := h_le_hyp_14222 (G (G (G (G (G (G (G (G (g + 2)))))))))
  have hsize : ∀ x ∈ S ∪ I₀ ∪ I₁ ∪ I₂, AlgOfSize (G (G (G (G (G (G (G (G (G (g + 2)))))))))) y x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
          exact mvpoly_poly_ideal_exists_lem_42 (by omega) ((h_finite_hyp_88 p).2 x hp)
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact mvpoly_poly_ideal_exists_lem_42 (by omega) hψs
            · rw [Finset.mem_singleton.mp hx]; exact mvpoly_poly_ideal_exists_lem_42 (by omega) (hinv hψs)
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact mvpoly_poly_ideal_exists_lem_42 (by omega) (hlj a).2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        exact mvpoly_poly_ideal_exists_lem_42 (by omega) (h_step_hyp_22058 p.1 p.2)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact mvpoly_poly_ideal_exists_lem_42 (by omega) (hinv (h_step_hyp_22058 p.1 p.2))
  have h_log_le_hyp_542 : G (G (G (G (G (G (G (G (G (g + 2))))))))) ≤ G' g := hfin 9 (by norm_num)
  have hMN : (G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) ≤ G' g := hfin 8 (by norm_num)
  refine ⟨ψ, S, S ∪ I₀ ∪ I₁ ∪ I₂, ⟨hcard.trans h_log_le_hyp_542, fun x hx => mvpoly_poly_ideal_exists_lem_42 h_log_le_hyp_542 (hsize x hx)⟩, fun x hx => ?_,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), fun F _ z h𝒢 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact h_step_hyp_9288 p x hp
  have h_step_hyp_58592 : ψ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
  have h_mem_hyp_3312 : ψ⁻¹ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  have h_step_hyp_4882 : ∀ a, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) ∈ z.A := fun a => h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have h_le_hyp_14552 : ∀ a B', MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B')))))
  have h_step_hyp_39066 : ∀ a B', (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B'))⁻¹ ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B'))))
  refine ⟨polynomial_rings_ne_zero_lem_4 z h_step_hyp_58592 h_mem_hyp_3312 hψ, fun v r hr h_eq_hyp_9568 a => ?_⟩
  have hfne : MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ≠ 0 := by
    rw [h_eventually_hyp_128]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr (hlj a).1)
  obtain ⟨B₁, hB₁⟩ := minor X.K k X.s δ X.D (ι ∘ u a ∘ e) hfne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B' => MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') ≠ 0)
    (fun B' => v (z.val (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B')))) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have h_step_hyp_21172 : z.val (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀)) ≠ 0 := polynomial_rings_ne_zero_lem_4 z (h_le_hyp_14552 a B₀) (h_step_hyp_39066 a B₀) hB₀
  have hpos : 0 < v (z.val (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀))) := v.pos h_step_hyp_21172
  have h_le_hyp_3174 : ∀ B', MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A :=
    fun B' => by rw [div_eq_mul_inv]; exact z.A.mul_mem (h_le_hyp_14552 a B') (h_step_hyp_39066 a B₀)
  have hfA : MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ∈ z.A := by
    rw [h_eventually_hyp_128]; exact z.A.mul_mem h_step_hyp_58592 (h_step_hyp_4882 a)
  have h_le_hyp_9082 : MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A := by
    rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (h_step_hyp_39066 a B₀)
  have hrv : ∀ B', v (z.val (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') /
      MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀))) ≤ 1 := by
    intro B'
    by_cases hB' : MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') = 0
    · rw [hB', zero_div, artin_galois_eq_zero_lem_6, map_zero]; exact zero_le_one
    · have hmul' : MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀) *
          MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀) = MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B') :=
        div_mul_cancel₀ _ hB₀
      have h1 : v (z.val (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B'))) ≤
          v (z.val (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀))) :=
        hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
      rw [← hmul', artin_galois_mem_lem_24 z (h_le_hyp_3174 B') (h_le_hyp_14552 a B₀), map_mul] at h1
      exact (mul_le_iff_le_one_left hpos).mp h1
  obtain ⟨hb, hb'⟩ := h_nat_deg_hyp_62 (a, B₀) hB₀ F z
    (fun x hx => h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩))))) h_le_hyp_3174 h_le_hyp_9082 v r hr
    (fun x hx => h_eq_hyp_9568 x (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩)) hrv
  have h_eq_hyp_322 : z.val ψ * z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a))) =
      z.val (MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀)) *
        z.val (MatrixLinearNs2526.matrixDetDef_90 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    rw [← artin_galois_mem_lem_24 z h_step_hyp_58592 (h_step_hyp_4882 a), ← artin_galois_mem_lem_24 z h_le_hyp_9082 (h_le_hyp_14552 a B₀), div_mul_cancel₀ _ hB₀, h_eventually_hyp_128]
  have hcast : ((G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast hMN
  refine ⟨e ∘ B₀, ?_, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_8170]; exact h_step_hyp_21172
  · rw [h_eq_hyp_322, map_mul, matrix_linear_eq_lem_8170]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hcast (by linarith))) (v.nonneg _)
  · intro hna
    rw [h_eq_hyp_322, map_mul, matrix_linear_eq_lem_8170]
    exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

end Arithmetic2.V.EffectiveForm.Field
