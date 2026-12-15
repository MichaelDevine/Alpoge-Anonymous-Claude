module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial Module
open Fintype (card)

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private lemma combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) hij b).trans (hG.1.iterate j hb)

private lemma core_arithmetic_le_lem_4444 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 1) * (b + 2) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc (b + 1) * (b + 2) ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma matrix_linear_prop_lem_18 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {a b d M : ℕ} (ha : a ≤ b * M) (hb : b ≤ M)
    (hd : d ≤ M) : a + b + b + d + 2 ≤ G M := by
  have := core_arithmetic_le_lem_4444 hG M
  have : b * M ≤ M * M := Nat.mul_le_mul_right _ hb
  nlinarith

private lemma matrix_linear_eq_lem_1888 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    abelianHeightsDef_608 d u = MatrixLinearNs2526.matrixDetDef_90 d u :=
  (Matrix.det_transpose _).symm

private lemma matrix_linear_prop_lem_662 {K ι ι' : Type} [Field K] [CharZero K] {x : ι → K}
    {t : ι' → K} (h : IsTranscendenceBasis ℚ (Sum.elim x t)) : IsTranscendenceBasis (gen x) t := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hswap : Sum.elim x t ∘ Sum.swap = Sum.elim t x := by ext (_ | _) <;> rfl
  have hind : AlgebraicIndependent ℚ (Sum.elim t x) :=
    hswap ▸ h.1.comp _ Sum.swap_leftInverse.injective
  refine (AlgebraicIndependent.sumElim_iff.mp hind).2.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have := h.isAlgebraic
  rw [show Algebra.adjoin ℚ (Set.range (Sum.elim x t)) =
    (Algebra.adjoin (Algebra.adjoin ℚ (Set.range x)) (Set.range t)).restrictScalars ℚ by
      rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin]] at this
  exact this

private lemma matrix_linear_prop_lem_2188 {K ι : Type} [Field K] [CharZero K] [Finite ι]
    (L : IntermediateField ℚ K) (v : ι → K) (core_arithmetic_eq_lem_15176 : gen v = ⊤) :
    (⊤ : IntermediateField L K).FG := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x ∈ gen v := core_arithmetic_eq_lem_15176 ▸ IntermediateField.mem_top
  have hle : gen v ≤
      (IntermediateField.adjoin L (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ =>
      IntermediateField.subset_adjoin L _ (by simp [← hi])
  exact hle hx

private lemma submodule_mem_lem_304 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (X : PolynomialRingsNs44)
    (E : Derivation ℚ X.K X.K) (hE : MatrixLinearNs2526.IsPolynomialRingsEqZeroPred8 X.κ E) :
    E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

section Point
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private lemma polynomial_rings_eq_lem_4206 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma artin_galois_mem_lem_24 {x x' : K} (hx : x ∈ z.A) (hx' : x' ∈ z.A) :
    z.val (x * x') = z.val x * z.val x' := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hx', polynomial_rings_eq_lem_4206 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

private lemma tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]
  exact map_one z.φ

private lemma artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

private lemma matrix_linear_eq_lem_182 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ * z.val x = 1 := by
  rw [← artin_galois_mem_lem_24 z hx' hx, inv_mul_cancel₀ h0, tensor_liouville_eq_zero_lem_2]

private lemma matrix_linear_exists_lem_188 {β : Type} [Finite β] (v : AbsoluteValue F ℝ) (M : β → K)
    (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0) :
    ∃ b₀, M b₀ ≠ 0 ∧ z.val (M b₀) ≠ 0 ∧ ∀ b, v (z.val (M b / M b₀)) ≤ 1 := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => M b ≠ 0)
    (fun b => v (z.val (M b))) ⟨b₁, by simpa using h₁⟩
  have h₀ : M b₀ ≠ 0 := (Finset.mem_filter.mp hb₀).2
  have hinv := matrix_linear_eq_lem_182 z (hM b₀).1 (hM b₀).2 h₀
  have core_arithmetic_eq_lem_15176 : z.val (M b₀) ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  refine ⟨b₀, h₀, core_arithmetic_eq_lem_15176, fun b => ?_⟩
  by_cases hb : M b = 0
  · simp [hb, artin_galois_eq_zero_lem_6]
  rw [div_eq_mul_inv, artin_galois_mem_lem_24 z (hM b).1 (hM b₀).2, map_mul]
  have hle : v (z.val (M b)) ≤ v (z.val (M b₀)) := hmax b (by simpa using hb)
  have matrix_linear_le_lem_796 : v (z.val (M b₀)⁻¹) * v (z.val (M b₀)) = 1 := by rw [← map_mul, hinv, map_one]
  nlinarith [v.nonneg (z.val (M b₀)⁻¹)]

end Point

private lemma matrix_linear_mem_lem_780 {G : ℕ → ℕ} (hR : IsPolynomialRingsExistsPred480 G) (E : ArtinGaloisNs758) (g : ℕ)
    {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (ρ : E.K) (P : Prop)
    (hc : E.ConvexMeasureNs1988 g c) (hy : E.ConvexMeasureNs1988 g y) (hρ : AlgOfSize g E.y ρ)
    (h : P → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ) :
    ∃ S : Finset E.K, FewOptimal (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F]
      (z : CoreArithmeticNs62 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
      (∀ i, w (z.val (y i)) ≤ 1) → P →
        w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  by_cases hP : P
  · obtain ⟨S, hS, hSc, hb⟩ := hR E g γ ι c y ρ hc hy hρ (h hP)
    exact ⟨S, hS, hSc, fun F _ z hS hy hρ w μ hμ hw hy' _ => hb F z hS hy hρ w μ hμ hw hy'⟩
  · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun _ _ _ _ _ _ _ _ _ _ _ hp => absurd hp hP⟩

private lemma witt_subspace_prop_of_prime_lem_6 {K F β : Type} [Field K] [Field F] [Finite β] (z : CoreArithmeticNs62 K F)
    (v : AbsoluteValue F ℝ) (N r : ℝ) (f : K) (M : β → K) (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A)
    (hf : f ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ b₀, M b₀ ≠ 0 → (∀ b, v (z.val (M b / M b₀)) ≤ 1) →
      v (z.val (f / M b₀)) ≤ N * r ∧ (IsNonarchimedean v → v (z.val (f / M b₀)) ≤ r)) :
    ∃ b₀, z.val (M b₀) ≠ 0 ∧ v (z.val f) ≤ N * r * v (z.val (M b₀)) ∧
      (IsNonarchimedean v → v (z.val f) ≤ r * v (z.val (M b₀))) := by
  obtain ⟨b₀, h0, abs_sum_le_lem_246, hle⟩ := matrix_linear_exists_lem_188 z v M hM h₁
  obtain ⟨hb, hb'⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 b₀ h0 hle
  have hq : f / M b₀ ∈ z.A := by rw [div_eq_mul_inv]; exact z.A.mul_mem hf (hM b₀).2
  have zmodDef_48 : v (z.val f) = v (z.val (f / M b₀)) * v (z.val (M b₀)) := by
    rw [← map_mul, ← artin_galois_mem_lem_24 z hq (hM b₀).1, div_mul_cancel₀ _ h0]
  refine ⟨b₀, abs_sum_le_lem_246, ?_, fun hna => ?_⟩
  · rw [zmodDef_48]; exact mul_le_mul_of_nonneg_right hb (v.nonneg _)
  · rw [zmodDef_48]; exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

private lemma matrix_linear_prop_lem_2232 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_12012 : IsPolynomialRingsEqPred1040 G)
    {g : ℕ} {X : PolynomialRingsNs44} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (hX : Sized2 g X y c w) {m : ℕ} (j : Fin m → γ)
    (hbasis : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) {x₀ : X.K} (hx₀ : AlgOfSize g y x₀)
    (d : Derivation ℚ X.K X.K) (hc : ∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1)
    (h_step_hyp_26526 : ∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) {x : X.K} (hx : AlgOfSize g y x) :
    AlgOfSize (G^[4] (2 * g)) y (d x / x) := by
  classical
  let E : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hg : ∀ i, g ≤ G^[i] (2 * g) := fun i =>
    (by omega : g ≤ 2 * g).trans (combinatorics_graph_le_lem_1586 hG (Nat.zero_le i) le_rfl)
  have matrix_linear_le_lem_662 : ∀ v : X.K, v = 0 ∨ v = 1 → AlgOfSize (G (2 * g)) y v := by
    have h₀ : AlgOfSize (2 * g) y x₀ := artin_galois_prop_lem_3028 (hg 0) hx₀
    have hq := (hS.1 E (2 * g) _ _ h₀ h₀).2.2.2.2.2
    rintro v (rfl | rfl)
    · simpa using hq 0 (by simp)
    · simpa using hq 1 (by simpa using Nat.one_le_two_pow)
  have h_inj_hyp_82 : Function.Injective j := fun a b h =>
    Sum.inl_injective (hbasis.1.injective (by simp [h]))
  have hm : m ≤ card γ := by simpa using Fintype.card_le_of_injective j h_inj_hyp_82
  have hsub : gen (c ∘ j) ≤ X.κ := hX.base ▸
    IntermediateField.adjoin.mono ℚ _ _ (Set.range_comp_subset_range j c)
  let X' : PolynomialRingsNs44 :=
    { K := X.K, κ := gen (c ∘ j), val_fld_5326 := ⟨Finset.univ.image (c ∘ j), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := matrix_linear_prop_lem_2188 _ _ hX.top, s := X.s, T := X.T,
      basis := matrix_linear_prop_lem_662 hbasis, D := X.D,
      vertical := fun i x hx => X.vertical i x (hsub hx), dual := X.dual }
  have h_card_eq_hyp_22 := hX.card_le
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x : X.K}, AlgOfSize g y x → AlgOfSize (G (2 * g)) y x := fun h =>
    artin_galois_prop_lem_3028 (hg 1) h
  have hX' : Sized2 (G (2 * g)) X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hX.indep, base := rfl
      top := by
        rw [eq_top_iff, ← hX.top]
        exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have : 2 * g ≤ G^[1] (2 * g) := combinatorics_graph_le_lem_1332 hG _
        simp only [Fintype.card_sum, Fintype.card_fin]
        change card τ + m + (card γ + card μ) + X.s ≤ G^[1] (2 * g)
        omega
      size := ⟨fun b => mvpoly_poly_ideal_exists_lem_42 (hX.size.1 (j b)), fun l => by
        cases l with
        | inl b => exact mvpoly_poly_ideal_exists_lem_42 (hX.size.1 b)
        | inr b => exact mvpoly_poly_ideal_exists_lem_42 (hX.size.2.1 b), fun i => mvpoly_poly_ideal_exists_lem_42 (hX.size.2.2 i)⟩ }
  have hd : AlgOfSize (G^[2] (2 * g)) y (d x) :=
    h_step_hyp_12012 (G (2 * g)) X' τ (Fin m) (γ ⊕ μ) y (c ∘ j) (Sum.elim c w) d hX'
      (fun b => matrix_linear_le_lem_662 _ (hc b)) (fun i => matrix_linear_le_lem_662 _ (h_step_hyp_26526 i)) x (mvpoly_poly_ideal_exists_lem_42 hx)
  have hi : AlgOfSize (G^[3] (2 * g)) y x⁻¹ :=
    (hS.1 E (G^[2] (2 * g)) x x (artin_galois_prop_lem_3028 (hg 2) hx) (artin_galois_prop_lem_3028 (hg 2) hx)).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 E (G^[3] (2 * g)) _ _ (artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl)
    hd) hi).2.1

theorem abs_eq_lem_274 : IsPolynomialRingsEqPred14 := by
  classical
  intro h_step_hyp_13276 h_step_hyp_9258 h_step_hyp_55644 h_step_hyp_15928 G G' hL hS h_step_hyp_12012 hR g X τ γ μ _ _ _ y c w hX K₀ _ _ h_step_hyp_50974 ι n deriv_sum_eq_of_coeff_lem
    T₀ hT B _ u hcard hu matrix_eq_zero_lem_168
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · exact ⟨1, ∅, ∅, ⟨by simp, by simp⟩, by simp, subset_rfl, fun F _ z _ =>
      ⟨by rw [tensor_liouville_eq_zero_lem_2]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := h_step_hyp_13276 X γ c hX.base K₀ h_step_hyp_50974 ι n deriv_sum_eq_of_coeff_lem T₀ hT
  have hG := hL.1
  set core_arithmetic_eq_of_matrix_lem_476 : ℕ → ℕ := fun i => G^[i] (2 * g)
  have abs_lt_lem_486 : ∀ i, G (core_arithmetic_eq_of_matrix_lem_476 i) = core_arithmetic_eq_of_matrix_lem_476 (i + 1) := fun i =>
    (Function.iterate_succ_apply' G i _).symm
  have supp_le_lem_24 : ∀ {i i'}, i ≤ i' → core_arithmetic_eq_of_matrix_lem_476 i ≤ core_arithmetic_eq_of_matrix_lem_476 i' := fun h => combinatorics_graph_le_lem_1586 hG h le_rfl
  have two_le : 2 * g ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have convex_measure_eq_zero_lem_44 : core_arithmetic_eq_of_matrix_lem_476 0 = 2 * g := rfl
  have pow_le : (g + 2) ^ (g + 2) ≤ core_arithmetic_eq_of_matrix_lem_476 1 :=
    (hG.2 g).trans ((hG.1 (by omega : g ≤ 2 * g)).trans_eq (Function.iterate_one G ▸ rfl))
  have core_arithmetic_le_lem_6248 : ∀ i ≤ 98, core_arithmetic_eq_of_matrix_lem_476 i ≤ G' g := fun i hi =>
    calc core_arithmetic_eq_of_matrix_lem_476 i = G^[i] (2 * g) := rfl
      _ ≤ G^[i] (G g) := hG.1.iterate i two_le
      _ = G^[i + 1] g := (Function.iterate_succ_apply G i g).symm
      _ ≤ G^[99] g := combinatorics_graph_le_lem_1586 hG (by omega) le_rfl
      _ ≤ G' g := hL.2 g
  have h_card_eq_hyp_22 := hX.card_le
  have hs : X.s ≤ g := by omega
  have hng : n ≤ g := by omega
  have hgl : ∀ i, g ≤ core_arithmetic_eq_of_matrix_lem_476 i := fun i => (show g ≤ core_arithmetic_eq_of_matrix_lem_476 0 by omega).trans (supp_le_lem_24 (Nat.zero_le i))
  let E : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {i i' : ℕ} {x : X.K}, i ≤ i' → AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 i) y x → AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 i') y x :=
    fun h => artin_galois_prop_lem_3028 (supp_le_lem_24 h)
  have hg : ∀ i {x : X.K}, AlgOfSize g y x → AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 i) y x := fun i =>
    artin_galois_prop_lem_3028 (hgl i)
  have hmul : ∀ i {x x' : X.K}, AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 i) y x → AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 i) y x' →
      AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 (i + 1)) y (x * x') := fun i {x x'} hx hx' => by
    rw [← abs_lt_lem_486]; exact (hS.1 E (core_arithmetic_eq_of_matrix_lem_476 i) x x' hx hx').2.1
  have hinv : ∀ i {x : X.K}, AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 i) y x → AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 (i + 1)) y x⁻¹ :=
    fun i {x} hx => by rw [← abs_lt_lem_486]; exact (hS.1 E (core_arithmetic_eq_of_matrix_lem_476 i) x x hx hx).2.2.2.1
  have diff_det_eq_of_matrix_lem_6 : ∀ i {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K), card ι ≤ core_arithmetic_eq_of_matrix_lem_476 i →
      (∀ a b, AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 i) y (M a b)) → AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 (i + 1)) y M.det :=
    fun i ι _ _ M hc hM => by rw [← abs_lt_lem_486]; exact (hS.2.1 E (core_arithmetic_eq_of_matrix_lem_476 i) ι).2 M hc hM
  have hdx : ∀ d : Derivation ℚ X.K X.K, (∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1) →
      (∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) → ∀ x, AlgOfSize g y x →
        AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 4) y (d x / x) := fun d hc h_step_hyp_26526 x hx =>
    matrix_linear_prop_lem_2232 hG hS h_step_hyp_12012 hX j hbasis (matrix_eq_zero_lem_168 a₀).2 d hc h_step_hyp_26526 hx
  have core_arithmetic_eq_lem_7230 : ∀ l : Fin k ⊕ Fin X.s,
      (∀ b, Sum.elim δ X.D l (c (j b)) = 0 ∨ Sum.elim δ X.D l (c (j b)) = 1) ∧
      ∀ i, Sum.elim δ X.D l (X.T i) = 0 ∨ Sum.elim δ X.D l (X.T i) = 1 := by
    rintro (a | i)
    · exact ⟨(hδ a).2.2, fun i => .inl ((hδ a).2.1 i)⟩
    · refine ⟨fun b => .inl (X.vertical i _ ?_), fun i' => ?_⟩
      · exact hX.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨j b, rfl⟩
      · simp only [Sum.elim_inr, X.dual]
        split_ifs <;> simp
  let ξ : B → Fin k ⊕ Fin X.s → X.K := fun a => ι ∘ u a ∘ e
  let full : B → X.K := fun a => MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ξ a)
  let β := Fin X.s → Fin k ⊕ Fin X.s
  let matrix_det_deriv_eq_zero_lem : B → β → X.K := fun a b => MatrixLinearNs2526.matrixDetDef_90 X.D (ξ a ∘ b)
  have matrix_linear_eq_lem_14132 : card (Fin k ⊕ Fin X.s) = n := by simpa using Fintype.card_congr e
  have h_step_hyp_31388 : ∀ a, AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 5) y (full a) := fun a =>
    diff_det_eq_of_matrix_lem_6 4 _ (by rw [matrix_linear_eq_lem_14132]; exact hng.trans (hgl 4))
      fun i l => hdx _ (core_arithmetic_eq_lem_7230 l).1 (core_arithmetic_eq_lem_7230 l).2 _ (hu a (e i))
  have h_step_hyp_59696 : ∀ a b, AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 5) y (matrix_det_deriv_eq_zero_lem a b) := fun a b =>
    diff_det_eq_of_matrix_lem_6 4 _ (by simpa using hs.trans (hgl 4))
      fun i l => hdx _ (core_arithmetic_eq_lem_7230 (.inr l)).1 (core_arithmetic_eq_lem_7230 (.inr l)).2 _ (hu a (e (b i)))
  have h_step_hyp_28892 : ∀ a, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) ≠ 0 := fun a => (map_ne_zero ι).mpr (matrix_eq_zero_lem_168 a).1
  have h_step_hyp_55128 : ∀ a, full a = ψ * ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) := fun a => by
    rw [matrix_linear_eq_lem_1888]; exact hcon (u a)
  have hψs : AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 6) y ψ := by
    have : ψ = full a₀ * (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a₀)))⁻¹ := by
      rw [h_step_hyp_55128, mul_inv_cancel_right₀ (h_step_hyp_28892 a₀)]
    rw [this]
    exact hmul 5 (h_step_hyp_31388 a₀) (hinv 4 (hg 4 (matrix_eq_zero_lem_168 a₀).2))
  have h_inj_hyp_124 : AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 7) y ψ⁻¹ := hinv 6 hψs
  have hquot : ∀ {x x' : X.K}, AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 5) y x → AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 5) y x' →
      AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 7) y (x / x') := fun hx hx' => by
    rw [div_eq_mul_inv]; exact hmul 6 (mvpoly_poly_ideal_exists_lem_42 (by norm_num) hx) (hinv 5 hx')
  have hβ : card β = n ^ X.s := by simp only [β, Fintype.card_fun, matrix_linear_eq_lem_14132, Fintype.card_fin]
  have hP : card (B × β) ≤ (g + 2) ^ (g + 2) := by
    rw [Fintype.card_prod, hβ]
    calc card B * n ^ X.s ≤ (g + 2) * (g + 2) ^ X.s :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (g + 2) ^ (X.s + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_hyp_8564 : card (B × β) ≤ core_arithmetic_eq_of_matrix_lem_476 7 := hP.trans (pow_le.trans (supp_le_lem_24 (by norm_num)))
  have h_le_hyp_3514 : card β ≤ core_arithmetic_eq_of_matrix_lem_476 7 := (Fintype.card_le_of_surjective Prod.snd
    fun b => ⟨(a₀, b), rfl⟩).trans h_step_hyp_8564
  have hcF : E.ConvexMeasureNs1988 (core_arithmetic_eq_of_matrix_lem_476 7) c := ⟨(by omega : card τ ≤ g).trans (hgl 7),
    (by omega : card γ ≤ g).trans (hgl 7), fun l => hg 7 (hX.size.1 l)⟩
  choose Sf h_finite_hyp_88 h_step_hyp_9288 h_nat_deg_hyp_62 using fun p : B × β =>
    matrix_linear_mem_lem_780 hR E (core_arithmetic_eq_of_matrix_lem_476 7) c (fun b => matrix_det_deriv_eq_zero_lem p.1 b / matrix_det_deriv_eq_zero_lem p.1 p.2) (full p.1 / matrix_det_deriv_eq_zero_lem p.1 p.2)
      (matrix_det_deriv_eq_zero_lem p.1 p.2 ≠ 0) hcF ⟨(by omega : card τ ≤ g).trans (hgl 7), h_le_hyp_3514,
        fun b => hquot (h_step_hyp_59696 p.1 b) (h_step_hyp_59696 p.1 p.2)⟩ (hquot (h_step_hyp_31388 p.1) (h_step_hyp_59696 p.1 p.2))
      fun h => hX.base ▸ h_step_hyp_9258 X.K X.κ X.fg k X.s δ X.D (fun a => (hδ a).1)
        (submodule_mem_lem_304 h_step_hyp_15928 X) (ξ p.1) p.2 h
  let h_step_hyp_50794 : Finset X.K := Finset.univ.biUnion Sf
  let i₁ : Finset X.K := Finset.univ.image fun p : B × β => matrix_det_deriv_eq_zero_lem p.1 p.2
  let i₂ : Finset X.K := Finset.univ.image fun p : B × β => (matrix_det_deriv_eq_zero_lem p.1 p.2)⁻¹
  let i₃ : Finset X.K := Finset.univ.image fun a => ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a))
  let 𝒢 : Finset X.K := h_step_hyp_50794 ∪ i₁ ∪ i₂ ∪ i₃ ∪ {ψ, ψ⁻¹}
  have h_mem_hyp_2650 : ∀ x, x ∈ h_step_hyp_50794 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ 𝒢 := by
    intro x hx
    simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨ψ, h_step_hyp_50794, 𝒢, ⟨?_, ?_⟩, ?_, fun x hx => h_mem_hyp_2650 x (.inl hx), ?_⟩
  · have h_mem_hyp_3668 : h_step_hyp_50794.card ≤ card (B × β) * core_arithmetic_eq_of_matrix_lem_476 8 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p, (Sf p).card ≤ ∑ _p : B × β, core_arithmetic_eq_of_matrix_lem_476 8 :=
            Finset.sum_le_sum fun p _ => (abs_lt_lem_486 7) ▸ (h_finite_hyp_88 p).1
        _ = card (B × β) * core_arithmetic_eq_of_matrix_lem_476 8 := by simp
    have e₁ : 𝒢.card ≤ (h_step_hyp_50794 ∪ i₁ ∪ i₂ ∪ i₃).card + ({ψ, ψ⁻¹} : Finset X.K).card :=
      Finset.card_union_le _ _
    have e₂ := Finset.card_union_le (h_step_hyp_50794 ∪ i₁ ∪ i₂) i₃
    have e₃ := Finset.card_union_le (h_step_hyp_50794 ∪ i₁) i₂
    have e₄ := Finset.card_union_le h_step_hyp_50794 i₁
    have f₁ : i₁.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₂ : i₂.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₃ : i₃.card ≤ card B := Finset.card_image_le.trans (by simp)
    have f₄ : ({ψ, ψ⁻¹} : Finset X.K).card ≤ 2 := Finset.card_le_two
    have := matrix_linear_prop_lem_18 hG h_mem_hyp_3668 (h_step_hyp_8564.trans (supp_le_lem_24 (by norm_num)))
      ((by omega : card B ≤ g).trans (hgl 8))
    rw [abs_lt_lem_486] at this
    exact (by omega : 𝒢.card ≤ core_arithmetic_eq_of_matrix_lem_476 (8 + 1)).trans (core_arithmetic_le_lem_6248 9 (by norm_num))
  · intro x hx
    have h_dvd_hyp_98 : ∀ {x : X.K}, AlgOfSize (core_arithmetic_eq_of_matrix_lem_476 8) y x → AlgOfSize (G' g) y x :=
      artin_galois_prop_lem_3028 (core_arithmetic_le_lem_6248 8 (by norm_num))
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h_dvd_hyp_98 (mvpoly_poly_ideal_exists_lem_42 (by norm_num) hψs)
      · rw [Finset.mem_singleton.mp hx]; exact h_dvd_hyp_98 (mvpoly_poly_ideal_exists_lem_42 (by norm_num) h_inj_hyp_124)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_dvd_hyp_98 (hg 8 (matrix_eq_zero_lem_168 a).2)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_dvd_hyp_98 (mvpoly_poly_ideal_exists_lem_42 (by norm_num) (hinv 5 (h_step_hyp_59696 p.1 p.2)))
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
      exact h_dvd_hyp_98 (by rw [← abs_lt_lem_486]; exact (h_finite_hyp_88 p).2 x hp)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_dvd_hyp_98 (mvpoly_poly_ideal_exists_lem_42 (by norm_num) (h_step_hyp_59696 p.1 p.2))
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hX.base ▸ h_step_hyp_9288 p x hp
  intro F _ z h𝒢
  have hA : ∀ {x}, x ∈ h_step_hyp_50794 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ z.A :=
    fun h => h𝒢 _ (h_mem_hyp_2650 _ h)
  have h_step_hyp_58592 : ψ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inl rfl)))))
  have h_mem_hyp_3312 : ψ⁻¹ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inr rfl)))))
  have h_le_hyp_14552 : ∀ a b, matrix_det_deriv_eq_zero_lem a b ∈ z.A ∧ (matrix_det_deriv_eq_zero_lem a b)⁻¹ ∈ z.A := fun a b =>
    ⟨hA (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))),
      hA (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))))⟩
  have h_step_hyp_36432 : ∀ a, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) ∈ z.A := fun a =>
    hA (.inr (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  refine ⟨right_ne_zero_of_mul_eq_one (matrix_linear_eq_lem_182 z h_step_hyp_58592 h_mem_hyp_3312 hψ), fun v r hr h_step_hyp_39036 a => ?_⟩
  have coeff_ne_zero_of_val_lem : full a ≠ 0 := by rw [h_step_hyp_55128]; exact mul_ne_zero hψ (h_step_hyp_28892 a)
  obtain ⟨b₁, hb₁⟩ := h_step_hyp_55644 X.K k X.s δ X.D (ξ a) coeff_ne_zero_of_val_lem
  have hfA : full a ∈ z.A := by rw [h_step_hyp_55128]; exact z.A.mul_mem h_step_hyp_58592 (h_step_hyp_36432 a)
  obtain ⟨b₀, abs_sum_le_lem_246, hb, hb'⟩ := witt_subspace_prop_of_prime_lem_6 z v (G (core_arithmetic_eq_of_matrix_lem_476 7)) r (full a) (matrix_det_deriv_eq_zero_lem a) (h_le_hyp_14552 a) hfA hb₁
    fun b₀ h0 hle => h_nat_deg_hyp_62 (a, b₀) F z
      (fun x hx => hA (.inl (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)))
      (fun b => by rw [div_eq_mul_inv]; exact z.A.mul_mem (h_le_hyp_14552 a b).1 (h_le_hyp_14552 a b₀).2)
      (by rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (h_le_hyp_14552 a b₀).2) v r hr
      (fun x hx => h_step_hyp_39036 x (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)) hle h0
  have zmodDef_48 : z.val ψ * z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a))) = z.val (full a) := by
    rw [← artin_galois_mem_lem_24 z h_step_hyp_58592 (h_step_hyp_36432 a), h_step_hyp_55128]
  have hlj : abelianHeightsDef_608 X.D (ι ∘ u a ∘ (e ∘ b₀)) = matrix_det_deriv_eq_zero_lem a b₀ := matrix_linear_eq_lem_1888 _ _
  have val_fld_650 : (G (core_arithmetic_eq_of_matrix_lem_476 7) : ℝ) ≤ G' g := by
    exact_mod_cast (abs_lt_lem_486 7).trans_le (core_arithmetic_le_lem_6248 8 (by norm_num))
  refine ⟨e ∘ b₀, by rw [hlj]; exact abs_sum_le_lem_246, ?_, fun hna => ?_⟩
  · rw [hlj, zmodDef_48]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right val_fld_650 (by linarith))
      (v.nonneg _))
  · rw [hlj, zmodDef_48]
    exact hb' hna

end Arithmetic2.V.EffectiveForm.Field
