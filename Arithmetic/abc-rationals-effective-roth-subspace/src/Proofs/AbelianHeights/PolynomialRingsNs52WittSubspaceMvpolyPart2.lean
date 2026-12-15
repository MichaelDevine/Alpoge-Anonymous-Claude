import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmetic1274Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

namespace AbelianHeightsNs466

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_56 c x P = aeval (Sum.elim c x) P := by
  simp [mvpolyPolyDef_56, aeval_def, algebraMap_int_eq]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) = mvpolyPolyDef_56 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = mvpolyPolyDef_56 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvpolyPolyDef_56]
    · rintro (k | l) <;> simp [mvpolyPolyDef_56]
  exact RingHom.congr_fun h P

private theorem deriv_eq_of_mvpoly_poly_lem_6 {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) = MatrixLinearNs1236.PolynomialRingsNs14.subst c (pderiv (Sum.inr l)
        P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add p q hp hq =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (MatrixLinearNs1236.PolynomialRingsNs14.subst c (X i)) =
        MatrixLinearNs1236.PolynomialRingsNs14.subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [MatrixLinearNs1236.PolynomialRingsNs14.subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [MatrixLinearNs1236.PolynomialRingsNs14.subst, pderiv_X]
        · simp [MatrixLinearNs1236.PolynomialRingsNs14.subst, pderiv_X, h]
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem matrix_det_ne_zero_of_mvpoly_poly_lem_14 {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ)
    (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ)
    (h : IsMvpolyPolyPropPred238 (Finset.univ.map e) (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else mvpolyPolyDef_56 c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_61964⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply core_arithmetic_eq_lem_15176
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun h_step_hyp_61964 l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun h_step_hyp_61964 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232, mul_comm]

private theorem matrix_det_ne_zero_lem_16 {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i))
        (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((matrixDef_466 ε x V A ν).A (.inl i))
      ((matrixDef_466 ε x V A ν).ν (.inl i)) (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((matrixDef_466 ε x V A ν).A (.inl i))
      ((matrixDef_466 ε x V A ν).ν (.inl i)) (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [matrixDef_466, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem polynomial_rings_eq_lem_1812 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : WittSubspaceNs788 ι s s' r' S)
    (k : ConvexMeasureStruct ι s s' r') : artinGaloisDef_450 (z.map f) k = f (artinGaloisDef_450 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem abelian_heights_eq_lem_310 {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : WittSubspaceNs788 ι s s' r' S)
    (hf : ∀ k, f (artinGaloisDef_450 z k) = artinGaloisDef_450 z k) : z.map f = z := by
  cases z
  simp only [WittSubspaceNs788.map, WittSubspaceNs788.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section ComplexAnalyticNs64
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : ComplexAnalyticNs64 σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem abelian_heights_ne_zero_lem_328 (i : ℕ) : κ.polynomialRingsDef_106 i = 0 ∨ κ.polynomialRingsDef_106 i = 1 := by
  unfold ComplexAnalyticNs64.polynomialRingsDef_106
  split_ifs <;> simp

omit [Fintype σ] in
private theorem abelian_heights_ne_zero_lem_114 {W : ℕ} (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular2 z W) (i : ArtinGaloisNs64 (σ ⊕ Fin r) r' r) : (κ.wittSubspaceDef_20 z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [ComplexAnalyticNs64.wittSubspaceDef_20, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem prod_ne_zero_lem_48 {D W l' : ℕ} (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular2 z W) : (κ.wittSubspaceDef_534 z D W l').1 ≠ 0 ∧ (κ.wittSubspaceDef_534 z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [ComplexAnalyticNs64.wittSubspaceDef_534, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem abelian_heights_le_lem_150 {W : ℕ} {S : Type} [CommRing S] (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' S)
    (hL : κ.IsLinearRecurrenceEqZeroPred W) (i : ArtinGaloisNs64 (σ ⊕ Fin r) r' r) :
    (κ.wittSubspaceDef_20 z i).2.2.1.natAbs + (κ.wittSubspaceDef_20 z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
      simp only [ComplexAnalyticNs64.wittSubspaceDef_20, ComplexAnalyticNs64.polynomialRingsDef_106] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem abelian_heights_le_lem_640 {D W l' : ℕ} {S : Type} [CommRing S] (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' S)
    (hL : κ.IsLinearRecurrenceEqZeroPred W) (hD : D ≤ W) :
    (κ.wittSubspaceDef_534 z D W l').2.2.1.natAbs + (κ.wittSubspaceDef_534 z D W l').2.2.2.natAbs ≤
        4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have h_step_hyp_59630 : κ.artin_galois_exists_lem_16 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold ComplexAnalyticNs64.artin_galois_exists_lem_16
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have h_step_hyp_6494 : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.wittSubspaceDef_534 z D W l').2.2.1.natAbs ≤ l' + κ.artin_galois_exists_lem_16 D W := by
    simp only [ComplexAnalyticNs64.wittSubspaceDef_534]
    rcases abelian_heights_ne_zero_lem_328 κ (s + r) with h | h <;> rcases abelian_heights_ne_zero_lem_328 κ s with h' | h' <;>
        simp [h, h'] <;> omega
  have h2 : (κ.wittSubspaceDef_534 z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [ComplexAnalyticNs64.wittSubspaceDef_534, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end ComplexAnalyticNs64

private theorem abelian_heights_le_lem_896 {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (ArtinGaloisNs64 (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [ArtinGaloisNs64, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem core_arithmetic_le_lem_1650 {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y)
    (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem abelian_heights_le_lem_190 (hF : IsCoreArithmeticLePred296) {a : ℕ} {G G' : ℕ → ℕ}
    (hS : PolynomialRingsNs1930.WittSubspaceNs138.CoreArithmeticNs24 a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ coreArithmeticDef_1626 a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨h_le_hyp_5482, h_eq_hyp_32⟩ := hS
  obtain ⟨-, -, h_step_hyp_28838⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := h_step_hyp_28838 G h_le_hyp_5482
  have h1 : g₀ ≤ G^[1] g := h₀.trans (h_le_hyp_5482.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (h_eq_hyp_32 g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem artin_galois_prop_of_mvpoly_poly_lem_312 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ
    s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : CoreArithmeticModelNs g 𝓜 I) (hg : g ≤ g') : CoreArithmeticModelNs g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, h_le_hyp_4608, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, witt_subspace_prop_of_mvpoly_poly_lem_190 hdl hg,
    ⟨hW.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (hW.2 k) hg⟩, fun f => ⟨(h_le_hyp_4608 f).1.trans hg, fun k =>
        witt_subspace_prop_of_mvpoly_poly_lem_190 ((h_le_hyp_4608 f).2 k) hg⟩, fun β => witt_subspace_prop_of_mvpoly_poly_lem_190 (hP β) hg⟩

private theorem abelian_heights_prop_lem_492 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ}
    {t : σ → F}
    (h : IsMvpolyPolyInfPlaceExistsPred10 e r t) (he : e ≤ e') (hr : r ≤ r') : IsMvpolyPolyInfPlaceExistsPred10 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem abelian_heights_le_lem_1156 (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem abelian_heights_le_lem_706 (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end AbelianHeightsNs466

open AbelianHeightsNs466 in
theorem abelian_heights_eq_lem_2486 : AbelianHeightsNs466 := by
  intro hC h_step_hyp_10226 hSB h_ne_zero_hyp_538 h_le_hyp_9956 h_step_hyp_18880 hB hF a G G' h_step_hyp_55878 hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ
      h0 hsr hr'
    hl' hD hW hsize hγ' hc' IsPolyCoeffNatDegLePred6 h_le_hyp_8720 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, h_mem_hyp_4052, h_step_hyp_38566, h_le_hyp_14844, h_step_hyp_34224⟩ :=
      h_step_hyp_18880 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := coreArithmeticDef_1274 a g
  obtain ⟨hg₀, h_le_hyp_11966, h_step_hyp_30436⟩ := abelian_heights_le_lem_190 hF h_step_hyp_55878 h_step_hyp_34224
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, diff_on_diff_exists_lem_8, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) diff_on_diff_exists_lem_8
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have h_eq_hyp_7622 : ∀ y : ℚ, 0 ≤ AbcStatement.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have h_le_hyp_3772 : 0 ≤ 𝓛.height_2 := by
    unfold PolynomialRingsNs116.height_2
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h_eq_hyp_7622 (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, AbcStatement.ht (Sum.elim 𝓛.c c' k) = 𝓛.height_2 + ∑ k, AbcStatement.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, PolynomialRingsNs116.height_2]
    ring
  have h_sum_hyp_312 : ∑ k, AbcStatement.ht (c' k) ≤ g * Λ :=
    calc ∑ k, AbcStatement.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, h_mem_hyp_2074⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i))
      (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨h_fin_place_prod_eq_hyp, h_card_le_hyp_228, h_step_hyp_1464⟩ :=
    h_step_hyp_10226 hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize h_le_hyp_8720 (by omega) hν
  set P := matrixDef_224 𝓛 ε W D l' x V A ν span
  let val_fld_2604 : Fintype P := h_fin_place_prod_eq_hyp.fintype
  have h_le_hyp_9248 : card P ≤ polynomialRingsDef_1138 (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact h_card_le_hyp_228
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      Bounded2 (polynomialRingsDef_146 (card σ + r) g W D l') n ∧ Bounded2 (polynomialRingsDef_146 (card σ + r) g W D l') d ∧
        mvpolyPolyDef_56 (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          mvpolyPolyDef_56 (Sum.elim 𝓛.c c') x d * f = mvpolyPolyDef_56 (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, core_arithmetic_exists_lem_828, hnd⟩ := h_step_hyp_1464 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [polynomial_rings_eq_of_mvpoly_poly_lem_400], by
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_400]; exact hnd⟩
  choose num den hnum hden h_ne_zero_hyp_1164 hnd using hq
  have h_step_hyp_35132 : ∀ f : P, mvpolyPolyDef_56 (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (h_ne_zero_hyp_1164 f) f.2.1
  have h_step_hyp_57016 := hC σ γ' r g 𝓛 c' x V A hsize h_le_hyp_8720
  have h_le_hyp_6798 := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c')
      (𝓛.e.trans Function.Embedding.inl)
    (IsMvpolyPolyPropPred144 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega)
        (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_57016.1 i) (by omega))
    h_step_hyp_57016.2 h_le_hyp_8720.ne_zero (fun f => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum f) hb2, witt_subspace_prop_of_mvpoly_poly_lem_190 (hden f) hb2, h_step_hyp_35132 f,
        h_ne_zero_hyp_1164 f⟩)
  rcases h_le_hyp_6798 with hrel | ⟨h_step_hyp_2364, Φ, h_step_hyp_32914, h_step_hyp_48884, 𝓜, matrixDef_390, h_mem_hyp_2732, ϑ, v, co, sym, h_le_hyp_810, InfPlacePrimeCardStruct, h_step_hyp_29500, matrix_linear_eq_lem_10524, h_step_hyp_53564, core_arithmetic_eq_lem_7230⟩
  · left
    refine abelian_heights_prop_lem_492 hrel h_le_hyp_11966 ?_
    rw [hsum]
    simpa only [add_zero] using core_arithmetic_le_lem_1650 (K := G g₀) (K' := G' g)
        (Y := 0) h_le_hyp_3772 hΛ le_rfl h_sum_hyp_312 h_step_hyp_30436
  right
  have h_exists_hyp_278 : IsMvpolyPolyPropPred66 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef matrixDef_390) matrixDef_390 :=
      fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := core_arithmetic_eq_lem_7230 ℚ matrixDef_390 _ ϑ v h_exists_hyp_278 h_step_hyp_29500
  have core_arithmetic_eq_lem_15176 : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [h_le_hyp_810.1, matrix_linear_eq_lem_10524] at h
    apply mul_left_cancel₀ (h_ne_zero_hyp_1164 f)
    rw [mul_comm, h, hnd f]
  let z := matrixDef_466 ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := h_le_hyp_8720.ne_zero
  let IsCoreArithmeticExistsPred320 : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have h_step_hyp_49442 : ∀ k, (IsCoreArithmeticExistsPred320 (artinGaloisDef_450 z k)).elim 0 v = artinGaloisDef_450 z k := by
    intro k
    by_cases hk : artinGaloisDef_450 z k ∈ P
    · simp only [IsCoreArithmeticExistsPred320, dite_eq_left hk, Option.elim_some]
      exact core_arithmetic_eq_lem_15176 ⟨_, hk⟩
    · simp only [IsCoreArithmeticExistsPred320, dite_eq_right hk, Option.elim_none]
      by_contra coeff_ne_zero_of_val_lem
      exact hk ⟨Ne.symm coeff_ne_zero_of_val_lem, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.ArtinGaloisStruct12 z ∨ (∃ i, y = κ.wittSubspaceDef_14 z i) ∨ y = (κ.wittSubspaceDef_534 z D W l').1 / (κ.wittSubspaceDef_534 z D W l').2.1 ∨
        ∃ i, y = (κ.wittSubspaceDef_20 z i).1 / (κ.wittSubspaceDef_20 z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have h_abs_eq_hyp_12 : {κ : ComplexAnalyticNs64 σ s 𝓛.s r | κ.Regular2 z W}.Finite :=
    (h_ne_zero_hyp_538 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : ComplexAnalyticNs64 σ s 𝓛.s r | κ.Regular2 z W}
  let h_step_hyp_62424 : Fintype ψ := h_abs_eq_hyp_12.fintype
  have hgmem : ∀ κ : ψ, (κ.1.wittSubspaceDef_534 z D W l').1 / (κ.1.wittSubspaceDef_534 z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (prod_ne_zero_lem_48 (D := D) (l' := l') κ.1 z hx κ.2).1
      (prod_ne_zero_lem_48 (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have h_step_hyp_12326 : ∀ (κ : ψ) i, (κ.1.wittSubspaceDef_20 z i).1 ≠ 0 → (κ.1.wittSubspaceDef_20 z i).1 / (κ.1.wittSubspaceDef_20 z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (abelian_heights_ne_zero_lem_114 κ.1 z hx κ.2 i))
        (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : WittSubspaceAtPrimeNs Φ (Bool × Bool) ψ (ArtinGaloisNs64 (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.wittSubspaceDef_534 z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.wittSubspaceDef_534 z D W l').2.2.2),
      fun κ i => if h : (κ.1.wittSubspaceDef_20 z i).1 = 0 then none else
        some (sym ⟨_, h_step_hyp_12326 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.wittSubspaceDef_20 z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.wittSubspaceDef_20 z i).2.2.2)⟩
  let 𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map IsCoreArithmeticExistsPred320, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.wittSubspaceDef_20 z i).1 = 0 → 𝒩.classes.z κ i = none :=
      fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.wittSubspaceDef_20 z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, h_step_hyp_12326 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.wittSubspaceDef_20 z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.wittSubspaceDef_20 z i).2.2.2) := fun κ i h => dite_eq_right h
  have h_step_hyp_38256 : 𝒩.name.map (fun o => o.elim 0 v) = matrixDef_466 ε x V A ν :=
    abelian_heights_eq_lem_310 (fun y => (IsCoreArithmeticExistsPred320 y).elim 0 v) z h_step_hyp_49442
  have h_step_hyp_20162 : MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := IsPolyCoeffNatDegLePred6
      point := h_le_hyp_8720
      normal := hN.1
      names := h_step_hyp_38256
      named := by
        intro k φ hk
        have hk' : IsCoreArithmeticExistsPred320 (artinGaloisDef_450 z k) = some φ := (polynomial_rings_eq_lem_1812 IsCoreArithmeticExistsPred320 z k).symm.trans hk
        by_cases h : artinGaloisDef_450 z k ∈ P
        · rw [show IsCoreArithmeticExistsPred320 (artinGaloisDef_450 z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show IsCoreArithmeticExistsPred320 (artinGaloisDef_450 z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, h_le_hyp_8720.prop_fld_1786, Or.inr (Or.inl rfl)⟩, core_arithmetic_eq_lem_15176 _⟩
      etale := ⟨.inr ⟨_, matrix_det_ne_zero_of_mvpoly_poly_lem_14 𝓛.c 𝓛.e 𝓛.R _ h_le_hyp_8720.etale, Or.inr (Or.inr (Or.inl rfl))⟩, core_arithmetic_eq_lem_15176 _⟩
      span := ⟨.inr ⟨_, matrix_det_ne_zero_lem_16 ε x h_le_hyp_8720.ne_zero V A ν span h_mem_hyp_2074,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, core_arithmetic_eq_lem_15176 _⟩
      val_fld_5714 := fun κ => κ.2.1
      IsSubmoduleMatrixDetExistsPred2 := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, core_arithmetic_eq_lem_15176 _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, core_arithmetic_eq_lem_15176 _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.wittSubspaceDef_20 z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      core_arithmetic_prop_of_matrix_lem_110 := by
        intro κ
        have hg := prod_ne_zero_lem_48 (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.wittSubspaceDef_534 z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.wittSubspaceDef_534 z D W l').1
          rw [core_arithmetic_eq_lem_15176]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.wittSubspaceDef_20 z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.wittSubspaceDef_20 z i).2.1 * v (sym ⟨_, h_step_hyp_12326 κ i h⟩) = (κ.1.wittSubspaceDef_20 z i).1
            rw [core_arithmetic_eq_lem_15176]
            exact mul_div_cancel₀ _ (abelian_heights_ne_zero_lem_114 κ.1 z hx κ.2 i) }
  refine ⟨h_step_hyp_2364, Φ, ψ, h_step_hyp_32914, h_step_hyp_48884, h_step_hyp_62424, 𝓜, ExplicitBounds.ArtinGaloisNs3096.primePrimeDef matrixDef_390, matrixDef_390, h_mem_hyp_2732 ∘ Sum.inl, 𝒩, ϑ, v,
      artin_galois_prop_of_mvpoly_poly_lem_312 InfPlacePrimeCardStruct h_le_hyp_11966,
    ?_, h_exists_hyp_278, ?_, ?_, h_step_hyp_29500, ?_, h_step_hyp_38256, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ polynomialRingsDef_552 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (h_ne_zero_hyp_538 σ s 𝓛.s r W).1).trans (h_ne_zero_hyp_538 σ s 𝓛.s r W).2
      have hE := abelian_heights_le_lem_896 (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, h_step_hyp_38566, hg₀]
    · exact (abelian_heights_le_lem_1156 _ _ _ _ j).trans ((abelian_heights_le_lem_640 κ.1 z κ.2.1 hD).trans (h_le_hyp_14844.trans hg₀))
    · by_cases h : (κ.1.wittSubspaceDef_20 z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (abelian_heights_le_lem_1156 _ _ _ _ j).trans ((abelian_heights_le_lem_150 κ.1 z κ.2.1 i).trans
          ((abelian_heights_le_lem_706 W D l' (card σ + r)).trans (h_le_hyp_14844.trans hg₀)))
  ·
    intro k
    refine (h_le_hyp_810.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using core_arithmetic_le_lem_1650 (K := G g₀) (K' := G' g)
        (Y := 0) h_le_hyp_3772 hΛ le_rfl h_sum_hyp_312 h_step_hyp_30436
  ·
    intro S _ c'' T Θ v' h_step_hyp_6406 h_step_hyp_36812
    obtain ⟨hT, hq', h_step_hyp_38046⟩ := core_arithmetic_eq_lem_7230 S c'' T Θ v' h_step_hyp_6406 h_step_hyp_36812
    have hbound : 2 * (polynomialRingsDef_462 (card σ + r) g W D l' + 1) *
        (card P * polynomialRingsDef_146 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) h_mem_hyp_4052
    exact h_le_hyp_9956 σ γ' h_step_hyp_2364 Φ ψ P s r r' δ g (polynomialRingsDef_146 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜
        (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef matrixDef_390) c' h_mem_hyp_2732 x V A ν
      v num den co sym InfPlacePrimeCardStruct.1 matrix_linear_eq_lem_10524 h_step_hyp_20162 (fun f =>
          ⟨hnum f, hden f, h_ne_zero_hyp_1164 f, by rw [core_arithmetic_eq_lem_15176]; exact hnd f⟩)
      S c'' T Θ v' h_step_hyp_6406 h_step_hyp_36812 (fun i => congrFun hT i) hq'
          (fun h hh h0 => h_step_hyp_38046 h (witt_subspace_prop_of_mvpoly_poly_lem_190 hh hbound) h0)
  ·
    intro f
    refine (h_step_hyp_53564 f).trans ?_
    rw [hsum]
    exact core_arithmetic_le_lem_1650 h_le_hyp_3772 hΛ (Finset.sum_nonneg fun l _ => h_eq_hyp_7622 (x l)) h_sum_hyp_312 h_step_hyp_30436
end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
