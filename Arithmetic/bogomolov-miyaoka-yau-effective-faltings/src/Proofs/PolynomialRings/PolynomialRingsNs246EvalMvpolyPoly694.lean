module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Fintype (card)

section Eval
variable {γ σ : Type} {s : ℕ}

private def mvpolyPolyDef_694 (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)

private def mvpolyPolyMvpolyDef_362 (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (mvpolyPolyDef_694 e)).toRingHom (X (.inr (.inr true)))

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_982 {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (mvpolyPolyMvpolyDef_362 e q) = mvpolyPolyDef_1352 c (x ∘ e) ϑ q := by
  unfold mvpolyPolyMvpolyDef_362 mvpolyPolyDef_1352
  refine (Polynomial.hom_eval₂ q (rename (mvpolyPolyDef_694 e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [abelianHeightsDef_36]
    · intro i
      cases i <;> simp [abelianHeightsDef_36, mvpolyPolyDef_694]
  · simp

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_964 (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : PolynomialRingsNs1488 b q) : Bounded2 (3 * b + 1) (mvpolyPolyMvpolyDef_362 e q) := by
  unfold mvpolyPolyMvpolyDef_362
  rw [Polynomial.eval₂_eq_sum_range]
  have h := card_sum_mem_of_mvpoly_poly_lem_10 (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (mvpolyPolyDef_694 e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hq.2 i) (mvpolyPolyDef_694 e))
        (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by have := hq.1; omega) h

end Eval

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : PolynomialRingsNs1488 b q) : PolynomialRingsNs1488 b' q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

private theorem poly_deriv_prop_of_mvpoly_lem {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : PolynomialRingsNs1488 b q) : PolynomialRingsNs1488 (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hq.2 (k + 1)) (mvpoly_poly_tot_deg_le_lem_60 hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact mvpoly_poly_le_lem_90 _

private theorem polynomial_rings_le_lem_54 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

private theorem polynomial_rings_le_lem_1516 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  have h_dvd_hyp_98 : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ h_dvd_hyp_98
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

private theorem polynomial_rings_le_lem_1076 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have coreArithmeticDef_2274 : id ≤ G := fun x => polynomial_rings_le_lem_54 hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h

section MatrixLinearNs598
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
private theorem polynomial_rings_iff_lem_222 (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular2 c t ϑ ↔ mvpolyPolyDef_1352 c t ϑ 𝒮.W = 0 ∧ mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (mvpolyPolyDef_1352 c t ϑ (𝒮.A l) * mvpolyPolyDef_1352 c t ϑ 𝒮.B) ≠ 0 := by
  simp only [MatrixLinearNs598.Regular2, MatrixLinearNs598.artinGaloisDef_50, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]

private def IsMvpolyPolyDerivEqPred4 : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim

private def mvpolyPolyDerivDef_16 (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename IsMvpolyPolyDerivEqPred4 (Y j i)
  | .inr (.inl _) => mvpolyPolyMvpolyDef_362 e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (mvpolyPolyMvpolyDef_362 e (Polynomial.derivative 𝒮.W) * ∏ l, (mvpolyPolyMvpolyDef_362 e (𝒮.A l) * mvpolyPolyMvpolyDef_362 e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => mvpolyPolyMvpolyDef_362 e 𝒮.B * X (.inl l) - mvpolyPolyMvpolyDef_362 e (𝒮.A (.inl l))

omit [Fintype γ] [DecidableEq σ] in
private theorem poly_deriv_iff_of_mvpoly_lem_2 (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (mvpolyPolyDerivDef_16 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ mvpolyPolyDef_1352 c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (mvpolyPolyDef_1352 c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (mvpolyPolyDef_1352 c (x ∘ e) ϑ (𝒮.A l) * mvpolyPolyDef_1352 c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, mvpolyPolyDef_1352 c (x ∘ e) ϑ 𝒮.B * x l = mvpolyPolyDef_1352 c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have coreArithmeticDef_1500 : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ IsMvpolyPolyDerivEqPred4 = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, mvpolyPolyDerivDef_16, aeval_rename, coreArithmeticDef_1500, polynomial_rings_eq_of_mvpoly_poly_lem_982, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_408 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular2 c t ϑ → (∀ i, aeval (𝒮.artinGaloisDef_50 c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.artinGaloisDef_50 c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, mvpolyPolyDef_1352 c t ϑ 𝒮.W = 0 → mvpolyPolyDef_1352 (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          mvpolyPolyDef_1352 (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        mvpolyPolyDef_1352 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.CoreArithmeticModelNs ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1070 {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : Bounded2 n F) :
    Bounded2 (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 h (mvpoly_poly_tot_deg_eq_lem_20 (mvpoly_poly_tot_deg_le_lem_60 (by simp [Nat.one_le_two_pow])))

omit [DecidableEq σ] in
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_456 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.PolynomialRingsNs10 ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, Bounded2 ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : Bounded2 (G (G g)) (mvpolyPolyDerivDef_16 𝒮 e Y i) := by
  have hW := polynomial_rings_prop_of_mvpoly_poly_lem_964 e hsize.2.1
  have hB := polynomial_rings_prop_of_mvpoly_poly_lem_964 e hsize.2.2.1
  have hA := fun l => polynomial_rings_prop_of_mvpoly_poly_lem_964 e (hsize.2.2.2.1 l)
  have h_step_hyp_40434 := polynomial_rings_le_lem_54 hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hY j i) IsMvpolyPolyDerivEqPred4)
    refine le_trans ?_ (hG.2 (G g))
    unfold coreArithmeticDef_1626
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 ((polynomial_rings_le_lem_1516 hG g _ (by nlinarith)).trans h_step_hyp_40434) hW
  · have mvpoly_poly_tot_deg_le_lem_206 := prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at mvpoly_poly_tot_deg_le_lem_206
    have h := polynomial_rings_prop_of_mvpoly_poly_lem_1070 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (.inr (.inr false)))
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_964 e (poly_deriv_prop_of_mvpoly_lem hsize.2.1)) mvpoly_poly_tot_deg_le_lem_206))
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 ((polynomial_rings_le_lem_1516 hG g _ (by nlinarith)).trans h_step_hyp_40434) h
  · have h := polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (mvpoly_poly_inj_le_lem_8 (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [mvpolyPolyDerivDef_16, sub_eq_add_neg]
    have h' := polynomial_rings_prop_of_mvpoly_poly_lem_1126 h (mvpoly_poly_tot_deg_eq_lem_20 (witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_succ _) (hA (.inl l))))
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 ((polynomial_rings_le_lem_1516 hG g _ (by nlinarith)).trans h_step_hyp_40434) h'

end MatrixLinearNs598

theorem polynomial_rings_eq_lem_3480 : IsPolynomialRingsEqPred646 := by
  intro hRoot h_step_hyp_52294 a G G' h_step_hyp_55878 γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := h_step_hyp_55878
  obtain ⟨J, _, D, P, h_eq_hyp_7458, hN⟩ := h_step_hyp_52294 a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, Bounded2 ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          mvpolyPolyDef_1352 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (witt_subspace_prop_of_mvpoly_poly_lem_18 (polynomial_rings_le_lem_54 hG g) hsize.2.1) (h_eq_hyp_7458 j).1 (h_eq_hyp_7458 j).2
  choose κ hκ Y h_le_hyp_1480 hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, mvpolyPolyDerivDef_16 𝒮 e Y,
    fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 ((polynomial_rings_le_lem_1076 hG g).trans (hG' g)) (polynomial_rings_prop_of_mvpoly_poly_lem_456 𝒮 ρ hG hσ hsize e Y h_le_hyp_1480 i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (poly_deriv_iff_of_mvpoly_lem_2 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.Regular2 c (x ∘ e) ϑ := (polynomial_rings_iff_lem_222 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(polynomial_rings_prop_of_mvpoly_poly_lem_408 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : mvpolyPolyDef_1352 c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, MatrixLinearNs598.artinGaloisDef_50]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (polynomial_rings_iff_lem_222 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (poly_deriv_iff_of_mvpoly_lem_2 𝒮 e Y x c ϑ _).mpr
      ⟨(polynomial_rings_prop_of_mvpoly_poly_lem_408 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : mvpolyPolyDef_1352 c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, MatrixLinearNs598.artinGaloisDef_50]
    field_simp

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
