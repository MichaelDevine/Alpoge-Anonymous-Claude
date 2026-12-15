module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart2
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart6

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
set_option maxRecDepth 8000
variable {l a n coreArithmeticDef_352 : ℕ} {𝓜 : MatrixLinearNs2886 l} (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin a) (cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F)
abbrev MatrixLinearNs1520 (coreArithmeticDef_352 l a n : ℕ) := Fin coreArithmeticDef_352 ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def prodDef_4 (h_step_hyp_15438 : Fin coreArithmeticDef_352 → F) (sh : Fin a × Fin l → F) (u : Fin a → ArtinGaloisJoinNs l) : ConvexMeasureNs1494 :=
  ∏ k, if h_step_hyp_15438 = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def MatrixLinearNs942 {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma core_arithmetic_eq_zero_lem_384 {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : MatrixLinearNs942 (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [MatrixLinearNs942, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {coreArithmeticDef_2402 AbsAbsVariant : Type} [Fintype coreArithmeticDef_2402] [Fintype AbsAbsVariant]
def PolynomialRingsNs1928 (core_arithmetic_eq_lem_10620 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → F) (deriv_norm_integral_le_lem_2 : AbsAbsVariant → Fin n → F) (w : AbsAbsVariant → ArtinGaloisJoinNs l) : ConvexMeasureNs1494 :=
  ∑ u : coreArithmeticDef_2402 × Fin a → ArtinGaloisJoinNs l, propIndicator (MatrixLinearNs942 (Sum.elim (fun j k => core_arithmetic_eq_lem_10620 j.1 (.inr (.inr (j.2, k)))) deriv_norm_integral_le_lem_2) (Sum.elim u w)) *
    ∏ j, prodDef_4 e cd (fun k => core_arithmetic_eq_lem_10620 j (.inl k)) (fun k => core_arithmetic_eq_lem_10620 j (.inr (.inl k))) fun r => u (j, r)

private lemma core_arithmetic_eq_lem_19742 [Val] {ι : Type} {s : ℕ} (h : ∀ k, ArtinGaloisNs444 s (𝓜.base k)) (h_step_hyp_15438 : Fin coreArithmeticDef_352 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BitHypercube l → ι) :
    TensorLiouvilleNs122 (card 𝓜.combinatoricsGraphDef_198 + (card 𝓜.combinatoricsGraphDef_198 * (5 * coreArithmeticDef_352 + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.combinatoricsGraphDef_198 * (10 * s))))) fun x =>
      prodDef_4 e cd (fun k => x (h_step_hyp_15438 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have h_step_hyp_45126 := CoreArithmeticNs2252.core_arithmetic_prop_lem_58 (g := fun (x : ι → F) k => propIndicator ((fun i => x (h_step_hyp_15438 i)) = cd k)) fun k => core_arithmetic_eq_lem_24168 h_step_hyp_15438 (cd k)
  have args := CoreArithmeticNs2252.coreArithmeticDef_34 fun r => core_arithmetic_eq_lem_10978 (ι := ι ⊕ 𝓜.combinatoricsGraphDef_198) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := card_prod_eq_lem_10 fun k => tensor_liouville_eq_lem_526 ((ι ⊕ 𝓜.combinatoricsGraphDef_198) ⊕ Fin a × BitHypercube l) _ _ _ (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inr k)))
    (tensor_liouville_eq_lem_614 (h k) fun p => .inr (e k p.1, p.2))
  refine (h_step_hyp_45126.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [prodDef_4, Sum.elim_inl, Sum.elim_inr, core_arithmetic_iff_lem_890]

private lemma core_arithmetic_eq_lem_9450 [Val] {ι : Type} {s q : ℕ} (h : ∀ k, ArtinGaloisNs444 s (𝓜.base k)) (h_step_hyp_15438 : Fin coreArithmeticDef_352 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BitHypercube l → ι) (h2 : card 𝓜.combinatoricsGraphDef_198 + coreArithmeticDef_352 ≤ q) (h3 : a + 999 ≤ q)
    (h_eq_hyp_9622 : 1000 ≤ q) (h4 : l ≤ q) (core_arithmetic_eq_lem_23628 : 2 ^ l ≤ s) : TensorLiouvilleNs122 (s * q ^ 25) fun x =>
      prodDef_4 e cd (fun k => x (h_step_hyp_15438 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine tensor_liouville_eq_lem_548 (core_arithmetic_eq_lem_19742 e cd h h_step_hyp_15438 sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * coreArithmeticDef_352 + 1 ≤ q ^ 2 := by nlinarith
  have h_step_hyp_45126 : card 𝓜.combinatoricsGraphDef_198 + card 𝓜.combinatoricsGraphDef_198 * (5 * coreArithmeticDef_352 + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (core_arithmetic_le_lem_1202 (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma core_arithmetic_eq_lem_2418 [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, ArtinGaloisNs444 s (𝓜.base k))
    (core_arithmetic_eq_lem_10620 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → ι) (deriv_norm_integral_le_lem_2 : AbsAbsVariant → Fin n → ι) (w : AbsAbsVariant → BitHypercube l → ι) (hi : card coreArithmeticDef_2402 ≤ N) (ho : card AbsAbsVariant ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.combinatoricsGraphDef_198 + coreArithmeticDef_352 ≤ q) (h3 : a + 999 ≤ q)
    (h_eq_hyp_9622 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (core_arithmetic_eq_lem_23628 : 2 ^ l ≤ s) : TensorLiouvilleNs122 (N * (s * q ^ 50)) fun x =>
      PolynomialRingsNs1928 e cd (fun j k => x (core_arithmetic_eq_lem_10620 j k)) (fun j k => x (deriv_norm_integral_le_lem_2 j k)) fun j k => x (w j k) := by
  have absSumDef_26 : card (Option (coreArithmeticDef_2402 × Fin a ⊕ AbsAbsVariant)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := tensor_liouville_eq_lem_876 (ι ⊕ (coreArithmeticDef_2402 × Fin a) × BitHypercube l) _ (Fin n) (BitHypercube l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (core_arithmetic_eq_lem_10620 j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (deriv_norm_integral_le_lem_2 j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (absSumDef_26.trans hσ)
    (by rintro (_ | _ | _) _; exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _, LinearRecurrenceNs152.polynomialRingsDef_42 _])
    (by rintro (_ | _ | _) _; exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _, LinearRecurrenceNs152.polynomialRingsDef_42 _])
  have h_eq_hyp_4738 := card_prod_eq_lem_10 fun j => core_arithmetic_eq_lem_9450 (ι := ι ⊕ (coreArithmeticDef_2402 × Fin a) × BitHypercube l) e cd h (fun k => .inl (core_arithmetic_eq_lem_10620 j (.inl k)))
    (fun k => .inl (core_arithmetic_eq_lem_10620 j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 h_eq_hyp_9622 h4 core_arithmetic_eq_lem_23628
  refine (tensor_liouville_prop_of_card_sum_lem (cons.mul h_eq_hyp_4738)).mono ?_ fun x => by rw [PolynomialRingsNs1928, ← sum_eq_lem_208]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have h_eq_hyp_4616 := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma core_arithmetic_exists_of_inj_lem_6 (hc : cd.Injective) (h_step_hyp_15438 sh u) :
    prodDef_4 e cd h_step_hyp_15438 sh u = 1 ∨ ∃ k x, prodDef_4 e cd h_step_hyp_15438 sh u = 𝓜.base k x := by
  by_cases h : ∃ k, h_step_hyp_15438 = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [prodDef_4, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma core_arithmetic_prop_of_inj_lem_42 {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, WittSubspaceNs1200 lo hi (𝓜.base k x)) (core_arithmetic_eq_lem_10620 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → F)
    (deriv_norm_integral_le_lem_2 : AbsAbsVariant → Fin n → F) (w : AbsAbsVariant → ArtinGaloisJoinNs l) : WittSubspaceNs1200 lo hi (PolynomialRingsNs1928 e cd core_arithmetic_eq_lem_10620 deriv_norm_integral_le_lem_2 w) := by
  refine WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => ?_)
  rcases core_arithmetic_exists_of_inj_lem_6 e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem, h k x]

private lemma core_arithmetic_le_of_inj_lem_8 {D mvpolyPolyDef_182 : ℕ} (hc : cd.Injective) (h : ∀ k x, norm_integral_eq_of_measurable_lem D (𝓜.base k x) ≤ 2 ^ mvpolyPolyDef_182)
    (core_arithmetic_eq_lem_10620 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → F) (deriv_norm_integral_le_lem_2 : AbsAbsVariant → Fin n → F) (w : AbsAbsVariant → ArtinGaloisJoinNs l) :
    norm_integral_eq_of_measurable_lem D (PolynomialRingsNs1928 e cd core_arithmetic_eq_lem_10620 deriv_norm_integral_le_lem_2 w) ≤ 2 ^ (card coreArithmeticDef_2402 * (a * 2 ^ l + mvpolyPolyDef_182)) := by
  have h_step_hyp_34606 : ∀ h_step_hyp_15438 sh u, norm_integral_eq_of_measurable_lem D (prodDef_4 e cd h_step_hyp_15438 sh u) ≤ 2 ^ mvpolyPolyDef_182 := fun h_step_hyp_15438 sh u => by
    rcases core_arithmetic_exists_of_inj_lem_6 e cd hc h_step_hyp_15438 sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [tensor_liouville_eq_lem_924.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : coreArithmeticDef_2402 → ConvexMeasureNs1494), (∀ j, norm_integral_eq_of_measurable_lem D (f j) ≤ 2 ^ mvpolyPolyDef_182) →
      norm_integral_eq_of_measurable_lem D (propIndicator p * ∏ j, f j) ≤ 2 ^ (card coreArithmeticDef_2402 * mvpolyPolyDef_182) := fun p f hf =>
    calc _ ≤ norm_integral_eq_of_measurable_lem D (propIndicator p) * norm_integral_eq_of_measurable_lem D (∏ j, f j) := card_le_of_matrix_lem_6
      _ ≤ 1 * ∏ _j : coreArithmeticDef_2402, (2 : ℝ) ^ mvpolyPolyDef_182 := mul_le_mul (convex_measure_le_lem_1518 p)
          ((abs_prod_le_lem_24 _ _).trans (prod_le_prod₀ (fun j _ => convex_measure_eq_zero_lem_728 _ _) fun j _ => hf j))
          (convex_measure_eq_zero_lem_728 _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (sum_prod_le_lem_34 _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => h_step_hyp_34606 _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma core_arithmetic_eq_lem_906 (h0 : ∀ k, cd k ≠ 0) : PolynomialRingsNs1928 e cd (0 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → F) (0 : AbsAbsVariant → Fin n → F) 0 = 1 := by
  have h_step_hyp_33254 : ∀ sh u, prodDef_4 e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have submoduleDef_248 : ∀ u : coreArithmeticDef_2402 × Fin a → ArtinGaloisJoinNs l, MatrixLinearNs942 (Sum.elim (fun (_ : coreArithmeticDef_2402 × Fin a) (_ : Fin n) => (0 : F)) (0 : AbsAbsVariant → Fin n → F))
      (Sum.elim u (0 : AbsAbsVariant → ArtinGaloisJoinNs l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [PolynomialRingsNs1928, Pi.zero_apply, h_step_hyp_33254, submoduleDef_248]
  exact (sum_exists_lem_338 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev coreArithmeticDef_1902 := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev coreArithmeticDef_816 := Σ p : coreArithmeticDef_1902 J M, Fin (2 ^ p.1.1 * 1)
abbrev ArtinGaloisNs144 (coreArithmeticDef_352 l a : ℕ) := coreArithmeticDef_1902 J M × Bool × Fin (2 ^ J * γ + 1) × MatrixLinearNs1520 coreArithmeticDef_352 l a J
end
noncomputable section
variable {l a coreArithmeticDef_352 : ℕ} {𝓜 : MatrixLinearNs2886 l} (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (a + 1)) (cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F) (J M γ : ℕ)
def IsSumProdLePred2 (x : ArtinGaloisNs144 J M γ coreArithmeticDef_352 l (a + 1) ⊕ coreArithmeticDef_816 J M × BitHypercube l → F) : ConvexMeasureNs1494 :=
  ∏ p : coreArithmeticDef_1902 J M, PolynomialRingsNs1928 e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_eq_lem_1616 (h : J ≤ M) (t : ℕ) : ∑ p : coreArithmeticDef_1902 J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma card_le_lem_858 (h : J ≤ M) : card (coreArithmeticDef_816 J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sum_eq_lem_1616 h 1
lemma core_arithmetic_le_lem_724 (h : J ≤ M) :
    card (ArtinGaloisNs144 J M γ coreArithmeticDef_352 l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (coreArithmeticDef_352 + a * (l + J)) := by
  have card_le_lem_860 : card (coreArithmeticDef_1902 J M) ≤ card (coreArithmeticDef_816 J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← card_le_lem_858 h]
  exact Nat.mul_le_mul card_le_lem_860 (by simp [mul_assoc, mul_add a])
lemma core_arithmetic_le_lem_2226 (h0 : ∀ k, cd k ≠ 0) : IsSumProdLePred2 e cd J M γ 0 = 1 := prod_eq_one fun p _ => core_arithmetic_eq_lem_906 e cd h0
theorem core_arithmetic_prop_lem_2556 [Val] {s q : ℕ} (h : ∀ k, ArtinGaloisNs444 s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.combinatoricsGraphDef_198 + coreArithmeticDef_352 ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (core_arithmetic_eq_lem_23628 : 2 ^ l ≤ s) :
    TensorLiouvilleNs122 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (IsSumProdLePred2 e cd J M γ) := by
  have : Nonempty (ArtinGaloisNs144 J M γ coreArithmeticDef_352 l (a + 1) ⊕ coreArithmeticDef_816 J M × BitHypercube l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have matrix_eq_zero_lem_168 : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have exp_eventually_lem_18 : ∀ p : coreArithmeticDef_1902 J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (core_arithmetic_eq_lem_192 (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine tensor_liouville_eq_lem_548 (TensorLiouvilleNs122.sum_prod_eq_lem_80 fun p : coreArithmeticDef_1902 J M => core_arithmetic_eq_lem_2418 e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (exp_eventually_lem_18 p) (by nlinarith) h2 (by omega) (by omega) h4 matrix_eq_zero_lem_168 core_arithmetic_eq_lem_23628) ?_
  simp only [mul_assoc (2 ^ _) γ, sum_eq_lem_1616 hM, mul_assoc _ γ, le_refl]
theorem core_arithmetic_le_of_inj_lem {D mvpolyPolyDef_182 lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, norm_integral_eq_of_measurable_lem D (𝓜.base k x) ≤ 2 ^ mvpolyPolyDef_182 ∧ WittSubspaceNs1200 lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : norm_integral_eq_of_measurable_lem D (IsSumProdLePred2 e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + mvpolyPolyDef_182)) ∧
      WittSubspaceNs1200 lo hi (IsSumProdLePred2 e cd J M γ x) := by
  refine ⟨(abs_prod_le_lem_24 _ _).trans ?_, WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun p _ => core_arithmetic_prop_of_inj_lem_42 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => convex_measure_eq_zero_lem_728 _ _) fun p _ => core_arithmetic_le_of_inj_lem_8 e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sum_eq_lem_1616 hM, mul_assoc _ γ]

end
end PlacedTensorLiouville.PlaquetteModels
