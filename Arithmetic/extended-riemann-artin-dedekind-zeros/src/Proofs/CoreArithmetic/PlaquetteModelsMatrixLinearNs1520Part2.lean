module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart2
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart11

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
lemma core_arithmetic_eq_zero_lem_384 {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0)
    (t : J → Option A)
    (v : J → V) : MatrixLinearNs942 (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  have e1 : ∀ j : Option J, j.elim 0 (fun j => c (t j)) = c (j.bind t) := by
    rintro (_ | j) <;> simp [hc]
  constructor
  · intro h
    refine ⟨fun i => if hi : ∃ j, t j = some i then v hi.choose else 0,
      fun i hi => dif_neg fun ⟨j, hj⟩ => hi j hj, fun j => ?_⟩
    cases matrix_linear_eq_lem_4026 : t j with
    | none => simpa using h (some j) none (by simp [matrix_linear_eq_lem_4026, hc])
    | some i =>
      have hi : ∃ j, t j = some i := ⟨j, matrix_linear_eq_lem_4026⟩
      simp only [Option.elim_some, dif_pos hi]
      exact h (some j) (some hi.choose) (by simp [matrix_linear_eq_lem_4026, hi.choose_spec])
  · rintro ⟨w, -, hw⟩ j j' h
    have e2 : ∀ j : Option J, j.elim 0 v = (j.bind t).elim 0 w := by
      rintro (_ | j) <;> simp [hw]
    simp only [e1, c.injective.eq_iff] at h
    rw [e2, e2, h]

variable {coreArithmeticDef_2402 AbsAbsVariant : Type} [Fintype coreArithmeticDef_2402] [Fintype AbsAbsVariant]
def PolynomialRingsNs1928 (core_arithmetic_eq_lem_10620 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → F) (deriv_norm_integral_le_lem_2 : AbsAbsVariant → Fin n → F) (w : AbsAbsVariant → ArtinGaloisJoinNs l) : ConvexMeasureNs1494 :=
  ∑ u : coreArithmeticDef_2402 × Fin a → ArtinGaloisJoinNs l, propIndicator (MatrixLinearNs942 (Sum.elim (fun j k => core_arithmetic_eq_lem_10620 j.1 (.inr (.inr (j.2, k)))) deriv_norm_integral_le_lem_2)
      (Sum.elim u w)) *
    ∏ j, prodDef_4 e cd (fun k => core_arithmetic_eq_lem_10620 j (.inl k)) (fun k => core_arithmetic_eq_lem_10620 j (.inr (.inl k))) fun r => u (j, r)

private lemma core_arithmetic_eq_lem_19742 [Val] {ι : Type} {s : ℕ} (h : ∀ k, ArtinGaloisNs444 s (𝓜.base k)) (h_step_hyp_15438 : Fin coreArithmeticDef_352 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BitHypercube l → ι) :
    TensorLiouvilleNs122 (card 𝓜.combinatoricsGraphDef_198 + (card 𝓜.combinatoricsGraphDef_198 * (5 * coreArithmeticDef_352 + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.combinatoricsGraphDef_198 * (10 * s)))))
    fun x =>
      prodDef_4 e cd (fun k => x (h_step_hyp_15438 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have h_step_hyp_45126 := CoreArithmeticNs2252.core_arithmetic_prop_lem_58 fun k => core_arithmetic_eq_lem_24168 h_step_hyp_15438 (cd k)
  have args := CoreArithmeticNs2252.coreArithmeticDef_34 fun r => core_arithmetic_eq_lem_10978 (ι := ι ⊕ 𝓜.combinatoricsGraphDef_198)
    (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := card_prod_eq_lem_10 fun k => tensor_liouville_eq_lem_526 _ _ _
    (fun z : (ι ⊕ 𝓜.combinatoricsGraphDef_198) ⊕ Fin a × BitHypercube l → F => z (.inl (.inr k))) (LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (tensor_liouville_eq_lem_614 (h k) fun IsMvpolyPolyCoeffEventuallyPred : 𝓜.ArtinGaloisNs1916 k × BitHypercube l => .inr (e k IsMvpolyPolyCoeffEventuallyPred.1, IsMvpolyPolyCoeffEventuallyPred.2))
  refine (h_step_hyp_45126.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [prodDef_4]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : (fun i => x (h_step_hyp_15438 i)) = cd k <;> simp [hk]

private lemma core_arithmetic_eq_lem_9450 [Val] {ι : Type} {s q : ℕ} (h : ∀ k, ArtinGaloisNs444 s (𝓜.base k)) (h_step_hyp_15438 : Fin coreArithmeticDef_352 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BitHypercube l → ι) (h2 : card 𝓜.combinatoricsGraphDef_198 + coreArithmeticDef_352 ≤ q) (h3 : a + 999 ≤ q)
    (h_eq_hyp_9622 : 1000 ≤ q) (h4 : l ≤ q) (core_arithmetic_eq_lem_23628 : 2 ^ l ≤ s) : TensorLiouvilleNs122 (s * q ^ 25) fun x =>
      prodDef_4 e cd (fun k => x (h_step_hyp_15438 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  refine tensor_liouville_eq_lem_548 (core_arithmetic_eq_lem_19742 e cd h h_step_hyp_15438 sh u) ?_
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow core_arithmetic_eq_lem_23628
  have hK : card 𝓜.combinatoricsGraphDef_198 ≤ s * q ^ 1 := by nlinarith
  have abs_eq_lem_1206 : 5 * coreArithmeticDef_352 + 1 ≤ q ^ 2 := by nlinarith
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  generalize 2 ^ l = t at *
  refine abs_le_lem_42 (core_arithmetic_le_lem_1562 hK (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_2992 hK abs_eq_lem_1206) (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_4282 core_arithmetic_eq_lem_23628) (core_arithmetic_le_lem_4460 (by omega)))
    (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_4282 core_arithmetic_eq_lem_23628) (core_arithmetic_le_lem_4282 core_arithmetic_eq_lem_23628)) (core_arithmetic_le_lem_4460 h_eq_hyp_9622)) hl) (core_arithmetic_le_lem_6130 2 hl)) (core_arithmetic_le_lem_4460 (by omega)))
      (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_4282 le_rfl) (core_arithmetic_le_lem_4460 (by omega))) (core_arithmetic_le_lem_4460 (by omega))))))) (by omega)

private lemma core_arithmetic_eq_lem_2418 [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, ArtinGaloisNs444 s (𝓜.base k))
    (core_arithmetic_eq_lem_10620 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → ι) (deriv_norm_integral_le_lem_2 : AbsAbsVariant → Fin n → ι) (w : AbsAbsVariant → BitHypercube l → ι) (hi : card coreArithmeticDef_2402 ≤ N)
    (ho : card AbsAbsVariant ≤ N) (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2)
    (h2 : card 𝓜.combinatoricsGraphDef_198 + coreArithmeticDef_352 ≤ q) (h3 : a + 999 ≤ q) (h_eq_hyp_9622 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l)
    (core_arithmetic_eq_lem_23628 : 2 ^ l ≤ s) : TensorLiouvilleNs122 (N * (s * q ^ 50)) fun x =>
      PolynomialRingsNs1928 e cd (fun j k => x (core_arithmetic_eq_lem_10620 j k)) (fun j k => x (deriv_norm_integral_le_lem_2 j k)) fun j k => x (w j k) := by
  have cons := tensor_liouville_eq_lem_876 (ι ⊕ (coreArithmeticDef_2402 × Fin a) × BitHypercube l) (Option (coreArithmeticDef_2402 × Fin a ⊕ AbsAbsVariant)) (Fin n) (BitHypercube l) σ
    (fun y j => j.elim 0 (Sum.elim (fun IsCardProdExistsPred12 k => y (.inl (core_arithmetic_eq_lem_10620 IsCardProdExistsPred12.1 (.inr (.inr (IsCardProdExistsPred12.2, k))))))
      fun o k => y (.inl (deriv_norm_integral_le_lem_2 o k))))
    (fun y j => j.elim 0 (Sum.elim (fun IsCardProdExistsPred12 p => y (.inr (IsCardProdExistsPred12, p))) fun o p => y (.inl (w o p))))
    (by simp; nlinarith [Nat.mul_le_mul_right a hi])
    (by rintro (_ | (_ | _)) k <;> first | exact LinearRecurrenceNs152.const 0 | exact LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (by rintro (_ | (_ | _)) p <;> first | exact LinearRecurrenceNs152.const 0 | exact LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have ops := card_prod_eq_lem_10 fun j : coreArithmeticDef_2402 => core_arithmetic_eq_lem_9450 e cd (ι := ι ⊕ (coreArithmeticDef_2402 × Fin a) × BitHypercube l) h
    (fun k => .inl (core_arithmetic_eq_lem_10620 j (.inl k))) (fun k => .inl (core_arithmetic_eq_lem_10620 j (.inr (.inl k))))
    (fun r p => .inr ((j, r), p)) h2 h3 h_eq_hyp_9622 h4 core_arithmetic_eq_lem_23628
  refine (tensor_liouville_prop_of_card_sum_lem (TensorLiouvilleNs122.mul cons ops)).mono ?_ fun x => by
    rw [PolynomialRingsNs1928, ← sum_eq_lem_208 (A := coreArithmeticDef_2402 × Fin a) (B := BitHypercube l)]; rfl
  have e1 : card coreArithmeticDef_2402 * a + card AbsAbsVariant + 1 ≤ N * (a + 2) := by nlinarith [Nat.mul_le_mul_right a hi]
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow core_arithmetic_eq_lem_23628
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  calc _ ≤ N * a * 2 ^ l + (1000 * (N * (a + 2)) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 +
        N * (s * q ^ 25)) := by gcongr
    _ = N * (a * 2 ^ l + 1000 * (a + 2) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 + s * q ^ 25) := by ring
    _ ≤ N * (s * q ^ 50) := Nat.mul_le_mul_left _ (by
      generalize 2 ^ l = t at *
      exact abs_le_lem_42 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_4282 core_arithmetic_eq_lem_23628) (core_arithmetic_le_lem_4460 (by omega))) (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_4282 (by omega))
        (core_arithmetic_le_lem_4282 core_arithmetic_eq_lem_23628)) (core_arithmetic_le_lem_4282 hs1)) (abs_eq_lem_82 (core_arithmetic_le_lem_4460 h_eq_hyp_9622) (core_arithmetic_le_lem_4460 (by omega)))) (core_arithmetic_le_lem_6130 2 hσ')))
        (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_4282 le_rfl) le_rfl)) (by omega))

private lemma core_arithmetic_exists_of_inj_lem_6 (hc : cd.Injective) (h_step_hyp_15438 sh u) :
    prodDef_4 e cd h_step_hyp_15438 sh u = 1 ∨ ∃ k x, prodDef_4 e cd h_step_hyp_15438 sh u = 𝓜.base k x := by
  unfold prodDef_4
  by_cases h : ∃ k, h_step_hyp_15438 = cd k
  · obtain ⟨k, hk⟩ := h
    exact .inr ⟨k, _, (Fintype.prod_eq_single k fun k' hk' =>
      if_neg fun h' => hk' (hc (h'.symm.trans hk))).trans (if_pos hk)⟩
  · exact .inl (prod_eq_one fun k _ => if_neg fun h' => h ⟨k, h'⟩)

private lemma core_arithmetic_prop_of_inj_lem_42 {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, WittSubspaceNs1200 lo hi (𝓜.base k x))
    (core_arithmetic_eq_lem_10620 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → F)
    (deriv_norm_integral_le_lem_2 : AbsAbsVariant → Fin n → F) (w : AbsAbsVariant → ArtinGaloisJoinNs l) : WittSubspaceNs1200 lo hi (PolynomialRingsNs1928 e cd core_arithmetic_eq_lem_10620 deriv_norm_integral_le_lem_2 w) := by
  have hs : ∀ h_step_hyp_15438 sh u, WittSubspaceNs1200 lo hi (prodDef_4 e cd h_step_hyp_15438 sh u) := fun h_step_hyp_15438 sh u => by
    rcases core_arithmetic_exists_of_inj_lem_6 e cd hc h_step_hyp_15438 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem, h k x]
  unfold PolynomialRingsNs1928
  exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => hs _ _ _)

private lemma core_arithmetic_le_of_inj_lem_8 {D mvpolyPolyDef_182 : ℕ} (hc : cd.Injective) (h : ∀ k x, norm_integral_eq_of_measurable_lem D (𝓜.base k x) ≤ 2 ^ mvpolyPolyDef_182)
    (core_arithmetic_eq_lem_10620 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → F) (deriv_norm_integral_le_lem_2 : AbsAbsVariant → Fin n → F) (w : AbsAbsVariant → ArtinGaloisJoinNs l) :
    norm_integral_eq_of_measurable_lem D (PolynomialRingsNs1928 e cd core_arithmetic_eq_lem_10620 deriv_norm_integral_le_lem_2 w) ≤ 2 ^ (card coreArithmeticDef_2402 * (a * 2 ^ l + mvpolyPolyDef_182)) := by
  have hs : ∀ h_step_hyp_15438 sh u, norm_integral_eq_of_measurable_lem D (prodDef_4 e cd h_step_hyp_15438 sh u) ≤ 2 ^ mvpolyPolyDef_182 := fun h_step_hyp_15438 sh u => by
    rcases core_arithmetic_exists_of_inj_lem_6 e cd hc h_step_hyp_15438 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [by rw [tensor_liouville_eq_lem_924]; exact one_le_pow₀ one_le_two, h k x]
  unfold PolynomialRingsNs1928
  refine (sum_prod_le_lem_34 _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ (card coreArithmeticDef_2402 * mvpolyPolyDef_182)) fun u _ => ?_).trans ?_)
  · refine card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518 _)).trans ?_)
    refine (abs_prod_le_lem_24 _ _).trans
      ((prod_le_prod₀ (fun j _ => convex_measure_eq_zero_lem_728 _ _) fun j _ => hs _ _ _).trans ?_)
    rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · rw [card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    ring

private lemma core_arithmetic_eq_lem_906 (h0 : ∀ k, cd k ≠ 0) :
    PolynomialRingsNs1928 e cd (0 : coreArithmeticDef_2402 → MatrixLinearNs1520 coreArithmeticDef_352 l a n → F) (0 : AbsAbsVariant → Fin n → F) 0 = 1 := by
  rw [PolynomialRingsNs1928, Fintype.sum_eq_single 0 fun u hu => by
    rw [core_arithmetic_eq_zero_lem_742, zero_mul]; exact fun h => hu (funext fun j => h (some (.inl j)) none rfl),
    core_arithmetic_eq_zero_lem_194, one_mul]
  · exact prod_eq_one fun j _ => prod_eq_one fun k _ => if_neg fun h => h0 k h.symm
  · intro j j' _
    rcases j with _ | (_ | _) <;> rcases j' with _ | (_ | _) <;> rfl

variable (J M γ : ℕ)
abbrev coreArithmeticDef_1902 := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev coreArithmeticDef_816 := Σ p : coreArithmeticDef_1902 J M, Fin (2 ^ p.1.1 * 1)
abbrev ArtinGaloisNs144 (coreArithmeticDef_352 l a : ℕ) := coreArithmeticDef_1902 J M × Bool × Fin (2 ^ J * γ + 1) × MatrixLinearNs1520 coreArithmeticDef_352 l a J
end
noncomputable section
variable {l a coreArithmeticDef_352 : ℕ} {𝓜 : MatrixLinearNs2886 l} (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (a + 1)) (cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F)
  (J M γ : ℕ)
def IsSumProdLePred2 (x : ArtinGaloisNs144 J M γ coreArithmeticDef_352 l (a + 1) ⊕ coreArithmeticDef_816 J M × BitHypercube l → F) : ConvexMeasureNs1494 :=
  ∏ p : coreArithmeticDef_1902 J M, PolynomialRingsNs1928 e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_eq_lem_1616 (h : J ≤ M) (t : ℕ) : ∑ p : coreArithmeticDef_1902 J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  rw [Fintype.sum_sigma]
  have hj : ∀ j : Fin (J + 1), 2 ^ (M - j) * (2 ^ (j : ℕ) * t) = 2 ^ M * t := fun j => by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hj]
  ring
lemma card_le_lem_858 (h : J ≤ M) : card (coreArithmeticDef_816 J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_eq_lem_1616 h 1, mul_one]
lemma core_arithmetic_le_lem_724 (h : J ≤ M) :
    card (ArtinGaloisNs144 J M γ coreArithmeticDef_352 l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (coreArithmeticDef_352 + a * (l + J)) := by
  have hP : card (coreArithmeticDef_1902 J M) ≤ (J + 1) * 2 ^ M :=
    (Fintype.card_le_of_injective (fun p => (⟨p, ⟨0, by positivity⟩⟩ : coreArithmeticDef_816 J M))
      fun p p' e => congrArg Sigma.fst e).trans (card_le_lem_858 h).le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum]
  exact (Nat.mul_le_mul_right _ hP).trans (le_of_eq (by ring))
lemma core_arithmetic_le_lem_2226 (h0 : ∀ k, cd k ≠ 0) : IsSumProdLePred2 e cd J M γ 0 = 1 := by
  unfold IsSumProdLePred2
  exact prod_eq_one fun p _ => core_arithmetic_eq_lem_906 e cd h0
theorem core_arithmetic_prop_lem_2556 [Val] {s q : ℕ} (h : ∀ k, ArtinGaloisNs444 s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ)
    (h1 : 2 ^ J * γ ≤ 2 ^ l) (h2 : card 𝓜.combinatoricsGraphDef_198 + coreArithmeticDef_352 ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q)
    (h5 : J ≤ l) (core_arithmetic_eq_lem_23628 : 2 ^ l ≤ s) :
    TensorLiouvilleNs122 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (IsSumProdLePred2 e cd J M γ) := by
  refine (TensorLiouvilleNs122.sum_prod_eq_lem_80 fun p : coreArithmeticDef_1902 J M => core_arithmetic_eq_lem_2418 e cd (N := 2 ^ p.1.1 * γ) (σ := l + q) h _ _ _ (by simp)
    (by simp only [Fintype.card_fin, mul_one]; exact Nat.le_mul_of_pos_right _ hγ)
    (Nat.mul_pos (Nat.two_pow_pos _) hγ) ?_ (by nlinarith) h2 (by omega) (by omega) h4
    (h5.trans Nat.lt_two_pow_self.le) core_arithmetic_eq_lem_23628).mono ?_ fun x => rfl
  · have hp : 2 ^ p.1.1 * γ ≤ 2 ^ l :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2))).trans h1
    rw [pow_add]
    exact Nat.mul_le_mul hp (by have := Nat.lt_two_pow_self (n := q); omega)
  · apply le_of_eq
    simp only [mul_assoc]
    rw [sum_eq_lem_1616 hM]
    ring
theorem core_arithmetic_le_of_inj_lem {D mvpolyPolyDef_182 lo hi : ℕ} (hc : cd.Injective)
    (h : ∀ k x, norm_integral_eq_of_measurable_lem D (𝓜.base k x) ≤ 2 ^ mvpolyPolyDef_182 ∧ WittSubspaceNs1200 lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) :
    norm_integral_eq_of_measurable_lem D (IsSumProdLePred2 e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + mvpolyPolyDef_182)) ∧
      WittSubspaceNs1200 lo hi (IsSumProdLePred2 e cd J M γ x) := by
  unfold IsSumProdLePred2
  refine ⟨(abs_prod_le_lem_24 _ _).trans ?_, WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun p _ => core_arithmetic_prop_of_inj_lem_42 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => convex_measure_eq_zero_lem_728 _ _)
    fun p _ => core_arithmetic_le_of_inj_lem_8 e cd hc (fun k x => (h k x).1) _ _ _).trans ?_
  rw [prod_pow_eq_pow_sum]
  apply le_of_eq
  congr 1
  simp only [Fintype.card_fin, mul_assoc]
  rw [sum_eq_lem_1616 hM]
  ring

end
end PlacedTensorLiouville.PlaquetteModels
