module

public import Proofs.CoreArithmetic.CoreArithmeticNs212CoreArithmeticNs2402Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2
variable {𝓦 : CoreArithmeticNs2594} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma abs_le_lem_1822 (row s) : combinatoricsGraphDef_248 row s ≤ 8 := by
  rcases s with (_ | _) | _ <;> cases row <;> simp [combinatoricsGraphDef_248]

def IsCoreArithmeticLtPred36 (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < combinatoricsGraphDef_248 row (st t.1)
def coreArithmeticDef_2030 {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W :=
  x v (cl v (r + 4 * j))
def coreArithmeticDef_134 (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → ConvexMeasureNs1494) (c : ℕ) (cl : Fin 4 → ℕ → Λ)
    (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : ConvexMeasureNs1494 :=
  propIndicator ok * ∏ j : Fin z, if j < c then ψ (st j) (coreArithmeticDef_2030 cl j x) else 1
def coreArithmeticDef_1584 (A : IsAnalyticCompactExpExistsPred 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z)
    (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : ConvexMeasureNs1494 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (abs_le_lem_1822 ..)))))
  else 1
def IsCoreArithmeticEqZeroPred10 (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop :=
  (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def IsSumLtPred14 {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ)
    (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (combinatoricsGraphDef_466 row s true) (.inr (false, p)) = w (combinatoricsGraphDef_466 row s false) (.inl (cl (combinatoricsGraphDef_466 row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma core_arithmetic_lt_of_sum_lem_12 : absDef (IsCoreArithmeticLtPred36 row c st) = ∑ j : Fin z, if j < c then combinatoricsGraphDef_248 row (st j) else 0 := by
  rw [sum_eq_lem_1042]
  exact sum_congr rfl fun j _ => by
    split_ifs with h <;> simp [IsCoreArithmeticLtPred36, h, card_le_lem_1030, Fin.card_filter_val_lt, abs_le_lem_1822]
lemma card_sum_le_lem_24 (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, Fin.card_filter_val_lt, min_eq_right hc]
lemma core_arithmetic_exists_lem_1162 (hc : c ≤ z) : absDef (IsCoreArithmeticLtPred36 row c st) ≤ 8 * c := by
  rw [core_arithmetic_lt_of_sum_lem_12, ← card_sum_le_lem_24 hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [abs_le_lem_1822 .., le_rfl]
lemma core_arithmetic_lt_lem_850 (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) :
    ∃ J : ℕ, J ≤ c ∧ absDef (IsCoreArithmeticLtPred36 true c st) + J = 8 * c ∧
    absDef (IsCoreArithmeticLtPred36 false c st) = 3 * c + 5 * J + 5 * absDef fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨absDef fun j : Fin z => j < c ∧ st j = .inl true,
    (inj_sum_prod_exists_lem fun j h => h.1).trans (by rw [card_le_lem_1030, Fin.card_filter_val_lt]; omega), ?_, ?_⟩ <;>
  rw [core_arithmetic_lt_of_sum_lem_12] <;> simp only [sum_eq_lem_294, mul_sum, ← card_sum_le_lem_24 hc 8, ← card_sum_le_lem_24 hc 3,
    ← sum_add_distrib] <;>
  exact sum_congr rfl fun j _ => by
    rcases st j with (_ | _) | _ <;> by_cases h : (j : ℕ) < c <;> simp [h, combinatoricsGraphDef_248]

variable (row c st) in
abbrev bitonicNetworkValid := Σ j : {j : Fin z // j < c}, Fin (combinatoricsGraphDef_248 row (st j))
def artinGaloisDef_450 (t : bitonicNetworkValid row c st) : Fin z := .ofNat z (artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (t.1, t.2.castLE (abs_le_lem_1822 ..)))
lemma core_arithmetic_eq_lem_14470 (hc : 8 * c ≤ z) (t : bitonicNetworkValid row c st) :
    artinGaloisDef_450 t = artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (t.1, t.2.castLE (abs_le_lem_1822 ..)) ∧ artinGaloisDef_450 t < absDef (IsCoreArithmeticLtPred36 row c st) := by
  have h : artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (t.1, t.2.castLE (abs_le_lem_1822 ..)) < absDef (IsCoreArithmeticLtPred36 row c st) :=
    abs_lt_lem_484 ⟨t.1.2, t.2.2⟩
  have e := Nat.mod_eq_of_lt (h.trans_le ((core_arithmetic_exists_lem_1162 (by omega)).trans hc))
  exact ⟨e, e.trans_lt h⟩
lemma core_arithmetic_eq_lem_18408 (hc : 8 * c ≤ z) : (artinGaloisDef_450 : bitonicNetworkValid row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ e
  obtain ⟨⟨⟩, h⟩ := Prod.mk.inj (tensor_liouville_lt_lem_4 (by exact ⟨hj, i.2⟩) (by exact ⟨hj', i'.2⟩)
    ((core_arithmetic_eq_lem_14470 hc _).1.symm.trans ((congrArg Fin.val e).trans (core_arithmetic_eq_lem_14470 hc _).1)))
  cases Fin.castLE_injective _ h
  rfl
lemma core_arithmetic_iff_lem_1034 (hc : 8 * c ≤ z) (p : Fin z) :
    (∃ t : bitonicNetworkValid row c st, artinGaloisDef_450 t = p) ↔ p < absDef (IsCoreArithmeticLtPred36 row c st) := by
  refine ⟨fun ⟨t, e⟩ => e ▸ (core_arithmetic_eq_lem_14470 hc t).2, fun h => ?_⟩
  obtain ⟨⟨j, i⟩, hs, e⟩ := tensor_liouville_exists_of_abs_lem h
  exact ⟨⟨⟨j, hs.1⟩, i, hs.2⟩, Fin.ext ((core_arithmetic_eq_lem_14470 hc _).1.trans e)⟩

def artinGaloisDef_14 (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : bitonicNetworkValid row c st → 𝓦.W) (v : Fin 4)
    (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend artinGaloisDef_450 θ 0 u.2)
      (if u.2 < c * 4 then x (combinatoricsGraphDef_466 row (v = 2) false) (cl (combinatoricsGraphDef_466 row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma inj_eq_zero_lem_16 (hc : 8 * c ≤ z) : (artinGaloisDef_14 cl x : (bitonicNetworkValid row c st → 𝓦.W) → _).Injective := by
  exact fun θ θ' e => funext fun t => by
    simpa [artinGaloisDef_14, (core_arithmetic_eq_lem_18408 hc).extend_apply] using congrFun (congrFun e 0) (true, artinGaloisDef_450 t)
lemma core_arithmetic_eq_zero_lem_326 (hc : 8 * c ≤ z) (θ : bitonicNetworkValid row c st → 𝓦.W) (v u)
    (h : ¬ IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st)) v u) :
    artinGaloisDef_14 cl x θ v u = 0 := by
  unfold artinGaloisDef_14
  by_cases core_arithmetic_eq_lem_15176 : v = 0 ∨ v = 2
  · rw [if_pos core_arithmetic_eq_lem_15176]
    obtain ⟨_ | _, p⟩ := u
    · simp only [Bool.cond_false]
      exact if_neg fun hp => h ⟨core_arithmetic_eq_lem_15176, hp⟩
    · exact Function.extend_apply' _ _ _ fun hp => h ⟨core_arithmetic_eq_lem_15176, (core_arithmetic_iff_lem_1034 hc p).1 hp⟩
  · exact if_neg core_arithmetic_eq_lem_15176
lemma core_arithmetic_eq_lem_20094 (θ : bitonicNetworkValid row c st → 𝓦.W) :
    IsSumLtPred14 row c (absDef (IsCoreArithmeticLtPred36 row c st)) cl fun v => Sum.elim (x v) (artinGaloisDef_14 cl x θ v) := by
  exact ⟨fun s p hp => by cases s <;> simp [artinGaloisDef_14, combinatoricsGraphDef_466, hp], fun p _ => by simp [artinGaloisDef_14]⟩
lemma core_arithmetic_eq_lem_14076 (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (matrix_abs_le_lem_10 : ∀ v u, ¬ IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st)) v u → y v u = 0)
    (convex_measure_prop_of_log_lem_72 : IsSumLtPred14 row c (absDef (IsCoreArithmeticLtPred36 row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : bitonicNetworkValid row c st → 𝓦.W, artinGaloisDef_14 cl x θ = y := by
  refine ⟨fun t => y 0 (true, artinGaloisDef_450 t), funext fun v => funext fun u => ?_⟩
  by_cases hl : IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st)) v u
  · obtain ⟨_ | _, p⟩ := u
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < c * 4⟩ := hl
      · simpa [artinGaloisDef_14, combinatoricsGraphDef_466, hp] using (convex_measure_prop_of_log_lem_72.1 false p hp).symm
      · simpa [artinGaloisDef_14, combinatoricsGraphDef_466, hp] using (convex_measure_prop_of_log_lem_72.1 true p hp).symm
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < absDef (IsCoreArithmeticLtPred36 row c st)⟩ := hl <;>
        obtain ⟨t, rfl⟩ := (core_arithmetic_iff_lem_1034 hc p).2 hp
      · simp [artinGaloisDef_14, (core_arithmetic_eq_lem_18408 hc).extend_apply]
      · simpa [artinGaloisDef_14, (core_arithmetic_eq_lem_18408 hc).extend_apply] using convex_measure_prop_of_log_lem_72.2 _ hp
  · rw [core_arithmetic_eq_zero_lem_326 hc _ v u hl, matrix_abs_le_lem_10 v u hl]

variable {A : IsAnalyticCompactExpExistsPred 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → ConvexMeasureNs1494}
lemma prod_eq_lem_260 (hc : 8 * c ≤ z) (θ : bitonicNetworkValid row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, coreArithmeticDef_1584 A row c cl v j (st j) (fun i => artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (j, i))
      (Sum.elim (x v) (artinGaloisDef_14 cl x θ v)) =
      ∏ side, A row (st j) side
        (Sum.elim (fun p => coreArithmeticDef_2030 cl j x (combinatoricsGraphDef_466 row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have e : ∀ q : Fin 4, (Fin.ofNat z (q + 4 * j) : ℕ) = q + 4 * j := fun q =>
    Nat.mod_eq_of_lt (by have := q.2; have := j.2; omega)
  have e' : ∀ q : Fin 4, (q : ℕ) + 4 * j < c * 4 := fun q => by have := q.2; have := j.2; omega
  have h4 : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) ∧ ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) ∧
    (0 : Fin 4) ≠ 2 := by decide
  rw [Fin.prod_univ_four, Fintype.prod_bool]
  simp only [coreArithmeticDef_1584, j.2, h4.1, h4.2.1, h4.2.2, and_true, and_false, true_or, or_true, ↓reduceIte,
      mul_one,
    decide_true, decide_false]
  rw [mul_comm]
  congr 2 <;> funext t <;> rcases t with ⟨_ | _, q⟩ | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, artinGaloisDef_14, coreArithmeticDef_2030, combinatoricsGraphDef_466, e,
        e', ↓reduceIte,
      true_or, or_true, decide_true, h4.2.2, decide_false] <;>
    exact (core_arithmetic_eq_lem_18408 hc).extend_apply θ 0 ⟨j, i⟩

def coreArithmeticDef_1450 (A : IsAnalyticCompactExpExistsPred 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → ConvexMeasureNs1494 :=
  j.elim (fun _ => propIndicator ok) fun j => coreArithmeticDef_1584 A row c cl v j (st j) fun i => artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (j, i)

lemma prod_eq_zero_of_sum_lem (h : ∀ s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (combinatoricsGraphDef_466 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : coreArithmeticDef_134 ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, propIndicator (∀ u, ¬ IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st)) v u → y v u = 0) *
        ∏ j, coreArithmeticDef_1450 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      propIndicator (IsSumLtPred14 row c (absDef (IsCoreArithmeticLtPred36 row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h_step_hyp_7150 : ok
  · rw [coreArithmeticDef_134, PlacedTensorLiouville.PlaquetteModels.core_arithmetic_eq_zero_lem_194 h_step_hyp_7150, one_mul, ← prod_filter,
      prod_subtype (p := fun j : Fin z => (j : ℕ) < c) _ fun _ => by simp]
    simp only [h]
    rw [← sum_prod_eq_lem_34]
    refine Fintype.sum_of_injective (artinGaloisDef_14 cl x) (inj_eq_zero_lem_16 hc) _ _ (fun y hy => ?_) fun θ => ?_
    · by_contra coeff_ne_zero_of_val_lem
      exact hy (core_arithmetic_eq_lem_14076 hc (fun v => PlacedTensorLiouville.PlaquetteModels.prod_eq_lem_388 (left_ne_zero_of_mul
        (prod_ne_zero_iff.1 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) v (mem_univ v))))
        (PlacedTensorLiouville.PlaquetteModels.prod_eq_lem_388 (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)))
    · simp only [PlacedTensorLiouville.PlaquetteModels.core_arithmetic_eq_zero_lem_194 (core_arithmetic_eq_lem_20094 θ), PlacedTensorLiouville.PlaquetteModels.core_arithmetic_eq_zero_lem_194 (core_arithmetic_eq_zero_lem_326 hc θ _),
        mul_one, one_mul, coreArithmeticDef_1450, Fintype.prod_option,
        Option.elim_none, Option.elim_some, PlacedTensorLiouville.PlaquetteModels.core_arithmetic_eq_zero_lem_194 h_step_hyp_7150]
      simp only [← prod_eq_lem_260 hc θ]
      rw [prod_comm]
      exact prod_congr rfl fun v _ => Fintype.prod_of_injective _ Subtype.val_injective _ _
        (fun j hj => if_neg fun hq => hj ⟨⟨j, hq.2⟩, rfl⟩) fun _ => rfl
  · simp [coreArithmeticDef_134, coreArithmeticDef_1450, Fintype.prod_option, PlacedTensorLiouville.PlaquetteModels.core_arithmetic_eq_zero_lem_742 h_step_hyp_7150]

lemma core_arithmetic_prop_of_sum_prod_lem (hA : ∀ s side, 𝓦.ArtinGaloisNs1958 _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (combinatoricsGraphDef_466 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    IsCoreArithmeticPropPred22 (U := Bool × Fin z) (52 * c + 4) (coreArithmeticDef_134 ψ c cl st ok) (IsSumLtPred14 row c (absDef (IsCoreArithmeticLtPred36 row c st)) cl)
      (IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st))) (coreArithmeticDef_1450 A row c cl st ok) := by
  refine ⟨fun v j => ?_, (sum_le_card_nsmul _ _ (13 * c + 1) fun v _ => ?_).trans (by simp; omega),
    fun x => prod_eq_zero_of_sum_lem h hc ok⟩
  · rcases j with _ | j
    · by_cases h_step_hyp_7150 : ok
      exacts [𝓦.IsAbelianHeightsLePred24 _ (.inr (PlacedTensorLiouville.PlaquetteModels.core_arithmetic_eq_zero_lem_194 h_step_hyp_7150)), 𝓦.IsAbelianHeightsLePred24 _ (.inl (PlacedTensorLiouville.PlaquetteModels.core_arithmetic_eq_zero_lem_742 h_step_hyp_7150))]
    · unfold coreArithmeticDef_1450 coreArithmeticDef_1584
      by_cases hq : (v = 0 ∨ v = 2) ∧ (j : ℕ) < c
      · simp only [Option.elim_some, if_pos hq]
        exact CoreArithmeticNs2594.comp (hA _ _) _
      · simp only [Option.elim_some, if_neg hq]
        exact 𝓦.IsAbelianHeightsLePred24 1 (.inr rfl)
  · have h1 : absDef (IsCoreArithmeticEqZeroPred10 (z := z) c (absDef (IsCoreArithmeticLtPred36 row c st)) v) ≤ 12 * c := by
      rw [sum_eq_lem_1042, Fintype.sum_bool]
      refine (add_le_add (inj_sum_prod_exists_lem fun p h => h.2) (inj_sum_prod_exists_lem fun p h => h.2)).trans ?_
      have := core_arithmetic_exists_lem_1162 (row := row) (st := st) (by omega : c ≤ z)
      simp only [Bool.cond_true, Bool.cond_false, card_le_lem_1030, Fin.card_filter_val_lt] at this ⊢
      omega
    have h2 : absDef (fun j => coreArithmeticDef_1450 A row c cl st ok v j ≠ 1) ≤ c + 1 := by
      rw [sum_eq_lem_294, Fintype.sum_option]
      refine (add_le_add (by split_ifs <;> simp : _ ≤ 1) ((sum_le_sum fun j _ => ?_).trans
        (card_sum_le_lem_24 (by omega : c ≤ z) 1).le)).trans (by omega)
      split_ifs with h1 h2 <;> simp
      exact h1 (funext fun w => if_neg fun hq => h2 hq.2)
    omega

lemma core_arithmetic_lt_of_prod_lem (κ : Fin z → CoreArithmeticNs2402) : ∏ j : Fin z, coreArithmeticDef_2134 (fun s => ψ s (coreArithmeticDef_2030 cl j x)) (j < c) (κ j) =
    coreArithmeticDef_134 ψ c cl (fun j => tensorLiouvilleDef_16 (κ j)) (∀ j : Fin z, IsSumEqZeroPred4 (j < c) (κ j)) x := by
  simp only [coreArithmeticDef_2134, coreArithmeticDef_134, prod_mul_distrib, prod_eq_lem_438]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
