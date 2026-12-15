module

public import Proofs.CoreArithmetic.CoreArithmeticNs212CoreArithmeticNs2402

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

lemma abs_le_lem_1822 (row s) : combinatoricsGraphDef_248 row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [combinatoricsGraphDef_248]

def IsCoreArithmeticLtPred36 (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < combinatoricsGraphDef_248 row (st t.1)
def coreArithmeticDef_2030 {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def coreArithmeticDef_134 (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → ConvexMeasureNs1494) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : ConvexMeasureNs1494 :=
  propIndicator ok * ∏ j : Fin z, if j < c then ψ (st j) (coreArithmeticDef_2030 cl j x) else 1
def coreArithmeticDef_1584 (A : IsAnalyticCompactExpExistsPred 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : ConvexMeasureNs1494 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (abs_le_lem_1822 ..)))))
  else 1
def IsCoreArithmeticEqZeroPred10 (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def IsSumLtPred14 {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (combinatoricsGraphDef_466 row s true) (.inr (false, p)) = w (combinatoricsGraphDef_466 row s false) (.inl (cl (combinatoricsGraphDef_466 row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma core_arithmetic_lt_of_sum_lem_12 : absDef (IsCoreArithmeticLtPred36 row c st) = ∑ j : Fin z, if j < c then combinatoricsGraphDef_248 row (st j) else 0 := by
  rw [sum_eq_lem_1042]
  refine sum_congr rfl fun j _ => ?_
  have := abs_le_lem_1822 row (st j)
  split_ifs with h
  · simp [IsCoreArithmeticLtPred36, h, card_le_lem_1030, Fin.card_filter_val_lt, this]
  · simp [IsCoreArithmeticLtPred36, h]
lemma card_sum_le_lem_24 (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma core_arithmetic_exists_lem_1162 (hc : c ≤ z) : absDef (IsCoreArithmeticLtPred36 row c st) ≤ 8 * c := by
  rw [core_arithmetic_lt_of_sum_lem_12, ← card_sum_le_lem_24 hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [abs_le_lem_1822 .., le_rfl]
lemma core_arithmetic_lt_lem_850 (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ absDef (IsCoreArithmeticLtPred36 true c st) + J = 8 * c ∧
    absDef (IsCoreArithmeticLtPred36 false c st) = 3 * c + 5 * J + 5 * absDef fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨absDef fun j : Fin z => j < c ∧ st j = .inl true,
    (inj_sum_prod_exists_lem fun _ h => h.1).trans (by simp [card_le_lem_1030, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [core_arithmetic_lt_of_sum_lem_12]
    simp only [sum_eq_lem_294, ← card_sum_le_lem_24 hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [combinatoricsGraphDef_248, h]

variable (row c st) in
abbrev bitonicNetworkValid := Σ j : {j : Fin z // j < c}, Fin (combinatoricsGraphDef_248 row (st j))
def artinGaloisDef_450 (t : bitonicNetworkValid row c st) : Fin z := .ofNat z (artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (t.1, t.2.castLE (abs_le_lem_1822 ..)))
lemma core_arithmetic_eq_lem_14470 (hc : 8 * c ≤ z) (t : bitonicNetworkValid row c st) :
    artinGaloisDef_450 t = artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (t.1, t.2.castLE (abs_le_lem_1822 ..)) ∧ artinGaloisDef_450 t < absDef (IsCoreArithmeticLtPred36 row c st) := by
  have h1 : _ < absDef _ := abs_lt_lem_484 (S := IsCoreArithmeticLtPred36 row c st) (j := (t.1, t.2.castLE (abs_le_lem_1822 ..))) ⟨t.1.2, t.2.2⟩
  have h2 := core_arithmetic_exists_lem_1162 (row := row) (c := c) (st := st) (by omega)
  simp only [artinGaloisDef_450, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma core_arithmetic_eq_lem_18408 (hc : 8 * c ≤ z) : (artinGaloisDef_450 : bitonicNetworkValid row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := tensor_liouville_lt_lem_4 (S := IsCoreArithmeticLtPred36 row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((core_arithmetic_eq_lem_14470 hc _).1.symm.trans ((congrArg _ H).trans (core_arithmetic_eq_lem_14470 hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma core_arithmetic_iff_lem_1034 (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : bitonicNetworkValid row c st, artinGaloisDef_450 t = p) ↔ p < absDef (IsCoreArithmeticLtPred36 row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (core_arithmetic_eq_lem_14470 hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := tensor_liouville_exists_of_abs_lem h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((core_arithmetic_eq_lem_14470 hc _).1.trans b)⟩⟩

def artinGaloisDef_14 (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : bitonicNetworkValid row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend artinGaloisDef_450 θ 0 u.2)
      (if u.2 < c * 4 then x (combinatoricsGraphDef_466 row (v = 2) false) (cl (combinatoricsGraphDef_466 row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma inj_eq_zero_lem_16 (hc : 8 * c ≤ z) : (artinGaloisDef_14 cl x : (bitonicNetworkValid row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [artinGaloisDef_14, (core_arithmetic_eq_lem_18408 hc).extend_apply] using congrFun₂ H 0 (true, artinGaloisDef_450 t)
lemma core_arithmetic_eq_zero_lem_326 (hc : 8 * c ≤ z) (θ : bitonicNetworkValid row c st → 𝓦.W) (v u) (h : ¬ IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st)) v u) :
    artinGaloisDef_14 cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (core_arithmetic_iff_lem_1034 hc p).1 h'⟩]
lemma core_arithmetic_eq_lem_20094 (θ : bitonicNetworkValid row c st → 𝓦.W) :
    IsSumLtPred14 row c (absDef (IsCoreArithmeticLtPred36 row c st)) cl fun v => Sum.elim (x v) (artinGaloisDef_14 cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma core_arithmetic_eq_lem_14076 (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (matrix_abs_le_lem_10 : ∀ v u, ¬ IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st)) v u → y v u = 0)
    (convex_measure_prop_of_log_lem_72 : IsSumLtPred14 row c (absDef (IsCoreArithmeticLtPred36 row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : bitonicNetworkValid row c st → 𝓦.W, artinGaloisDef_14 cl x θ = y := by
  refine ⟨fun t => y 0 (true, artinGaloisDef_450 t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [artinGaloisDef_14]
  by_cases core_arithmetic_eq_lem_15176 : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right core_arithmetic_eq_lem_15176, matrix_abs_le_lem_10 _ _ fun h => core_arithmetic_eq_lem_15176 h.1]
  rw [ite_eq_left core_arithmetic_eq_lem_15176]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases core_arithmetic_eq_lem_15176 with rfl | rfl
      exacts [(convex_measure_prop_of_log_lem_72.1 false p hp).symm, (convex_measure_prop_of_log_lem_72.1 true p hp).symm]
    · exact (matrix_abs_le_lem_10 _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : bitonicNetworkValid row c st, artinGaloisDef_450 t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (core_arithmetic_eq_lem_18408 hc).extend_apply]
      rcases core_arithmetic_eq_lem_15176 with rfl | rfl
      exacts [rfl, convex_measure_prop_of_log_lem_72.2 _ (core_arithmetic_eq_lem_14470 hc t).2]
    · rw [matrix_abs_le_lem_10 v (true, p) fun h => hp ((core_arithmetic_iff_lem_1034 hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : IsAnalyticCompactExpExistsPred 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → ConvexMeasureNs1494}
lemma prod_eq_lem_260 (hc : 8 * c ≤ z) (θ : bitonicNetworkValid row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, coreArithmeticDef_1584 A row c cl v j (st j) (fun i => artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (j, i)) (Sum.elim (x v) (artinGaloisDef_14 cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => coreArithmeticDef_2030 cl j x (combinatoricsGraphDef_466 row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (core_arithmetic_eq_lem_18408 hc).extend_apply θ 0 ⟨j, i⟩
  simp only [coreArithmeticDef_1584, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def coreArithmeticDef_1450 (A : IsAnalyticCompactExpExistsPred 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → ConvexMeasureNs1494 :=
  j.elim (fun _ => propIndicator ok) fun j => coreArithmeticDef_1584 A row c cl v j (st j) fun i => artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (j, i)

lemma prod_eq_zero_of_sum_lem (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (combinatoricsGraphDef_466 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : coreArithmeticDef_134 ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, propIndicator (∀ u, ¬ IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st)) v u → y v u = 0) *
        ∏ j, coreArithmeticDef_1450 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      propIndicator (IsSumLtPred14 row c (absDef (IsCoreArithmeticLtPred36 row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h_step_hyp_7150 : ok
  swap; · simp [coreArithmeticDef_134, coreArithmeticDef_1450, h_step_hyp_7150, Fintype.prod_option]
  have coreArithmeticDef_350 : ∀ f : Fin z → ConvexMeasureNs1494, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [coreArithmeticDef_134, core_arithmetic_eq_zero_lem_194 h_step_hyp_7150, one_mul, coreArithmeticDef_350, h, ← sum_prod_eq_lem_34]
  refine Fintype.sum_of_injective (artinGaloisDef_14 cl x) (inj_eq_zero_lem_16 hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra coeff_ne_zero_of_val_lem
    exact hy (core_arithmetic_eq_lem_14076 hc (fun v => prod_eq_lem_388 (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) v (mem_univ v)))) (prod_eq_lem_388 (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)))
  · simp only [core_arithmetic_eq_zero_lem_194 (core_arithmetic_eq_lem_20094 θ), core_arithmetic_eq_zero_lem_194 (core_arithmetic_eq_zero_lem_326 hc θ _), one_mul, mul_one, Fintype.prod_option, coreArithmeticDef_1450,
      Option.elim, core_arithmetic_eq_zero_lem_194 h_step_hyp_7150, ← prod_eq_lem_260 hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← coreArithmeticDef_350 fun j => ∏ v, coreArithmeticDef_1584 A row c cl v j (st j)
      (fun i => artinGaloisDef_56 (IsCoreArithmeticLtPred36 row c st) (j, i)) (Sum.elim (x v) (artinGaloisDef_14 cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [coreArithmeticDef_1584, hj]

lemma core_arithmetic_prop_of_sum_prod_lem (hA : ∀ s side, 𝓦.ArtinGaloisNs1958 _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (combinatoricsGraphDef_466 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    IsCoreArithmeticPropPred22 (U := Bool × Fin z) (52 * c + 4) (coreArithmeticDef_134 ψ c cl st ok) (IsSumLtPred14 row c (absDef (IsCoreArithmeticLtPred36 row c st)) cl)
      (IsCoreArithmeticEqZeroPred10 c (absDef (IsCoreArithmeticLtPred36 row c st))) (coreArithmeticDef_1450 A row c cl st ok) := by
  have hS := core_arithmetic_exists_lem_1162 (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => prod_eq_zero_of_sum_lem h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.IsAbelianHeightsLePred24 (propIndicator _) (by rw [tensor_liouville_eq_lem_104]; split_ifs <;> simp)
    · unfold coreArithmeticDef_1450 coreArithmeticDef_1584; dsimp only [Option.elim]; split_ifs; exacts [CoreArithmeticNs2594.comp (hA ..) _, 𝓦.IsAbelianHeightsLePred24 _ (.inr rfl)]
  · refine (inj_sum_prod_exists_lem fun _ h => h.2).trans ?_
    generalize absDef (IsCoreArithmeticLtPred36 row c st) = r at *
    rw [sum_eq_lem_1042]; simp [card_le_lem_1030, Fin.card_filter_val_lt]; omega
  · rw [sum_eq_lem_294, Fintype.sum_option, ← sum_eq_lem_294]
    refine add_le_add (by split_ifs <;> simp) ((inj_sum_prod_exists_lem (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [card_le_lem_1030, Fin.card_filter_val_lt]))

lemma core_arithmetic_lt_of_prod_lem (κ : Fin z → CoreArithmeticNs2402) : ∏ j : Fin z, coreArithmeticDef_2134 (fun s => ψ s (coreArithmeticDef_2030 cl j x)) (j < c) (κ j) =
    coreArithmeticDef_134 ψ c cl (fun j => tensorLiouvilleDef_16 (κ j)) (∀ j : Fin z, IsSumEqZeroPred4 (j < c) (κ j)) x := by
  simp only [coreArithmeticDef_2134, coreArithmeticDef_134, prod_mul_distrib, prod_eq_lem_438]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
