module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs1740AlgClosureLoc10Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

lemma core_arithmetic_eq_lem_25108 {T s : ℕ} {ι B : Type} [Fintype B] {p : (BitHypercube T → ι ⊕ B → F) → Prop} {q : (BitHypercube T → ι → F) → Prop}
    (h : TensorLiouvilleNs180 s fun x => propIndicator (p x)) (f : (BitHypercube T → ι → F) → BitHypercube T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : TensorLiouvilleNs180 (card B + s) fun x => propIndicator (q x) :=
  tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 h) le_rfl fun x => (TensorLiouvilleNs80.sum_eq_lem_2570 (f x) (e x)).symm

lemma core_arithmetic_eq_lem_5054 {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {g : (BitHypercube T → κ → F) → ConvexMeasureNs1494}
    {P : (BitHypercube T → ι → F) → Prop} (U : (BitHypercube T → ι → F) → BitHypercube T → A → F) (hA : card A ≤ a)
    (hL : IsTensorLiouvilleEqPred28 s 0 fun x : BitHypercube T → ι ⊕ A → F =>
      propIndicator (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, LinearRecurrenceNs152 (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    CoreArithmeticNs3216 s 0 a (fun x => propIndicator (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun x => TensorLiouvilleNs178.propIndicator _, hr, fun x => ?_⟩
  show propIndicator (P x) * f x = ∑ u, propIndicator (P x ∧ u = U x) * g fun h => r (Sum.elim (x h) (u h))
  by_cases hP : P x
  · simp only [hP, true_and, sum_exists_lem_338]
    simp [propIndicator, e x hP]
  · simp [hP, propIndicator]

lemma core_arithmetic_le_lem_3018 {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1 with hL
  set u := P * a * (t + k + 1) with hu
  have L1 : 1 ≤ L := by omega
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n * (2 + t) ≤ 2 * c * L * u := by
    calc n * (2 + t) ≤ c * L * P * a * (2 * (t + k + 1)) := Nat.mul_le_mul hn (by omega)
      _ = 2 * c * L * u := by rw [hu]; ring
  have hT' : T ≤ L * u := by
    calc T ≤ a * (t + 1) := hT
      _ ≤ 1 * (P * a * (t + k + 1)) := by
        rw [one_mul, mul_assoc]; exact Nat.le_mul_of_pos_left _ P0 |>.trans' (Nat.mul_le_mul_left _ (by omega))
      _ ≤ L * u := Nat.mul_le_mul_right _ L1
  have hs : n * (2 + t) + T + 1 ≤ (2 * c + 2) * L * u := by nlinarith
  have MatrixLinearNs992 : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) _
  have L2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right L1 (by norm_num)
  have e1 : q * (1 + n * (2 + t)) ≤ W * ((1 + 2 * c) * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul MatrixLinearNs992 (le_refl u))]
  have e2 : q * (c * L ^ 2 * P * a * (t + k + 1)) ≤ W * (c * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    rw [hu]; have := Nat.mul_le_mul_left c L2
    calc c * L ^ 2 * P * a * (t + k + 1) = c * L ^ 2 * (P * a * (t + k + 1)) := by ring
      _ ≤ c * L ^ 5 * (P * a * (t + k + 1)) := Nat.mul_le_mul_right _ this
  have matrix_linear_eq_lem_9940 : d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ W * (d * (2 * c + 2) * L ^ 5 * u) := by
    calc d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ d * L ^ 4 * W * ((2 * c + 2) * L * u) := Nat.mul_le_mul_left _ hs
      _ = W * (d * (2 * c + 2) * L ^ 5 * u) := by ring
  calc _ ≤ W * ((1 + 2 * c) * L ^ 5 * u) + (W * (c * L ^ 5 * u) + W * (d * (2 * c + 2) * L ^ 5 * u)) :=
        Nat.add_le_add e1 (Nat.add_le_add e2 matrix_linear_eq_lem_9940)
    _ = ((1 + 3 * c) + d * (2 * c + 2)) * (L ^ 5 * W * u) := by ring
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [hu]; ring

lemma core_arithmetic_exists_lem_400 : ∃ c, ∀ (T W a j k κ : ℕ) (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card WittSubspaceNs754 + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (CoreArithmeticNs3170 : (BitHypercube T × Q × J → F) → Prop)
      (Z : (BitHypercube T → Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) → BitHypercube T → Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → CoreArithmeticNs3170 S) ∧
      (∀ x, CoreArithmeticNs3170 (fun p => x p.1 (p.2.1, p.2.2, arithmeticAction)) → prodDef_10 (Z x) =
        ∏ g, ∏ q, if ArtinGaloisNs950 a κ (wt fun i => x g (q, i, arithmeticAction)) then CoreArithmeticInjNs2 fun p => x g (q, p) else 1) ∧
      TensorLiouvilleNs180 (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card WittSubspaceNs754 + card Kv + k + 1))
        fun x : BitHypercube T → Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv ⊕ Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F =>
          propIndicator (CoreArithmeticNs3170 (fun p => x p.1 (.inl (p.2.1, p.2.2, arithmeticAction))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_1320
  obtain ⟨d, hd⟩ := coreArithmeticDef_2396
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 hak a0 hκ val_fld_3716 val_fld_2744 hT => ?_⟩
  obtain ⟨J₁, _, Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := hc a j k κ J WittSubspaceNs754 Kv matrix_eq_zero_lem_168 hak a0 hκ
  obtain ⟨Q₁, _, ArtinGaloisNs636, ν, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := hd T W j κ Q (J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) hQ hκ val_fld_3716 val_fld_2744
  have cd : c ≤ (d + 1) * (3 * c + 2) := by nlinarith
  have mvpoly_poly_det_exists_lem_2 : d ≤ (d + 1) * (3 * c + 2) := by nlinarith
  let fl : (BitHypercube T → Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) → BitHypercube T × Q → F :=
    fun x p => propIndicator (ArtinGaloisNs950 a κ (wt fun i => x p.1 (p.2, i, arithmeticAction)))
  let Z : (BitHypercube T → Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) → BitHypercube T → Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F :=
    fun x g p => IsSumEqZeroPred6 (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance,
    fun S => ArtinGaloisNs636 fun p => propIndicator (ArtinGaloisNs950 a κ (wt fun i => S (p.1, p.2, i))), Z, ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ mvpoly_poly_det_exists_lem_2))
  · exact core_arithmetic_le_lem_1694.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cd)))
  · intro S hS
    apply d2
    have hb : Fintype.card (BitHypercube T) = 2 ^ T := by simp
    have hN : Fintype.card (BitHypercube T) * Fintype.card Q ≤ W * 2 ^ T := by
      rw [hb, Nat.mul_comm W]; exact Nat.mul_le_mul_left _ hQ
    have := core_arithmetic_le_lem_1036 (κ := κ) a0 hN S (by rw [← Nat.mul_assoc]; exact hS)
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have hinj := d3 (fl x) hG
    have h0 : CoreArithmeticInjNs2 (0 : J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F) = 1 := abs_eq_lem_830 fun i => by simp
    have key := prod_eq_of_abs_lem (P := BitHypercube T × Q₁) hinj (fun r => Y fun i => x r.1 (r.2, i)) CoreArithmeticInjNs2 h0
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_)
    by_cases hc' : ArtinGaloisNs950 a κ (wt fun i => x g (q, i, arithmeticAction))
    · simp [fl, propIndicator, hc', y2 (fun p => x g (q, p)) hc']
    · simp [fl, propIndicator, hc']
  ·
    let combinatoricsGraphDef_88 : Q ⊕ (Q ⊕ Q₁) × (J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) →
        (Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv ⊕ Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) ⊕ Q × (Unit ⊕ J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have hA : TensorLiouvilleNs180 (Fintype.card Q * (c * (j + 1) ^ 2 * 2 ^ j * a * (Fintype.card WittSubspaceNs754 + Fintype.card Kv + k + 1)))
        fun y : BitHypercube T → (Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv ⊕ Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) ⊕ Q × (Unit ⊕ J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) → F =>
          ∏ g, propIndicator (∀ q, (fun o => y g (.inr (q, o))) =
            Sum.elim (fun _ => propIndicator (ArtinGaloisNs950 a κ (wt fun i => y g (.inl (.inl (q, i, arithmeticAction))))))
              (Y fun i => y g (.inl (.inl (q, i))))) :=
      tensor_liouville_eq_lem_788.loc (card_eq_lem_458 (J := Q) fun q => tensor_liouville_eq_lem_614 h_val_hyp_172 (Sum.elim
        (fun i => (Sum.inl (Sum.inl (q, i)) : (Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv ⊕ Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) ⊕ Q × (Unit ⊕ J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv)))
        (fun b => Sum.inr (q, b))))
    have hD : TensorLiouvilleNs180 (d * (j + 1) ^ 4 * W * (Fintype.card (J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) + T + 1))
        fun y : BitHypercube T → (Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv ⊕ Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) ⊕ Q × (Unit ⊕ J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) → F =>
          propIndicator (ArtinGaloisNs636 (fun p => y p.1 (combinatoricsGraphDef_88 (.inl p.2))) ∧ ∀ g q m, y g (combinatoricsGraphDef_88 (.inr (.inr q, m))) =
            IsSumEqZeroPred6 (fun p => y p.1 (combinatoricsGraphDef_88 (.inl p.2))) (ν fun p => y p.1 (combinatoricsGraphDef_88 (.inl p.2)))
              (fun p => y p.1 (combinatoricsGraphDef_88 (.inr (.inl p.2, m)))) (g, q)) :=
      tensor_liouville_eq_lem_788.comp core_arithmetic_le_lem_3474 (f := fun w o => w (combinatoricsGraphDef_88 o)) fun o => ⟨combinatoricsGraphDef_88 o, id, fun _ => rfl⟩
    have h := tensor_liouville_eq_lem_310 (tensor_liouville_eq_lem_788.mul hA hD) le_rfl fun y => by rw [← sum_prod_iff_lem_12, ← prod_eq_lem_524]
    refine tensor_liouville_eq_lem_788.mono (core_arithmetic_eq_lem_25108 h (fun x g artin_galois_exists_lem_488 => Sum.elim
      (fun _ => propIndicator (ArtinGaloisNs950 a κ (wt fun i => x g (.inl (artin_galois_exists_lem_488.1, i, arithmeticAction))))) (Y fun i => x g (.inl (artin_galois_exists_lem_488.1, i))) artin_galois_exists_lem_488.2)
      fun x b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, IsConvexMeasureExistsPred82⟩ => ?_⟩) ?_
    · have hb : b = fun g artin_galois_exists_lem_488 => Sum.elim
          (fun _ => propIndicator (ArtinGaloisNs950 a κ (wt fun i => x g (.inl (artin_galois_exists_lem_488.1, i, arithmeticAction))))) (Y fun i => x g (.inl (artin_galois_exists_lem_488.1, i))) artin_galois_exists_lem_488.2 := by
        funext g artin_galois_exists_lem_488
        exact congrFun (hA' g artin_galois_exists_lem_488.1) artin_galois_exists_lem_488.2
      subst hb
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun IsConvexMeasureExistsPred82 g) (q, m)⟩
    · have hn : Fintype.card J₁ ≤ c * (j + 1) * 2 ^ j * a :=
        core_arithmetic_le_lem_1694.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hκ)))
      have := core_arithmetic_le_lem_3018 (c := c) (d := d) (k := k) hQ hn hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740
