module
public import Proofs.CombinatoricsGraph.PlaquetteModelsSumEqZero
import Proofs.CombinatoricsGraph.PlaquetteModelsSumStruct114Part2
import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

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
namespace CoreArithmeticNs628

lemma abs_le_lem_718 (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have hD : 0 < card D := Fintype.card_pos
  have hle : card P ≤ card (D × Fin (card P / card D + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.lt_mul_div_succ _ hD).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h1 : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (Finset.card_le_card_of_injOn (t := (univ : Finset (Fin (card P / card D + 1))))
      (fun p => (e p).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact e.injective (Prod.ext (hx.trans hy.symm) hxy)
  have h2 := Nat.mul_div_le (card P) (card D)
  have h3 := Nat.mul_le_mul_left (card D) h1
  rw [mul_add, mul_one] at h3
  show card D * #{p | (e p).1 = d} ≤ card P + card D
  omega

def monoAbsDef (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma mono_abs_le_lem_6 (a : ℕ) : Monotone (monoAbsDef a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => simp [monoAbsDef]
  | succ l =>
    simp only [monoAbsDef]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) 1

lemma core_arithmetic_le_lem_1650 {a n l : ℕ} (h : monoAbsDef a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => simp
  | succ m =>
    simp only [monoAbsDef] at h
    have : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by ring
    omega

lemma core_arithmetic_lt_of_matrix_lem (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), monoAbsDef a m ≤ n ∧ n < monoAbsDef a (m + 1) ↔ l = m := by
  by_cases hn : n ≤ 2 ^ j * a
  swap
  · exact ⟨0, fun h => absurd h hn⟩
  have hc : 2 ^ j * a = a * 2 ^ j := mul_comm _ _
  have hex : ∃ l, n < monoAbsDef a (l + 1) := ⟨j, by simp only [monoAbsDef]; omega⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex (by simp only [monoAbsDef]; omega)
  have hlo : monoAbsDef a (Nat.find hex) ≤ n := by
    rcases h : Nat.find hex with _ | k
    · simp [monoAbsDef]
    · exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
  refine ⟨⟨Nat.find hex, by omega⟩, fun _ m => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have := (mono_abs_le_lem_6 a).reflect_lt (lt_of_le_of_lt h1 (Nat.find_spec hex))
    have := Nat.find_min' hex h2
    ext; simp only; omega
  · rintro rfl
    exact ⟨hlo, Nat.find_spec hex⟩

variable [Val]

lemma core_arithmetic_lt_lem_130 {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → ConvexMeasureNs1494} (r : J → ι) (h : TensorLiouvilleNs122 s Φ) (h' : TensorLiouvilleNs122 s' Ψ)
    (matrix_eq_zero_lem_168 : card J < 2 ^ w) (hn : n < 2 ^ w) :
    TensorLiouvilleNs122 (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have : Nonempty (ι ⊕ Option (Fin w)) := ⟨.inr none⟩
  have hW : ∀ x : ι → F, wt (fun j => x (r j)) < 2 ^ w := fun x =>
    lt_of_le_of_lt (card_filter_le _ _) (by rwa [card_univ])
  have h_lin_indep_hyp_140 : ∀ q : ι ⊕ Option (Fin w), LinearRecurrenceNs152 fun x : ι ⊕ Option (Fin w) → F => x q :=
    fun q => ⟨q, id, fun _ => rfl⟩
  have hconst : ∀ c : F, LinearRecurrenceNs152 fun _ : ι ⊕ Option (Fin w) → F => c :=
    fun c => ⟨.inr none, fun _ => c, fun _ => rfl⟩
  have h1 := core_arithmetic_eq_lem_22002 (J := J) (a := fun (x : ι ⊕ Option (Fin w) → F) j => x (.inl (r j)))
    (o := fun x i => x (.inr (some i)))
    (fun _ => h_lin_indep_hyp_140 _) (fun _ => h_lin_indep_hyp_140 _)
  have h2 := TensorLiouvilleNs80.TensorLiouvilleStruct24 w (a := fun (x : ι ⊕ Option (Fin w) → F) i => x (.inr (some i)))
    (b := fun _ => normDef_18 w n) (ci := fun _ => 0)
    (co := fun x => x (.inr none)) (fun _ => h_lin_indep_hyp_140 _) (fun _ => hconst _) (hconst 0) (h_lin_indep_hyp_140 _)
  have h3 := core_arithmetic_eq_lem_6644 (b := fun x : ι ⊕ Option (Fin w) → F => x (.inr none)) (h_lin_indep_hyp_140 _) (tensor_liouville_eq_lem_614 h Sum.inl)
    (tensor_liouville_eq_lem_614 h' Sum.inl)
  refine TensorLiouvilleNs122.mono (tensor_liouville_prop_of_card_sum_lem (B := Option (Fin w)) (TensorLiouvilleNs122.mul (tensor_liouville_eq_lem_780 h1 h2) h3))
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) fun x => ?_
  have matrix_linear_le_lem_662 : ¬ ((0 : F) = 1) := by decide
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (fun o => o.elim (propIndicator (wt (fun j => x (r j)) < n)) (normDef_18 w (wt fun j => x (r j))))]
  · by_cases hc : wt (fun j => x (r j)) < n <;> simp [propIndicator, hc, abs_le_lem_134 (hW x), abs_le_lem_134 hn, matrix_linear_le_lem_662]
  · intro y _ hy
    simp only [propIndicator]
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨e1, e2⟩
    apply hy
    funext o
    cases o with
    | none =>
      simp only [Option.elim, abs_le_lem_134 hn, e1, matrix_linear_le_lem_662, and_false, or_false] at e2 ⊢
      by_cases hc : wt (fun j => x (r j)) < n
      · simp only [propIndicator, hc, ite_true]; exact e2.2 hc
      · simp only [propIndicator, hc, ite_false]
        exact (core_arithmetic_eq_zero_lem_560 (y none)).resolve_right fun e => hc (e2.1 e)
    | some i => exact congrFun (core_arithmetic_eq_lem_9354 e1) i
  · simp

theorem MatrixLinearNs2798 : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      CoreArithmeticNs1894 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := convex_measure_le_lem_46
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k matrix_eq_zero_lem_168 hk hD => ?_⟩
  have ha : 1 ≤ a := le_trans Fintype.card_pos hD
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.2), mul_comm]
  have matrix_linear_ne_zero_lem_686 : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l => by
    rw [← deriv_coeff_nat_deg_le_lem_6 l]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl := fun l : Fin (j + 1) => hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (by rw [deriv_coeff_nat_deg_le_lem_6]; exact matrix_eq_zero_lem_168)
    (le_trans (matrix_linear_ne_zero_lem_686 l) hk)
  choose idealDef_86 h_step_hyp_39760 h_step_hyp_11908 hcard hinj hpc using hl
  choose cl polynomial_rings_eq_lem_148 using fun l => abs_le_lem_718 (idealDef_86 l) D
  choose sc mvpoly_poly_supp_mem_lem_114 using fun n => core_arithmetic_lt_of_matrix_lem a j n
  have hwt : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S =>
    le_trans (card_filter_le _ _) (by rw [card_univ]; exact matrix_eq_zero_lem_168)
  have h_step_hyp_1838 : ∀ S : J → F, monoAbsDef a (sc (wt S)) ≤ wt S ∧ wt S < monoAbsDef a ((sc (wt S) : ℕ) + 1) :=
    fun S => (mvpoly_poly_supp_mem_lem_114 _ (hwt S) _).2 rfl
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ S : J → F, wt S ≤ a * 2 ^ ((sc (wt S)) : ℕ) := fun S => by
    have := (h_step_hyp_1838 S).2; simp only [monoAbsDef] at this; omega
  refine ⟨Σ l : Fin (j + 1), idealDef_86 l, inferInstance, fun S i => ⟨sc (wt S), h_step_hyp_11908 (sc (wt S)) S i⟩,
    fun q => cl q.1 q.2, ?card, ?h_step_hyp_49794, ?abs_eq_lem_500⟩
  case card =>
    rw [Fintype.card_sigma]
    have hg : ∑ l : Fin (j + 1), 2 ^ (l : ℕ) + 1 = 2 ^ (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l)]
      have := geom_sum_mul_add 1 (j + 1)
      norm_num at this
      exact this
    calc ∑ l, card (idealDef_86 l) ≤ ∑ l : Fin (j + 1), c * (j + 1) * a * 2 ^ (l : ℕ) := by
          gcongr with l
          calc card (idealDef_86 l) ≤ _ := hcard l
            _ ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := by gcongr; omega
            _ = _ := by ring
      _ = c * (j + 1) * a * ∑ l : Fin (j + 1), 2 ^ (l : ℕ) := by rw [Finset.mul_sum]
      _ ≤ c * (j + 1) * a * 2 ^ (j + 1) := by gcongr; omega
      _ = 2 * c * ((j + 1) * (2 ^ j * a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 ^ j * a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case abs_eq_lem_500 =>
    intro S d
    show card D * #{i | S i = 1 ∧ cl (sc (wt S)) (h_step_hyp_11908 (sc (wt S)) S i) = d} ≤ _
    have h1 : #{i | S i = 1 ∧ cl (sc (wt S)) (h_step_hyp_11908 (sc (wt S)) S i) = d} ≤ #{p | cl (sc (wt S)) p = d} := by
      refine Finset.card_le_card_of_injOn (fun i => h_step_hyp_11908 (sc (wt S)) S i) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        exact hi.2
      · intro i hi i' hi' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
        exact hinj _ S (polynomial_rings_le_of_mvpoly_poly_lem_152 S) hi.1 hi'.1 e
    have h3 := core_arithmetic_le_lem_1650 (h_step_hyp_1838 S).1
    calc card D * #{i | S i = 1 ∧ cl (sc (wt S)) (h_step_hyp_11908 (sc (wt S)) S i) = d}
        ≤ card D * #{p | cl (sc (wt S)) p = d} := Nat.mul_le_mul_left _ h1
      _ ≤ card (idealDef_86 (sc (wt S))) + card D := polynomial_rings_eq_lem_148 _ d
      _ ≤ c * (j - (sc (wt S) : ℕ) + 1) * (a * 2 ^ ((sc (wt S)) : ℕ)) + a := add_le_add (hcard _) hD
      _ ≤ c * (j + 1) * (2 * wt S + a) + (j + 1) * (2 * wt S + a) := by
          gcongr
          · omega
          · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      _ = (c + 1) * ((j + 1) * (2 * wt S + a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 * wt S + a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case h_step_hyp_49794 =>
    refine ⟨fun S _ i hi i' hi' e => hinj _ S (polynomial_rings_le_of_mvpoly_poly_lem_152 S) hi hi' (eq_of_heq (Sigma.mk.inj_iff.1 e).2), ?_⟩
    set M := (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) with hM
    have hM1 : card J + k + 3 ≤ 4 * M := by
      have e0 : 1 ≤ 2 ^ j * a := le_trans ha (Nat.le_mul_of_pos_left _ (by positivity))
      have e1 : 2 ^ j * a ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : card Kv + k + j + 1 ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have matrix_linear_eq_lem_9940 : 2 ^ j * a * (card Kv + k + j + 1) ≤ M := by
        rw [hM, show (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) =
          (j + 1) * (2 ^ j * a * (card Kv + k + j + 1)) by ring]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h_lin_indep_hyp_140 : ∀ q : J ⊕ (J ⊕ (Σ l : Fin (j + 1), idealDef_86 l)) × Kv,
        LinearRecurrenceNs152 fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), idealDef_86 l)) × Kv → F => x q := fun q => ⟨q, id, fun _ => rfl⟩
    have IsConvexMeasureExistsPred82 : ∀ l : Fin (j + 1), TensorLiouvilleNs122 (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), idealDef_86 l)) × Kv → F =>
        propIndicator (∀ (p : idealDef_86 l) (IsCoreArithmeticLePred110 : Kv), x (.inr (.inr ⟨l, p⟩, IsCoreArithmeticLePred110)) = 0) := fun l => by
      refine tensor_liouville_eq_lem_548 (card_eq_lem_458 fun p => card_eq_lem_458 fun IsCoreArithmeticLePred110 => tensor_liouville_eq_lem_718 (h_lin_indep_hyp_140 (.inr (.inr ⟨l, p⟩, IsCoreArithmeticLePred110)))
        (h_lin_indep_hyp_140 (.inr (.inr ⟨l, p⟩, IsCoreArithmeticLePred110))) (h_lin_indep_hyp_140 (.inr (.inr ⟨l, p⟩, IsCoreArithmeticLePred110))) (fun b _ _ => b = 0)) ?_
      calc card (idealDef_86 l) * (card Kv * 1) ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by
            refine Nat.mul_le_mul ((hcard l).trans ?_) (by omega)
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (matrix_linear_ne_zero_lem_686 l)
        _ = c * M := by rw [hM]; ring
    have hF : ∀ l : Fin (j + 1), TensorLiouvilleNs122 (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), idealDef_86 l)) × Kv → F =>
        propIndicator (wt (fun i => x (.inl i)) ≤ a * 2 ^ (l : ℕ) ∧ ∀ (p : idealDef_86 l) (IsCoreArithmeticLePred110 : Kv),
          x (.inr (.inr ⟨l, p⟩, IsCoreArithmeticLePred110)) = ∑ i, propIndicator (x (.inl i) = 1 ∧ h_step_hyp_11908 l (fun i => x (.inl i)) i = p) *
            x (.inr (.inl i, IsCoreArithmeticLePred110))) := fun l => by
      refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_614 (hpc l) (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) ?_
      rw [deriv_coeff_nat_deg_le_lem_6 l]
      calc c * (j - (l : ℕ) + 1) * (2 ^ j * a) * (card Kv + k + (j - (l : ℕ)) + 1)
          ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by gcongr <;> omega
        _ = c * M := by rw [hM]; ring
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h5 := Nat.one_le_two_pow (n := k)
    have hw1 : card J < 2 ^ (k + 2) := by omega
    have core_arithmetic_exists_lem_718 : ∀ l : Fin (j + 1), monoAbsDef a ((l : ℕ) + 1) < 2 ^ (k + 2) := fun l => by
      have := matrix_linear_ne_zero_lem_686 l; simp only [monoAbsDef]; omega
    have hw0 : ∀ l : Fin (j + 1), monoAbsDef a l < 2 ^ (k + 2) := fun l =>
      lt_of_le_of_lt (mono_abs_le_lem_6 a (Nat.le_succ _)) (core_arithmetic_exists_lem_718 l)
    have hT := fun l : Fin (j + 1) => tensor_liouville_eq_lem_548 (core_arithmetic_lt_lem_130 (w := k + 2) (n := monoAbsDef a ((l : ℕ) + 1)) Sum.inl
      (core_arithmetic_lt_lem_130 (w := k + 2) (n := monoAbsDef a l) Sum.inl (IsConvexMeasureExistsPred82 l) (hF l) hw1 (hw0 l)) (IsConvexMeasureExistsPred82 l) hw1 (core_arithmetic_exists_lem_718 l))
      (s' := (210 * c + 88000) * M) (by
        have e : (210 * c + 88000) * M = 210 * (c * M) + 88000 * M := by ring
        rw [e]; omega)
    refine TensorLiouvilleNs122.mono (card_prod_eq_lem_10 hT) (le_of_eq (by rw [Fintype.card_fin, hM]; ring)) fun x => ?_
    have hS := h_step_hyp_1838 (fun i => x (.inl i))
    refine (Finset.prod_congr rfl (g := fun l : Fin (j + 1) => (propIndicator (∀ (p : idealDef_86 l) (IsCoreArithmeticLePred110 : Kv),
        x (.inr (.inr ⟨l, p⟩, IsCoreArithmeticLePred110)) = IsSumEqZeroPred6 (fun i => x (.inl i))
          (fun i => (⟨sc (wt fun i => x (.inl i)), h_step_hyp_11908 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
            Σ l : Fin (j + 1), idealDef_86 l)) (fun i => x (.inr (.inl i, IsCoreArithmeticLePred110))) ⟨l, p⟩) : ConvexMeasureNs1494)) fun l _ => ?_).trans ?_
    · by_cases hl : sc (wt fun i => x (.inl i)) = l
      · subst hl
        rw [ite_eq_left hS.2, ite_eq_right (not_lt.2 hS.1)]
        congr 1
        apply propext
        simp only [polynomial_rings_le_of_mvpoly_poly_lem_152 (fun i => x (.inl i)), true_and, IsSumEqZeroPred6, Sigma.mk.inj_iff, heq_eq_eq]
      · have hz : ∀ (p : idealDef_86 l) (IsCoreArithmeticLePred110 : Kv), IsSumEqZeroPred6 (fun i => x (.inl i))
            (fun i => (⟨sc (wt fun i => x (.inl i)), h_step_hyp_11908 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
              Σ l : Fin (j + 1), idealDef_86 l)) (fun i => x (.inr (.inl i, IsCoreArithmeticLePred110))) ⟨l, p⟩ = 0 :=
          fun p IsCoreArithmeticLePred110 => abs_eq_zero_lem_48 fun i _ e => hl (congrArg Sigma.fst e)
        simp only [hz]
        by_cases h1 : wt (fun i => x (.inl i)) < monoAbsDef a ((l : ℕ) + 1)
        · rw [ite_eq_left h1, ite_eq_left (not_le.1 fun h => hl ((mvpoly_poly_supp_mem_lem_114 _ (hwt _) l).1 ⟨h, h1⟩))]
        · rw [ite_eq_right h1]
    · rw [← sum_prod_iff_lem_12]
      congr 1
      apply propext
      simp only [true_and, Sigma.forall]

end CoreArithmeticNs628
end
end PlacedTensorLiouville.PlaquetteModels
