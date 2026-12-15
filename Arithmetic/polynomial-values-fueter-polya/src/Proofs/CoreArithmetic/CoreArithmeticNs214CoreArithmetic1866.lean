module

public import Proofs.CoreArithmetic.CoreArithmeticNs214Prod68

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D j l s : ℕ} {p : TensorLiouvilleNs32}

def coreArithmeticDef_1866 (e : Fin (2 ^ l) ≃ BitHypercube l) (a : CoreArithmeticNs4006 → ArtinGaloisJoinNs l) :
    Fin (2 ^ l) ⊕ CoreArithmeticNs1946 4 (2 ^ l) ⊕ Bool × CoreArithmeticNs1946 (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma core_arithmetic_eq_of_sum_lem_44 (e : Fin (2 ^ l) ≃ BitHypercube l) (f : (Fin (2 ^ l) → F) → ConvexMeasureNs1494) :
    ∑ θ, f θ = ∑ θ : ArtinGaloisJoinNs l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma core_arithmetic_eq_of_sum_lem_6 (e : Fin (2 ^ l) ≃ BitHypercube l) (f : (Fin 4 → CoreArithmeticNs1946 (4 + 1) (2 ^ l) → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → ArtinGaloisJoinNs l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma core_arithmetic_iff_lem_1032 (h : CoreArithmeticNs2110 D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (CoreArithmeticNs4006 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) (G : Bool → (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494),
      (∀ c v, CoreArithmeticNs1936 D j s (A c v)) ∧ (∀ b, CoreArithmeticNs1936 D j s fun a : Fin 4 × Fin 4 → ArtinGaloisJoinNs l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, CoreArithmeticNs1322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, sumProdDef (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, norm_le_lem, h_le_hyp_672, cls, zero, det_eq_lem_342⟩ := h
  let e : Fin (2 ^ l) ≃ BitHypercube l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → Fin 4 × CoreArithmeticNs1946 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (coreArithmeticDef_1866 e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => norm_le_lem ..⟩,
    fun b => ⟨tensor_liouville_eq_lem_614 (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(det_eq_lem_342 _).tensor_liouville_eq_lem (some b), h_le_hyp_672 ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => coreArithmeticDef_1866 e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _)
  · simpa [coreArithmeticDef_1866] using zero c v _ k b (q, e.symm i) hq
  · convert det_eq_lem_342 (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [tensorLiouvilleDef_104, Option.elim_none, sumProdDef, core_arithmetic_eq_of_sum_lem_44 e, core_arithmetic_eq_of_sum_lem_6 e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def matrix_linear_le_lem_378 (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma core_arithmetic_mem_lem_416 (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, matrix_linear_le_lem_378 hi p.2} = card (Fin (combinatoricsGraphDef_248 hi (.inl hi))) := by
  unfold matrix_linear_le_lem_378
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [combinatoricsGraphDef_248]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [combinatoricsGraphDef_248]

lemma core_arithmetic_exists_lem_372 (h : CoreArithmeticNs2110 D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (CoreArithmeticNs4006 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) (G : Bool → (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494),
      (∀ hi v, CoreArithmeticNs1936 D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, CoreArithmeticNs1936 D j s fun a : Fin 4 × Fin 4 → ArtinGaloisJoinNs l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ matrix_linear_le_lem_378 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, CoreArithmeticNs1322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (sumProdDef (B false) x + sumProdDef (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, det_eq_lem_342⟩ := core_arithmetic_iff_lem_1032 h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (CoreArithmeticNs1936.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [matrix_linear_le_lem_378, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : sumProdDef (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4, sumProdDef (A c.castSucc) x := by
      simp only [sumProdDef]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => sum_prod_eq_lem_172 _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert det_eq_lem_342 x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem core_arithmetic_prop_lem_808 (h : CoreArithmeticNs2110 D j p 4 (2 ^ l) s) :
    ∃ A : IsAnalyticCompactExpExistsPred (ArtinGaloisJoinNs l), IsSumProdExistsPred8 D j p A ∧ ∀ row st side, CoreArithmeticNs1936 D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, det_eq_lem_342⟩ := core_arithmetic_exists_lem_372 h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => CoreArithmeticNs1118.core_arithmetic_prop_lem_2 (hB hi) (matrix_linear_le_lem_378 hi) (zero hi) (core_arithmetic_mem_lem_416 hi)
  have polynomial_rings_eq_lem_4394 : ∀ row st, CoreArithmeticNs1118 D j (1000 * (s + 2 ^ l)) row (Fin (combinatoricsGraphDef_248 row st))
      (Sum.elim (fun hi => sumProdDef (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : combinatoricsGraphDef_248 hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (CoreArithmeticNs1118.core_arithmetic_prop_lem_26 (good hi).core_arithmetic_eq_lem_23790 (by simp [combinatoricsGraphDef_248, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (CoreArithmeticNs1118.core_arithmetic_prop_lem_26 (hG b) (by simp [combinatoricsGraphDef_248])).mono (by omega)
  choose A h1 h2 using polynomial_rings_eq_lem_4394
  exact ⟨A, ⟨Sum.elim (fun hi => sumProdDef (B hi)) G, det_eq_lem_342, h2⟩, h1⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
