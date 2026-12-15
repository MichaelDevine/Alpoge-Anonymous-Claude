module
public import Proofs.CoreArithmetic.CoreArithmeticNs214Prod68Part2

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
    ∑ θ, f θ = ∑ θ : ArtinGaloisJoinNs l, f fun k => θ (e k) := by
  exact ((Equiv.arrowCongr e (Equiv.refl F)).symm.sum_comp f).symm
lemma core_arithmetic_eq_of_sum_lem_6 (e : Fin (2 ^ l) ≃ BitHypercube l) (f : (Fin 4 → CoreArithmeticNs1946 (4 + 1) (2 ^ l) → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → ArtinGaloisJoinNs l, f fun v q => u v q.1 (e q.2) := by
  exact (Equiv.sum_comp
    { toFun := fun u v q => u v q.1 (e q.2), invFun := fun u v a b => u v (a, e.symm b)
      left_inv := fun u => by ext; simp, right_inv := fun u => by ext; simp } f).symm

variable [Val]

lemma core_arithmetic_iff_lem_1032 (h : CoreArithmeticNs2110 D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (CoreArithmeticNs4006 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) (G : Bool → (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494),
      (∀ c v, CoreArithmeticNs1936 D j s (A c v)) ∧ (∀ b, CoreArithmeticNs1936 D j s fun a : Fin 4 × Fin 4 → ArtinGaloisJoinNs l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, CoreArithmeticNs1322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, sumProdDef (A c) x) fun b => G b x := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ l) ≃ BitHypercube l) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨A, G, hA, hG, hAn, h_step_hyp_55716, hu, hz, ht⟩ := h
  refine ⟨fun c v a => A c v (coreArithmeticDef_1866 e a), fun b x => G b fun z => x z.1 z.2.1 (e z.2.2), fun c v => ⟨?_, fun a => hAn c v _⟩,
    fun b => ⟨tensor_liouville_eq_lem_614 (hG b) fun z => ((z.1, z.2.1), e z.2.2), fun a => ⟨(ht fun z => a (z.1, z.2.1) (e z.2.2)).tensor_liouville_eq_lem (some b), h_step_hyp_55716 b _⟩⟩,
    fun c c' v v' y y' h1 h2 h3 => hu c c' v v' _ _ h1 h2 fun k => congrFun h3 (e k),
    fun c v y hy b q hq => funext fun w => by simpa [coreArithmeticDef_1866] using hz c v _ hy b (q, e.symm w) hq, fun x => ?_⟩
  · exact tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_614 (hA c v) (Sum.elim (fun k => (none, e k)) (Sum.elim (fun q => (some (.inl q.1), e q.2))
      fun q => (some (.inr (q.1, q.2.1)), e q.2.2)))) fun x => congrArg (A c v) (funext fun i => by rcases i with k | q | q <;> rfl)
  · convert ht (fun z => x z.1 z.2.1 (e z.2.2)) using 2
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    rename_i st
    rcases st with _ | b
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [sumProdDef, core_arithmetic_eq_of_sum_lem_44 e]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [core_arithmetic_eq_of_sum_lem_6 e]
      rfl
    · rfl

def matrix_linear_le_lem_378 (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma core_arithmetic_mem_lem_416 (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, matrix_linear_le_lem_378 hi p.2} = card (Fin (combinatoricsGraphDef_248 hi (.inl hi))) := by
  rw [Fintype.card_fin]
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [matrix_linear_le_lem_378, combinatoricsGraphDef_248]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [matrix_linear_le_lem_378, combinatoricsGraphDef_248]

lemma core_arithmetic_exists_lem_372 (h : CoreArithmeticNs2110 D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (CoreArithmeticNs4006 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) (G : Bool → (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494),
      (∀ hi v, CoreArithmeticNs1936 D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, CoreArithmeticNs1936 D j s fun a : Fin 4 × Fin 4 → ArtinGaloisJoinNs l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ matrix_linear_le_lem_378 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, CoreArithmeticNs1322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (sumProdDef (B false) x + sumProdDef (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hu, hz, ht⟩ := core_arithmetic_iff_lem_1032 h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G,
    fun hi v => ?_, hG, fun hi v y hy q hq => ?_, fun x => ?_⟩
  · cases hi
    · exact (hA _ v).mono (by omega)
    · exact (CoreArithmeticNs1936.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · cases hi
    · exact hz _ v y hy true q (by have := q.isLt; simp [matrix_linear_le_lem_378] at hq; simp; omega)
    · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c : Fin 4, A c.castSucc v y ≠ 0 from hy)
      exact hz _ v y hc false q (by have := c.isLt; simp [matrix_linear_le_lem_378] at hq; simp; omega)
  · convert ht x using 2
    rename_i st
    rcases st with _ | b
    · show _ + _ = ∑ c, sumProdDef (A c) x
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      calc _ = ∑ θ : ArtinGaloisJoinNs l, ∑ u : Fin 4 → Fin 5 → ArtinGaloisJoinNs l, ∑ c : Fin 4,
              ∏ v, A c.castSucc v (coreArithmeticDef_584 θ (x v) fun c' => u (tensorLiouvilleDef_30 v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun u _ =>
              sum_prod_eq_lem_172 (fun c v => A c.castSucc v (coreArithmeticDef_584 θ (x v) fun c' => u (tensorLiouvilleDef_30 v c')))
                fun c c' v v' h1 h2 => Fin.castSucc_injective _ (hu _ _ v v' (coreArithmeticDef_584 θ (x v) fun b => u (tensorLiouvilleDef_30 v b)) (coreArithmeticDef_584 θ (x v') fun b => u (tensorLiouvilleDef_30 v' b)) h1 h2 rfl)
        _ = ∑ θ : ArtinGaloisJoinNs l, ∑ c : Fin 4, ∑ u : Fin 4 → Fin 5 → ArtinGaloisJoinNs l,
              ∏ v, A c.castSucc v (coreArithmeticDef_584 θ (x v) fun c' => u (tensorLiouvilleDef_30 v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    · rfl

theorem core_arithmetic_prop_lem_808 (h : CoreArithmeticNs2110 D j p 4 (2 ^ l) s) :
    ∃ A : IsAnalyticCompactExpExistsPred (ArtinGaloisJoinNs l), IsSumProdExistsPred8 D j p A ∧ ∀ row st side, CoreArithmeticNs1936 D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, h0, ht⟩ := core_arithmetic_exists_lem_372 h
  have cut : ∀ hi, CoreArithmeticNs1118 D j (5 * 2 ^ l + 2 * (132 + 40 * s)) hi (Fin (combinatoricsGraphDef_248 hi (.inl hi))) (sumProdDef (B hi)) :=
    fun hi => CoreArithmeticNs1118.core_arithmetic_prop_lem_2 (hB hi) (matrix_linear_le_lem_378 hi) (h0 hi) (core_arithmetic_mem_lem_416 hi)
  let ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494 := fun st => st.elim (fun hi => sumProdDef (B hi)) G
  have hR : ∀ row st, CoreArithmeticNs1118 D j (1000 * (s + 2 ^ l)) row (Fin (combinatoricsGraphDef_248 row st)) (ψ st) := by
    intro row st
    have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rcases st with hi | b
    · by_cases hr : row = hi
      · subst hr
        exact (cut row).mono (by omega)
      · refine (CoreArithmeticNs1118.core_arithmetic_prop_lem_26 (cut hi).core_arithmetic_eq_lem_23790 (by simp [combinatoricsGraphDef_248, hr])).mono ?_
        cases hi <;> simp [combinatoricsGraphDef_248] <;> omega
    · exact (CoreArithmeticNs1118.core_arithmetic_prop_lem_26 (hG b) (by simp [combinatoricsGraphDef_248])).mono (by omega)
  unfold CoreArithmeticNs1118 at hR
  choose A hA h_sum_mem_hyp_72 using hR
  exact ⟨A, ⟨ψ, ht, h_sum_mem_hyp_72⟩, hA⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
