module
public import Proofs.TensorLiouville.PlaquetteModelsPolynomialRingsNs1332Part2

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

namespace TensorLiouvilleNs94

def IsMatrixDetNeZeroPred8 : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def IsCoreArithmeticEqPred2272 : Fin 4 → Bool := ![false, false, true, true]
lemma core_arithmetic_eq_lem_8198 : ∀ s, tensorLiouvilleDef_30 (IsMatrixDetNeZeroPred8 s) (IsCoreArithmeticEqPred2272 s) = s := by
  decide
lemma core_arithmetic_eq_lem_25442 : ∀ v b, IsCoreArithmeticEqPred2272 (tensorLiouvilleDef_30 v b) = b := by
  decide

section h_step_hyp_40096
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def IsArtinGaloisExistsPred326 (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = convexMeasureDef_48 (m none · = 1) d k) ∧ ∀ b j, u b j = convexMeasureDef_48 (m (some b) · = 1) d (ε b j)

lemma core_arithmetic_eq_of_sum_lem_76 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (propIndicator (∀ v, IsArtinGaloisExistsPred326 ε m (d v) L fun b => u (tensorLiouvilleDef_30 v b)) : ConvexMeasureNs1494) =
      propIndicator (IsTensorLiouvilleEqPred m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_eq_lem_2162 (Q := fun p : (Fin N' → F) × (Fin 4 → O → F) =>
    ∀ v, IsArtinGaloisExistsPred326 ε m (d v) p.1 fun b => p.2 (tensorLiouvilleDef_30 v b)) ?_ ?_
  · rintro ⟨L, u⟩ hS (_ | b) e he v v' core_arithmetic_eq_lem_15176
    · exact (tensor_liouville_iff_lem_40 (Equiv.refl _) h0 _ _).1 (fun k => ((hS v).1 k).symm.trans ((hS v').1 k)) e he
    · change tensorLiouvilleDef_30 v b = tensorLiouvilleDef_30 v' b at core_arithmetic_eq_lem_15176
      refine (tensor_liouville_iff_lem_40 (ε b) (h1 b) _ _).1 (fun j => ?_) e he
      have h := (hS v).2 b j
      have h' := (hS v').2 b j
      simp only [core_arithmetic_eq_lem_15176] at h
      exact h.symm.trans h'
  · intro hC
    refine ⟨(fun k => convexMeasureDef_48 (m none · = 1) (d 0) k,
      fun s j => convexMeasureDef_48 (m (some (IsCoreArithmeticEqPred2272 s)) · = 1) (d (IsMatrixDetNeZeroPred8 s)) (ε (IsCoreArithmeticEqPred2272 s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩, ?_⟩
    · exact (tensor_liouville_iff_lem_40 (Equiv.refl _) h0 _ _).2 (fun e he => hC none e he 0 v trivial) k
    · have hs := core_arithmetic_eq_lem_8198 (tensorLiouvilleDef_30 v b)
      simp only [core_arithmetic_eq_lem_25442] at hs ⊢
      exact (tensor_liouville_iff_lem_40 (ε b) (h1 b) _ _).2 (fun e he => hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext fun k => (hQ 0).1 k) (funext fun s => funext fun j => ?_)
      have := (hQ (IsMatrixDetNeZeroPred8 s)).2 (IsCoreArithmeticEqPred2272 s) j
      simpa only [core_arithmetic_eq_lem_8198] using this

lemma prod_prop_of_sum_lem_18 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → ConvexMeasureNs1494) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, propIndicator (IsArtinGaloisExistsPred326 ε m d L fun b => u (tensorLiouvilleDef_30 v b)) * T v d =
      ∑ d : Fin 4 → J → F, propIndicator (IsTensorLiouvilleEqPred m d) * ∏ v, T v (d v) := by
  have e : ∀ (L : Fin N' → F) (u : Fin 4 → O → F),
      ∏ v, ∑ d, (propIndicator (IsArtinGaloisExistsPred326 ε m d L fun b => u (tensorLiouvilleDef_30 v b)) : ConvexMeasureNs1494) * T v d =
        ∑ d : Fin 4 → J → F, propIndicator (∀ v, IsArtinGaloisExistsPred326 ε m (d v) L fun b => u (tensorLiouvilleDef_30 v b)) * ∏ v, T v (d v) := by
    intro L u
    rw [← sum_prod_eq_lem_138]
    simp only [Finset.prod_mul_distrib, prod_eq_lem_438]
  simp only [e]
  conv_lhs => enter [2, L]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← core_arithmetic_eq_of_sum_lem_76 ε h0 h1 d, Finset.sum_mul]
  exact Finset.sum_congr rfl fun L _ => (Finset.sum_mul ..).symm
end h_step_hyp_40096

def norm_iff_lem (x w : ℕ) (b : Bool) : CoreArithmeticNs1946 x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma core_arithmetic_eq_lem_2482 {x w : ℕ} (j : CoreArithmeticNs1946 x w) : (norm_iff_lem x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma core_arithmetic_eq_lem_9306 {x w : ℕ} (j : CoreArithmeticNs1946 x w) : (norm_iff_lem x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def ArtinGaloisNs950 (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma ArtinGaloisNs950.matrix_linear_eq_of_mvpoly_poly_lem_8 {w c c' P : ℕ} (h : ArtinGaloisNs950 w c P) (h' : ArtinGaloisNs950 w c' P) : c = c' := by
  have key : ∀ {a b}, ArtinGaloisNs950 w a P → ArtinGaloisNs950 w b P → a ≤ b := fun ha hb => by
    have := ha.2; have := hb.1
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by rw [Nat.succ_mul]; omega))
  exact le_antisymm (key h h') (key h' h)
lemma core_arithmetic_eq_of_sum_lem_24 {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (propIndicator (ArtinGaloisNs950 w c P) : ConvexMeasureNs1494) = 1 := by
  rw [sum_eq_lem_2162 (p := True) (fun _ _ => trivial), core_arithmetic_eq_zero_lem_910]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : ArtinGaloisNs950 w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by rw [add_mul, one_mul]; omega)⟩, hc,
    fun c h => Fin.ext (h.matrix_linear_eq_of_mvpoly_poly_lem_8 hc)⟩

namespace WittSubspaceNs1120
variable {E combinatoricsGraphDef_198 Y IsCoreArithmeticEqPred2670 MatrixLinearNs1998 : Type} [Fintype E] [Fintype IsCoreArithmeticEqPred2670] [Fintype combinatoricsGraphDef_198] [Fintype MatrixLinearNs1998] (S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y)
  {x w N : ℕ} (i : ℕ) (Q : combinatoricsGraphDef_198 → ℕ → Prop) (q : IsCoreArithmeticEqPred2670 × MatrixLinearNs1998 ⊕ Fin N ↪ Fin w)

def coreArithmeticDef_2316 (c : ℕ) (v : Fin 4) (cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F) (L : Fin N → F) (y : IsCoreArithmeticEqPred2670 → Y → F) (u : Bool → CoreArithmeticNs1946 (x + 1) w → F) :
    ConvexMeasureNs1494 := propIndicator (S.PolynomialRingsNs410 Q cd ∧ ArtinGaloisNs950 w c (wt (S.tensorLiouvilleDef_48 cd (some false)))) *
  ∑ d : IsCoreArithmeticEqPred2670 × E → F, propIndicator (IsArtinGaloisExistsPred326 (norm_iff_lem (x + 1) w) (S.tensorLiouvilleDef_48 cd) d L u) * S.ArtinGaloisStruct2 i v cd y d

def ring (e : IsCoreArithmeticEqPred2670 × Y → CoreArithmeticNs1946 x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F) : ConvexMeasureNs1494 :=
  propIndicator (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.coreArithmeticDef_2316 i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : IsCoreArithmeticEqPred2670 × Y → CoreArithmeticNs1946 x w}
lemma core_arithmetic_eq_lem_22802 {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have hk : ∀ {c : Fin (x + 1)} {v : Fin 4} {y : Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F},
      S.ring i Q q e c v y ≠ 0 → ArtinGaloisNs950 w c (wt (S.tensorLiouvilleDef_48 (fun b k => y (.inl (q (.inl (b, k))))) (some false))) :=
    fun h => (prod_eq_lem_388 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have hc := hk h'
  simp only [← hy] at hc
  exact Fin.ext ((hk h).matrix_linear_eq_of_mvpoly_poly_lem_8 hc)

lemma core_arithmetic_eq_zero_lem_744 (hm : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, wt (S.tensorLiouvilleDef_48 cd (some false)) + wt (S.tensorLiouvilleDef_48 cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP⟩ := prod_eq_lem_388 (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prod_eq_lem_388 (left_ne_zero_of_mul hd)).2 b j).trans (tensor_liouville_iff_lem_42 ?_ _)
  have hx := hm (fun b k => y (.inl (q (.inl (b, k)))))
  have hc := c.2
  obtain ⟨hP1, hP2⟩ := hP
  cases b
  · rw [core_arithmetic_eq_lem_2482]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w (by simpa using hj)
    omega
  · rw [core_arithmetic_eq_lem_9306]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]; ring
    omega

lemma prod_eq_of_sum_lem_60 (hw : 0 < w)
    (hm : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, wt (S.tensorLiouvilleDef_48 cd (some false)) + wt (S.tensorLiouvilleDef_48 cd (some true)) ≤ x * w)
    (hN : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, S.PolynomialRingsNs410 Q cd → wt (S.tensorLiouvilleDef_48 cd none) ≤ N) (X : Fin 4 × CoreArithmeticNs1946 x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (tensorLiouvilleDef_30 v p.1) p.2)) =
    S.abs_sum_exists_of_deg_lem i Q fun b v r => X (v, e (b, r)) := by
  have hp : ∀ (c : Fin (x + 1)) (θ : Fin w → F) (u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F),
      ∏ v, S.ring i Q q e c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (tensorLiouvilleDef_30 v p.1) p.2)) =
        propIndicator (∀ k, (¬ ∃ a, q a = k) → θ k = 0) *
          (propIndicator (S.PolynomialRingsNs410 Q (fun b k => θ (q (.inl (b, k)))) ∧
              ArtinGaloisNs950 w c (wt (S.tensorLiouvilleDef_48 (fun b k => θ (q (.inl (b, k)))) (some false)))) *
            ∏ v, ∑ d, propIndicator (IsArtinGaloisExistsPred326 (norm_iff_lem (x + 1) w)
              (S.tensorLiouvilleDef_48 fun b k => θ (q (.inl (b, k)))) d (fun k => θ (q (.inr k))) fun b => u (tensorLiouvilleDef_30 v b)) *
                S.ArtinGaloisStruct2 i v (fun b k => θ (q (.inl (b, k)))) (fun b r => X (v, e (b, r))) d) := by
    intro c θ u
    simp only [WittSubspaceNs1120.ring, WittSubspaceNs1120.coreArithmeticDef_2316, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, prod_eq_lem_438, forall_const]
  have key : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      propIndicator (S.PolynomialRingsNs410 Q cd ∧ ArtinGaloisNs950 w c (wt (S.tensorLiouvilleDef_48 cd (some false)))) *
        ∑ u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F, ∏ v, ∑ d, propIndicator (IsArtinGaloisExistsPred326 (norm_iff_lem (x + 1) w) (S.tensorLiouvilleDef_48 cd) d L
          fun b => u (tensorLiouvilleDef_30 v b)) * S.ArtinGaloisStruct2 i v cd (fun b r => X (v, e (b, r))) d =
      propIndicator (S.PolynomialRingsNs410 Q cd) * ∏ b, S.term i (cd b) fun v r => X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.PolynomialRingsNs410 Q cd
    · have hx : x * w ≤ (x + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ x)
      have h1 : ∀ b, wt (S.tensorLiouvilleDef_48 cd (some b)) ≤ (x + 1) * w := by
        have := hm cd
        rintro (_ | _) <;> omega
      rw [core_arithmetic_eq_zero_lem_194 hA, one_mul, prod_prop_of_sum_lem_6, ← prod_prop_of_sum_lem_18 (norm_iff_lem (x + 1) w) (hN cd hA) h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [hA, true_and, ← Finset.sum_mul]
      rw [core_arithmetic_eq_of_sum_lem_24 hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    · simp only [hA, false_and, core_arithmetic_iff_lem_920, zero_mul, Finset.sum_const_zero]
  rw [WittSubspaceNs1120.abs_sum_exists_of_deg_lem, ← (Equiv.curry IsCoreArithmeticEqPred2670 MatrixLinearNs1998 F).sum_comp]
  simp only [hp, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun (c : Fin (x + 1)) _ => sum_exists_of_inj_lem_2 (K := ConvexMeasureNs1494) (0 : F) q q.injective fun a =>
    propIndicator (S.PolynomialRingsNs410 Q (fun b k => a (.inl (b, k))) ∧ ArtinGaloisNs950 w c (wt (S.tensorLiouvilleDef_48 (fun b k => a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F, ∏ v, ∑ d, propIndicator (IsArtinGaloisExistsPred326 (norm_iff_lem (x + 1) w) (S.tensorLiouvilleDef_48 fun b k => a (.inl (b, k))) d
        (fun k => a (.inr k)) fun b => u (tensorLiouvilleDef_30 v b)) *
          S.ArtinGaloisStruct2 i v (fun b k => a (.inl (b, k))) (fun b r => X (v, e (b, r))) d).trans ?_
  rw [Finset.sum_comm, sum_eq_lem_2580]
  exact Finset.sum_congr rfl fun cd _ => key (Function.curry cd)

lemma core_arithmetic_prop_lem_3916 [V : Val] (hS : S.SchemesCurvesNs180 V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card IsCoreArithmeticEqPred2670 + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (IsCoreArithmeticEqPred2670 × E) + (x + 1) * w ≤ Z) (h4 : card (IsCoreArithmeticEqPred2670 × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    TensorLiouvilleNs122 (10 ^ 6 * (card combinatoricsGraphDef_198 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), LinearRecurrenceNs152 fun z : κ → F => z k := fun k => ⟨k, id, fun _ => rfl⟩
  have p1 := card_eq_lem_458 (J := Fin w) (s := 1)
    (p := fun k (y : Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F) => (¬ ∃ a, q a = k) → y (.inl k) = 0)
    fun k => have l := lit (Sum.inl k : Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w)
      tensor_liouville_eq_lem_718 l l l fun a _ _ => (¬ ∃ a', q a' = k) → a = 0
  have p2 := tensor_liouville_eq_lem_780
    (tensor_liouville_eq_lem_212 hS (cd := fun (y : Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _) Q)
    (tensor_liouville_eq_lem_682 (hS.mask (some false))
      (cd := fun (y : Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _)
      (tensor_liouville_eq_lem_28 (a := fun (z : (Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w) ⊕ IsCoreArithmeticEqPred2670 × E → F) p => z (.inr p))
        (fun p => lit _) (ArtinGaloisNs950 w c)))
  have core_arithmetic_ne_zero_lem_70 := tensor_liouville_eq_lem_682 (hS.mask none)
    (cd := fun (z : (Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w) ⊕ IsCoreArithmeticEqPred2670 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (tensor_liouville_eq_lem_934 (Equiv.refl (Fin N)) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' k => z' (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have matrix_linear_le_lem_512 := card_eq_lem_458 (J := Bool) fun b => tensor_liouville_eq_lem_682 (hS.mask (some b))
    (cd := fun (z : (Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w) ⊕ IsCoreArithmeticEqPred2670 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (tensor_liouville_eq_lem_934 (norm_iff_lem (x + 1) w b) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' j => z' (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have core_arithmetic_iff_lem_736 := tensor_liouville_eq_lem_904 hS
    (cd := fun (z : (Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w) ⊕ IsCoreArithmeticEqPred2670 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _) v (y := fun z b r => z (.inl (.inr (.inl (e (b, r)))))) (fun b k => lit _)
    (d := fun z p => z (.inr p)) fun _ => lit _
  refine TensorLiouvilleNs122.mono (p1.mul (p2.mul (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_780 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512).mul core_arithmetic_iff_lem_736)))) ?_ fun _ => rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736
  generalize (σ + 2) ^ 3 = T at *
  have a1 := Nat.mul_le_mul_right T h4
  have a2 := Nat.mul_le_mul_right T h3
  have a3 : Z ≤ Z * T := Nat.le_mul_of_pos_right _ hT
  have polynomial_rings_le_lem_1128 := Nat.mul_le_mul_left (card combinatoricsGraphDef_198 + 1) (h1.trans a3)
  have polynomial_rings_le_lem_1056 : 1 ≤ (x + 1) * w := Nat.mul_pos (Nat.succ_pos x) hw
  have polynomial_rings_exists_lem_148 := Nat.zero_le (card combinatoricsGraphDef_198 * Z * T)
  linarith
end WittSubspaceNs1120
end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
