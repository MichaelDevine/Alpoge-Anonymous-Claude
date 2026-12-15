module

public import Proofs.TensorLiouville.PlaquetteModelsPolynomialRingsNs1332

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
lemma core_arithmetic_eq_lem_8198 : ∀ s, tensorLiouvilleDef_30 (IsMatrixDetNeZeroPred8 s) (IsCoreArithmeticEqPred2272 s) = s := by decide
lemma core_arithmetic_eq_lem_25442 : ∀ v b, IsCoreArithmeticEqPred2272 (tensorLiouvilleDef_30 v b) = b := by decide

section h_step_hyp_40096
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def IsArtinGaloisExistsPred326 (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = convexMeasureDef_48 (m none · = 1) d k) ∧ ∀ b j, u b j = convexMeasureDef_48 (m (some b) · = 1) d (ε b j)

lemma core_arithmetic_eq_of_sum_lem_76 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (propIndicator (∀ v, IsArtinGaloisExistsPred326 ε m (d v) L fun b => u (tensorLiouvilleDef_30 v b)) : ConvexMeasureNs1494) =
      propIndicator (IsTensorLiouvilleEqPred m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_eq_lem_2162 (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => convexMeasureDef_48 (m none · = 1) (d 0) k,
    fun s j => convexMeasureDef_48 (m (some (IsCoreArithmeticEqPred2272 s)) · = 1) (d (IsMatrixDetNeZeroPred8 s)) (ε (IsCoreArithmeticEqPred2272 s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (tensor_liouville_iff_lem_40 (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (tensor_liouville_iff_lem_40 (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : tensorLiouvilleDef_30 v b = tensorLiouvilleDef_30 v' b)).trans ((h v').2 b k)
  · exact (tensor_liouville_iff_lem_40 (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [core_arithmetic_eq_lem_25442]
    refine (tensor_liouville_iff_lem_40 (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := core_arithmetic_eq_lem_8198 (tensorLiouvilleDef_30 v b)
    rwa [core_arithmetic_eq_lem_25442] at this
  · have := (ha (IsMatrixDetNeZeroPred8 s)).2 (IsCoreArithmeticEqPred2272 s) j
    simpa only [core_arithmetic_eq_lem_8198] using this

lemma prod_prop_of_sum_lem_18 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → ConvexMeasureNs1494) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, propIndicator (IsArtinGaloisExistsPred326 ε m d L fun b => u (tensorLiouvilleDef_30 v b)) * T v d =
      ∑ d : Fin 4 → J → F, propIndicator (IsTensorLiouvilleEqPred m d) * ∏ v, T v (d v) := by
  simp only [← sum_prod_eq_lem_138, prod_mul_distrib, prod_eq_lem_438, ← core_arithmetic_eq_of_sum_lem_76 ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end h_step_hyp_40096

def norm_iff_lem (x w : ℕ) (b : Bool) : CoreArithmeticNs1946 x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma core_arithmetic_eq_lem_2482 {x w : ℕ} (j : CoreArithmeticNs1946 x w) : (norm_iff_lem x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma core_arithmetic_eq_lem_9306 {x w : ℕ} (j : CoreArithmeticNs1946 x w) : (norm_iff_lem x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def ArtinGaloisNs950 (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma ArtinGaloisNs950.matrix_linear_eq_of_mvpoly_poly_lem_8 {w c c' P : ℕ} (h : ArtinGaloisNs950 w c P) (h' : ArtinGaloisNs950 w c' P) : c = c' := by
  have k : ∀ {a b}, ArtinGaloisNs950 w a P → ArtinGaloisNs950 w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma core_arithmetic_eq_of_sum_lem_24 {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (propIndicator (ArtinGaloisNs950 w c P) : ConvexMeasureNs1494) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sum_eq_lem_2162 (p := True) (fun _ _ => trivial) fun _ => ?_).trans core_arithmetic_eq_zero_lem_910
  have hc : ArtinGaloisNs950 w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.matrix_linear_eq_of_mvpoly_poly_lem_8 hc)⟩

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
  have k := (prod_eq_lem_388 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (prod_eq_lem_388 (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.matrix_linear_eq_of_mvpoly_poly_lem_8 k')

lemma core_arithmetic_eq_zero_lem_744 (hm : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, wt (S.tensorLiouvilleDef_48 cd (some false)) + wt (S.tensorLiouvilleDef_48 cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (prod_eq_lem_388 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prod_eq_lem_388 (left_ne_zero_of_mul hd)).2 b j).trans (tensor_liouville_iff_lem_42 ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [core_arithmetic_eq_lem_2482, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [core_arithmetic_eq_lem_9306]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma prod_eq_of_sum_lem_60 (hw : 0 < w)
    (hm : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, wt (S.tensorLiouvilleDef_48 cd (some false)) + wt (S.tensorLiouvilleDef_48 cd (some true)) ≤ x * w)
    (hN : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, S.PolynomialRingsNs410 Q cd → wt (S.tensorLiouvilleDef_48 cd none) ≤ N) (X : Fin 4 × CoreArithmeticNs1946 x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (tensorLiouvilleDef_30 v p.1) p.2)) =
    S.abs_sum_exists_of_deg_lem i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (propIndicator p : ConvexMeasureNs1494) = propIndicator p := fun p => by rw [prod_eq_lem_438]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => sum_exists_of_inj_lem_2 0 q q.injective fun a => ∑ u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F, ∏ v,
    S.coreArithmeticDef_2316 i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (tensorLiouvilleDef_30 v b) j, sum_comm, sum_eq_lem_2580, abs_sum_exists_of_deg_lem, ← sum_eq_lem_208]
  refine sum_congr rfl fun cd _ => ?_
  simp only [coreArithmeticDef_2316, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← tensor_liouville_eq_zero_lem_10]
  by_cases hA : S.PolynomialRingsNs410 Q fun b k => cd (b, k)
  swap
  · simp only [core_arithmetic_eq_zero_lem_742 hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [core_arithmetic_eq_of_sum_lem_24 hw (by omega), mul_one, prod_prop_of_sum_lem_6, prod_prop_of_sum_lem_18 _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma core_arithmetic_prop_lem_3916 [V : Val] (hS : S.SchemesCurvesNs180 V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card IsCoreArithmeticEqPred2670 + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (IsCoreArithmeticEqPred2670 × E) + (x + 1) * w ≤ Z) (h4 : card (IsCoreArithmeticEqPred2670 × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    TensorLiouvilleNs122 (10 ^ 6 * (card combinatoricsGraphDef_198 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w
  let cd : (ι → F) → IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, LinearRecurrenceNs152 (cd · b k) := fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have h_step_hyp_27024 : ∀ b k, LinearRecurrenceNs152 fun y : ι ⊕ IsCoreArithmeticEqPred2670 × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).core_arithmetic_eq_lem_22754 Sum.inl
  have p1 := card_eq_lem_458 fun k : Fin w => tensor_liouville_eq_lem_718 (ι := ι) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl k)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl k)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_212 hS lc Q) (tensor_liouville_eq_lem_682 (hS.mask (some false)) lc
    (tensor_liouville_eq_lem_28 (a := fun y p => y (.inr p)) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (ArtinGaloisNs950 w c)))
  have core_arithmetic_ne_zero_lem_70 := tensor_liouville_eq_lem_682 (hS.mask none) h_step_hyp_27024 (tensor_liouville_eq_lem_934 (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have matrix_linear_le_lem_512 := card_eq_lem_458 fun b : Bool => tensor_liouville_eq_lem_682 (hS.mask (some b)) h_step_hyp_27024 (tensor_liouville_eq_lem_934 (norm_iff_lem (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have core_arithmetic_iff_lem_736 := tensor_liouville_eq_lem_904 hS h_step_hyp_27024 v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_548 (p1.mul (p2.mul (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_780 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512).mul core_arithmetic_iff_lem_736)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have polynomial_rings_le_lem_1128 : (card combinatoricsGraphDef_198 + 1) * (card IsCoreArithmeticEqPred2670 + 1) ≤ (card combinatoricsGraphDef_198 + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 polynomial_rings_le_lem_1128 ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card combinatoricsGraphDef_198) 1 U] at *
  omega
end WittSubspaceNs1120
end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
