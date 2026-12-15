module

public import Proofs.CombinatoricsGraph.TensorLiouvilleNs30SumProdMemPart2
public import Proofs.TensorLiouville.TensorLiouvilleNs30CoreArithmeticNs3876Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 N X : Type} [Fintype H] [Fintype G] [Fintype IsCoreArithmeticEqPred2670] [Fintype MatrixLinearNs1586]
  [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : CombinatoricsGraphNs932 H G MatrixLinearNs1586 ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.ConvexMeasureSitesNs2 D j (j + 1)) (hd : TensorLiouvilleNs122 1 T.MatrixLinearNs2504) (core_arithmetic_eq_lem_15176 : ∀ v, TensorLiouvilleNs122 1 (T.zmodDef_386 v))
    (hF : ArtinGaloisNs1154 H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : IsCoreArithmeticEqPred2670 × N ≃ BitHypercube l) (v₀ : H)
    (i₀ : G)
    (e : CoreArithmeticNs1872 κ H IsCoreArithmeticEqPred2670 MatrixLinearNs1586 ((Bool × Fin β) × N) (BitHypercube l)) {fl : G → Equiv.Perm H} (hc : ComplexAnalyticNs122 fl)
    (hβ : 0 < β)
    {B : WittSubspaceNs122 X J z} {I : X → Prop} (hB : B.Spec lo hi acc I)
    {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : IsCoreArithmeticEqPred2670 → _), T.core_arithmetic_eq_lem_23790 fl κ s x = B.abs_sum_exists_of_deg_lem lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : TensorLiouvilleNs32}
    (h1 : p.e + 2 * card IsCoreArithmeticEqPred2670 ≤ acc * κ) (h2 : lo * card IsCoreArithmeticEqPred2670 ≤ p.b) (h3 : p.ζ + lo * card IsCoreArithmeticEqPred2670 ≤ hi * κ)
    (h4 : 804 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ ≤ p.m) :
    ∃ A : CoreArithmeticNs214.IsLogSumNeZeroPred6 (ArtinGaloisJoinNs l) H G β ld, CoreArithmeticNs214.IsCombinatoricsGraphPropPred24 D j p fl π A ∧
      ∀ s v, ArtinGaloisNs444 ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l +
        400404 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) (A s v) := by
  obtain ⟨A, hA, hP⟩ := sum_prod_eq_lem_106 ε v₀ i₀ e hd core_arithmetic_eq_lem_15176 hF hc hβ
  refine ⟨A, ?_, hP⟩
  intro x
  have hN : ∀ s, norm_integral_eq_of_measurable_lem D (B.abs_sum_exists_of_deg_lem lo hi j κ I (fun b => toX (IsSumProdMemPred2 ε x b)) s) ≤ 2 ^ p.m := fun s => by
    rw [← hT]
    exact ((combinatorics_graph_eq_lem_3938 hd core_arithmetic_eq_lem_15176 hF fl s (ι := Unit ⊕ IsCoreArithmeticEqPred2670 × (H × (Bool × Fin β) × N))
      (X := fun a b k => a (.inr (b, k))) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _).abs_le_lem_2132 hV
      (Sum.elim (fun _ => 0) fun q => IsSumProdMemPred2 ε x q.1 q.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  convert tensor_liouville_prop_lem_98 hB h1 h2 h3 _ hN using 1
  · simp only [hI, IsSumProdMemPred2]
    exact ⟨fun h b v t i => by rw [h], fun h v t => funext fun w => by
      obtain ⟨⟨b, i⟩, rfl⟩ := ε.surjective w; exact h b v t i⟩
  · funext s
    exact (hA x s).trans (hT s _)
end

lemma tensor_liouville_eq_of_submodule_lem {k d : ℕ} {g : Fin d → BitHypercube k} (h : Submodule.span MatrixLinearNs1124 (Set.range g) = ⊤) :
    ComplexAnalyticNs122 fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' core_arithmetic_eq_lem_15176
  have key : ∀ a ∈ Submodule.span MatrixLinearNs1124 (Set.range g), ∀ w, Q (w + a) ↔ Q w := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (hQ · i)
    | zero => simp
    | add x y _ _ hx hy => intro w; rw [← add_assoc, hy, hx]
    | smul c x _ hx =>
      intro w
      rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl <;> simp [hx]
  simpa using (key (v' - v) (by simp [h]) v).2 core_arithmetic_eq_lem_15176

@[reducible] def matrix_linear_eq_lem_138 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma tensor_liouville_eq_lem_162 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (matrix_linear_eq_lem_138 j φ).ConvexMeasureNs74 j φ :=
  ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩

def tensorLiouvilleDef_150 (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def IsTensorLiouvilleLePred (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (tensorLiouvilleDef_150 h d β ld + 2))

lemma tensor_liouville_le_lem_148 {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    tensor_liouville_prop_lem_2 m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * matrixLinearDef_900 (2 ^ l)) := by
  rw [tensor_liouville_prop_lem_2, matrixLinearDef_900, Nat.log_pow (by norm_num), ← h]
  calc _ ≤ m * ((c + 2) * n * (l + 1)) * (4 * (l + 1) ^ 2) := by
        gcongr <;> nlinarith [Nat.mul_le_mul (le_refl (c * n)) (Nat.le_add_left 1 l),
          Nat.mul_le_mul (show 1 ≤ n by omega) (le_refl (l + 1))]
    _ = _ := by ring

lemma abelian_heights_le_lem_48 {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have hq : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (by nlinarith)
  have hm := Nat.lt_mul_div_succ m hc
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c hq]

lemma tensor_liouville_le_lem_172 {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
  have hq := Nat.div_mul_le_self (C * (m * n)) K
  nlinarith [Nat.mul_le_mul_left (C * n) h1, Nat.mul_le_mul_right K h1,
    Nat.mul_le_mul_right (κ * K) h2, Nat.mul_le_mul_right (n * κ * K) hC]
lemma combinatorics_graph_le_lem_12 {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
  have hq := Nat.div_mul_le_self (C' * (m * n)) K
  nlinarith [Nat.mul_le_mul_left (C' * n) h1, Nat.mul_le_mul_right (n * m) hC]

lemma tensor_liouville_le_lem_84 {m n c : ℕ} (hn : 20 ≤ n) :
    m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have hq := Nat.div_mul_le_self m (4 * c)
  have h5 : 2 * (5 + n / 4) ≤ n := by omega
  nlinarith [Nat.mul_le_mul_left m h5, Nat.mul_le_mul_right n hq]

lemma tensor_liouville_exists_lem_112 (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n →
    (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, hb₀⟩ := @core_arithmetic_exists_lem_672 Val.witt_subspace_exists_lem_2 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => ?_⟩
  have h1 : (4 * b₀ + 4 * b + 4) * S ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hn
  have a1 := Nat.mul_le_mul_left (4 * b₀ + 4) hS
  have a2 := Nat.mul_le_mul_left (4 * b) hS
  have h2 : 4 * b₀ + 4 ≤ n := by nlinarith
  have h3 : n ≤ 5 * (n / 4) + 2 := by omega
  have h5 : S + 4 * b ≤ n := by nlinarith
  calc _ = (S + 4 * b) * n + 4 := by ring
    _ ≤ n * n + n * n := by nlinarith [Nat.mul_le_mul_right n h5]
    _ ≤ (5 * (n / 4) + 2) ^ 3 := by
      nlinarith [Nat.mul_le_mul h3 h3,
        Nat.mul_le_mul_right ((5 * (n / 4) + 2) * (5 * (n / 4) + 2))
          (by omega : 2 ≤ 5 * (n / 4) + 2)]
    _ ≤ 2 ^ (n / 4) := hb₀ _ (by omega)

lemma tensor_liouville_prop_lem_72 {Q H G MatrixLinearNs1586 L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype MatrixLinearNs1586] [Fintype L]
    [Fintype Y] [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H}
    {B : Q → WittSubspaceNs122 X J z} {I : Q → X → Prop} (hB : ∀ q, (B q).Spec lo hi acc (I q))
    {toX : (H × L → F) → X} (hW : ∀ q j, CoreArithmeticNs3876 Y fl toX ((B q).t j))
    (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card MatrixLinearNs1586) + (card H + 1) * card L +
      2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.ConvexMeasureNs74 j φ → ∀ q,
      ∃ T : CombinatoricsGraphNs932 H G MatrixLinearNs1586 L Y, TensorLiouvilleNs122 1 T.MatrixLinearNs2504 ∧ (∀ v, TensorLiouvilleNs122 1 (T.zmodDef_386 v)) ∧
        ∀ (IsCoreArithmeticEqPred2670 : Type) [Fintype IsCoreArithmeticEqPred2670] (κ : ℕ) s (x : IsCoreArithmeticEqPred2670 → _),
        T.core_arithmetic_eq_lem_23790 fl κ s x = (B q).abs_sum_exists_of_deg_lem lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, hφ, hT⟩ := TensorLiouvilleStruct40 (T := Q × Option H)
    (A := ((CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ H × L) ⊕ ((CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ L ⊕ (Bool × G) × Y))
    (fun t w => t.2.elim (TensorLiouvilleStruct lo hi (B t.1) (I t.1) toX nm fun k => w (.inl k))
      fun v => AbsStruct92 (B t.1) nm v₀ (A t.1) v fun k => w (.inr k)) (by
      simp
      nlinarith [ha])
  refine ⟨φ, fun v => ?_, fun V j hV q =>
    ⟨tensorLiouvilleDef_152 lo hi (B q) (I q) toX nm v₀ (A q) j, ?_, fun v => ?_,
    fun IsCoreArithmeticEqPred2670 _ κ s x => tensor_liouville_eq_lem_954 lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, o⟩, u, hu⟩ := hφ v
    rw [hu]
    rcases o with _ | w
    · exact abs_le_lem_1688 lo hi (B q) (I q) toX nm h1 h2 fun k => u (Sum.inl k)
    refine abs_le_lem_108 (B q) nm v₀ (A q) (fun j => ?_) w fun k => u (Sum.inr k)
    have := (hB q).1 j
    exact abs_le.2 ⟨by omega, by omega⟩
  · exact tensor_liouville_eq_lem_960 ((hT V j hV (q, none)).comp (g := fun u => Sum.elim u 0)
      fun k => by rcases k with k | k; exacts [LinearRecurrenceNs152.polynomialRingsDef_42 _, LinearRecurrenceNs152.const _]) fun u => rfl
  · exact tensor_liouville_eq_lem_960 ((hT V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u)
      fun k => by rcases k with k | k; exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _]) fun u => rfl

lemma tensor_liouville_prop_lem_226 [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.ConvexMeasureSitesNs2 D j (j + 1)) {T : CombinatoricsGraphNs932 H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : TensorLiouvilleNs122 1 T.MatrixLinearNs2504) (core_arithmetic_eq_lem_15176 : ∀ v, TensorLiouvilleNs122 1 (T.zmodDef_386 v)) (v₀ : H) (i₀ : G)
    {fl : G → Equiv.Perm H} (hc : ComplexAnalyticNs122 fl) (hβ : 0 < β)
    {B : WittSubspaceNs122 X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X}
    (hT : ∀ (IsCoreArithmeticEqPred2670 : Type) [Fintype IsCoreArithmeticEqPred2670] (κ : ℕ) s (x : IsCoreArithmeticEqPred2670 → _),
      T.core_arithmetic_eq_lem_23790 fl κ s x = B.abs_sum_exists_of_deg_lem ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : IsTensorLiouvilleLePred (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : PlaquetteModels.CoreArithmeticNs214.IsLogSumNeZeroPred6 (ArtinGaloisJoinNs l) H G β ld,
      PlaquetteModels.CoreArithmeticNs214.IsCombinatoricsGraphPropPred24 D j
        ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * matrixLinearDef_900 (2 ^ l)⟩ fl π A ∧
        ∀ s v, ArtinGaloisNs444 (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) (A s v) := by
  obtain ⟨m, hm'⟩ := hm
  have hmn : m * n = 2 ^ l := by rw [hm', mul_comm]
  unfold IsTensorLiouvilleLePred at hK
  have hK0 : 0 < K := by omega
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  have h_le_hyp_10896 : K ≤ m := Nat.le_of_mul_le_mul_right (hmn ▸ hl) core_arithmetic_le_lem_1142
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  have h_eq_hyp_1426 : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := abelian_heights_le_lem_48 h_eq_hyp_1426 (K := K)
    (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) h_le_hyp_10896
  have hu := tensor_liouville_le_lem_148 (c := tensorLiouvilleDef_150 (card H) (card G) β ld) core_arithmetic_le_lem_1142 hmn
  have h_ne_zero_hyp_236 : 2 ^ l ≤ 2 ^ l * matrixLinearDef_900 (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold matrixLinearDef_900; positivity)
  let ε : Fin m × Fin n ≃ BitHypercube l := Fintype.equivOfCardEq (by simpa using hmn)
  obtain ⟨e⟩ : Nonempty (CoreArithmeticNs1872 (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4))
      ((Bool × Fin β) × Fin n) (BitHypercube l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hmn, mul_assoc] using tensor_liouville_le_lem_84 (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have hF : ArtinGaloisNs1154 H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (tensorLiouvilleDef_150 (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hmn]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ core_arithmetic_le_lem_1142)
    · have := Nat.le_mul_of_pos_right (card H) core_arithmetic_le_lem_1142
      have := Nat.div_le_self n 4
      simp [tensorLiouvilleDef_150]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * matrixLinearDef_900 (2 ^ l))
    ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) h_ne_zero_hyp_236
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨A, hA, hP⟩ := use hV hd core_arithmetic_eq_lem_15176 hF ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * matrixLinearDef_900 (2 ^ l)⟩)
    (by simpa [← hmn] using tensor_liouville_le_lem_172 hK0 hC hκ hn)
    (le_of_eq (by simp only [← hmn, Fintype.card_fin]; ring))
    (by simpa [← hmn] using combinatorics_graph_le_lem_12 (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨A, hA, fun s v => tensor_liouville_eq_lem_548 (hP s v) (by rw [Fintype.card_fin]; omega)⟩

theorem tensor_liouville_prop_of_submodule_lem {k d β ld b K C C' n J : ℕ} {g : Fin d → BitHypercube k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span MatrixLinearNs1124 (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (BitHypercube k)), DecidablePred
      fun x : BitHypercube k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {core_arithmetic_le_lem_2850 : DecidableEq (BitHypercube k)} {core_arithmetic_le_lem_3670 : Fintype (BitHypercube k × Fin d)} {core_arithmetic_le_lem_3792 : DecidableEq (BitHypercube k × Fin d)}
    (h : ∀ π : Equiv.Perm (BitHypercube k),
      DyadicSignedPlaquetteExpansion (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@HasBoundedEdgeChannelSignFactorization _ (BitHypercube k × Fin d) Pi.instFintype core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 _ (fun p c => cond c (p.1 + g p.2) p.1)
        fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : IsTensorLiouvilleLePred (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (matrix_eq_zero_lem_168 : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.ConvexMeasureNs74 j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
        ∀ q : BitHypercube k,
        ∃ A : PlaquetteModels.CoreArithmeticNs214.IsLogSumNeZeroPred6 (ArtinGaloisJoinNs l) (BitHypercube k) (Fin d) β ld,
          PlaquetteModels.CoreArithmeticNs214.IsCombinatoricsGraphPropPred24 D j
            ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * matrixLinearDef_900 (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, ArtinGaloisNs444 (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) (A s v) ∧
          ∀ a, WittSubspaceNs1200 j (j + 1) (A s v a) ∧ norm_integral_eq_of_measurable_lem D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * matrixLinearDef_900 (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (BitHypercube k)) = h_step_hyp_45792 from Subsingleton.elim _ _] at h
  choose B hBg hB using fun q : BitHypercube k =>
    tensor_liouville_prop_lem_80 (h (.addRight q)) (le_of_eq (add_mul ..))
  obtain ⟨e⟩ : Nonempty ((Fin β × Fin n → F) ≃ Fin (2 ^ (β * n))) :=
    ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨deriv_eq_lem_876, hV2⟩ : ∃ deriv_eq_lem_876 : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (deriv_eq_lem_876 y).2 = (deriv_eq_lem_876 y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (e fun p => y ((false, p.1), p.2), e fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [e.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (ComplexAnalyticNs18 J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using matrix_eq_zero_lem_168)
  have hn1 : 1 ≤ n := by unfold IsTensorLiouvilleLePred at hK; omega
  have h_ideal_norm_ideal_ne_zero_hyp_6 := (Nat.mul_le_mul_right n (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β +
    2 * d * ld ≤ IsTensorLiouvilleLePred (2 ^ k) d β ld by unfold IsTensorLiouvilleLePred; omega)).trans (Nat.mul_le_mul_right n hK)
  obtain ⟨φ, hφ, h_eq_hyp_3744⟩ := tensor_liouville_prop_lem_72 (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => tensor_liouville_eq_lem_814 (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hBg q j)
      (by simp) deriv_eq_lem_876) nm (by nlinarith) (by nlinarith) (by
      simp
      nlinarith [Nat.div_le_self n 4, Nat.mul_le_mul_left (2 ^ k * (2 ^ k + 1)) hn1])
  refine ⟨φ, hφ, fun V D j l hV hD hm hl q => ?_⟩
  have hS : (matrix_linear_eq_lem_138 j φ).ConvexMeasureSitesNs2 D j (j + 1) :=
    fun _ => ⟨le_rfl, j.lt_succ_self, fun v => (hφ v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, hd', hv', h_exists_hyp_160⟩ := h_eq_hyp_3744 _ j (tensor_liouville_eq_lem_162 j φ) q
  obtain ⟨A, hA, hP⟩ := tensor_liouville_prop_lem_226 (V := matrix_linear_eq_lem_138 j φ) hS hd' hv' 0 ⟨0, hd⟩ (tensor_liouville_eq_of_submodule_lem hg) hβ (hB q)
    (toX := fun y v => deriv_eq_lem_876 fun l => y (v, l)) h_exists_hyp_160 (π := (· + q))
    (fun y => forall_congr' fun v => hV2 _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨A, hA, fun s v => ⟨TensorLiouvilleNs122.lift' (V := matrix_linear_eq_lem_138 j φ) (fun _ => hV) (hP s v), fun a =>
    ⟨TensorLiouvilleNs122.tensor_liouville_eq_lem (V := matrix_linear_eq_lem_138 j φ) (hP s v) hS fun p => a p.1 p.2,
      TensorLiouvilleNs122.abs_le_lem_2132 (V := matrix_linear_eq_lem_138 j φ) (hP s v) hS fun p => a p.1 p.2⟩⟩⟩

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
