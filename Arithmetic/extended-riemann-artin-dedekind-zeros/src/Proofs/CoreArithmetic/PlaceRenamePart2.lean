module
public import Proofs.CombinatoricsGraph.PlaceAbelianHeightsNs112

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Place
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {J P P' C Kv h_step_hyp_46564 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma abs_iff_lem_2 {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  rcases h : Ψ o with _ | ⟨g', p⟩ <;> simp [rename, h, and_comm, eq_comm]

lemma CoreArithmeticNs1640.rename (h : CoreArithmeticNs1640 Ψ) : CoreArithmeticNs1640 (rename ρ Ψ) := by
  rintro a b ⟨g, p'⟩ ha hb
  obtain ⟨p, hp, rfl⟩ := abs_iff_lem_2 ρ |>.1 ha
  obtain ⟨p₂, hp₂, e⟩ := abs_iff_lem_2 ρ |>.1 hb
  exact h a b _ hp (ρ.injective e ▸ hp₂)

variable [Fintype O] (v : O → F) (g : G)
lemma core_arithmetic_exists_lem_862 (p : P) : matrix_linear_eq_lem_120 (rename ρ Ψ) v (g, ρ p) = matrix_linear_eq_lem_120 Ψ v (g, p) := by
  refine core_arithmetic_eq_lem_18080 fun o => ?_
  rw [abs_iff_lem_2]
  exact ⟨fun ⟨p₂, hp, e⟩ => ρ.injective e ▸ hp, fun hp => ⟨p, hp, rfl⟩⟩
lemma core_arithmetic_eq_zero_lem_784 {p' : P'} (h : ¬ ∃ p, ρ p = p') : matrix_linear_eq_lem_120 (rename ρ Ψ) v (g, p') = 0 :=
  core_arithmetic_exists_lem_188 fun o e => h <| by obtain ⟨p, -, e⟩ := (abs_iff_lem_2 ρ).1 e; exact ⟨p, e⟩
end

lemma CoreArithmeticNs1694.rename [Fintype P'] [Fintype C] [Fintype Kv] {CoreArithmeticNs3170 : (BitHypercube T × J → C → F) → Prop}
    {Ψ : (BitHypercube T × J → C → F) → BitHypercube T × J → Option (BitHypercube T × P)} (h : CoreArithmeticNs1694 Kv s CoreArithmeticNs3170 Ψ) (ρ : P ↪ P') :
    CoreArithmeticNs1694 Kv (s + card P' * (card C + card Kv)) CoreArithmeticNs3170 fun c => rename ρ (Ψ c) := by
  have hA := matrixMatrixDef_14.comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2)) h
    fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hB : TensorLiouvilleNs122 (card P' * (card C + card Kv)) fun y : (J ⊕ P') × (C ⊕ Kv) → F =>
      propIndicator (∀ i : P' × (C ⊕ Kv), (¬ ∃ p, ρ p = i.1) → y (.inr i.1, i.2) = 0) :=
    have hl (i : P' × (C ⊕ Kv)) := Comp.LinearRecurrenceNs152.polynomialRingsDef_42 (ι := (J ⊕ P') × (C ⊕ Kv)) (.inr i.1, i.2)
    tensor_liouville_eq_lem_548 (card_eq_lem_458 fun i => tensor_liouville_eq_lem_718 (hl i) (hl i) (hl i) fun a _ _ => (¬ ∃ p, ρ p = i.1) → a = 0) (by simp)
  refine tensor_liouville_eq_lem_310 (matrixMatrixDef_14.mul hA (matrixMatrixDef_14.loc hB)) le_rfl fun x => ?_
  rw [← sum_prod_iff_lem_12, ← prod_eq_lem_524]
  congr 1
  simp only [Sum.map_inl, Sum.map_inr, id, and_assoc]
  refine propext (and_congr_right fun _ => ⟨fun H => ⟨fun g p r => by rw [H, core_arithmetic_exists_lem_862],
    fun g i hi => by rw [H, core_arithmetic_eq_zero_lem_784 _ _ _ hi]⟩, fun H g p' r => ?_⟩)
  by_cases hp : ∃ p, ρ p = p'
  · obtain ⟨p, rfl⟩ := hp
    rw [H.1, core_arithmetic_exists_lem_862]
  · rw [H.2 g (p', r) hp, core_arithmetic_eq_zero_lem_784 _ _ _ hp]

private def computable_eq_lem_48 (ε : h_step_hyp_46564 ↪ I × Kv) (i : I) (y : (J × Fin b ⊕ (J ⊕ P) × h_step_hyp_46564) ⊕ P × Option (Fin b) → F) :
    (J ⊕ P) × (Option (Fin b) ⊕ Kv) → F
  | (.inl j, .inl t) => arithmeticAction (fun k => y (.inl (.inl (j, k)))) t
  | (.inr p, .inl t) => y (.inr (p, t))
  | (a, .inr v) => Function.extend ε (fun w => y (.inl (.inr (a, w)))) 0 (i, v)

private lemma core_arithmetic_eq_lem_18860 [Nonempty P] (ε : h_step_hyp_46564 ↪ I × Kv) (i : I) (c : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) :
    Comp.LinearRecurrenceNs152 fun y => computable_eq_lem_48 (J := J) ε i y c := by
  rcases c with ⟨j | p, (_ | k) | v⟩
  · exact ⟨.inr (Classical.arbitrary _), fun _ => 1, fun _ => rfl⟩
  · exact Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _
  · exact core_arithmetic_eq_lem_1482 (ι := (J × Fin b ⊕ (J ⊕ P) × h_step_hyp_46564) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inl j, w))) (i, v)
  · exact Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _
  · exact Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _
  · exact core_arithmetic_eq_lem_1482 (ι := (J × Fin b ⊕ (J ⊕ P) × h_step_hyp_46564) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inr p, w))) (i, v)

lemma CoreArithmeticNs1694.core_arithmetic_eq_lem_18896 [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {CoreArithmeticNs3170 : (BitHypercube T × J → Option (Fin b) → F) → Prop}
    {Ψ : (BitHypercube T × J → Option (Fin b) → F) → BitHypercube T × J → Option (BitHypercube T × P)} (h : CoreArithmeticNs1694 Kv s CoreArithmeticNs3170 Ψ)
    (ε : h_step_hyp_46564 ↪ I × Kv) : TensorLiouvilleNs180 (card P * (b + 1) + card I * s) fun x : BitHypercube T → J × Fin b ⊕ (J ⊕ P) × h_step_hyp_46564 → F =>
      propIndicator (CoreArithmeticNs3170 (fun o => arithmeticAction fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        matrix_linear_eq_lem_120 (Ψ fun o => arithmeticAction fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have core_arithmetic_eq_lem_7230 := core_arithmetic_eq_lem_20752 (I := I) fun i => matrixMatrixDef_14.comp (f := computable_eq_lem_48 ε i) h (core_arithmetic_eq_lem_18860 ε i)
  refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25108 core_arithmetic_eq_lem_7230 (fun x g pt => matrix_linear_eq_lem_120 (Ψ fun o => arithmeticAction fun t => x o.1 (.inl (o.2, t)))
    (fun o => arithmeticAction (fun t => x o.1 (.inl (o.2, t))) pt.2) (g, pt.1)) fun x matrix_det_ne_zero_of_lin_indep_lem_4 => ?_) (by simp) fun _ => rfl
  simp only [computable_eq_lem_48, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H
    have i₀ : I := Classical.arbitrary I
    have hb : matrix_det_ne_zero_of_lin_indep_lem_4 = _ := funext fun g => funext fun pt => by simpa [computable_eq_lem_48] using (H i₀).2 g pt.1 (.inl pt.2)
    refine ⟨hb, (H i₀).1, fun g p v => ?_⟩
    simpa [computable_eq_lem_48, ε.injective.extend_apply] using (H (ε v).1).2 g p (.inr (ε v).2)
  · rintro ⟨rfl, hG, hq⟩ i
    refine ⟨hG, fun g p r => ?_⟩
    rcases r with t | u
    · simp
    · by_cases hu : ∃ v, ε v = (i, u)
      · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hu
        simpa [computable_eq_lem_48, ← core_arithmetic_eq_lem_15176, ε.injective.extend_apply] using hq g p v
      · simp [Function.extend_apply' _ _ _ hu, IsSumEqZeroPred6]

lemma core_arithmetic_eq_lem_24890 {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : CoreArithmeticNs96 J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  have e : (J' ⊕ J') ⊕ J' ↪ Fin R :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp [Fintype.card_sum]; omega))
  refine ⟨(((Equiv.sumAssoc J J' J').sumCongr (Equiv.refl J')).trans (Equiv.sumAssoc _ _ _)).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl J) e), fun p s hp => ?_⟩
  rcases p with ((j | a) | a) | a <;> simp_all [Function.Embedding.sumMap]

private lemma core_arithmetic_eq_lem_10822 {O P : Type} [Fintype O] {φ : O → Option P} (h : ∀ o, φ o ≠ none) (d : P) (v : O → F)
    (p : P) : matrix_linear_eq_lem_120 φ v p = IsSumEqZeroPred6 (fun _ => 1) (fun o => (φ o).getD d) v p := by
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h o)
  simp [ha]

private lemma matrix_linear_le_lem_2 {c q N R b v w : ℕ} (hR : R ≤ N) (hbw : b + 1 ≤ w) (hq : 1 ≤ q ^ 2) (h_step_hyp_41738 : v / w * w ≤ v) :
    (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w)) ≤
      (3 * c + 6) * q ^ 2 * N * (v + w) :=
  calc (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w))
      ≤ 2 * N * w + (v / w + 1) * (c * q ^ 2 * N * w + 2 * N * (2 * w)) := by gcongr <;> omega
    _ = 2 * N * w + (v / w * w + w) * (N * (c * q ^ 2 + 4)) := by ring
    _ ≤ 2 * N * (v + w) + (v + w) * (N * (c * q ^ 2 + 4)) := by gcongr; omega
    _ = (v + w) * N * (c * q ^ 2 + 6) := by ring
    _ ≤ (v + w) * N * ((3 * c + 6) * q ^ 2) := by gcongr; nlinarith
    _ = (3 * c + 6) * q ^ 2 * N * (v + w) := by ring

theorem inj_abs_le_lem {c₁ : ℕ} (hM : IsAbsExistsPred166 c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (BitHypercube T × Fin B × Fin π → Fin b → F) → BitHypercube T × Fin B × Fin π → BitHypercube T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | matrixDef_726 (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, matrixDef_726 (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → matrixDef_726 (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (BitHypercube T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → ConvexMeasureNs1494,
        TensorLiouvilleNs180 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : BitHypercube T × Fin B × Fin π | matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : BitHypercube T × Fin B × Fin π, matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = propIndicator (∀ g p v, x g (.inr (.inr p, v)) = IsSumEqZeroPred6 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, hc⟩ := primeCardDef hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB h_step_hyp_18248 h_step_hyp_6868 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 => ?_⟩
  obtain ⟨J', _, CoreArithmeticNs3170, Ψ, hJ', hk, hG⟩ := hc T B π q b hq hB h_step_hyp_18248 h_step_hyp_6868 h5 core_arithmetic_eq_lem_23628
  have hπ : 0 < π := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h5; omega
  have h_le_hyp_13582 : 3 * card J' ≤ R := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (3 * card J') ≤ 3 * (c * (Nat.log 2 q + 1) * B * (B * π)) := by linarith
      _ = 3 * c * (Nat.log 2 q + 1) * B * (B * π) := by ring
      _ ≤ (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by gcongr; omega
      _ ≤ q * R := h7
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : 0 < (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by positivity
    rw [Nat.mul_zero] at h7
    omega
  obtain ⟨ρ, hρ⟩ := core_arithmetic_eq_lem_24890 (J := Fin B × Fin π) h_le_hyp_13582
  let d : BitHypercube T × (Fin B × Fin π ⊕ Fin R) := (0, .inr ⟨0, hR⟩)
  let ψ : (BitHypercube T × Fin B × Fin π → Fin b → F) → BitHypercube T × Fin B × Fin π → BitHypercube T × (Fin B × Fin π ⊕ Fin R) :=
    fun k o => (rename ρ (Ψ fun o => arithmeticAction (k o)) o).getD d
  have hsome : ∀ k : BitHypercube T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | matrixDef_726 (k o) = γ} ≤ (π + 1) * 2 ^ T) →
      (∀ o, matrixDef_726 (k o) < B) → ∀ o, rename ρ (Ψ fun o => arithmeticAction (k o)) o = some (ψ k o) := by
    intro k h1 h2 o
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hk k h1 h2).2.2.1 o)
    simp [ψ, rename, ha]
  refine ⟨ψ, fun k h1 h2 => ⟨fun a a' e => ?_, fun o g p e => ?_⟩, fun Kv _ => ?_⟩
  · exact (hk k h1 h2).2.1.rename ρ a a' _ (hsome k h1 h2 a) (by rw [e]; exact hsome k h1 h2 a')
  · obtain ⟨p₀, h₀, h₀'⟩ := (abs_iff_lem_2 ρ).1 (e ▸ hsome k h1 h2 o)
    obtain rfl := hρ p₀ p h₀'
    exact (hk k h1 h2).2.2.2 o g p h₀
  · have hw : 0 < (T + 1) ^ 4 := by positivity
    have hle : card Kv ≤ (card Kv / (T + 1) ^ 4 + 1) * (T + 1) ^ 4 := by
      have := Nat.div_add_mod (card Kv) ((T + 1) ^ 4)
      have := Nat.mod_lt (card Kv) hw
      nlinarith
    let ε : Kv ↪ Fin (card Kv / (T + 1) ^ 4 + 1) × Fin ((T + 1) ^ 4) :=
      (Fintype.equivFin Kv).toEmbedding.trans ((Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding)
    have : NeZero B := ⟨hB.ne'⟩
    have : NeZero π := ⟨hπ.ne'⟩
    refine ⟨_, matrixMatrixDef_14.mono ((hG.rename ρ).core_arithmetic_eq_lem_18896 ε) ?_, fun x h1 h2 => ?_⟩
    · have hbw : b + 1 ≤ (T + 1) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (T + 1))
      have h_step_hyp_41738 := Nat.div_mul_le_self (card Kv) ((T + 1) ^ 4)
      have norm_le_lem_540 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      exact matrix_linear_le_lem_2 h_dvd_hyp_98 hbw norm_le_lem_540 h_step_hyp_41738
    · have hk' := hk (fun o t => x o.1 (.inl (o.2, t))) h1 h2
      have h_cont_hyp_126 : ∀ (u : BitHypercube T × Fin B × Fin π → F) gp, matrix_linear_eq_lem_120 (rename ρ (Ψ fun o => arithmeticAction fun t => x o.1 (.inl (o.2, t)))) u gp
          = IsSumEqZeroPred6 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t))) u gp := fun u gp =>
        core_arithmetic_eq_lem_10822 (fun o => by rw [hsome _ h1 h2 o]; simp) d u gp
      simp only [h_cont_hyp_126]
      exact congrArg propIndicator (propext (and_iff_right hk'.1))

end
end PlacedTensorLiouville.PlaquetteModels.Place
