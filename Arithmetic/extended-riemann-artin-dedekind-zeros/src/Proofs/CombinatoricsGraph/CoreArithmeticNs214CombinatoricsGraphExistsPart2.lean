module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CoreArithmeticEqPart2
public import Proofs.TensorLiouville.CoreArithmeticNs214TensorLiouvilleNs132Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart4
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraph124Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraph452Part2
import Proofs.CoreArithmetic.CoreArithmeticNs214ConvexMeasureNs2232Part2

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

def IsCombinatoricsGraphExistsPred40 {l} (𝓜 : MatrixLinearNs2886 l) (P : CoreArithmeticStruct58) (k σ₁ a I n : ℕ) {MatrixLinearNs1324 : Type} [Fintype MatrixLinearNs1324]
    (f : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  ∃ (R X Λ C coreArithmeticDef_830 : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C)
    (_ : Fintype coreArithmeticDef_830)
    (st : X → Λ → (R → F) → Option (Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)))
    (op : X → C → (R → F) → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494)
    (convexMeasureDef_462 : R → Option (ℕ × Bool)) (V : (R → F) → (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494), CoreArithmeticLawsNs P k f convexMeasureDef_462 V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card coreArithmeticDef_830 ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, CoreArithmeticNs2546 (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, CoreArithmeticNs2546 (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op v c κ)) ∧
    (∀ κ, CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : coreArithmeticDef_830 → ArtinGaloisJoinNs l,
      propIndicator (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → ArtinGaloisJoinNs l, propIndicator (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (st v i κ) (w i)) *
        ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop :=
  ∀ (mvpolyPolyDef_780 V : Val) (D i₀ l s I : ℕ) (p : TensorLiouvilleNs32), 0 < D → mvpolyPolyDef_780.Le V → mvpolyPolyDef_780.ConvexMeasureSitesNs2 D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I →
      mvpolyPolyDef_780.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @TensorLiouvilleNs132 V D j p l s ∧ @TensorLiouvilleNs142 V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : MatrixLinearNs2886 l, card 𝓜.combinatoricsGraphDef_198 ≤ card (@CoreArithmeticNs638 mvpolyPolyDef_780) + a * I ∧ (∀ k, card (𝓜.ArtinGaloisNs1916 k) ≤ mvpolyPolyDef_780.a + a) ∧
      (∀ k, @ArtinGaloisNs444 V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (Pl : Type) [Fintype Pl] (P : CoreArithmeticStruct58),
        1 ≤ y →
        card Pl ≤ y → n = (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ T' → (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.MatrixLinearNs718.D → P.i₀ = i₀ → P.MatrixLinearNs718.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.MatrixLinearNs718.s ≤ P.h →
        p.MatrixLinearNs364 P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (BitHypercube T → Pl → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 mvpolyPolyDef_780 _ _ y f → IsCombinatoricsGraphExistsPred40 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × BitHypercube T' → ArtinGaloisJoinNs l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma combinatorics_graph_prop_lem_182 {p : CoreArithmeticStruct58} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → ConvexMeasureNs1494}
    {convexMeasureDef_462 : R → Option (ℕ × Bool)} {V : (R → F) → X → ConvexMeasureNs1494} (H : CoreArithmeticLawsNs p k f convexMeasureDef_462 V)
    (he : ∀ κ x, WittSubspaceNs1200 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.MatrixLinearNs718.Flat p.i₀ (p.i₀ + (k + k')) p.h) : CoreArithmeticLawsNs p (k + k') f convexMeasureDef_462 V := by
  induction k' with
  | zero => exact H
  | succ k' ih =>
    exact (ih (hF.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega))).core_arithmetic_eq_lem_36 (hF.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega))
      fun κ x => (he κ x).mono le_rfl (by omega)

private lemma polynomial_rings_eq_lem_56 {l D₀ mvpolyPolyDef_182 z k k' km σ₁ h_step_hyp_53514 nR N K coreArithmeticDef_1150 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : MatrixLinearNs2886 l}
    {mvpolyPolyDef_780 : Val}
    {h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780} {MatrixLinearNs1324 D : Type} [Fintype MatrixLinearNs1324] [Fintype D] {Γ : CoreArithmeticNs104 (Fin z) z} {P : CoreArithmeticStruct58}
    {p : TensorLiouvilleNs32}
    {f : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}
    (H : MatrixLinearNs1270 ⟨combinatoricsGraphDef_160 h D₀ mvpolyPolyDef_182, MatrixLinearNs1324, z, Γ, P, p, k, km, σ₁, h_step_hyp_53514, f⟩ 0 D nR N K coreArithmeticDef_1150 s (B / 2 ^ I)
      ((B' / 2 ^ I) ^ 2))
    (hF : P.MatrixLinearNs718.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n)
    (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I))
    (h5 : N + 4 * B' ≤ a * I * n)
    (core_arithmetic_eq_lem_23628 : 2 * B' ≤ a * n) : IsCombinatoricsGraphExistsPred40 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, hX, -, ⟨R, Λ, _, _, cl, m, convexMeasureDef_462, V, hR, h_step_hyp_40020,
    ⟨C, _, st, op, hΛ, hC, hst, complex_analytic_eq_lem_858, h_le_hyp_8720, hN, h_mem_hyp_3092, hV⟩, hm, -, hΨ⟩, h_step_hyp_11870⟩ := H
  have log_height_finrank_log_le_lem_8 : Γ.matrix_linear_le_lem_4 0 = Γ.S + 1 := by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]
  rw [log_height_finrank_log_le_lem_8] at hΛ hC
  rw [le_div_iff₀ (by positivity)] at hX
  have hX2 : 2 ^ I * card X ≤ B := by exact_mod_cast (by linarith : (2 ^ I * card X : ℝ) ≤ B)
  have hs0 : Γ.matrix_linear_le_lem_4 0 ≤ 2 ^ (a * I) := by omega
  have hz2 : z ^ 2 ≤ 2 ^ (a * I) := by omega
  have he : ∀ κ x, WittSubspaceNs1200 0 (P.i₀ + k) (V κ x) := fun κ x => by
    rw [hV]
    exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun a _ => (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun v _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul
      (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => (show CombinatoricsGraphNs916 𝓜 D₀ mvpolyPolyDef_182 _ _ _ from h_le_hyp_8720 v j κ).2.1 _)).mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance,
      inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => CombinatoricsGraphNs314.combinatoricsGraphDef_212 π (m · · κ) (st · · κ) v i,
    fun v c κ => CombinatoricsGraphNs314.IsCombinatoricsGraphIffPred28 π cl (m · · κ) (op · · κ) v c, convexMeasureDef_462, V, combinatorics_graph_prop_lem_182 h_step_hyp_40020 he k' hF,
    hR.trans h1,
    by simpa using (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hX2))).trans h2, hX2.trans h3,
    by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, fun κ o => CombinatoricsGraphNs314.combinatorics_graph_eq_lem_6246 _ _ _ (h_mem_hyp_3092 κ o),
    fun κ t => CombinatoricsGraphNs314.combinatorics_graph_exists_lem_378 _ _ _ t, fun κ x => (hV κ x).trans (CombinatoricsGraphNs314.value_2 ..)⟩
  · rintro v (i | i)
    exacts [((hst v i).map fun o => o.map (·.map Sum.inl)).combinatorics_graph_prop_lem_1000 hs0 hs0,
      ((hm i.1 _).map (CombinatoricsGraphNs314.IsCombinatoricsGraphLtPred6 π MatrixLinearNs1324 v i)).combinatorics_graph_prop_lem_1000 hz2 hs0]
  · rintro v (j | i)
    exacts [((complex_analytic_eq_lem_858 v j).map fun g (w : Λ ⊕ D × Bool × Fin z → ArtinGaloisJoinNs l) => g (w ∘ Sum.inl)).combinatorics_graph_prop_lem_1000 hs0 hs0,
        ((hm i.1 _).map (CombinatoricsGraphNs314.IsCombinatoricsGraphLtPred24 cl (ArtinGaloisJoinNs l) i)).combinatorics_graph_prop_lem_1000 hz2 hs0]
  · rintro v (j | i) κ
    exacts [(CombinatoricsGraphNs916.core_arithmetic_eq_lem_22754 (show CombinatoricsGraphNs916 𝓜 D₀ mvpolyPolyDef_182 _ _ _ from h_le_hyp_8720 v j κ)
      fun i => some (Sum.inl i : Λ ⊕ D × Bool × Fin z)).1, by
      show CombinatoricsGraphNs314.IsCombinatoricsGraphLtPred24 cl (ArtinGaloisJoinNs l) i _ = 1 ∨ 𝓜.ArtinGaloisNs1958 _ (CombinatoricsGraphNs314.IsCombinatoricsGraphLtPred24 cl (ArtinGaloisJoinNs l) i _)
      unfold CombinatoricsGraphNs314.IsCombinatoricsGraphLtPred24; split_ifs
      exacts [(CombinatoricsGraphNs916.eq (D := 0) (mvpolyPolyDef_182 := 0) (i := 0) h _ _).1, .inl rfl]]
  · intro κ hκ
    have hl := sum_le_lem_1442 (hΨ κ hκ) h_step_hyp_11870
    have c1 := CombinatoricsGraphNs314.matrix_linear_prop_of_poly_inj_lem (z := z) π cl (m · · κ) (st · · κ) (op · · κ)
    have c2 := CombinatoricsGraphNs314.sum_exists_lem_94 (z := z) π (m · · κ) (st · · κ)
    rw [card_le_lem_1030, card_le_lem_1030] at c1
    rw [card_le_lem_1030] at c2
    refine ⟨(c1.trans (Nat.add_le_add (hN κ hκ) (Nat.mul_le_mul_left 4
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl)))).trans h5, ?_⟩
    convert (Nat.mul_le_mul_left (2 ^ I) c2).trans
      (by rw [mul_left_comm]; omega : 2 ^ I * (2 * ∑ k, ∑ o, m k o κ) ≤ a * n)

private lemma convexMeasureDef_460 {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ}
    (hD : 4 ≤ card D)
    (h : ConvexMeasureNs1308 hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a)
    (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : MatrixLinearNs2886 l} {mvpolyPolyDef_780 : Val} (hM : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780) {p : TensorLiouvilleNs32} {P : CoreArithmeticStruct58}
    (hV : mvpolyPolyDef_780.ConvexMeasureSitesNs2 P.MatrixLinearNs718.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : mvpolyPolyDef_780.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (combinatoricsGraphDef_160 hM P.MatrixLinearNs718.D (2 * s)) p j)
    {T' T y n σ₁ : ℕ}
    (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ T') (hT : (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T')
    (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.MatrixLinearNs718.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.MatrixLinearNs718.s ≤ P.h)
    (hp : p.MatrixLinearNs364 P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (BitHypercube T → Pl → F) → ConvexMeasureNs1494}
    (hφ : @TensorLiouvilleNs180 mvpolyPolyDef_780 _ _ y φ) :
    IsCombinatoricsGraphExistsPred40 𝓜 P ((e + 1) * I) σ₁ a I n
      fun x : Pl × BitHypercube T' → ArtinGaloisJoinNs l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  have S := core_arithmetic_le_lem_104 (d := card D) hI a1
  generalize 2 ^ ((c + 3) * I) = z at S
  haveI : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hY⟩ := exp_eventually_lem_18 (α := mvpolyPolyDef_780.a + 3) a3 (by omega) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have f1 : c * I * B * z ≤ 2 ^ (a * I) * n := by rw [hB]; linarith [Nat.mul_le_mul_right n S.index]
  have f2 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.cells]
  have linear_recurrence_eq_lem_228 : c * 2 ^ I * (z * σ₁) ≤ B := by
    rw [hB]; linarith [Nat.mul_le_mul_right σ₁ S.IsCombinatoricsGraphLePred68, Nat.mul_le_mul_right (2 * n) hD]
  have linear_recurrence_eq_lem_836 : card D * (B * z) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.tags]
  have matrix_linear_eq_lem_2406 : (5 * c + 1) * B ≤ a * n := by rw [hB]; linarith [Nat.mul_le_mul_right n a2]
  obtain ⟨Γ, hΓ, H⟩ := h I (combinatoricsGraphDef_124 hM P.MatrixLinearNs718.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _)
    _ _ _ _ _ _
    ⟨rfl, hF, hc, hp⟩ hg (show 0 + e * I ≤ (e + 1) * I by rw [Nat.succ_mul]; omega) (S.load _ hα) hY
    ((zero_add _).trans_le f1) f2 linear_recurrence_eq_lem_228 (wittSubspaceDef_60 hM (by omega) (hα.trans S.arity) hV hD ε hy hP hφ
      (by rw [hB, hn]))
  rw [← Nat.cast_mul] at H
  have key : B + c * I * B + 4 * (c * B) ≤ (5 * c + 1) * B * I := by
    obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
    linarith [Nat.zero_le (c * I' * B), Nat.zero_le (I' * B)]
  rw [show (e + 1) * I = 0 + e * I + I by ring] at hF ⊢
  exact polynomial_rings_eq_lem_56 (h := hM) (z := z) (k' := I) (B' := c * B) H hF ((zero_add _).trans_le f1) linear_recurrence_eq_lem_836
    (by linarith [Nat.zero_le (c * B)])
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hΓ _) _) _).trans S.last)
    (key.trans (by linarith [Nat.mul_le_mul_right I matrix_linear_eq_lem_2406])) (by linarith [Nat.zero_le (c * B)])

theorem matrix_linear_prop_of_matrix_lem (hR : IsCombinatoricsGraphExistsPred2) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G]
    (fl : G → Equiv.Perm (BitHypercube k)) (β ld : ℕ),
    0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, hk⟩ := hR C
  refine ⟨n, k₀, fun k hk₀ G _ fl β ld hG h_step_hyp_55716 hβ h_diff_hyp_84 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, hS⟩ := hk k hk₀ G fl β ld hG h_step_hyp_55716 hβ h_diff_hyp_84
  refine ⟨(c + 3) * (2 * c + 2 * card D + 20) + (5 * c + 1) * (card D * 2) + (c + f) +
      (e + 1) * (16 + 3 * card (BitHypercube k) ^ 2) +
      (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (BitHypercube k)))),
    e + 1, Nat.one_le_iff_ne_zero.2 (by positivity), by omega, ?_⟩
  intro mvpolyPolyDef_780 V D₀ i₀ l s I p h_eq_hyp_3386 hle h_witt_ne_hyp hs hI hα hg
  obtain ⟨𝓜, hM, h1, h2, h3, h4⟩ := abs_le_lem_804 fl β ld h_eq_hyp_3386 hle hs hg
  refine ⟨𝓜, h1.trans (Nat.add_le_add_left ?_ _), fun k => (h2 k).trans (by omega), h3, ?_⟩
  · rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
  intro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ h_eq_hyp_7458 hi hF hc hp φ hφ
  subst hi
  exact convexMeasureDef_460 hD hS (by omega) (by omega) (by omega) hM
    (fun t => ⟨(h_witt_ne_hyp t).1, (h_witt_ne_hyp t).2.1, fun v => ((h_witt_ne_hyp t).2.2 v).trans (by exact_mod_cast h_eq_hyp_7458)⟩)
    hs hI hα
    (h4 _ h_eq_hyp_7458) ε hy hP hn hT hσ hF hc hp hφ

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
