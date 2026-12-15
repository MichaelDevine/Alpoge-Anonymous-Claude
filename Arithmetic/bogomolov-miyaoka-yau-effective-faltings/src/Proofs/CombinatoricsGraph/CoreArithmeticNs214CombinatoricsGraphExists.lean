module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CoreArithmeticEq
public import Proofs.TensorLiouville.CoreArithmeticNs214TensorLiouvilleNs132
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraph124
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraph452
import Proofs.CoreArithmetic.CoreArithmeticNs214ConvexMeasureNs2232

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

def IsCombinatoricsGraphExistsPred40 {l} (𝓜 : MatrixLinearNs2886 l) (P : CoreArithmeticStruct58) (k σ₁ a I n : ℕ) {MatrixLinearNs1324 : Type} [Fintype MatrixLinearNs1324] (f : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  ∃ (R X Λ C coreArithmeticDef_830 : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype coreArithmeticDef_830)
    (st : X → Λ → (R → F) → Option (Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool))) (op : X → C → (R → F) → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494)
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
    ∀ κ x, V κ x = ∑ y : coreArithmeticDef_830 → ArtinGaloisJoinNs l, propIndicator (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → ArtinGaloisJoinNs l, propIndicator (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (mvpolyPolyDef_780 V : Val) (D i₀ l s I : ℕ) (p : TensorLiouvilleNs32), 0 < D → mvpolyPolyDef_780.Le V → mvpolyPolyDef_780.ConvexMeasureSitesNs2 D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → mvpolyPolyDef_780.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @TensorLiouvilleNs132 V D j p l s ∧ @TensorLiouvilleNs142 V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : MatrixLinearNs2886 l, card 𝓜.combinatoricsGraphDef_198 ≤ card (@CoreArithmeticNs638 mvpolyPolyDef_780) + a * I ∧ (∀ k, card (𝓜.ArtinGaloisNs1916 k) ≤ mvpolyPolyDef_780.a + a) ∧
      (∀ k, @ArtinGaloisNs444 V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (Pl : Type) [Fintype Pl] (P : CoreArithmeticStruct58), 1 ≤ y →
        card Pl ≤ y → n = (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ T' → (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.MatrixLinearNs718.D → P.i₀ = i₀ → P.MatrixLinearNs718.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.MatrixLinearNs718.s ≤ P.h →
        p.MatrixLinearNs364 P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (BitHypercube T → Pl → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 mvpolyPolyDef_780 _ _ y f → IsCombinatoricsGraphExistsPred40 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × BitHypercube T' → ArtinGaloisJoinNs l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma combinatorics_graph_prop_lem_182 {p : CoreArithmeticStruct58} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → ConvexMeasureNs1494}
    {convexMeasureDef_462 : R → Option (ℕ × Bool)} {V : (R → F) → X → ConvexMeasureNs1494} (H : CoreArithmeticLawsNs p k f convexMeasureDef_462 V) (he : ∀ κ x, WittSubspaceNs1200 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.MatrixLinearNs718.Flat p.i₀ (p.i₀ + (k + k')) p.h) : CoreArithmeticLawsNs p (k + k') f convexMeasureDef_462 V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).core_arithmetic_eq_lem_36 hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma polynomial_rings_eq_lem_56 {l D₀ mvpolyPolyDef_182 z k k' km σ₁ h_step_hyp_53514 nR N K coreArithmeticDef_1150 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : MatrixLinearNs2886 l} {mvpolyPolyDef_780 : Val}
    {h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780} {MatrixLinearNs1324 D : Type} [Fintype MatrixLinearNs1324] [Fintype D] {Γ : CoreArithmeticNs104 (Fin z) z} {P : CoreArithmeticStruct58} {p : TensorLiouvilleNs32}
    {f : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}
    (H : MatrixLinearNs1270 ⟨combinatoricsGraphDef_160 h D₀ mvpolyPolyDef_182, MatrixLinearNs1324, z, Γ, P, p, k, km, σ₁, h_step_hyp_53514, f⟩ 0 D nR N K coreArithmeticDef_1150 s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.MatrixLinearNs718.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (core_arithmetic_eq_lem_23628 : 2 * B' ≤ a * n) : IsCombinatoricsGraphExistsPred40 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, convexMeasureDef_462, V, a2, hR, ⟨C, _, st, op, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982⟩,
    a3, -, polynomial_rings_le_lem_1128⟩, polynomial_rings_le_lem_1056⟩ := H
  dsimp only at *
  have c0 : Γ.matrix_linear_le_lem_4 0 = Γ.S + 1 := by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]
  have matrix_linear_eq_lem_12938 : Γ.matrix_linear_le_lem_4 0 ≤ 2 ^ (a * I) := by omega
  have combinatoricsGraphDef_634 : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    sum_le_lem_1442 (polynomial_rings_le_lem_1128 κ hκ) (by exact_mod_cast polynomial_rings_le_lem_1056)
  have he : ∀ κ x, WittSubspaceNs1200 0 (P.i₀ + k) (V κ x) := fun κ x => h_eq_hyp_6982 κ x ▸ WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun a _ =>
    (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun v _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => (core_arithmetic_le_lem_4402 v j κ).2.1 _)).mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => CombinatoricsGraphNs314.combinatoricsGraphDef_212 π (m · · κ) (st · · κ) v i,
    fun v j κ => CombinatoricsGraphNs314.IsCombinatoricsGraphIffPred28 π cl (m · · κ) (op · · κ) v j, convexMeasureDef_462, V, combinatorics_graph_prop_lem_182 hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => CombinatoricsGraphNs314.combinatorics_graph_eq_lem_6246 _ _ _ (val_fld_2352 κ o), fun κ t => CombinatoricsGraphNs314.combinatorics_graph_exists_lem_378 .., fun κ x => (h_eq_hyp_6982 κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(CoreArithmeticNs16.map (polynomial_rings_eq_lem_3516 v i) (Option.map (·.map Sum.inl))).combinatorics_graph_prop_lem_1000 matrix_linear_eq_lem_12938 matrix_linear_eq_lem_12938,
      (CoreArithmeticNs16.map (a3 ..) (CombinatoricsGraphNs314.IsCombinatoricsGraphLtPred6 π MatrixLinearNs1324 v i)).combinatorics_graph_prop_lem_1000 combinatoricsGraphDef_634 matrix_linear_eq_lem_12938]
  · rintro v (i | i)
    exacts [(CoreArithmeticNs16.map (polynomial_rings_exists_lem_690 v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).combinatorics_graph_prop_lem_1000 matrix_linear_eq_lem_12938 matrix_linear_eq_lem_12938,
      (CoreArithmeticNs16.map (a3 ..) (CombinatoricsGraphNs314.IsCombinatoricsGraphLtPred24 cl (ArtinGaloisJoinNs l) i)).combinatorics_graph_prop_lem_1000 combinatoricsGraphDef_634 matrix_linear_eq_lem_12938]
  · rintro v (i | i) κ
    · exact ((core_arithmetic_le_lem_4402 v i κ).core_arithmetic_eq_lem_22754 fun j => some (Sum.inl j)).1
    · simp only [CombinatoricsGraphNs314.IsCombinatoricsGraphIffPred28, CombinatoricsGraphNs314.IsCombinatoricsGraphLtPred24, Sum.elim_inr]
      split_ifs
      exacts [(CombinatoricsGraphNs916.eq (D := D₀) (mvpolyPolyDef_182 := mvpolyPolyDef_182) (i := 0) h ..).1, .inl rfl]
  · have linear_recurrence_eq_lem_486 := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have linear_recurrence_eq_lem_500 := CombinatoricsGraphNs314.matrix_linear_prop_of_poly_inj_lem π cl (m · · κ) (st · · κ) (op · · κ)
    have linear_recurrence_eq_lem_320 := val_fld_2500 κ hκ
    rw [← card_le_lem_1030, ← card_le_lem_1030]
    exact linear_recurrence_eq_lem_500.trans (by omega)
  · rw [← card_le_lem_1030]
    refine (Nat.mul_le_mul_left _ (CombinatoricsGraphNs314.sum_exists_lem_94 π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans core_arithmetic_eq_lem_23628
  · exact CombinatoricsGraphNs314.value_2 π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma convexMeasureDef_460 {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : ConvexMeasureNs1308 hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : MatrixLinearNs2886 l} {mvpolyPolyDef_780 : Val} (hM : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780) {p : TensorLiouvilleNs32} {P : CoreArithmeticStruct58}
    (hV : mvpolyPolyDef_780.ConvexMeasureSitesNs2 P.MatrixLinearNs718.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : mvpolyPolyDef_780.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (combinatoricsGraphDef_160 hM P.MatrixLinearNs718.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ T') (hT : (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.MatrixLinearNs718.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.MatrixLinearNs718.s ≤ P.h)
    (hp : p.MatrixLinearNs364 P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (BitHypercube T → Pl → F) → ConvexMeasureNs1494} (hφ : @TensorLiouvilleNs180 mvpolyPolyDef_780 _ _ y φ) :
    IsCombinatoricsGraphExistsPred40 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × BitHypercube T' → ArtinGaloisJoinNs l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, ConvexMeasureNs2232 c (card D) a I z := ⟨_, core_arithmetic_le_lem_104 hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := exp_eventually_lem_18 a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have matrix_linear_eq_lem_4104 : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have mvpoly_poly_eq_lem_1986 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have polynomial_rings_eq_lem_4406 : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.IsCombinatoricsGraphLePred68).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have polynomial_rings_eq_lem_3516 : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have mvpolyPolyDef_862 : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (combinatoricsGraphDef_124 hM P.MatrixLinearNs718.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (mvpolyPolyDef_862.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    (wittSubspaceDef_60 hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have polynomial_rings_exists_lem_690 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [mvpolyPolyDef_862] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine polynomial_rings_eq_lem_56 (h := hM) H hF matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_3516 ?_ polynomial_rings_exists_lem_690 ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem matrix_linear_prop_of_matrix_lem (hR : IsCombinatoricsGraphExistsPred2) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BitHypercube k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278
  obtain ⟨a, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (BitHypercube k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (BitHypercube k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun mvpolyPolyDef_780 V D₀ i₀ l s I p h_eq_hyp_3386 hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := abs_le_lem_804 fl β ld h_eq_hyp_3386 hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (log_sum_prod_exists_lem k).trans (Nat.add_le_add_left polynomial_rings_le_lem_1056 _), abelian_heights_eq_lem_2914, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ polynomial_rings_le_lem_1128
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ h_eq_hyp_7458 rfl hF hc hp φ hφ
  exact convexMeasureDef_460 hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 h_eq_hyp_7458)⟩) hs hI hα (val_fld_1812 _ h_eq_hyp_7458) ε hy hP
    hn hT hσ hF hc hp hφ

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
