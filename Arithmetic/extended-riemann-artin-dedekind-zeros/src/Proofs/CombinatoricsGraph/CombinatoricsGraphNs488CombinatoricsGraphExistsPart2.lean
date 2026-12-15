module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs488CombinatoricsGraphIffPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

def IsCombinatoricsGraphExistsPred32 (N v h s a : ℕ) {X : Type} (P : (X → F) → ConvexMeasureNs1494) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, AbelianHeightsNs16 (fun p => matrixDef_726 fun b => x (p, matrix_linear_eventually_of_submodule_lem_4 b)) (σ x)) ∧ CoreArithmeticNs3448 s a (combinatoricsGraphDef_24 σ) P

lemma combinatorics_graph_prop_lem_634 {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    IsCombinatoricsGraphExistsPred32 N v h (N * (5 * (h + τ) + 3)) (N * τ)
      (CoreArithmeticInjNs2 (J := Fin (2 * N)) (WittSubspaceNs754 := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ matrix_linear_eventually_of_submodule_lem_4 hI core_arithmetic_eq_lem_15176 => combinatorics_graph_eq_lem_2166 matrix_linear_eventually_of_submodule_lem_4 hI hN core_arithmetic_eq_lem_15176

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → ConvexMeasureNs1494}
  {P₂ : (X₂ → F) → ConvexMeasureNs1494}

def combinatoricsGraphDef_164 (σ : (CoreArithmeticNs226 (2 ^ h + B) β × CombinatoricsGraphNs544 L h Kv → F) → Equiv.Perm (CoreArithmeticNs226 (2 ^ h + B) β))
    (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (y : MatrixLinearNs1568 G (2 ^ h + B) β × CombinatoricsGraphNs544 L h Kv) : F :=
  combinatoricsGraphDef_24 σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def combinatoricsGraphDef_454 {W : Type} (a : MatrixLinearNs1568 G B β × W → F) (z : AbelianHeightsNs314 G B × Fin (β + 1) × W) : F :=
  a (toLex (z.1, z.2.1), z.2.2)

def combinatoricsGraphDef_154 {W : Type} (π : (AbelianHeightsNs314 G B × Fin (β + 1) × W → F) → Equiv.Perm (AbelianHeightsNs314 G B))
    (a : MatrixLinearNs1568 G B β × W → F)
    (y : MatrixLinearNs1568 G B β × W) : F := combinatoricsGraphDef_24 π (combinatoricsGraphDef_454 a) (y.1.1, y.1.2, y.2)

lemma combinatorics_graph_prop_lem_438 {σ : (CoreArithmeticNs226 (2 ^ h + B) β × CombinatoricsGraphNs544 L h Kv → F) → Equiv.Perm (CoreArithmeticNs226 (2 ^ h + B) β)}
    (H : CoreArithmeticNs3448 s₁ a₁ (combinatoricsGraphDef_24 σ) P₁) :
    CoreArithmeticNs3448 ((G + 1) * s₁) ((G + 1) * a₁) (combinatoricsGraphDef_164 (G := G) σ) (core_arithmetic_exists_lem_400 (Fin (G + 1)) P₁) := by
  refine ((H.sum_prod_mem_of_mvpoly_poly_lem (Fin (G + 1))).comp (fun x q => q.2.elim (ext (fun i => x (.inl i)) q.1)
    fun p => x (.inr (toLex (toLex (q.1, p.1.1), p.1.2), p.2))) ?_).congr (fun x => ?_)
    |>.mono (by simp) (by simp)
  · rintro ⟨g, y | p⟩
    exacts [(combinatorics_graph_eq_lem_3602 g y).core_arithmetic_eq_lem_22754 _, .polynomialRingsDef_42 _]
  simp only [core_arithmetic_exists_lem_400, prod_eq_lem_438]
  exact core_arithmetic_eq_lem_7614 ⟨fun h g => funext fun k => congrFun h _,
    fun h => funext fun y => congrFun (h y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma combinatorics_graph_prop_lem_1538 {W : Type} {π : (AbelianHeightsNs314 G B × Fin (β + 1) × W → F) → Equiv.Perm (AbelianHeightsNs314 G B)}
    (H : CoreArithmeticNs3448 s₂ a₂ (combinatoricsGraphDef_24 π) P₂) : CoreArithmeticNs3448 s₂ a₂ (combinatoricsGraphDef_154 π) P₂ :=
  (H.comp (fun x => x ∘ Sum.map (fun z => (toLex (z.1, z.2.1), z.2.2))
    fun z => (toLex (z.1, z.2.1), z.2.2)) fun _ => .polynomialRingsDef_42 _).congr fun x =>
    core_arithmetic_eq_lem_7614 ⟨fun h => funext fun k => congrFun h _,
      fun h => funext fun y => congrFun h (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma combinatorics_graph_le_lem_1240 (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option]
  gcongr <;> omega

lemma combinatorics_graph_le_lem_2974 (H₁ : IsCombinatoricsGraphExistsPred32 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : IsCombinatoricsGraphExistsPred32 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) → ConvexMeasureNs1494,
      CoreArithmeticNs1548 (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (core_arithmetic_exists_lem_400 (Fin r) (mvpoly_poly_eq_lem_28 (core_arithmetic_exists_lem_400 (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, MatrixLinearNs42 (r ≤ ·.1.1) x.curry → Φ x = propIndicator (CoreArithmeticNs3844 x.curry) := by
  induction r with
  | zero =>
    intro _ B hB
    obtain ⟨Φ, p, sg, e⟩ := core_arithmetic_eq_lem_12326 (I := MatrixLinearNs1568 G B β) (WittSubspaceNs754 := Fin L × Fin h) (Kv := Kv)
    refine ⟨Φ, (CoreArithmeticNs1548.convexMeasureDef_16 p sg fun _ => Fin.prod_univ_zero _).mono ?_ (Nat.zero_le _),
      fun x hx => e x (by simpa using hx)⟩
    have := combinatorics_graph_le_lem_1240 (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option] at this ⊢
    linarith
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hΦ⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hσ⟩ := H₁ (CoreArithmeticNs226 (2 ^ h + B) β) (CombinatoricsGraphNs544 L h Kv) (fun c => .inl (⟨r, hr⟩, c))
      (by simp; first | omega | (gcongr <;> omega)) (by simp; omega)
    obtain ⟨π, hp, hπ⟩ := H₂ (AbelianHeightsNs314 G (2 ^ h + B)) (Fin (β + 1) × CombinatoricsGraphNs544 L h Kv)
      (fun c => (.last β, .inl (⟨r, hr⟩, c))) (by simp; first | omega | (gcongr <;> omega))
      (by simp; first | omega | (gcongr <;> omega))
    refine ⟨_, ((combinatorics_graph_prop_lem_438 (G := G) hσ).use ((combinatorics_graph_prop_lem_1538 hπ).use hL)).convex_measure_eq_lem_18.computable_eq_lem_6.mono
      (by linarith)
      (by linarith [combinatorics_graph_le_lem_1240 (G := G) (B := 2 ^ h + B) (β := β) (n := n) hb (by omega)]),
      fun x hx => ?_⟩
    have P : bitonicNetworkValid ⟨r, hr⟩ x (fun g => σ (ext x g))
      (fun u i => (combinatoricsGraphDef_164 σ x).curry (toLex (u, i))) (π (combinatoricsGraphDef_454 (combinatoricsGraphDef_164 σ x))) :=
      ⟨fun g => hs (ext x g), fun _ _ _ => rfl, hp (combinatoricsGraphDef_454 (combinatoricsGraphDef_164 σ x))⟩
    exact (hΦ (combinatoricsGraphDef_154 π (combinatoricsGraphDef_164 σ x)) (P.spec.2 hx)).trans (core_arithmetic_eq_lem_7614 P.spec.1)

variable {J WittSubspaceNs754 : Type} [Fintype J] [Fintype WittSubspaceNs754]

def core_arithmetic_le_lem_6086 (f : MatrixLinearNs1568 G B β → Option J) (f' : Fin L × Fin h → Option WittSubspaceNs754)
    (x : J × (WittSubspaceNs754 ⊕ Kv) ⊕ Unit → F)
    (y : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma combinatorics_graph_prop_lem_980 (f : MatrixLinearNs1568 G B β → Option J) (f' : Fin L × Fin h → Option WittSubspaceNs754)
    (y : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv) :
    LinearRecurrenceNs152 (core_arithmetic_le_lem_6086 f f' · y) := by
  obtain ⟨p, t | _ | k⟩ := y <;> simp only [core_arithmetic_le_lem_6086, Sum.elim_inl, Sum.elim_inr] <;> cases f p <;>
    try cases f' t
  all_goals first | exact .const 0 | exact .const 1 | exact .polynomialRingsDef_42 _

lemma combinatorics_graph_eq_of_surj_lem_2 {f : MatrixLinearNs1568 G B β → Option J} {f' : Fin L × Fin h → Option WittSubspaceNs754}
    (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (WittSubspaceNs754 ⊕ Kv) → F) :
    propIndicator (CoreArithmeticNs3844 (core_arithmetic_le_lem_6086 f f' (Sum.elim x 0)).curry) = Deduction x := by
  refine core_arithmetic_eq_lem_7614 ⟨fun H i j e k => ?_, fun H p q hp hq e k => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    simpa [core_arithmetic_le_lem_6086, hp, hq] using H p q (by simp [core_arithmetic_le_lem_6086, hp]) (by simp [core_arithmetic_le_lem_6086, hq])
      (fun t => by simp [core_arithmetic_le_lem_6086, hp, hq, e]) (some k)
  rcases hi : f p with _ | i <;> rcases hj : f q with _ | j <;> simp [core_arithmetic_le_lem_6086, hi, hj] at hp hq ⊢
  rcases k with _ | k
  · rfl
  refine H i j (fun t => ?_) k
  obtain ⟨u, hu⟩ := hf' (some t)
  simpa [core_arithmetic_le_lem_6086, hi, hj, hu] using e u

lemma combinatorics_graph_prop_lem_786 (H₁ : IsCombinatoricsGraphExistsPred32 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : IsCombinatoricsGraphExistsPred32 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (matrix_eq_zero_lem_168 : card J ≤ (G + 1) * (B + 1) * (β + 1)) (core_arithmetic_eq_lem_15176 : card WittSubspaceNs754 + 1 ≤ L * h)
    (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    CoreArithmeticNs1548 (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂)))
      (Deduction (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (core_arithmetic_exists_lem_400 (Fin L) (mvpoly_poly_eq_lem_28 (core_arithmetic_exists_lem_400 (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, hL, hΦ⟩ := combinatorics_graph_le_lem_2974 H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := MatrixLinearNs1568 G B β)
    (by simpa using matrix_eq_zero_lem_168)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option WittSubspaceNs754) (β := Fin L × Fin h)
    (by simpa using core_arithmetic_eq_lem_15176)
  exact (hL.mvpoly_poly_coeff_eq_lem (core_arithmetic_le_lem_6086 (Function.partialInv e) (Function.invFun e'))
    (combinatorics_graph_prop_lem_980 _ _)).congr fun x => ((hΦ _ fun _ _ _ _ _ _ _ _ _ t ht =>
      (Nat.not_le.2 t.1.2 ht).elim).trans (combinatorics_graph_eq_of_surj_lem_2 (fun j => ⟨e j, Function.partialInv_left
        e.injective j⟩) (Function.invFun_surjective e'.injective) x)).symm

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
