module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisLt
public import Proofs.CoreArithmetic.FieldZmodEq1158

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

namespace CombinatoricsGraphNs512

abbrev IsComplexAnalyticLtPred2 : Type :=
  ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) × convexMeasureDef_696 D G.B₀ × convexMeasureDef_696 D G.PolynomialRingsNs134 × (Fin G.N → convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀)

def proj (k : ℕ) (hk : k < G.n) : IsComplexAnalyticLtPred2 G →+ convexMeasureDef_696 D (G.CoreArithmeticNs3984 k) × ZmodStruct30 G k × ZmodStruct56 G k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surj_ne_lem (k : ℕ) (hk : k < G.n) : Function.Surjective (proj G k hk) := by
  rintro ⟨x, linear_recurrence_eq_lem_96, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin G.n => if h : (i : ℕ) < k then linear_recurrence_eq_lem_96 ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have coeff_ne_zero_of_val_lem : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne coeff_ne_zero_of_val_lem, a.2]
  · funext a
    have coeff_ne_zero_of_val_lem : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne coeff_ne_zero_of_val_lem, h2, a.2]

theorem core_arithmetic_lt_lem_724 {a : ℕ} (ha : a < G.n) : MatrixLinearNs1134 (G.X a) := by
  let f : IsComplexAnalyticLtPred2 G →+ convexMeasureDef_696 D (G.CoreArithmeticNs3984 a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine G.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 f fun x =>
    ⟨(Function.update (0 : (k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem core_arithmetic_eq_lem_18450 : MatrixLinearNs1134 G.R := by
  let f : IsComplexAnalyticLtPred2 G →+ convexMeasureDef_696 D G.PolynomialRingsNs134 :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact G.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem combinatorics_graph_lt_lem_582 {k j : ℕ} (h : j < k) : G.IsCoreArithmeticLtPred26 k j = fun ω => core_arithmetic_iff_lem_206 b (G.X j ω) := by
  rw [CoreArithmeticNs3528.IsCoreArithmeticLtPred26, if_pos h]

theorem combinatorics_graph_lt_lem_26 {k j : ℕ} (h : ¬ j < k) : G.IsCoreArithmeticLtPred26 k j = G.matrix_linear_mem_of_mvpoly_poly_lem_134 j := by
  rw [CoreArithmeticNs3528.IsCoreArithmeticLtPred26, if_neg h]

theorem combinatorics_graph_ne_lem_8 (c₀ : ℤ) {k j : ℕ} (h : j < k) : G.IsCoreArithmeticLtPred8 c₀ k j = fun ω => core_arithmetic_iff_lem_206 b (G.X j ω) := by
  rw [CoreArithmeticNs3528.IsCoreArithmeticLtPred8, if_pos h]

theorem combinatorics_graph_eq_lem_5954 (c₀ : ℤ) {k j : ℕ} (h : ¬ j < k) (h' : j ≠ G.n) :
    G.IsCoreArithmeticLtPred8 c₀ k j = G.small (G.coreArithmeticDef_1846 c₀) j := by
  rw [CoreArithmeticNs3528.IsCoreArithmeticLtPred8, if_neg h, if_neg h']

theorem combinatorics_graph_eq_lem_2982 (c₀ : ℤ) {k : ℕ} (h : ¬ G.n < k) : G.IsCoreArithmeticLtPred8 c₀ k G.n = fun ω => core_arithmetic_iff_lem_206 b (G.R ω) := by
  rw [CoreArithmeticNs3528.IsCoreArithmeticLtPred8, if_neg h, if_pos rfl]

theorem combinatorics_graph_eq_lem_554 {k : ℕ} (a : Fin k) : absZmodDef_2 G k (.inl a) = G.X a := by
  funext ω
  show zmodDef_370 b (G.CoreArithmeticNs3984 a) (G.IsCoreArithmeticLtPred26 k a ω) = G.X a ω
  rw [combinatorics_graph_lt_lem_582 G a.2]
  exact zmod_eq_lem_198 b _

theorem combinatorics_graph_eq_lem_944 (c₀ : ℤ) {k : ℕ} (a : Fin k) : absZmodDef_38 G c₀ k (.inl a) = G.X a := by
  funext ω
  show zmodDef_370 b (G.CoreArithmeticNs3984 a) (G.IsCoreArithmeticLtPred8 c₀ k a ω) = G.X a ω
  rw [combinatorics_graph_ne_lem_8 G c₀ a.2]
  exact zmod_eq_lem_198 b _

theorem combinatorics_graph_eq_lem_3356 {Γ : Type} {q : ℕ} {V : towerBound → 𝓞 L} {Z : towerBound → Γ} (h : IsConvexMeasureEqPred184 V Z) :
    IsConvexMeasureEqPred184 (fun ω => zmodDef_370 b q (V ω)) Z :=
  fun ω ω' e => by simp only [h ω ω' e]

theorem combinatorics_graph_eq_lem_6130 {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : towerBound → 𝓞 L}
    (hV : MatrixLinearNs1134 (fun ω => zmodDef_370 b q (V ω))) : MatrixLinearNs1134 (fun ω => zmodDef_370 b q' (V ω)) := by
  subst h
  exact hV

theorem combinatorics_graph_lt_lem_622 {q q' : ℕ} (h : q = q') (t : 𝓞 L) : core_arithmetic_iff_lem_206 b (zmodDef_370 b q t) = core_arithmetic_iff_lem_206 b (zmodDef_370 b q' t) := by
  subst h
  rfl

theorem combinatorics_graph_prop_lem_464 {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    IsConvexMeasureEqPred184 (G.IsCoreArithmeticLtPred26 k (k + 1 + j)) (high G k) := by
  have hj := j.2
  rw [combinatorics_graph_lt_lem_26 G (by omega)]
  intro ω ω' e
  refine G.core_arithmetic_le_lem_1174 (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
  · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
  · exact congrArg Prod.fst (congrArg Prod.snd e)

theorem combinatorics_graph_prop_lem_1250 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    IsConvexMeasureEqPred184 (G.IsCoreArithmeticLtPred8 c₀ k (k + 1 + j)) (high G k) := by
  have hj := j.2
  by_cases ht : k + 1 + (j : ℕ) = G.n
  · rw [ht, combinatorics_graph_eq_lem_2982 G c₀ (by omega)]
    intro ω ω' e
    show core_arithmetic_iff_lem_206 b (G.R ω) = core_arithmetic_iff_lem_206 b (G.R ω')
    rw [show G.R ω = G.R ω' from congrArg Prod.snd (congrArg Prod.snd e)]
  · rw [combinatorics_graph_eq_lem_5954 G c₀ (by omega) ht]
    intro ω ω' e
    refine G.core_arithmetic_le_lem_1280 c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
    · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
    · exact (congrArg Prod.snd (congrArg Prod.snd e) : G.R ω = G.R ω')

theorem combinatorics_graph_le_lem_890 : 0 < G.S * G.u * G.B₀ * G.PolynomialRingsNs134 :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.core_arithmetic_lt_lem_826)
    (Nat.pos_of_ne_zero (NeZero.ne _))

theorem combinatorics_graph_le_lem_1582 (i : ℕ) : G.CoreArithmeticNs3984 i ≤ G.S * G.u * G.B₀ * G.PolynomialRingsNs134 := by
  have h1 : (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega
  show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀ ≤
    (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e * G.B₀ * G.PolynomialRingsNs134
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem combinatorics_graph_le_lem_2898 : G.B₀ * G.PolynomialRingsNs134 ≤ G.S * G.u * G.B₀ * G.PolynomialRingsNs134 := by
  have h1 : 1 ≤ G.S := pow_pos G.q₀.2.pos _
  have h2 : 1 ≤ G.u := pow_pos G.q₀.2.pos _
  calc G.B₀ * G.PolynomialRingsNs134 = 1 * 1 * G.B₀ * G.PolynomialRingsNs134 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl) le_rfl

theorem card_le_lem_1122 (p : Fin G.n → Prop) [DecidablePred p] :
    Fintype.card ((a : {i : Fin G.n // p i}) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 a.1)) ≤
      (G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ (Fintype.card D * Fintype.card {i : Fin G.n // p i}) := by
  rw [Fintype.card_pi]
  calc ∏ a : {i : Fin G.n // p i}, Fintype.card (convexMeasureDef_696 D (G.CoreArithmeticNs3984 a.1))
      ≤ ∏ _a : {i : Fin G.n // p i}, (G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ Fintype.card D :=
        Finset.prod_le_prod' fun a _ => by
          rw [Fintype.card_fun, ZMod.card]
          exact Nat.pow_le_pow_left (combinatorics_graph_le_lem_1582 G _) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem card_le_lem_938 :
    Fintype.card (convexMeasureDef_696 D G.B₀) * Fintype.card (convexMeasureDef_696 D G.PolynomialRingsNs134) ≤ (G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (combinatorics_graph_le_lem_2898 G) _

end CombinatoricsGraphNs512

theorem artin_galois_eq_lem_598 {k : ℕ} (hk : k < G.n) : MatrixLinearNs1134 (fun ω => (G.X k ω, low G k ω, high G k ω)) :=
  G.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 (CombinatoricsGraphNs512.proj G k hk) (CombinatoricsGraphNs512.surj_ne_lem G k hk))

theorem combinatorics_graph_eq_lem_3064 {k : ℕ} (hk : k < G.n) (a : Fin k) : IsConvexMeasureEqPred184 (absZmodDef_2 G k (.inl a)) (low G k) := by
  have ha := a.2
  rw [CombinatoricsGraphNs512.combinatorics_graph_eq_lem_554]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem combinatorics_graph_prop_lem_1664 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (a : Fin k) :
    IsConvexMeasureEqPred184 (absZmodDef_38 G c₀ k (.inl a)) (low G k) := by
  have ha := a.2
  rw [CombinatoricsGraphNs512.combinatorics_graph_eq_lem_944]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem combinatorics_graph_lt_lem_632 {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) : IsConvexMeasureEqPred184 (absZmodDef_2 G k (.inr j)) (high G k) := by
  unfold absZmodDef_2
  exact CombinatoricsGraphNs512.combinatorics_graph_eq_lem_3356 (CombinatoricsGraphNs512.combinatorics_graph_prop_lem_464 G hk j)

theorem combinatorics_graph_prop_lem_708 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    IsConvexMeasureEqPred184 (absZmodDef_38 G c₀ k (.inr j)) (high G k) := by
  unfold absZmodDef_38
  exact CombinatoricsGraphNs512.combinatorics_graph_eq_lem_3356 (CombinatoricsGraphNs512.combinatorics_graph_prop_lem_1250 G c₀ hk j)

theorem abs_eq_lem_1196 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : MatrixLinearNs1134 (absZmodDef_2 G k γ) := by
  rcases γ with a | j
  · rw [CombinatoricsGraphNs512.combinatorics_graph_eq_lem_554]
    exact CombinatoricsGraphNs512.core_arithmetic_lt_lem_724 G (by have := a.2; omega)
  · have hj := j.2
    show MatrixLinearNs1134 (fun ω => zmodDef_370 b (G.M (k + 1 + j)) (G.IsCoreArithmeticLtPred26 k (k + 1 + j) ω))
    rw [CombinatoricsGraphNs512.combinatorics_graph_lt_lem_26 G (by omega)]
    exact G.core_arithmetic_le_lem_5482 (by omega)

theorem combinatorics_graph_prop_lem_312 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    MatrixLinearNs1134 (absZmodDef_38 G c₀ k γ) := by
  rcases γ with a | j
  · rw [CombinatoricsGraphNs512.combinatorics_graph_eq_lem_944]
    exact CombinatoricsGraphNs512.core_arithmetic_lt_lem_724 G (by have := a.2; omega)
  · have hj := j.2
    unfold absZmodDef_38
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · refine CombinatoricsGraphNs512.combinatorics_graph_eq_lem_6130 (q := G.CoreArithmeticNs3984 (k + 1 + j)) (by simp [IsAbsZmodLtPred, IsArtinGaloisLtPred2, ht]) ?_
      show MatrixLinearNs1134 (fun ω => zmodDef_370 b (G.CoreArithmeticNs3984 (k + 1 + j)) (G.IsCoreArithmeticLtPred8 c₀ k (k + 1 + j) ω))
      rw [CombinatoricsGraphNs512.combinatorics_graph_eq_lem_5954 G c₀ (by omega) (by omega)]
      exact G.core_arithmetic_eq_lem_3608 hc ht
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      refine CombinatoricsGraphNs512.combinatorics_graph_eq_lem_6130 (q :=           G.PolynomialRingsNs134) (by simp [IsAbsZmodLtPred, IsArtinGaloisLtPred2, ht]) ?_
      show MatrixLinearNs1134 (fun ω => zmodDef_370 b G.PolynomialRingsNs134 (G.IsCoreArithmeticLtPred8 c₀ k (k + 1 + j) ω))
      rw [hn, CombinatoricsGraphNs512.combinatorics_graph_eq_lem_2982 G c₀ (by       omega)]
      simp only [zmod_eq_lem_198]
      exact CombinatoricsGraphNs512.core_arithmetic_eq_lem_18450 G

theorem combinatorics_graph_eq_lem_5984 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => core_arithmetic_iff_lem_206 b (absZmodDef_2 G k γ ω)) = G.IsCoreArithmeticLtPred26 k (IsArtinGaloisLtPred2 G k γ) := by
  rcases γ with a | j
  · funext ω
    show core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 a) (G.IsCoreArithmeticLtPred26 k a ω)) = G.IsCoreArithmeticLtPred26 k a ω
    rw [CombinatoricsGraphNs512.combinatorics_graph_lt_lem_582 G a.2]
    exact congrArg (core_arithmetic_iff_lem_206 b) (zmod_eq_lem_198 b _)
  · have hj := j.2
    show (fun ω => core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M (k + 1 + j)) (G.IsCoreArithmeticLtPred26 k (k + 1 + j) ω))) = G.IsCoreArithmeticLtPred26 k (k + 1 + j)
    rw [CombinatoricsGraphNs512.combinatorics_graph_lt_lem_26 G (by omega)]
    exact G.core_arithmetic_le_lem_558 (by omega)

theorem combinatorics_graph_eq_lem_5888 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => core_arithmetic_iff_lem_206 b (absZmodDef_38 G c₀ k γ ω)) = G.IsCoreArithmeticLtPred8 c₀ k (IsArtinGaloisLtPred2 G k γ) := by
  rcases γ with a | j
  · funext ω
    show core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 a) (G.IsCoreArithmeticLtPred8 c₀ k a ω)) = G.IsCoreArithmeticLtPred8 c₀ k a ω
    rw [CombinatoricsGraphNs512.combinatorics_graph_ne_lem_8 G c₀ a.2]
    exact congrArg (core_arithmetic_iff_lem_206 b) (zmod_eq_lem_198 b _)
  · have hj := j.2
    funext ω
    show core_arithmetic_iff_lem_206 b (zmodDef_370 b (IsAbsZmodLtPred G k (.inr j)) (G.IsCoreArithmeticLtPred8 c₀ k (k + 1 + j) ω)) = G.IsCoreArithmeticLtPred8 c₀ k (k + 1 + j) ω
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [CombinatoricsGraphNs512.combinatorics_graph_lt_lem_622 (q' := G.CoreArithmeticNs3984 (k + 1 + j)) (by simp [IsAbsZmodLtPred, ht]),
        CombinatoricsGraphNs512.combinatorics_graph_eq_lem_5954 G c₀ (by omega) (by omega)]
      exact congrFun (G.core_arithmetic_eq_lem_14672 hc ht) ω
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      rw [CombinatoricsGraphNs512.combinatorics_graph_lt_lem_622 (q' := G.PolynomialRingsNs134)  (by simp [IsAbsZmodLtPred, ht]), hn,
        CombinatoricsGraphNs512.combinatorics_graph_eq_lem_2982 G c₀ (by omega)]
      exact congrArg (core_arithmetic_iff_lem_206 b) (zmod_eq_lem_198 b (G.R ω))

theorem card_le_lem_76 (k : ℕ) :
    Fintype.card (ZmodStruct30 G k) ≤ (G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // (i : ℕ) < k} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  exact (CombinatoricsGraphNs512.card_le_lem_1122 G (fun i => (i : ℕ) < k)).trans
    (Nat.pow_le_pow_right (CombinatoricsGraphNs512.combinatorics_graph_le_lem_890 G) (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _))))

theorem card_le_lem_754 (k : ℕ) :
    Fintype.card (ZmodStruct56 G k) ≤ (G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ (Fintype.card D * (G.n + 1)) := by
  have hA := CombinatoricsGraphNs512.card_le_lem_1122 G (fun i => k < (i : ℕ))
  have hc : Fintype.card {i : Fin G.n // k < (i : ℕ)} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc _ ≤ (G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ (Fintype.card D * Fintype.card {i : Fin G.n // k < (i : ℕ)}) *
        (G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ Fintype.card D := Nat.mul_le_mul hA (CombinatoricsGraphNs512.card_le_lem_938 G)
    _ = (G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ (Fintype.card D * (Fintype.card {i : Fin G.n // k < (i : ℕ)} + 1)) := by
        rw [← pow_add, mul_add, mul_one]
    _ ≤ _ := Nat.pow_le_pow_right (CombinatoricsGraphNs512.combinatorics_graph_le_lem_890 G) (Nat.mul_le_mul_left _ (by omega))

end AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2200
