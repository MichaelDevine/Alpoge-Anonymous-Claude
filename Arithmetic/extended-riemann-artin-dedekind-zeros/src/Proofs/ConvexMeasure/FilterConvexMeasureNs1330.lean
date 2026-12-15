module

public import Proofs.ConvexMeasure.FilterMatrixLinearNs1586
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

structure ConvexMeasureNs1330 (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) : Prop where
  exp_eventually_lem_18 : ConvexMeasureNs326 c sc g
  matrix_linear_mem_of_mvpoly_poly_lem_134 : (g.β * sc.T) ^ c ≤ sc.G
  prop_fld_1558 : sc.G ^ c ≤ sc.ω.Λ
  polynomial_rings_exists_lem_300 : ConvexMeasureNs1482.IsTendstoEqPred20 sc

def convexMeasureDef_156 {κ m : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) : Finset (MatrixLinearNs1586 κ m → ℤ) :=
  E.map (Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.toEmbedding

abbrev MatrixLinearNs796 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) : Type := ∀ α : MatrixLinearNs1586 κ m, ZMod (Q α.2)

def ConvexMeasureNs1216 {m : ℕ} (K : ℝ) (Q : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin (m + 1), ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
    ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K ≤ Q i

def combinatorics_graph_eq_lem_26 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) (B : MatrixLinearNs796 (κ := κ) Q) : MatrixLinearNs796 (κ := κ) Q := fun α =>
  B α + (((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l),
    ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ)) : ℤ) : ZMod (Q α.2))

theorem bij_prop_lem_62 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) :
    Function.Bijective (combinatorics_graph_eq_lem_26 (κ := κ) (Q := Q) a) := by
  have hS : ∀ (B B' : MatrixLinearNs796 (κ := κ) Q) (α : MatrixLinearNs1586 κ m), (∀ β : MatrixLinearNs1586 κ m, α.2 < β.2 → B β = B' β) →
      combinatorics_graph_eq_lem_26 a B α - B α = combinatorics_graph_eq_lem_26 a B' α - B' α := by
    intro B B' α h
    simp only [combinatorics_graph_eq_lem_26, add_sub_cancel_left]
    refine congrArg (fun z : ℤ => (z : ZMod (Q α.2))) (Finset.sum_congr rfl fun l hl => ?_)
    rw [h (α.1, l) (Finset.mem_filter.mp hl).2]
  have inj : Function.Injective (combinatorics_graph_eq_lem_26 (κ := κ) (Q := Q) a) := by
    intro B B' h
    have key : ∀ k : ℕ, ∀ α : MatrixLinearNs1586 κ m, m + 1 ≤ (α.2 : ℕ) + k → B α = B' α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        have e := hS B B' α fun β hβ => ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega)
        rw [h] at e
        exact sub_right_injective e
    funext α
    exact key (m + 1) α (by omega)
  have surj : Function.Surjective (combinatorics_graph_eq_lem_26 (κ := κ) (Q := Q) a) := by
    intro C
    let T : MatrixLinearNs796 (κ := κ) Q → MatrixLinearNs796 (κ := κ) Q := fun B α => C α - (combinatorics_graph_eq_lem_26 a B α - B α)
    have hT : ∀ k : ℕ, ∀ α : MatrixLinearNs1586 κ m, m + 1 ≤ (α.2 : ℕ) + k →
        T^[k] (T 0) α = T^[k] (0 : MatrixLinearNs796 (κ := κ) Q) α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (C α - ·) (hS (T^[k] (T 0)) (T^[k] 0) α fun β hβ =>
          ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega))
    have hfix : T (T^[m + 1] 0) = T^[m + 1] 0 := by
      rw [(Function.iterate_succ_apply' T (m + 1) 0).symm.trans (Function.iterate_succ_apply T (m + 1) 0)]
      funext α
      exact hT (m + 1) α (by omega)
    obtain ⟨X, hX⟩ : ∃ X, T X = X := ⟨_, hfix⟩
    refine ⟨X, funext fun α => ?_⟩
    have h1 : C α - (combinatorics_graph_eq_lem_26 a X α - X α) = X α := congrFun hX α
    linear_combination -h1
  exact ⟨inj, surj⟩

def bijZmodDef {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (B : MatrixLinearNs796 (κ := κ) Q) : ∀ α : MatrixLinearNs1586 κ m, ZMod (Q (Fin.rev α.2)) :=
  fun α => B (α.1, Fin.rev α.2)

theorem bij_zmod_eq_lem_4 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} : Function.Bijective (bijZmodDef (κ := κ) (Q := Q)) := by
  exact (Equiv.piCongrLeft' (fun α : MatrixLinearNs1586 κ m => ZMod (Q α.2))
    ((Equiv.refl (Fin κ)).prodCongr Fin.revPerm)).bijective

theorem matrix_linear_eq_of_bij_lem {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f : Γ' → Γ} (hf : Function.Bijective f) :
    CoreArithmeticNs118 f := by
  intro c
  have h1 : Nat.card {a // f a = c} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (hf.1 (x.2.trans y.2.symm))⟩,
      ⟨⟨_, (hf.2 c).choose_spec⟩⟩⟩
  rw [h1, one_mul]
  exact (Fintype.card_of_bijective hf).symm

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def convexMeasureDef_134 {sc : CoreArithmeticNs3364} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) : Node2 → ConvexMeasureNs1988 w (MatrixLinearNs796 (κ := κ) Q)
  | some b => PolynomialRingsNs52.tensorLiouvilleDef_10 (combinatorics_graph_eq_lem_26 b) (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 b))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => ConvexMeasureNs1988.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988)
  | none => PolynomialRingsNs52.tensorLiouvilleDef_10 bijZmodDef (matrix_linear_eq_of_bij_lem bij_zmod_eq_lem_4)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => ConvexMeasureNs1988.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J (Fin.rev α.2)).toArtinGaloisNs814.toConvexMeasureNs1988)

def convexMeasureDef_326 {κ m N : ℕ} {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} (c : ℤ) (B : MatrixLinearNs796 (κ := κ) Q)
    (x : MatrixLinearNs2330 𝓔 N) : MatrixLinearNs796 (κ := κ) Q :=
  fun α => B α + ((c * convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (Q α.2))

theorem convex_measure_prop_lem_1638 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] :
    CoreArithmeticNs118 fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N => convexMeasureDef_326 1 p.1 p.2 := by
  intro c
  have e : {p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N // convexMeasureDef_326 1 p.1 p.2 = c} ≃ MatrixLinearNs2330 𝓔 N :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(fun α => c α - ((1 * convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (Q α.2)), x), by
        funext α
        exact sub_add_cancel (c α) _⟩
      left_inv := fun p => by
        obtain ⟨⟨B, x⟩, hp⟩ := p
        subst hp
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        exact add_sub_cancel_right (B α) _
      right_inv := fun x => rfl }
  have h1 : Nat.card {p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N // convexMeasureDef_326 1 p.1 p.2 = c} = Fintype.card (MatrixLinearNs2330 𝓔 N) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact (congrArg (· * Fintype.card (MatrixLinearNs796 (κ := κ) Q)) h1).trans
    ((mul_comm _ _).trans (Fintype.card_prod (MatrixLinearNs796 (κ := κ) Q) (MatrixLinearNs2330 𝓔 N)).symm)

def IsPolynomialRingsLtPred96 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (J : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (Q α.2))) : ConvexMeasureNs1988 w (MatrixLinearNs2330 𝓔 N) :=
  ConvexMeasureNs1988.proj (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst
    (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N => convexMeasureDef_326 1 p.1 p.2) convex_measure_prop_lem_1638 (ConvexMeasureNs1988.coreArithmeticDef_34 J)))

structure ConvexMeasureNs2232 (C c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ) :
    Prop where
  ε_pos : 0 < ε
  card_le_lem_534 : ε ≤ 1 / 10
  prop_fld_1322 : g.η ≤ 1 / 10
  prop_fld_498 : κ = ⌈ε⁻¹ ^ 2⌉₊
  r_le_n : r ≤ sc.n
  prop_fld_1336 : 1 ≤ m
  prop_fld_800 : m ≤ r
  r_le : (r : ℝ) ≤ Θ
  val_fld_5624 : (κ : ℝ) ≤ Θ
  prop_fld_1544 : ε⁻¹ ≤ Θ
  log_le_fld_64 : Real.log sc.Y ≤ Θ
  core_arithmetic_le_lem_686 : 100 ≤ Θ
  core_arithmetic_le_lem_4586 : (C : ℝ) ≤ Θ
  prop_fld_538 : Θ ^ c ≤ sc.T
  submodule_le_lem_178 : kl ≤ i₀
  prop_fld_540 : i₀ + val_fld_1420 ≤ g.K
  val_fld_4342 : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))
  log_eq_fld_2 : val_fld_1420 = ⌈Real.log 2 / g.η⌉₊
  core_arithmetic_ne_lem_212 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊
  convex_measure_le_lem_1188 : ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N
  log_le_fld_50 : Real.log N ≤ Θ

end ArtinDedekindLSeries.Filter
