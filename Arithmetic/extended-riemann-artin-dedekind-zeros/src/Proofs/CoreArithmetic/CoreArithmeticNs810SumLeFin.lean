module

public import Proofs.ConvexMeasure.CombinatoricsGraphPairNsZmodEqPred4

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def sum_le_of_fin_place_lem_28 {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ :=
  (Finset.univ.toList.map F).foldr add mvpoly_poly_eq_lem_20

private theorem core_arithmetic_prop_lem_676 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : CoreArithmeticNs118 f) (g : Δ ≃ Δ') : CoreArithmeticNs118 (g ∘ f) := by
  intro c
  have h1 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]
      exact (Equiv.eq_symm_apply g).symm)
  rw [h1, ← Fintype.card_congr g]
  exact hf _

private theorem core_arithmetic_prop_of_surj_lem_14 {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] (f : G →+ H) (hf : Function.Surjective f) : CoreArithmeticNs118 f := by
  intro c
  obtain ⟨x₀, hx₀⟩ := hf c
  have h1 : Nat.card {x // f x = c} = Nat.card f.ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by simp [AddMonoidHom.mem_ker, x.2, hx₀]⟩
        invFun := fun y => ⟨y.1 + x₀, by simp [(AddMonoidHom.mem_ker).1 y.2, hx₀]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
  have h2 : f.ker.index = Fintype.card H := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf, AddSubgroup.card_top,
      Nat.card_eq_fintype_card]
  rw [h1, ← h2, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]

def proj {σ : Type} {Q : σ → ℕ} (α : σ) (X : Box Q) : ZMod (Q α) := X α

theorem core_arithmetic_prop_lem_1512 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] (α : σ) :
    CoreArithmeticNs118 (proj (Q := Q) α) := by
  show CoreArithmeticNs118 (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α : Box Q → ZMod (Q α))
  refine core_arithmetic_prop_of_surj_lem_14 _ fun c => ⟨Pi.single α c, by simp⟩

def zmodDef_90 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) :
    ZMod (Q (e.lo π)) :=
  ((e.convexMeasureDef_160 a X' π : ℕ) : ZMod (Q (e.lo π)))

theorem core_arithmetic_prop_lem_2238 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q) (π : Pl) : CoreArithmeticNs118 (zmodDef_90 e (Q := Q) a π) := by
  classical
  have : NeZero a := ⟨by have := ha.1; omega⟩
  have hlo : e.matrix_linear_prop_lem_860 a Q (e.lo π) = Q (e.lo π) / a := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.lo]
  have mvpoly_poly_ideal_exists_lem_42 : e.matrix_linear_prop_lem_860 a Q (e.up π) = a * Q (e.up π) := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.up]
  have coeff_ne_zero_of_val_lem : e.lo π ≠ e.up π := by simp [CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo]
  have hdvd : a ∣ e.matrix_linear_prop_lem_860 a Q (e.up π) := mvpoly_poly_ideal_exists_lem_42 ▸ dvd_mul_right a _
  let h : Box (e.matrix_linear_prop_lem_860 a Q) →+ ZMod (e.matrix_linear_prop_lem_860 a Q (e.lo π)) × ZMod a :=
    (Pi.evalAddMonoidHom (fun β => ZMod (e.matrix_linear_prop_lem_860 a Q β)) (e.lo π)).prod
      ((ZMod.castHom hdvd (ZMod a)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun β => ZMod (e.matrix_linear_prop_lem_860 a Q β)) (e.up π)))
  have hs : Function.Surjective h := by
    rintro ⟨x, r⟩
    refine ⟨Pi.single (e.lo π) x + Pi.single (e.up π) ((r.val : ℕ) : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π))), ?_⟩
    simp [h, coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm]
  let matrixLinearDef_936 : ZMod (e.matrix_linear_prop_lem_860 a Q (e.lo π)) × ZMod a → ZMod (Q (e.lo π)) :=
    fun p => ((a * p.1.val + p.2.val : ℕ) : ZMod (Q (e.lo π)))
  have hQ : Q (e.lo π) / a * a = Q (e.lo π) := Nat.div_mul_cancel (ha.2 π)
  have hinj : Function.Injective matrixLinearDef_936 := by
    rintro ⟨x, r⟩ ⟨x', r'⟩ hxy
    have hx : x.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x
    have hx' : x'.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x'
    have hr : r.val < a := ZMod.val_lt r
    have hr' : r'.val < a := ZMod.val_lt r'
    have hb : ∀ (u v : ℕ), u < Q (e.lo π) / a → v < a → a * u + v < Q (e.lo π) := by
      intro u v hu core_arithmetic_eq_lem_15176
      calc a * u + v < a * (u + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ a * (Q (e.lo π) / a) := Nat.mul_le_mul_left _ hu
        _ = Q (e.lo π) := by rw [Nat.mul_comm]; exact hQ
    have h1 := congrArg ZMod.val hxy
    simp only [matrixLinearDef_936, ZMod.val_natCast, Nat.mod_eq_of_lt (hb _ _ hx hr),
      Nat.mod_eq_of_lt (hb _ _ hx' hr')] at h1
    have e2 : r.val = r'.val := by
      have := congrArg (· % a) h1
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    have e1 : x.val = x'.val := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
      have := congrArg (· / a) h1
      simpa [Nat.mul_add_div ha0, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] using this
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have hcard : Fintype.card (ZMod (e.matrix_linear_prop_lem_860 a Q (e.lo π)) × ZMod a) = Fintype.card (ZMod (Q (e.lo π))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hlo, hQ]
  have hbij : Function.Bijective matrixLinearDef_936 := (Fintype.bijective_iff_injective_and_card matrixLinearDef_936).2 ⟨hinj, hcard⟩
  have h_eq_hyp_9734 : zmodDef_90 e (Q := Q) a π = Equiv.ofBijective matrixLinearDef_936 hbij ∘ h := by
    funext X
    simp only [zmodDef_90, CombinatoricsGraphPairNs.convexMeasureDef_160, Function.comp_apply, Equiv.ofBijective_apply, matrixLinearDef_936, h,
      AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Pi.evalAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [h_eq_hyp_9734]
  exact core_arithmetic_prop_lem_676 (core_arithmetic_prop_of_surj_lem_14 h hs) _

def zmodDef_262 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q) (J' : ∀ α, ConvexMeasureNs1988 w (ZMod (e.matrix_linear_prop_lem_860 a Q α)))
    (h_step_hyp_48312 : ∀ π, ConvexMeasureNs1988 w (ZMod (Q (e.lo π)))) : ConvexMeasureNs1988 w (Box (e.matrix_linear_prop_lem_860 a Q)) :=
  add (sum_le_of_fin_place_lem_28 fun π => add (tensorLiouvilleDef_10 (proj (e.up π)) (core_arithmetic_prop_lem_1512 _) (J' (e.up π)))
      (tensorLiouvilleDef_10 (zmodDef_90 e a π) (core_arithmetic_prop_lem_2238 e ha π) (h_step_hyp_48312 π)))
    (sum_le_of_fin_place_lem_28 fun i => tensorLiouvilleDef_10 (proj (e (Sum.inr i))) (core_arithmetic_prop_lem_1512 _) (J' (e (Sum.inr i))))

open Classical in
def IsCoreArithmeticPropPred88 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) {k : ℕ} (ν : Fin k → ℤ) (a : ℕ) (wi : ℤ) (t : ℝ≥0)
    (sU polynomialRingsDef_94 X Y : ℕ → ℝ → ℝ≥0) (δ₀ : ℝ) : Prop :=
  sc.ω.ConvexMeasureNs2124 (1 / 8) (fun P =>
    ∀ E₁ E₂ : towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
      (Function.Injective fun v => ((ν v : ℤ) : PrimeZmodPrimeStruct P)) → ((a : ℕ) : PrimeZmodPrimeStruct P) ≠ 0 →
      (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : PrimeZmodPrimeStruct P) ≠ 0) →
      ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
        (∀ v, z (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
          t • (w.cone_2 P sc.n sU (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
            w.cone_2 P sc.n polynomialRingsDef_94 E₂)) →
        dist (((k : ℝ≥0) * t)⁻¹ • convexMeasureDef_844 (P : ℕ)
            (Finset.univ.image fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z
            ((((wi : ℤ) : PrimeZmodPrimeStruct P) + ((a : ℕ) : PrimeZmodPrimeStruct P)⁻¹ : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
          (w.cone_2 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
              (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.cone_2 P sc.n Y E₂) ≤ δ₀)

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810
