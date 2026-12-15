import Proofs.SchemesCurves.MatrixLinearNs1352PolynomialRingsMem
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.MatrixLinearNs1352
open Matrix Filter MvPowerSeries CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402

theorem sum_eq_lem_844 {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ} {A : Type} [CommRing A] (G : ArtinGaloisNs636 H μ A) {h W : IsPolynomialRingsEqPred490 n A} (e : h = G.h) {Y : CoreArithmeticNs1920 n A}
    (lo : AbelianHeightsNs112 H μ ⊤ W) (f : CoreArithmeticNs3732 H μ (Y * ex H W)) {a} (w : H.wt a ⬝ᵥ μ = -1) :
    W a = -(∑ b, Y a b * h b + ∑ b, (Y a b - (1 : CoreArithmeticNs1920 n A) a b) * W b) := by
  have z : ((Y * ex H W) *ᵥ G.h) a = 0 := Finset.sum_eq_zero (s := Finset.univ) (f := fun b => (Y * ex H W) a b * G.h b)
    fun b _ => by
      by_cases y : G.h b = 0
      · rw [y, mul_zero]
      · exact mul_eq_zero_of_left (f a b (by rw [w, show H.wt b = 0 from G.linear_recurrence_eq_lem_362 b y]; simp)) _
  rw [← mulVec_mulVec, G.linear_recurrence_eq_lem_610 lo, mulVec_add, ← e, Pi.add_apply] at z
  show _ = -((Y *ᵥ h) a + ((Y - 1) *ᵥ W) a)
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  linear_combination z

theorem core_arithmetic_eq_lem_13294 : IsPolynomialRingsLePred8 := fun D C s K N g d J _ => by
  let ι := {z : ℝ × (g.R →+* ℂ) × (g.R →+* MvPowerSeries (Fin d) ℂ) × IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin d) ℂ) // 2 ≤ z.1 ∧
    (∀ a, z.2.1 (g.o a) = (a : K)) ∧ LinearRecurrenceNs106 (d := d) s g z.2.1 z.2.2.1 z.2.2.2 ∧
    ∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → ArtinGaloisNs2100 z.1 ((z.2.2.1 (g.f j)).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  suffices h : LinearRecurrenceNs162 (matrixLinearDef_1426 (Fin d) (ArtinGaloisNs1316 hX) (J + 1)) fun i => i.1.2.2.2 by
    haveI := (Finsupp.finite_of_degree_le (σ := Fin d) J).to_subtype
    obtain ⟨c, hc⟩ := deriv_norm_eventually_lem hX (fun z : Fin s.s.N × {ν : Fin d →₀ ℕ | ν.degree ≤ J} => co z.2.1 fun i => i.1.2.2.2 z.1)
      fun z => h _ _ (Nat.lt_succ_of_le z.2.2)
    exact ⟨c, fun X x ψ W a b e f i ν l => hc (i, ⟨ν, l⟩) ⟨(X, x, ψ, W), a, b, e, f⟩⟩
  obtain ⟨h, h1, h2⟩ := g.eta
  let Ψ : g.R →+* ι → MvPowerSeries (Fin d) ℂ := RingHom.pi fun i => i.1.2.2.1
  have a1 : Set.range g.o ∪ Set.range g.f ⊆ (matrixLinearDef_1426 (Fin d) (ArtinGaloisNs1316 hX) (J + 1)).comap Ψ := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap, show Ψ (g.o a) = fun _ => .C ((a : K) : ℂ) from
        funext fun i => (i.2.2.2.1.pt.2 a).trans (congrArg _ (i.2.2.1 a))]
      exact matrix_linear_eq_zero_lem_648 (witt_subspace_eq_lem_1868 hX (a.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom).isAlgebraic)
    · exact fun ν e => ⟨1, fun i => by rw [pow_one]; exact i.2.2.2.2 j ν (Nat.le_of_lt_succ e)⟩
  have a2 := schemes_curves_mem_lem_402 hX h2 (fun i => i.1.2.2.1) (J + 1) fun r => (Subring.closure_le (t := (matrixLinearDef_1426 (Fin d) (ArtinGaloisNs1316 hX) (J + 1)).comap Ψ)).2 (Set.insert_subset
    (schemes_curves_mem_lem_420 hX (a := Ψ h) (b := Ψ h⁻¹.1) (Subring.closure_le.2 a1 h1) (by rw [← map_mul, h.mul_inv, map_one])) a1) r.2
  choose Y MatrixLinearNs1718 WittSubspaceNs1126 ComplexAnalyticNs164 using fun i : ι => i.2.2.2.1.has_deriv_eq_lem_8
  have IsPolynomialRingsExistsPred146 : ∀ a b, co 0 (fun i => Y i a b) = fun _ => (1 : CoreArithmeticNs1920 _ ℂ) a b := fun a b => funext fun i => congrFun₂ (MatrixLinearNs1718 i) a b
  have hY : ∀ k ≤ J + 1, CoreArithmeticNs3780 (matrixLinearDef_1426 (Fin d) (ArtinGaloisNs1316 hX) k) Y := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun e a b => matrix_linear_mem_of_deriv_lem (fun _ => matrix_linear_exists_lem_656 hX) (IsPolynomialRingsExistsPred146 a b ▸ schemes_curves_eq_lem_1850 a b) fun j => ?_
      rw [show (fun i => pderiv j (Y i a b)) = _ from funext fun i => congrFun₂ (ComplexAnalyticNs164 i (pderiv j)) a b]
      refine CoreArithmeticNs3780.mul (LinearRecurrenceNs162.ad fun c => ?_) (ih (by omega)) a b
      simp only [Finset.sum_apply]
      exact sum_mem_lem_970 fun l => mul_mem (deriv_deg_mem_lem j (matrix_linear_mem_lem_510 e (a2 _))) (matrix_linear_mem_lem_510 (by omega) (a2 _))
  let τ : ℚ →+* MvPowerSeries (Fin d) ℂ := MvPowerSeries.C.comp (algebraMap ℚ ℂ)
  have G := (schemes_curves_eq_lem_1142 s).map τ
  suffices h : ∀ k ≤ J + 1, LinearRecurrenceNs162 (matrixLinearDef_1426 (Fin d) (ArtinGaloisNs1316 hX) k) fun i => i.1.2.2.2 from h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro e a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · rw [show (fun i : ι => i.1.2.2.2 a) = 0 from funext fun i => by_contra fun z => w (i.2.2.2.1.low.1 a z).1]
      exact zero_mem _
    have := neg_mem (add_mem (sum_mem_lem_970 fun b => mul_mem (hY _ e a b) (matrix_linear_eq_zero_lem_648 (witt_subspace_eq_lem_1868 hX (schemes_curves_eq_lem_1534 ((schemes_curves_eq_lem_1142 s).h b)))))
      (sum_mem_lem_970 fun b => matrix_linear_mem_lem_2592 (sub_mem (hY _ e a b) (schemes_curves_eq_lem_1850 a b)) (by
        rw [map_sub, IsPolynomialRingsExistsPred146, sub_eq_zero]
        exact funext fun i => by simp [co, one_apply, apply_ite]) (ih (by omega) b)))
    rw [show (fun i : ι => i.1.2.2.2 a) = _ from funext fun i => sum_eq_lem_844 G ((schemes_curves_eq_lem_1142 s).abs_eq_zero_lem_232 τ G) i.2.2.2.1.low.1 (WittSubspaceNs1126 i) w]
    exact this

end PureShimura.CoreArithmeticNs1968.MatrixLinearNs1352
