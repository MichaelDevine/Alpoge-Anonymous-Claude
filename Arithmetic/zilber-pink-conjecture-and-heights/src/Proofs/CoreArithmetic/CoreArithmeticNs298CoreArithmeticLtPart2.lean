module
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoeffSum16Part2

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}
theorem core_arithmetic_lt_lem_136 (l : OnePoint k) (x y : k[X]) :
    convexMeasureDef_430 (l.map φ) (x.map φ) (y.map φ) = (convexMeasureDef_430 l x y).map φ := by
  cases l <;> simp [convexMeasureDef_430, Polynomial.map_sub]
theorem core_arithmetic_eq_lem_4582 (b : OnePoint k) (D : ℕ) (q : k[X]) :
    valPrimeSpectrumDef_6 (b.map φ) D (q.map φ) = valPrimeSpectrumDef_6 b D q := by
  cases b <;> simp [valPrimeSpectrumDef_6, ← eq_rootMultiplicity_map φ.injective]
theorem core_arithmetic_eq_lem_11586 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]}
    (h : IsNatDegEqZeroPred n N b l D x y) :
    IsNatDegEqZeroPred n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  rw [core_arithmetic_lt_lem_136, core_arithmetic_eq_lem_4582, Polynomial.map_eq_zero]
  exact h.2.2 v core_arithmetic_eq_lem_15176
theorem core_arithmetic_eq_lem_11172 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    prodZmodDef_2 n N (fun v => (b v).map φ) = (prodZmodDef_2 n N b).map φ := by
  rw [prodZmodDef_2, prodZmodDef_2, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun v _ => by cases b v <;> simp
theorem core_arithmetic_le_of_coprime_lem_6 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsCoprimeLePred18 (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    sumDef_72 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤
      convexMeasureDef_200 (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ :=
    sum_exists_lem_22 n N (id : OnePoint k → OnePoint k) id (Set.injOn_id _)
  obtain ⟨f₀, g₀, h₀, h₀'⟩ := convex_measure_exists_lem_402 (fun v => 2 * n v) (fun v => even_two_mul _) N
  have hle := h.2 f₀ g₀ h₀.1
  have hk := convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG hs hs' hd h.1
  have e1 : f * y = g * x → convexMeasureDef_200 (fun v => 2 * n v) N f g = 2 * G := hk.1
  have e2 : f * y ≠ g * x → convexMeasureDef_200 (fun v => 2 * n v) N f g ≤ -(2 * G) := hk.2
  have hinj : Set.InjOn (fun v : OnePoint k => v.map φ) N :=
    fun u _ v _ e => Option.map_injective φ.injective e
  have hd' : x.map φ * y'.map φ - y.map φ * x'.map φ = prodZmodDef_2 n N (fun v => (id v).map φ) := by
    rw [core_arithmetic_eq_lem_11172, ← hd, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  have hk' := convex_measure_ne_of_coprime_sum_lem hinj hG (core_arithmetic_eq_lem_11586 φ hs) (core_arithmetic_eq_lem_11586 φ hs') hd' h'
  have matrix_linear_eq_lem_9940 : f' * y.map φ = g' * x.map φ →
      sumDef_72 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' = 2 * G := hk'.1
  have matrix_linear_eq_lem_662 : f' * y.map φ ≠ g' * x.map φ →
      sumDef_72 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ -(2 * G) := hk'.2
  by_cases e : f * y = g * x <;> by_cases e' : f' * y.map φ = g' * x.map φ
  all_goals first | have := e1 e | have := e2 e
  all_goals first | have := matrix_linear_eq_lem_9940 e' | have := matrix_linear_eq_lem_662 e'
  all_goals omega
theorem core_arithmetic_eq_lem_8078 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    sumDef_72 (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = sumDef_72 a N b l f g := by
  rw [sumDef_72, sumDef_72, Equiv.sum_comp N.equivFin.symm fun v : N => convex_measure_eq_lem_1400 (a v) (b v) (l v) f g,
    Finset.sum_coe_sort N fun v => convex_measure_eq_lem_1400 (a v) (b v) (l v) f g]
variable [DecidableEq k']
theorem core_arithmetic_exists_lem_350 [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ : ∃ c : k', ∀ a, φ a - c ≠ 0 := by
    by_contra! h
    have : Finite k' := Finite.of_surjective φ fun c => (h c).imp fun a e => (sub_eq_zero.1 e)
    exact not_finite k'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp),
    fun v => v.elim 0 fun a => (φ a - c)⁻¹, fun v => ?_⟩
  cases v with
  | infty => simp [OnePoint.smul_some_eq_ite]
  | coe a =>
    simp [OnePoint.smul_some_eq_ite, hc a]
    linear_combination c * mul_inv_cancel₀ (hc a)
theorem tensor_liouville_prop_lem_14 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsCoprimeLePred18 (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      sumDef_72 (fun v => 2 * n v) N b (fun v => v.map φ) F G = convexMeasureDef_200 (fun v => 2 * n v) N f g ∧
      (∀ s, coeffDef_78 F G (b s) = (coeffDef_78 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        sumDef_72 (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤
          convexMeasureDef_200 (fun v => 2 * n v) N f g := by
  obtain ⟨mvpoly_poly_coeff_eq_lem_106, zmodDef_48⟩ := convex_measure_eq_lem_3360 φ (fun v => 2 * n v) N id id f g
  have hc : IsCoprime (f.map φ) (g.map φ) := by simpa using h.1.map (mapRingHom φ)
  obtain ⟨hcop, val_fld_2332, hlv⟩ :=
    coprime_eq_lem_6 γ (fun v => 2 * n v) N b (fun v : OnePoint k => v.map φ) hc
  refine ⟨_, _, hcop, ?_, fun s => by rw [hlv, hb]; exact zmodDef_48 s, fun F' G' hFG => ?_⟩
  · rw [val_fld_2332, show (fun v => γ • b v) = fun v : OnePoint k => v.map φ from funext hb]
    exact mvpoly_poly_coeff_eq_lem_106
  obtain ⟨h_coprime_hyp_24, h_step_hyp_27264, -⟩ := coprime_eq_lem_6 γ⁻¹ (fun v => 2 * n v) N
    (fun v : OnePoint k => v.map φ) (fun v => v.map φ) hFG
  rw [show (fun v : OnePoint k => γ⁻¹ • v.map φ) = b from
    funext fun v => by rw [← hb, inv_smul_smul]] at h_step_hyp_27264
  rw [← h_step_hyp_27264]
  exact core_arithmetic_le_of_coprime_lem_6 φ h h_coprime_hyp_24

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
