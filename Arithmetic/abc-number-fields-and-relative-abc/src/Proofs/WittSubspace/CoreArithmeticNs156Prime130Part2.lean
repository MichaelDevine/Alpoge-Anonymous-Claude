import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs630Part2
import Proofs.WittSubspace.CombinatoricsGraphNs812CoreArithmetic452
import Proofs.CoreArithmetic.PolynomialRingsNs1992CoreArithmetic22Part4

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs294

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def primeDef_130 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2724 (σ : ℤ) (t : Fin 3) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) (if t = 1 then 0 else σ) m
        (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < primeDef_54 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t).coeff j = X w := by
    rw [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * primeDef_130 p m w := by
    by_cases ht : t = 1 <;> simp [primeDef_130, w, ht]
  rw [hc, hw]
  exact WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (fun v => σ * primeDef_130 p m v) w

private theorem witt_eq_lem_8 (σ : ℤ) (θ : WittVector p K) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) 0 m
        (WittVector.map (C : K →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _

private theorem witt_subspace_eq_of_witt_lem_60 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) σ m (coreArithmeticDef_2142 p K m θ e i) := by
  have h0 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 0
  have h1 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 1
  have h2 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((witt_eq_lem_8 σ θ).mul h0).core_arithmetic_eq_lem_216 (zero_add σ)
  have hl := ((h1.pow e).mul h2).core_arithmetic_eq_lem_216 (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem sum_eq_of_witt_supp_lem {θ : WittVector p K} {e : ℕ} {a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} {c : K}
    {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (hb : b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (monomial a c)).support) :
    Finsupp.weight (primeDef_130 p m) b = ∑ i, (absDef_436 p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (primeDef_130 p m) b ≤ σ * ∑ i, (absDef_436 p a i : ℤ) := by
    intro σ
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K _ (coreArithmeticDef_2142 p K m θ e) (monomial a c) ∈
        (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v).F (σ * ∑ i, (absDef_436 p a i : ℤ)) := by
      refine witt_subspace_mem_of_mono_supp_lem (K := K) (dep := primeDef_54 2 (m + 1)) (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v)
          (WittJetPolynomials.mono_mem_lem_14 _)
        (fun c => ?_) (z := coreArithmeticDef_2142 p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c
      · exact witt_subspace_eq_of_witt_lem_60 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 matrix_linear_eq_of_mvpoly_poly_lem_12 b hb
    have hσ : Finsupp.weight (fun v => σ * primeDef_130 p m v) b = σ * Finsupp.weight (primeDef_130 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem supp_exists_lem {θ : WittVector p K} {e : ℕ} {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))}
    {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))}
    (hb : b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      deg_ne_lem p 1 a = (Finsupp.weight (primeDef_130 p m) b : ℤ) *
              ((p : ℝ) / (p : ℝ) ^ (m + 1)) + deg_ne_lem p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_step_hyp_57022⟩ := supp_exists_lem_6 ha'
  refine ⟨a, ha, ?_⟩
  rw [sum_eq_of_witt_supp_lem hb']
  simp only [sum_eq_lem_1924, h_step_hyp_57022, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem witt_subspace_mem_of_witt_supp_lem {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (h : P + P' ∈ wittSubmoduleWittDef p K m θ e g) (hP : ∀ a ∈ P.support, deg_ne_lem p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, deg_ne_lem p 1 a ≠ γ) : P ∈ wittSubmoduleWittDef p K m θ e g := by
  simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (b (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (b (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := supp_exists_lem hb
    obtain ⟨a', ha', hd'⟩ := supp_exists_lem hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end WittSubspaceNs294

open WittSubspaceNs294 in
theorem witt_subspace_eq_lem_2402 : WittSubspaceNs294 := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * val_iff_lem_160 p v) (deg_ne_lem p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if deg_ne_lem p 1 a = deg_ne_lem p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, deg_ne_lem p 1 a = deg_ne_lem p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have h_prod_mem_hyp_4 : ∀ a ∈ (P - P₁).support, deg_ne_lem p 1 a ≠ deg_ne_lem p 1 a₀ := fun a ha IsPolyCoeffNatDegLePred6 => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left IsPolyCoeffNatDegLePred6, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, deg_ne_lem p 1 a₀, fun hz => ?_, ?_, supp_iff_lem_32.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [IsWittSubmoduleWittLePred2, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨supp_iff_lem_50.2 fun a ha => supp_iff_lem_50.1 h.1 a (hsupp a ha).2, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  refine witt_subspace_mem_of_witt_supp_lem (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_prod_mem_hyp_4
  rw [add_sub_cancel]
  exact h.2 v e he matrix_linear_eq_lem_4016

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

theorem core_arithmetic_le_lem_4682 (m N : ℕ) (hN : 2 * m + 3 ≤ N) : IsMvpolyPolyPrimeExistsPred28 m N ((N + 1) ^ (4 * m + 2)) := by
  have le : PolynomialRingsNs1992.polynomialRingsDef_1092 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := PolynomialRingsNs1992.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem computable_eq_lem_776 (q : ℕ) : IsPrimeEqPred40 q (wittSubspaceDef_768 q) (wittSubspaceDef_748 q) (wittSubspaceDef_264 q) :=
  core_arithmetic_prop_lem_662 (matrix_linear_eq_lem_13746 (polynomial_rings_eq_lem_3468 matrix_eq_lem_1810) polynomial_rings_ne_zero_lem_516)
      (matrix_linear_eq_lem_1654 witt_subspace_le_lem_1304 witt_subspace_eq_lem_2402)
    (fun q l => Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812.witt_subspace_eq_lem_608 2 q _ _ l
      (Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812.coreArithmeticDef_452 2 (q + 1) (wittSubspaceDef_62 q) (wittSubspaceDef_584 q) (core_arithmetic_eq_lem_13274 q).1
          (core_arithmetic_eq_lem_13274 q).2 l))
    core_arithmetic_le_lem_4682 q

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
