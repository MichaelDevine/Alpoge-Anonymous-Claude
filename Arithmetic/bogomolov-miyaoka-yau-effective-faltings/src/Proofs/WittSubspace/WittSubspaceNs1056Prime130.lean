module
public import Proofs.WittSubspace.WittSubspaceNs1056Prime202

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace WittSubspaceNs294

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def primeDef_130 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2724 (σ : ℤ) (t : Fin 3) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) (if t = 1 then 0 else σ) m (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t) := by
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
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) 0 m (WittVector.map (C : K →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) θ) := by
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
      refine witt_subspace_mem_of_mono_supp_lem (K := K) (dep := primeDef_54 2 (m + 1)) (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) (WittJetPolynomials.mono_mem_lem_14 _)
        (fun c => ?_) (z := coreArithmeticDef_2142 p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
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

omit [Fact p.Prime] in
private theorem sum_eq_lem_1044 (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = ∑ i, absDef_436 p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [absDef_436]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [absDef_436]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [absDef_436, primeDef_202, Finsupp.weight_single]
    · intro i _ hi
      simp [absDef_436, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem supp_exists_of_witt_lem {θ : WittVector p K} {e : ℕ} {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))}
    {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))}
    (hb : b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a : ℤ) =
      Finsupp.weight (primeDef_130 p m) b + Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_step_hyp_57022⟩ := supp_exists_lem_6 ha'
  refine ⟨a, ha, ?_⟩
  rw [sum_eq_of_witt_supp_lem hb', sum_eq_lem_1044, sum_eq_lem_1044, h_step_hyp_57022]
  simp [Finset.sum_add_distrib]

private theorem witt_subspace_mem_of_witt_supp_lem {θ : WittVector p K} {e : ℕ} {g : ℝ} {P P' : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ wittSubmoduleWittDef p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a ≠ N) :
    P ∈ wittSubmoduleWittDef p K m θ e g := by
  simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (b (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (b (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := supp_exists_of_witt_lem hb
    obtain ⟨a', ha', hd'⟩ := supp_exists_of_witt_lem hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end WittSubspaceNs294

open WittSubspaceNs294 in
theorem witt_subspace_eq_lem_2402 : WittSubspaceNs294 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (primeDef_202 p (primeDef_54 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = N ∧ a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have h_prod_mem_hyp_4 : ∀ a ∈ (P - P₁).support, Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a ≠ N := fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [IsWittSubmoduleWittLePred2, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨supp_iff_lem_50.2 fun a ha => supp_iff_lem_50.1 h.1 a (hsupp a ha).2, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  refine witt_subspace_mem_of_witt_supp_lem (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_prod_mem_hyp_4
  rw [add_sub_cancel]
  exact h.2 v e he matrix_linear_eq_lem_4016

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
