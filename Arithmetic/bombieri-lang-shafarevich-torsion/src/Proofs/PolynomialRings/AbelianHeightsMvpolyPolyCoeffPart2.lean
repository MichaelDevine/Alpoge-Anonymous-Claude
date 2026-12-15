module

public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIrred
import Proofs.PolynomialRings.AbelianHeightsPolyMvpolyPoly
import Proofs.PolynomialRings.AbelianHeightsPolyNatDeg
import Proofs.CombinatoricsGraph.AbelianHeightsMvpolyPolyNorm
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Polynomial Filter Topology

private theorem mvpoly_poly_coeff_mem_lem_70 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    mvpolyPolyMvpolyDef_266 F s y =
      ∑ i ∈ Finset.range (F.natDegree + 1), MvPolynomial.eval s (F.coeff i) * y ^ i := by
  rw [mvpolyPolyMvpolyDef_266, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_852 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2) := by
  simp only [mvpoly_poly_coeff_mem_lem_70]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval (F.coeff i)).comp continuous_fst).mul (continuous_snd.pow i)

private theorem cont_eq_of_mvpoly_poly_lem {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hf : ContinuousOn f U) :
    ContinuousOn (fun s => mvpolyPolyMvpolyDef_266 F s (f s)) U :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_852 F).comp_continuousOn (continuousOn_id.prodMk hf)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1366 {d : ℕ} (A B : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : mvpolyPolyMvpolyDef_266 (A * B) s y = mvpolyPolyMvpolyDef_266 A s y * mvpolyPolyMvpolyDef_266 B s y := by
  simp [mvpolyPolyMvpolyDef_266, Polynomial.map_mul]

private def mvpolyPolyDef_622 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (F.natDegree + 1),
    MvPolynomial.eval s (F.coeff i) * ∑ j ∈ Finset.range i, y ^ j * z ^ (i - 1 - j)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_590 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y z : ℂ) :
    mvpolyPolyMvpolyDef_266 F s y - mvpolyPolyMvpolyDef_266 F s z = (y - z) * mvpolyPolyDef_622 F s y z := by
  rw [mvpoly_poly_coeff_mem_lem_70, mvpoly_poly_coeff_mem_lem_70, mvpolyPolyDef_622, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

private theorem cont_eq_of_mvpoly_poly_lem_8 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun p : (Fin d → ℂ) × ℂ × ℂ => mvpolyPolyDef_622 F p.1 p.2.1 p.2.2) := by
  simp only [mvpolyPolyDef_622]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (continuous_finsetSum _ fun j _ =>
        ((continuous_fst.comp continuous_snd).pow j).mul
          ((continuous_snd.comp continuous_snd).pow _))

private theorem deriv_eq_of_mvpoly_poly_lem_50 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : mvpolyPolyDef_622 F s y y = mvpolyPolyMvpolyDef_266 (derivative F) s y := by
  rw [mvpolyPolyDef_622, mvpolyPolyMvpolyDef_266, ← derivative_map, derivative_eval,
    sum_over_range' _ (fun n => by simp) (F.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∑ j ∈ Finset.range i, y ^ j * y ^ (i - 1 - j) = i * y ^ (i - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => y ^ (i - 1)) fun j hj => by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.mp hj
      omega]
    simp
  rw [h, coeff_map]
  ring

private theorem coeff_sum_eq_zero_of_nat_deg_lem_2 {d : ℕ} (A B : Polynomial (MvPolynomial (Fin d) ℂ))
    (hA : A.natDegree ≠ 0)
    (h : IsCoprime
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
      (B.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :
    ∃ (δ : MvPolynomial (Fin d) ℂ) (p q : Polynomial (MvPolynomial (Fin d) ℂ)), δ ≠ 0 ∧
      A * p + B * q = C δ := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl (Or.inl hA)
  refine ⟨_, p, q, ?_, e⟩
  intro h0
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ))) := IsFractionRing.injective _ _
  have hres := resultant_map_map A B A.natDegree B.natDegree
    (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))
  rw [h0, map_zero, ← natDegree_map_eq_of_injective hinj A,
    ← natDegree_map_eq_of_injective hinj B] at hres
  exact (resultant_eq_zero_iff.mp hres).2 h

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_102 {d : ℕ} {A B p q : Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} (e : A * p + B * q = C δ) {s : Fin d → ℂ}
    (hs : MvPolynomial.eval s δ ≠ 0) {y : ℂ} (hA : mvpolyPolyMvpolyDef_266 A s y = 0) : mvpolyPolyMvpolyDef_266 B s y ≠ 0 := by
  intro hB
  have h := congrArg (fun P => mvpolyPolyMvpolyDef_266 P s y) e
  simp only [mvpolyPolyMvpolyDef_266, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add,
    eval_mul, eval_C] at h hA hB
  rw [hA, hB] at h
  exact hs (by simpa using h.symm)

private theorem mvpoly_poly_separable_prop_lem {d : ℕ} {F p q : Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} (e : F * p + derivative F * q = C δ) {s : Fin d → ℂ}
    (hs : MvPolynomial.eval s δ ≠ 0) : (F.map (MvPolynomial.eval s)).Separable := by
  have e' := congrArg (Polynomial.map (MvPolynomial.eval s)) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at e'
  have hC : C (MvPolynomial.eval s δ)⁻¹ * C (MvPolynomial.eval s δ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hs, C_1]
  refine ⟨p.map (MvPolynomial.eval s) * C (MvPolynomial.eval s δ)⁻¹,
    q.map (MvPolynomial.eval s) * C (MvPolynomial.eval s δ)⁻¹, ?_⟩
  linear_combination C (MvPolynomial.eval s δ)⁻¹ * e' + hC

private theorem mvpoly_poly_ne_zero_lem_128 {d : ℕ} {D δ : MvPolynomial (Fin d) ℂ} (hδ : δ ≠ 0)
    {g : (Fin d → ℂ) → ℂ} (hg : ContinuousOn g {s | MvPolynomial.eval s D ≠ 0})
    (h : ∀ s, MvPolynomial.eval s D ≠ 0 → MvPolynomial.eval s δ ≠ 0 → g s = 0) :
    ∀ s, MvPolynomial.eval s D ≠ 0 → g s = 0 := by
  intro s₀ hs₀
  by_contra hg₀
  have hU : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval D) continuous_const
  have hW := hg.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℂ)))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun s => MvPolynomial.eval s δ) =ᶠ[𝓝 s₀] 0 := by
    filter_upwards [hW.mem_nhds ⟨hs₀, hg₀⟩] with s hs
    by_contra coeff_ne_zero_of_val_lem
    exact hs.2 (h s hs.1 coeff_ne_zero_of_val_lem)
  have core_arithmetic_eq_lem_7230 := (AnalyticOnNhd.eval_mvPolynomial δ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ s₀) matrix_linear_eq_of_mvpoly_poly_lem_12
  exact hδ (MvPolynomial.funext fun s => by simpa using core_arithmetic_eq_lem_7230 (Set.mem_univ s))

private theorem mvpoly_poly_irred_prop_lem_2 {d : ℕ} {A : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hA : A.Monic) (hirr : Irreducible A) :
    Irreducible
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
  hA.irreducible_iff_irreducible_map_fraction_map.mp hirr

private theorem nat_deg_ne_zero_of_mvpoly_poly_lem_2 {d : ℕ}
    {A : Polynomial (MvPolynomial (Fin d) ℂ)} (hA : A.Monic) (hirr : Irreducible A) :
    A.natDegree ≠ 0 := fun h0 =>
  hirr.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hA h0]; exact isUnit_one)

private theorem mvpoly_poly_ne_zero_lem_296 {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {Q : Polynomial (MvPolynomial (Fin d) ℂ)} {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0) (hQ : Q.Monic)
    (hirr : Irreducible Q)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ s, MvPolynomial.eval s D ≠ 0 → mvpolyPolyMvpolyDef_266 Q s (f s) = 0)
    (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0}) :
    ∃ c : MvPolynomial (Fin d) ℂ, ∀ s, MvPolynomial.eval s D ≠ 0 → f s = MvPolynomial.eval s c := by
  have IsPolyCoeffNatDegLePred6 := nat_deg_ne_zero_of_mvpoly_poly_lem_2 hQ hirr
  have h_separable_hyp_22 := (mvpoly_poly_irred_prop_lem_2 hQ hirr).separable
  obtain ⟨δ, p, q, hδ, e⟩ := coeff_sum_eq_zero_of_nat_deg_lem_2 Q (derivative Q) IsPolyCoeffNatDegLePred6
    (by rw [← derivative_map]; exact h_separable_hyp_22)
  have h_step_hyp_4904 : D * δ ≠ 0 := mul_ne_zero hD hδ
  have h_step_hyp_53932 : ∀ s, MvPolynomial.eval s (D * δ) ≠ 0 →
      MvPolynomial.eval s D ≠ 0 ∧ MvPolynomial.eval s δ ≠ 0 := fun s hs => by
    rw [map_mul] at hs
    exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩
  have hconn := combinatorics_graph_eq_lem_1624 abs_ne_zero_lem_50
    polynomial_rings_eq_lem_548 d Q (D * δ) hQ hirr h_step_hyp_4904
    (fun s hs => mvpoly_poly_separable_prop_lem e (h_step_hyp_53932 s hs).2)
  have hV : IsOpen {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0} :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp continuous_fst) continuous_const
  have hfp : ContinuousOn (fun p : (Fin d → ℂ) × ℂ => f p.1)
      {p | MvPolynomial.eval p.1 (D * δ) ≠ 0} :=
    hf.comp continuous_fst.continuousOn fun p hp => (h_step_hyp_53932 p.1 hp).1
  have hu : IsOpen {p : (Fin d → ℂ) × ℂ |
      MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ mvpolyPolyDef_622 Q p.1 p.2 (f p.1) ≠ 0} :=
    ((cont_eq_of_mvpoly_poly_lem_8 Q).comp_continuousOn
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk hfp))).isOpen_inter_preimage hV
      isOpen_compl_singleton
  have core_arithmetic_eq_lem_15176 : IsOpen {p : (Fin d → ℂ) × ℂ |
      MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0} :=
    (continuousOn_snd.sub hfp).isOpen_inter_preimage hV isOpen_compl_singleton
  have hcover : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
      mvpolyPolyMvpolyDef_266 Q p.1 p.2 = 0} ⊆
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ mvpolyPolyDef_622 Q p.1 p.2 (f p.1) ≠ 0} ∪
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    by_cases hyf : y = f s
    · left
      refine ⟨hs, ?_⟩
      simp only
      rw [← hyf, deriv_eq_of_mvpoly_poly_lem_50]
      exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_102 e (h_step_hyp_53932 s hs).2 hy
    · exact Or.inr ⟨hs, sub_ne_zero.mpr hyf⟩
  have hdisj : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
      mvpolyPolyMvpolyDef_266 Q p.1 p.2 = 0} ∩
      ({p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ mvpolyPolyDef_622 Q p.1 p.2 (f p.1) ≠ 0} ∩
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0}) = ∅ := by
    ext ⟨s, y⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hs, hy⟩, ⟨-, hH⟩, ⟨-, coeff_ne_zero_of_val_lem⟩⟩
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_590 Q s y (f s)
    rw [hy, witt_subspace_prop_of_mvpoly_poly_lem_138 s (h_step_hyp_53932 s hs).1, sub_zero] at h
    exact (mul_ne_zero coeff_ne_zero_of_val_lem hH) h.symm
  have core_arithmetic_eq_lem_7230 : ∀ s y, MvPolynomial.eval s (D * δ) ≠ 0 → mvpolyPolyMvpolyDef_266 Q s y = 0 → y = f s := by
    rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected) _ _ hu core_arithmetic_eq_lem_15176 hcover
      hdisj with h | h
    · intro s y hs hy
      by_contra coeff_ne_zero_of_val_lem
      have hm : (s, y) ∈ {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
          mvpolyPolyMvpolyDef_266 Q p.1 p.2 = 0} ∩
          ({p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
            mvpolyPolyDef_622 Q p.1 p.2 (f p.1) ≠ 0} ∩
          {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0}) :=
        ⟨⟨hs, hy⟩, h ⟨hs, hy⟩, hs, sub_ne_zero.mpr coeff_ne_zero_of_val_lem⟩
      rw [hdisj] at hm
      exact hm
    · exfalso
      obtain ⟨⟨s, y⟩, hs, -⟩ := hconn.nonempty
      exact (@h (s, f s) ⟨hs, witt_subspace_prop_of_mvpoly_poly_lem_138 s (h_step_hyp_53932 s hs).1⟩).2 (sub_self _)
  obtain ⟨⟨s₀, y₀⟩, hs₀, -⟩ := hconn.nonempty
  have h_nat_deg_hyp_56 : Q.natDegree = 1 := by
    have hsep := mvpoly_poly_separable_prop_lem e (h_step_hyp_53932 s₀ hs₀).2
    have coeff_ne_zero_of_val_lem : Q.map (MvPolynomial.eval s₀) ≠ 0 := (hQ.map _).ne_zero
    have hsub : (Q.map (MvPolynomial.eval s₀)).roots ⊆ {f s₀} := fun x hx => by
      rw [Multiset.mem_singleton]
      exact core_arithmetic_eq_lem_7230 s₀ x hs₀ ((mem_roots coeff_ne_zero_of_val_lem).mp hx)
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (nodup_roots hsep)).mpr hsub)
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ.natDegree_map, Multiset.card_singleton] at hle
    omega
  refine ⟨-Q.coeff 0, mvpoly_poly_ne_zero_lem_128 (g := fun s => f s - MvPolynomial.eval s (-Q.coeff 0))
    hδ (hf.sub (MvPolynomial.continuous_eval _).continuousOn) ?_ |> fun h s hs =>
      sub_eq_zero.mp (h s hs)⟩
  intro s hs h_mem_hyp_26
  have h := witt_subspace_prop_of_mvpoly_poly_lem_138 s hs
  rw [mvpolyPolyMvpolyDef_266, hQ.eq_X_add_C h_nat_deg_hyp_56] at h
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X,
    eval_C] at h
  simp only [map_neg]
  linear_combination h

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_904 {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {A B : Polynomial (MvPolynomial (Fin d) ℂ)} {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0)
    (hA : A.natDegree ≠ 0)
    (hcop : IsCoprime
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
      (B.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))))
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ s, MvPolynomial.eval s D ≠ 0 → mvpolyPolyMvpolyDef_266 (A * B) s (f s) = 0)
    (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0}) :
    (∀ s, MvPolynomial.eval s D ≠ 0 → mvpolyPolyMvpolyDef_266 A s (f s) = 0) ∨
      (∀ s, MvPolynomial.eval s D ≠ 0 → mvpolyPolyMvpolyDef_266 B s (f s) = 0) := by
  obtain ⟨δ, p, q, hδ, e⟩ := coeff_sum_eq_zero_of_nat_deg_lem_2 A B hA hcop
  have h_step_hyp_4904 : D * δ ≠ 0 := mul_ne_zero hD hδ
  have h_step_hyp_53932 : ∀ s, MvPolynomial.eval s (D * δ) ≠ 0 →
      MvPolynomial.eval s D ≠ 0 ∧ MvPolynomial.eval s δ ≠ 0 := fun s hs => by
    rw [map_mul] at hs
    exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩
  have hDE : ∀ s, MvPolynomial.eval s D ≠ 0 → MvPolynomial.eval s δ ≠ 0 →
      MvPolynomial.eval s (D * δ) ≠ 0 := fun s h1 h2 => by
    rw [map_mul]
    exact mul_ne_zero h1 h2
  have hconn := abs_ne_zero_lem_50 d (D * δ) h_step_hyp_4904
  have hV : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have h_cont_hyp_40 : ContinuousOn f {s | MvPolynomial.eval s (D * δ) ≠ 0} :=
    hf.mono fun s hs => (h_step_hyp_53932 s hs).1
  have hu : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvpolyPolyMvpolyDef_266 A s (f s) ≠ 0} :=
    (cont_eq_of_mvpoly_poly_lem A h_cont_hyp_40).isOpen_inter_preimage hV isOpen_compl_singleton
  have core_arithmetic_eq_lem_15176 : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvpolyPolyMvpolyDef_266 B s (f s) ≠ 0} :=
    (cont_eq_of_mvpoly_poly_lem B h_cont_hyp_40).isOpen_inter_preimage hV isOpen_compl_singleton
  have hcover : {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} ⊆
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvpolyPolyMvpolyDef_266 A s (f s) ≠ 0} ∪
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvpolyPolyMvpolyDef_266 B s (f s) ≠ 0} := by
    intro s hs
    by_cases hAs : mvpolyPolyMvpolyDef_266 A s (f s) = 0
    · exact Or.inr ⟨hs, polynomial_rings_ne_zero_of_mvpoly_poly_lem_102 e (h_step_hyp_53932 s hs).2 hAs⟩
    · exact Or.inl ⟨hs, hAs⟩
  have hdisj : {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} ∩
      ({s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvpolyPolyMvpolyDef_266 A s (f s) ≠ 0} ∩
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvpolyPolyMvpolyDef_266 B s (f s) ≠ 0}) = ∅ := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ⟨-, hAs⟩, ⟨-, hBs⟩⟩
    have h := witt_subspace_prop_of_mvpoly_poly_lem_138 s (h_step_hyp_53932 s hs).1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1366] at h
    exact mul_ne_zero hAs hBs h
  rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected) _ _ hu core_arithmetic_eq_lem_15176 hcover
    hdisj with h | h
  · refine Or.inr (mvpoly_poly_ne_zero_lem_128 hδ (cont_eq_of_mvpoly_poly_lem B hf) fun s hs h_mem_hyp_26 => ?_)
    have hr := witt_subspace_prop_of_mvpoly_poly_lem_138 s hs
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1366] at hr
    exact (mul_eq_zero.mp hr).resolve_left (h (hDE s hs h_mem_hyp_26)).2
  · refine Or.inl (mvpoly_poly_ne_zero_lem_128 hδ (cont_eq_of_mvpoly_poly_lem A hf) fun s hs h_mem_hyp_26 => ?_)
    have hr := witt_subspace_prop_of_mvpoly_poly_lem_138 s hs
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1366] at hr
    exact (mul_eq_zero.mp hr).resolve_right (h (hDE s hs h_mem_hyp_26)).2

private theorem mvpoly_poly_irred_lt_lem {d : ℕ} {Q : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hQ : Q.Monic) (h0 : Q.natDegree ≠ 0) (hirr : ¬ Irreducible Q) :
    ∃ A B : Polynomial (MvPolynomial (Fin d) ℂ), Q = A * B ∧ A.Monic ∧ B.Monic ∧
      Irreducible A ∧ A.natDegree < Q.natDegree ∧ B.natDegree < Q.natDegree := by
  have hunit : ¬ IsUnit Q := fun hu => h0 (by rw [hQ.isUnit_iff.mp hu, natDegree_one])
  obtain ⟨A₀, hA₀, B₀, h_step_hyp_22376⟩ := WfDvdMonoid.exists_irreducible_factor hunit hQ.ne_zero
  have hlc : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← h_step_hyp_22376, hQ.leadingCoeff]
  obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one _ hlc
  have hA : (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu, Units.mul_inv]
  have hAB : Q =
      A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ) * (C (↑u : MvPolynomial (Fin d) ℂ) * B₀) := by
    rw [h_step_hyp_22376, mul_assoc, ← mul_assoc (C _), ← C_mul, Units.inv_mul, C_1, one_mul]
  have hB : (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).Monic := hA.of_mul_monic_left (hAB ▸ hQ)
  have h_irred_hyp_38 : Irreducible (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)) :=
    (associated_mul_unit_right A₀ _ (isUnit_C.mpr u⁻¹.isUnit)).irreducible hA₀
  have combinatoricsGraphDef_90 := nat_deg_ne_zero_of_mvpoly_poly_lem_2 hA h_irred_hyp_38
  have h_step_hyp_16512 : (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).natDegree ≠ 0 := fun h => hirr (by
    rw [hAB, eq_one_of_monic_natDegree_zero hB h, mul_one]
    exact h_irred_hyp_38)
  have IsPolyCoeffNatDegLePred6 : Q.natDegree = (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)).natDegree +
      (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).natDegree := by
    rw [hAB]
    exact hA.natDegree_mul hB
  exact ⟨_, _, hAB, hA, hB, h_irred_hyp_38, by omega, by omega⟩

private theorem mvpoly_poly_ne_zero_lem_86 {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0) (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0})
    (n : ℕ) :
    ∀ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.natDegree = n → Q.Monic →
      (∀ s, MvPolynomial.eval s D ≠ 0 → mvpolyPolyMvpolyDef_266 Q s (f s) = 0) →
      ∃ c : MvPolynomial (Fin d) ℂ, ∀ s, MvPolynomial.eval s D ≠ 0 →
        f s = MvPolynomial.eval s c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ witt_subspace_prop_of_mvpoly_poly_lem_138
  by_cases hirr : Irreducible Q
  · exact mvpoly_poly_ne_zero_lem_296 hD hQ hirr witt_subspace_prop_of_mvpoly_poly_lem_138 hf
  by_cases h0 : Q.natDegree = 0
  · refine ⟨0, fun s hs => ?_⟩
    have h := witt_subspace_prop_of_mvpoly_poly_lem_138 s hs
    rw [eq_one_of_monic_natDegree_zero hQ h0] at h
    simp [mvpolyPolyMvpolyDef_266] at h
  obtain ⟨A, B, hAB, hA, hB, h_irred_hyp_38, combinatoricsGraphDef_90, h_step_hyp_16512⟩ := mvpoly_poly_irred_lt_lem hQ h0 hirr
  subst hn
  by_cases hdvd : A ∣ B
  · obtain ⟨B₂, hB₂⟩ := hdvd
    refine ih _ h_step_hyp_16512 B rfl hB fun s hs => ?_
    have h := witt_subspace_prop_of_mvpoly_poly_lem_138 s hs
    rw [hAB, polynomial_rings_eq_of_mvpoly_poly_lem_1366, hB₂, polynomial_rings_eq_of_mvpoly_poly_lem_1366] at h
    rw [hB₂, polynomial_rings_eq_of_mvpoly_poly_lem_1366]
    rcases mul_eq_zero.mp h with h | h
    · rw [h, zero_mul]
    · exact h
  · have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ)
        (FractionRing (MvPolynomial (Fin d) ℂ))) := IsFractionRing.injective _ _
    have hcop := (mvpoly_poly_irred_prop_lem_2 hA h_irred_hyp_38).coprime_iff_not_dvd.mpr
      fun h => hdvd ((map_dvd_map _ hinj hA).mp h)
    rcases polynomial_rings_prop_of_mvpoly_poly_lem_904 hD (nat_deg_ne_zero_of_mvpoly_poly_lem_2 hA h_irred_hyp_38) hcop
      (fun s hs => by rw [← hAB]; exact witt_subspace_prop_of_mvpoly_poly_lem_138 s hs) hf with h | h
    · exact ih _ combinatoricsGraphDef_90 A rfl hA h
    · exact ih _ h_step_hyp_16512 B rfl hB h

public theorem polynomial_rings_eq_lem_364 : IsMvpolyPolyContExistsPred4 := by
  intro d D Q f hD hQ witt_subspace_prop_of_mvpoly_poly_lem_138 hf
  exact mvpoly_poly_ne_zero_lem_86 hD hf _ Q rfl hQ witt_subspace_prop_of_mvpoly_poly_lem_138

end Arithmetic2.AbelianHeights
