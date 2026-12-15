import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2022

def artinGaloisDef_576 {d : ℕ} (X : ConvexMeasureNs2086 d) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 _ Unit g g' H H).1 h hb, he⟩

theorem inj_le_lem_42 {d : ℕ} (X : ConvexMeasureNs2086 d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := (X.basis.1.injective).of_comp
  simpa using Fintype.card_le_of_injective X.T hT

theorem artin_galois_prop_lem_1888 {d N : ℕ} (X : ConvexMeasureNs2086 d) {e : Fin N → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.ConvexMeasureNs1988 s e) :
    X.ConvexMeasureNs1988 s' e :=
  ⟨he.1.trans h, fun i => artin_galois_prop_lem_3028 h (he.2 i)⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {d : ℕ} (X : ConvexMeasureNs2086 d) (p : MvPolynomial (Fin (d + 2)) ℤ) :
    aeval X.y p ∈ Algebra.adjoin ℚ (Set.range X.y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem matrix_linear_eq_lem_48 {d : ℕ} (X : ConvexMeasureNs2086 d) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range X.y)) X.K := by
  have h1 : Module.finrank (IntermediateField.adjoin ℚ (Set.range X.y)) X.K = 1 :=
    by rw [show IntermediateField.adjoin ℚ (Set.range X.y) = ⊤ from X.top]
       exact IntermediateField.finrank_top
  exact Module.finite_of_finrank_pos (by rw [h1]; norm_num)

end ArtinGaloisNs2022

theorem ArtinGaloisNs2022 : IsPolynomialRingsEqPred434 := by
  intro h_ne_zero_hyp_1504 hPow G G' hGG' h_eq_hyp_746 h_mem_hyp_3848 h_step_hyp_1214 g d X hX
  have hG : CoreArithmeticNs3170 G := hGG'.1
  obtain ⟨-, h_step_hyp_56674, -, -, h_step_hyp_23118, -⟩ := h_eq_hyp_746
  have hn : X.n ≤ d + 2 := ArtinGaloisNs2022.inj_le_lem_42 X
  have matrix_linear_eq_lem_5466 : d + 2 ≤ g := hX.1
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ ideal_zmod_eventually_lem, ideal_zmod_eventually_lem = g * (X.n + 4) := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = ideal_zmod_eventually_lem + X.n + 4 := ⟨_, rfl⟩
  have h_le_hyp_2422 : g ≤ m0 := by
    have : g ≤ g * (X.n + 4) := Nat.le_mul_of_pos_right g (by omega)
    omega
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46, h_step_hyp_36354⟩ := h_ne_zero_hyp_1504 ℚ X.K X.n d X.D X.y X.injective X.zero X.one
    (ArtinGaloisNs2022.matrix_linear_eq_lem_48 X) (ideal_zmod_eventually_lem + 1)
  have sumDef_264 : ∀ a, X.IsForm m0 (X.y a ^ (ideal_zmod_eventually_lem + 1) * linear_recurrence_eq_lem_96) := by
    intro a O hO
    obtain ⟨u, hu1, hu2⟩ := h_step_hyp_36354 O hO.1
    refine ⟨u, fun hg => hu1 hg.2, ?_⟩
    have e : ideal_zmod_eventually_lem + 1 + X.n + 3 = m0 := by omega
    have := hu2 a
    rw [e] at this
    exact this
  have h_step_hyp_23938 : X.IsForm m0 linear_recurrence_eq_lem_96 := by simpa [X.one] using sumDef_264 1
  obtain ⟨N, e, h_eq_hyp_8116, h_mem_hyp_2074⟩ := h_mem_hyp_3848 m0 d m0 X (ArtinGaloisNs2022.artin_galois_prop_lem_1888 X h_le_hyp_2422 hX) le_rfl
  have h_mem_hyp_106 : linear_recurrence_eq_lem_96 ∈ submodule_abs_le_of_matrix_lem e := h_mem_hyp_2074 _ h_step_hyp_23938
  obtain ⟨t, ht⟩ : ∃ t, t = G m0 := ⟨_, rfl⟩
  have h_step_hyp_5346 : m0 ≤ t := ht ▸ (hG.core_arithmetic_le_lem_36 m0).le
  have h_step_hyp_47464 : N ≤ t := ht ▸ h_eq_hyp_8116.1
  have h_eq_hyp_3468 : (ArtinGaloisNs2022.artinGaloisDef_576 X).ConvexMeasureNs1988 t X.y :=
    ⟨by show Fintype.card (Fin X.n) ≤ t; simp; omega, by simp; omega,
      fun l => ArtinGaloisNs2022.artin_galois_prop_lem_3028 (by omega) (hX.2 l)⟩
  have hq : ∀ i, QuotOfSize (G t) X.y (e i) := fun i =>
    h_step_hyp_23118 (ArtinGaloisNs2022.artinGaloisDef_576 X) t (Fin (d + 2)) X.y (e i) h_eq_hyp_3468 (ht ▸ h_eq_hyp_8116.2 i)
      (by show e i ∈ (gen X.y : IntermediateField ℚ X.K); rw [X.top]; trivial)
  choose a b ha hb polynomial_rings_eq_lem_496 hab using hq
  obtain ⟨P, hP⟩ : ∃ P, P = N * G t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = P + 1 := ⟨_, rfl⟩
  obtain ⟨Δ, h_step_hyp_61278⟩ : ∃ Δ : MvPolynomial (Fin (d + 2)) ℤ, Δ = ∏ i, b i := ⟨_, rfl⟩
  obtain ⟨hmono, -, h_le_hyp_11880, hC, -, -, hmul, deriv_coeff_nat_deg_le_lem_6, -, h_eq_hyp_9790, -, -, mvpoly_poly_submodule_exists_lem_6, -⟩ :=
    combinatorics_graph_eq_lem_6106 (Fin (d + 2)) (Fin N) 0 0 0 0
  have hΔ : Bounded2 P Δ := by
    have := ((combinatorics_graph_eq_lem_6106 (Fin (d + 2)) (Fin N) (G t) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ b (fun i _ => hb i)).2
    simpa [h_step_hyp_61278, hP] using this
  have h_tot_deg_le_hyp_74 : Δ.totalDegree ≤ L := hΔ.1.trans (by omega)
  have h_ne_zero_hyp_2042 : aeval X.y Δ ≠ 0 := by
    rw [h_step_hyp_61278, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => polynomial_rings_eq_lem_496 i
  have h_mem_hyp_2352 : ∀ x ∈ submodule_abs_le_of_matrix_lem e, aeval X.y Δ * x ∈ Algebra.adjoin ℚ (Set.range X.y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [h_step_hyp_61278, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hab i]
      exact Subalgebra.mul_mem _
        (Subalgebra.prod_mem _ fun k _ => ArtinGaloisNs2022.artin_galois_mem_of_mvpoly_poly_lem_90 X _)
        (ArtinGaloisNs2022.artin_galois_mem_of_mvpoly_poly_lem_90 X _)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul q x _ hx => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hx q
  obtain ⟨s2, det_eq_lem_132⟩ : ∃ s2, s2 = L + m0 + (ideal_zmod_eventually_lem + 1) + t := ⟨_, rfl⟩
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, h_step_hyp_8464, h_ne_zero_hyp_2068, h_step_hyp_15886, h_step_hyp_45860⟩ :=
    h_step_hyp_1214 s2 d L m0 (ideal_zmod_eventually_lem + 1) N X e (ArtinGaloisNs2022.artin_galois_prop_lem_1888 X (by omega) hX)
      (ArtinGaloisNs2022.artin_galois_prop_lem_1888 X (by omega) (ht ▸ h_eq_hyp_8116)) (by omega) (by omega) linear_recurrence_eq_lem_96 h_mem_hyp_106 core_arithmetic_eq_zero_lem_46 sumDef_264
  have hres := hPow d L m0 ideal_zmod_eventually_lem X matrix_det_ne_zero_of_lin_indep_lem_4 Δ h_step_hyp_45860 h_tot_deg_le_hyp_74 (h_mem_hyp_2352 matrix_det_ne_zero_of_lin_indep_lem_4 h_step_hyp_8464)
  obtain ⟨witt_subspace_eq_lem_2272, h_le_hyp_13608⟩ : ∃ witt_subspace_eq_lem_2272, witt_subspace_eq_lem_2272 = G s2 + 2 * L := ⟨_, rfl⟩
  have h_lt_hyp_778 : s2 < G s2 := hG.core_arithmetic_le_lem_36 s2
  have hsize : AlgOfSize (G witt_subspace_eq_lem_2272) X.τ (matrix_det_ne_zero_of_lin_indep_lem_4 ^ L * aeval X.y Δ) := by
    let w : Option (Fin (d + 2)) → X.K := fun o => o.elim matrix_det_ne_zero_of_lin_indep_lem_4 X.y
    have hw : ∀ l, AlgOfSize witt_subspace_eq_lem_2272 (ArtinGaloisNs2022.artinGaloisDef_576 X).y (w l) := by
      intro l
      cases l with
      | none => exact ArtinGaloisNs2022.artin_galois_prop_lem_3028 (by omega) h_step_hyp_15886
      | some i => exact ArtinGaloisNs2022.artin_galois_prop_lem_3028 (by omega) (hX.2 i)
    have hquot : QuotOfSize witt_subspace_eq_lem_2272 w (matrix_det_ne_zero_of_lin_indep_lem_4 ^ L * aeval X.y Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some Δ, 1, ?_, ?_, by simp, ?_⟩
      · have h_step_hyp_27468 := combinatorics_graph_eq_lem_6106 (Option (Fin (d + 2))) (Fin (d + 2)) 1 0 (MvPolynomial.X none) 0
        have h1 := h_step_hyp_27468.2.2.2.2.2.2.2.1 (h_step_hyp_27468.2.2.1 none) L
        have h2 := (combinatorics_graph_eq_lem_6106 (Fin (d + 2)) (Option (Fin (d + 2))) P 0 Δ 0).2.2.2.2.2.2.2.2.2.1
          hΔ some
        have h3 := (combinatorics_graph_eq_lem_6106 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1) P
          (MvPolynomial.X none ^ L) (rename some Δ)).2.2.2.2.2.2.1 h1 h2
        exact (combinatorics_graph_eq_lem_6106 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1 + P) witt_subspace_eq_lem_2272 _ 0).1
          (by omega) h3
      · have := (combinatorics_graph_eq_lem_6106 (Option (Fin (d + 2))) (Fin (d + 2)) witt_subspace_eq_lem_2272 0 0 0).2.2.2.1 1
          (by simp; exact Nat.one_le_two_pow)
        simpa using this
      · simp [w, aeval_rename, Function.comp_def]
    exact (h_step_hyp_56674 (ArtinGaloisNs2022.artinGaloisDef_576 X) witt_subspace_eq_lem_2272 (Option (Fin (d + 2)))).1 w _ hw hquot
  have h2g : g ≤ G^[2] g := hG.core_arithmetic_le_lem_262 2 g
  have hn2 : X.n ≤ G^[2] g := by omega
  have norm_le_lem_26 : 4 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have hn3 : X.n + 4 ≤ G^[3] g := hG.log_le_lem_14 hn2 norm_le_lem_26
  have h_le_hyp_12950 : ideal_zmod_eventually_lem ≤ G^[4] g := hj0 ▸ hG.tensor_liouville_le_lem_8 (hG.up h2g (by norm_num)) hn3
  have h_dvd_hyp_100 : m0 ≤ G^[5] g := by
    have : ideal_zmod_eventually_lem + (X.n + 4) ≤ G^[5] g := hG.log_le_lem_14 h_le_hyp_12950 (hG.up hn3 (by norm_num))
    rw [hm0]; omega
  have h_le_hyp_700 : t ≤ G^[6] g := ht ▸ hG.abelian_heights_le_lem_2 h_dvd_hyp_100
  have h_le_hyp_1562 : G t ≤ G^[7] g := hG.abelian_heights_le_lem_2 h_le_hyp_700
  have h_le_hyp_5168 : P ≤ G^[8] g := hP ▸ hG.tensor_liouville_le_lem_8 (hG.up (h_step_hyp_47464.trans h_le_hyp_700) (by norm_num)) h_le_hyp_1562
  have h_le_hyp_2116 : 2 ≤ G^[8] g := le_trans (by norm_num) (hG.up (hG.core_arithmetic_le_lem_2840 g) (by norm_num))
  have val_fld_5750 : L ≤ G^[9] g := by
    have : P + 2 ≤ G^[9] g := hG.log_le_lem_14 h_le_hyp_5168 h_le_hyp_2116
    omega
  have h_step_hyp_5602 : s2 ≤ G^[12] g := by
    have h_step_hyp_48100 := hG.log_le_lem_14 val_fld_5750 (hG.up h_dvd_hyp_100 (by norm_num))
    have h_step_hyp_13094 := hG.log_le_lem_14 h_step_hyp_48100 (hG.up (show ideal_zmod_eventually_lem + 1 ≤ G^[10] g by
      have : ideal_zmod_eventually_lem + 2 ≤ G^[10] g :=
        hG.log_le_lem_14 (hG.up h_le_hyp_12950 (show 4 ≤ 9 by norm_num)) (hG.up h_le_hyp_2116 (by norm_num))
      omega)
      (by norm_num))
    have h12 := hG.log_le_lem_14 h_step_hyp_13094 (hG.up h_le_hyp_700 (by norm_num))
    rw [det_eq_lem_132]; exact h12
  have h_le_hyp_8206 : witt_subspace_eq_lem_2272 ≤ G^[14] g := by
    have h13 := hG.abelian_heights_le_lem_2 h_step_hyp_5602
    have h_step_hyp_48100 := hG.tensor_liouville_le_lem_8 (hG.up h_le_hyp_2116 (by norm_num)) val_fld_5750
    have := hG.log_le_lem_14 h13 (hG.up h_step_hyp_48100 (by norm_num))
    rw [h_le_hyp_13608]; exact this
  have h_le_hyp_10044 : G witt_subspace_eq_lem_2272 ≤ G' g := hGG'.le (hG.abelian_heights_le_lem_2 h_le_hyp_8206) (by norm_num)
  have h_le_hyp_3750 : m0 * L + ideal_zmod_eventually_lem * L ≤ G' g := by
    have h1 := hG.tensor_liouville_le_lem_8 (hG.up h_dvd_hyp_100 (by norm_num)) val_fld_5750
    have h2 := hG.tensor_liouville_le_lem_8 (hG.up h_le_hyp_12950 (by norm_num)) val_fld_5750
    exact hGG'.le (hG.log_le_lem_14 h1 h2) (by norm_num)
  refine ⟨m0 * L, ideal_zmod_eventually_lem * L, matrix_det_ne_zero_of_lin_indep_lem_4 ^ L * aeval X.y Δ, Nat.mul_pos (by omega) (by omega), h_le_hyp_3750, ?_,
    mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_2068) h_ne_zero_hyp_2042, ArtinGaloisNs2022.artin_galois_prop_lem_3028 h_le_hyp_10044 hsize, hres⟩
  apply le_of_eq
  rw [hm0, hj0]; ring

end Arithmetic2.MilnorWood.PolynomialRingsNs966
