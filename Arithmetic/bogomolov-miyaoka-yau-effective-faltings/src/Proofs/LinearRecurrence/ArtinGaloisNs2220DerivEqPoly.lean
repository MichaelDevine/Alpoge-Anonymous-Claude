import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace LinearRecurrenceNs92

open Polynomial

theorem deriv_eq_of_poly_lem_4 {R : Type*} [CommRing R] [IsAddTorsionFree R] (p : Polynomial R)
    (r : R) : derivative (p.scaleRoots r) = (derivative p).scaleRoots r := by
  ext i
  simp only [coeff_derivative, coeff_scaleRoots, natDegree_derivative]
  rw [show p.natDegree - (i + 1) = p.natDegree - 1 - i by omega]
  ring

theorem separable_prop_of_poly_lem {R : Type*} [CommRing R] [IsAddTorsionFree R] {p : Polynomial R}
    (hp : p.Separable) {r : R} (hr : IsUnit r) : (p.scaleRoots r).Separable := by
  unfold Polynomial.Separable at hp ⊢
  rw [deriv_eq_of_poly_lem_4]
  exact isCoprime_scaleRoots _ _ _ hr hp

theorem card_eq_zero_lem {α R : Type*} [CommRing R] {l : Filter α} (P : Polynomial (α → R))
    (h : P.map (Filter.Germ.coeRingHom l) = 0) :
    ∀ᶠ x in l, P.map (Pi.evalRingHom (fun _ => R) x) = 0 := by
  have hc : ∀ n ∈ P.support, ∀ᶠ x in l, P.coeff n x = 0 := by
    intro n _
    have h1 := congrArg (fun Q => Polynomial.coeff Q n) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    have h2 : ((P.coeff n : α → R) : l.Germ R) = ((0 : α → R) : l.Germ R) := h1
    exact Filter.Germ.coe_eq.1 h2
  filter_upwards [(Filter.eventually_all_finset _).2 hc] with x hx
  ext n
  simp only [Polynomial.coeff_map, Pi.evalRingHom_apply, Polynomial.coeff_zero]
  by_cases hn : n ∈ P.support
  · exact hx n hn
  · rw [Polynomial.notMem_support_iff.1 hn]
    rfl

theorem artin_galois_mem_lem_386 {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)
    (hs : O.valuation (s : K) < 1) (c : K) (n : ℤ) (hc : O.valuation c = O.valuation (s ^ n : Kˣ))
    (k : ℕ) (hk : 0 ≤ n + k) : c * (s : K) ^ k ∈ O := by
  have coeff_ne_zero_of_val_lem : O.valuation (s : K) ≠ 0 := (Valuation.ne_zero_iff _).2 s.ne_zero
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, hc, Units.val_zpow_eq_zpow_val,
    map_zpow₀, map_pow, ← zpow_natCast, ← zpow_add₀ coeff_ne_zero_of_val_lem]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
  rw [hj, zpow_natCast]
  exact pow_le_one₀ zero_le hs.le

end LinearRecurrenceNs92

namespace LinearRecurrenceNs92

open Polynomial

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred1580 := by
  intro _ core_arithmetic_eq_lem_14054 val_fld_3282 G L _ _ hfin
  obtain ⟨-, hs1, h_step_hyp_30152, deriv_coeff_nat_deg_le_lem_6, -⟩ := val_fld_3282 G
  let pb := Field.powerBasisOfFiniteOfSeparable G.K L
  have hint : IsIntegral G.K pb.gen := pb.isIntegral_gen
  set p := minpoly G.K pb.gen with hp
  have matrix_linear_eq_lem_7668 : p.Monic := minpoly.monic hint
  have h_separable_hyp_14 : p.Separable := Algebra.IsSeparable.isSeparable G.K pb.gen
  set d := p.natDegree with h_diff_on_diff_hyp_6
  have hd : 0 < d := minpoly.natDegree_pos hint
  have hex : ∀ i, ∃ n : ℤ, p.coeff i = 0 ∨
      G.O.valuation (p.coeff i) = G.O.valuation (G.s ^ n : G.Kˣ) := by
    intro i
    by_cases h : p.coeff i = 0
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨n, hn⟩ := h_step_hyp_30152 _ h
      exact ⟨n, Or.inr hn⟩
  choose n hn using hex
  set M := ∑ i ∈ Finset.range d, (-(n i)).toNat with hM
  set r : G.K := (G.s : G.K) ^ M with hr
  have h_poly_hyp_18 : IsUnit r := by rw [hr]; exact G.s.isUnit.pow M
  set q := p.scaleRoots r with hq
  have hqm : q.Monic := (monic_scaleRoots_iff r).2 matrix_linear_eq_lem_7668
  have h_step_hyp_9328 : q.natDegree = d := natDegree_scaleRoots p r
  have h_separable_hyp : q.Separable := separable_prop_of_poly_lem h_separable_hyp_14 h_poly_hyp_18
  have h_step_hyp_40776 : ∀ i : ℕ, i < d → q.coeff i ∈ G.O := by
    intro i hi
    rw [hq, coeff_scaleRoots, hr, ← pow_mul]
    rcases hn i with h0 | core_arithmetic_eq_lem_15176
    · rw [h0, zero_mul]; exact G.O.zero_mem
    · apply artin_galois_mem_lem_386 G.O G.s hs1 _ (n i) core_arithmetic_eq_lem_15176
      have h1 : (-(n i)).toNat ≤ M :=
        Finset.single_le_sum (f := fun j => (-(n j)).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)
      have h2 : M ≤ M * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : ((-(n i)).toNat : ℤ) ≤ ((M * (p.natDegree - i) : ℕ) : ℤ) := by
        exact_mod_cast h1.trans h2
      omega
  choose f hf using fun i : Fin d => (G.mem _).1 (h_step_hyp_40776 i i.2)
  let b : ℂ → Fin d → ℂ := fun s i => f i s
  have hb : AnalyticAt ℂ b 0 := AnalyticAt.pi fun i => (hf i).1
  have h_step_hyp_22194 : q = X ^ d + ∑ i : Fin d, C (q.coeff i) * X ^ (i : ℕ) := by
    conv_lhs => rw [hqm.as_sum, h_step_hyp_9328]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i) d]
  set cr := Filter.Germ.coeRingHom (R := ℂ) (𝓝[≠] (0 : ℂ)) with h_step_hyp_41694
  let Q : Polynomial (ℂ → ℂ) := X ^ d + ∑ i : Fin d, C (f i) * X ^ (i : ℕ)
  have hQ : Q.map cr = q.map G.ι := by
    rw [h_step_hyp_22194]
    simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).2]
    rfl
  have hQs : ∀ s, Q.map (Pi.evalRingHom (fun _ => ℂ) s) = Arithmetic2.MilnorWood.coeff_le_lem_2 (b s) := by
    intro s
    simp [Q, b, Arithmetic2.MilnorWood.coeff_le_lem_2, Polynomial.map_sum]
  have hsep : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (Arithmetic2.MilnorWood.coeff_le_lem_2 (b s)).Separable := by
    obtain ⟨u, v, huv⟩ := h_separable_hyp
    have hsurj : Function.Surjective cr := fun g => Filter.Germ.inductionOn g fun h => ⟨h, rfl⟩
    obtain ⟨U, hU⟩ := Polynomial.map_surjective cr hsurj (u.map G.ι)
    obtain ⟨V, hV⟩ := Polynomial.map_surjective cr hsurj (v.map G.ι)
    have h0 : (U * Q + V * derivative Q - 1).map cr = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, hU, hV, hQ, Polynomial.map_one, derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, ← Polynomial.map_add, huv, Polynomial.map_one, sub_self]
    filter_upwards [card_eq_zero_lem _ h0] with s hs
    refine ⟨U.map (Pi.evalRingHom _ s), V.map (Pi.evalRingHom _ s), ?_⟩
    rw [← hQs, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
    rw [Polynomial.map_sub, Polynomial.map_one, sub_eq_zero] at hs
    exact hs
  obtain ⟨N, y, hN, hy, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_14054 d b hb hsep
  let Y : ℂ → ℂ := fun s => y s ⟨0, hd⟩
  have hY : AnalyticAt ℂ Y 0 := (analyticAt_pi_iff (f := fun i s => y s i)).1 hy ⟨0, hd⟩
  obtain ⟨γ, hγ⟩ := (G.range Y).2 hY.meromorphicAt
  obtain ⟨h_step_hyp_37566, h_le_hyp_11726, -⟩ := deriv_coeff_nat_deg_le_lem_6 N hN
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : q.eval₂ h_step_hyp_37566 γ = 0 := by
    apply G.ι.injective
    rw [map_zero]
    have h_le_hyp_7494 : ∀ i : Fin d, G.ι (h_step_hyp_37566 (q.coeff i)) = cr (fun s => f i (s ^ N)) :=
      fun i => h_le_hyp_11726 _ _ (hf i).2
    have hγ' : G.ι γ = cr Y := hγ
    calc G.ι (q.eval₂ h_step_hyp_37566 γ)
        = cr (Y ^ d + ∑ i : Fin d, (fun s => f i (s ^ N)) * Y ^ (i : ℕ)) := by
          conv_lhs => rw [h_step_hyp_22194]
          simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, map_add,
            map_pow, map_sum, map_mul, hγ', h_le_hyp_7494]
      _ = cr 0 := by
          apply Filter.Germ.coe_eq.2
          filter_upwards [nhdsWithin_le_nhds matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
          have he := congrArg (Polynomial.eval (Y s)) hs
          rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [Y])] at he
          simpa [Arithmetic2.MilnorWood.coeff_le_lem_2, eval_finsetSum, b, Finset.sum_apply] using he
      _ = 0 := map_zero cr
  have h_step_hyp_45300 : h_step_hyp_37566 r ≠ 0 := (map_ne_zero h_step_hyp_37566).2 h_poly_hyp_18.ne_zero
  set x := γ / h_step_hyp_37566 r with hx
  have hpx : p.eval₂ h_step_hyp_37566 x = 0 := by
    have h := scaleRoots_eval₂_mul (p := p) h_step_hyp_37566 x r
    rw [hx, mul_div_cancel₀ _ h_step_hyp_45300, ← hq, witt_subspace_prop_of_mvpoly_poly_lem_138] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ h_step_hyp_45300)
  have hp0 : p ≠ 0 := matrix_linear_eq_lem_7668.ne_zero
  have artin_galois_exists_of_submodule_matrix_lem : minpoly G.K pb.gen = minpoly G.K (AdjoinRoot.powerBasis hp0).gen :=
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic matrix_linear_eq_lem_7668).symm
  let h_step_hyp_36816 : L →+* G.K :=
    (AdjoinRoot.lift h_step_hyp_37566 x hpx).comp (pb.equivOfMinpoly (AdjoinRoot.powerBasis hp0) artin_galois_exists_of_submodule_matrix_lem).toRingHom
  have h_mem_hyp_3380 : ∀ a, h_step_hyp_36816 (algebraMap G.K L a) = h_step_hyp_37566 a := by
    intro a
    show AdjoinRoot.lift h_step_hyp_37566 x hpx ((pb.equivOfMinpoly _ artin_galois_exists_of_submodule_matrix_lem) (algebraMap G.K L a)) = h_step_hyp_37566 a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  refine ⟨N, hN, h_step_hyp_36816, fun a g hg => ?_⟩
  show G.ι (h_step_hyp_36816 (algebraMap G.K L a)) = _
  rw [h_mem_hyp_3380]
  exact h_le_hyp_11726 a g hg

end LinearRecurrenceNs92

theorem LinearRecurrenceNs92 : IsCoreArithmeticEqPred1580 := by
  exact LinearRecurrenceNs92.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
