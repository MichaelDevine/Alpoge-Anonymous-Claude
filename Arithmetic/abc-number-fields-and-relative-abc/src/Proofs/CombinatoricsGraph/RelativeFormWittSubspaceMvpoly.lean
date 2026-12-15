import Proofs.WittSubspace.RelativeFormDefsOrderPart2
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart6
import Proofs.ArtinGalois.CombinatoricsGraphNs338ArtinGaloisNePart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs338LinearRecurrence4

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)

namespace AbelianHeightsNs42
variable {k γ ι : Type} [Field k]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 hg hP

theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ τ g 0 P 0
  exact h hP f

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_118 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded2 g R) :
    PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g 0 0 0
  exact h R hR

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
             aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_le_lem_62 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ height_2 c := by
  unfold height_2
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => log_height_le_lem_88 (c j)
  linarith

theorem abelian_heights_le_lem_120 {b : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have deriv_coeff_nat_deg_le_lem_6 : (b + n + 2) ^ 2 ≤ coreArithmeticDef_1626 b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans
        (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (deriv_coeff_nat_deg_le_lem_6.trans (hG.2 n)), hlt.trans_le (deriv_coeff_nat_deg_le_lem_6.trans (hG.2 n))⟩

theorem core_arithmetic_le_lem_262 {b : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (abelian_heights_le_lem_120 hG _).1

theorem val_iff_lem_104 [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 b G) (witt_subspace_prop_of_mvpoly_poly_lem_138 : Lang.AbelianHeightsNs158 G)
    (coreArithmeticDef_1500 : PolynomialRingsNs1758 b G) {d g : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    (hd : d ≤ b)
    (hsize : 𝓛.PolynomialRingsNs10 g) (hst : IsMvpolyPolyPropPred234 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * height_2 c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < coreArithmeticDef_1626 b g := by unfold coreArithmeticDef_1626; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := coreArithmeticDef_1500 (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (abelian_heights_le_lem_120 hG g).1 (hsize.2.1 i))
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_inj_le_lem_8 _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [polynomial_rings_eq_of_mvpoly_poly_lem_232]; conv_lhs => rw [hunique f]
  have hbound := witt_subspace_prop_of_mvpoly_poly_lem_138 (G (G g)) k 𝓛.γ c (a l) _
      (combinatorics_graph_prop_of_mvpoly_poly_lem_118 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hPb e))
    (by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [core_arithmetic_eq_lem_7230])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [height_2] using hbound

end AbelianHeightsNs42

open AbelianHeightsNs42 in
theorem abelian_heights_eq_lem_380 : AbelianHeightsNs42 := by
  intro b G G' core_arithmetic_exists_lem_630 witt_subspace_prop_of_mvpoly_poly_lem_138 coreArithmeticDef_1500 k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := core_arithmetic_exists_lem_630.1
  set N := G (G (G g))
  have hH := mvpoly_poly_le_lem_62 c
  have h_step_hyp_46074 : ∑ l, ht (a l) ≤ d * (N * height_2 c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * height_2 c :=
          Finset.sum_le_sum fun l _ => val_iff_lem_104 hG witt_subspace_prop_of_mvpoly_poly_lem_138 coreArithmeticDef_1500 hd hsize hst hs l
      _ = d * (N * height_2 c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (abelian_heights_le_lem_120 hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply',
                                    Function.iterate_zero_apply]
    have h_eq_hyp_32 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact core_arithmetic_le_lem_262 hG 5 _
    exact h1.trans_le ((h4 ▸ h_eq_hyp_32).trans (core_arithmetic_exists_lem_630.2 g))
  have h_lt_hyp_1068 : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < height_2 c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * height_2 c) + d * height_2 c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * height_2 c := by push_cast; ring
    _ < G' g * height_2 c := mul_lt_mul_of_pos_right h_lt_hyp_1068 hpos

end Arithmetic2.RelativeForm

end

namespace Arithmetic2.RelativeForm
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open AbcStatement (ht)

namespace CombinatoricsGraphNs338

theorem log_sum_le_of_prod_lem_2 {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι)
    (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s,
        mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have diff_on_diff_exists_lem_8 : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s,
      Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have h_eq_hyp_7622 : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [h_eq_hyp_7622, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, h_eq_hyp_7622]
  exact div_le_div_of_nonneg_right diff_on_diff_exists_lem_8 hw.le

end CombinatoricsGraphNs338

open CombinatoricsGraphNs338 in
theorem combinatorics_graph_eq_lem_2064 : MvpolyPolyFinrankStruct4 := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have IsPolyCoeffNatDegLePred6 : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have core_arithmetic_exists_lem_828 : 0 < d := hd ▸ finrank_pos
  have h_step_hyp_40776 : ∀ l : Fin d, coeffDef_90 k d x₀ l = p.coeff l := fun l => rfl
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (coeffDef_90 k d x₀ l) with ha
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, IsPolyCoeffNatDegLePred6, Finset.sum_range_succ, ← IsPolyCoeffNatDegLePred6, hmonic.coeff_natDegree,
          IsPolyCoeffNatDegLePred6, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ,
        mulHeight₁ (a l) ^ 1 := by
      refine prod_le_lem_106 Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_)
          (fun v core_arithmetic_eq_lem_15176 => ?_)
      · simpa only [pow_one] using prod_le_of_sum_lem_8 v core_arithmetic_exists_lem_828 a x₀ witt_subspace_prop_of_mvpoly_poly_lem_138
      · simpa only [pow_one] using prod_le_of_sum_lem_2
            (isNonarchimedean v core_arithmetic_eq_lem_15176) a x₀ witt_subspace_prop_of_mvpoly_poly_lem_138
    have h := log_sum_le_of_prod_lem_2 Finset.univ a x₀ (Nat.cast_pos.mpr core_arithmetic_exists_lem_828) 1 hH
    have hinv : ∀ l, ht (a l) = ht (coeffDef_90 k d x₀ l) := fun l => artin_galois_eq_lem_7158 (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have h_diff_hyp_84 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr core_arithmetic_exists_lem_828)).trans
        (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have mvpoly_poly_tot_deg_le_lem_206 : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← IsPolyCoeffNatDegLePred6, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have h_step_hyp_39036 : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by
      rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have h_step_hyp_22826 : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine artin_galois_eq_lem_8290 (k := k) x₀ (r i)
          (linear_recurrence_prop_lem_4 (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (coeffDef_90 k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) :=
        fun l => by
      have h := congrArg (fun q => Polynomial.coeff q l) mvpoly_poly_tot_deg_le_lem_206
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, h_step_hyp_39036]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) =
        v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2)
        (one_le_pow₀ (by norm_num))
    have zmodDef_48 : MvPolynomial.aeval y P =
        algebraMap k L (MvPolynomial.aeval (coeffDef_90 k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (coeffDef_90 k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine prod_le_lem_106 Finset.univ r _ _ e (by positivity) (fun v _ => ?_)
          (fun v core_arithmetic_eq_lem_15176 => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := card_prod_le_lem_30 v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 :=
              Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (supp_coeff_le_of_mvpoly_poly_lem_28 v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v core_arithmetic_eq_lem_15176
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact prod_le_lem_224 hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (polynomial_rings_le_of_mvpoly_poly_lem_58 hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := log_sum_le_of_prod_lem_2 Finset.univ r _ (by positivity) e hH
    rw [zmodDef_48, artin_galois_eq_lem_7158] at h
    simp only [h_step_hyp_22826, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have h_log_hyp_572 : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_exists_lem_828
    have h_eq_hyp_7622 : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he h_eq_hyp_7622, mul_nonneg (mul_nonneg he h_eq_hyp_7622) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d),
          mul_nonneg (mul_nonneg he h_eq_hyp_7622) (by linarith : (0 : ℝ) ≤ d)]

end Arithmetic2.RelativeForm

namespace Arithmetic2.RelativeForm

theorem core_arithmetic_eq_lem_12180 : IsMatrixLePred4 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum,
      fun C diff_det_eq_of_matrix_lem_6 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C diff_det_eq_of_matrix_lem_6).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C diff_det_eq_of_matrix_lem_6).2 w fun a l => hw a (f l)

end Arithmetic2.RelativeForm
