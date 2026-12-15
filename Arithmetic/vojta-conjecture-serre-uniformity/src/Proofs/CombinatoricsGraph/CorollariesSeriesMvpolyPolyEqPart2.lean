module
public import Proofs.PolynomialRings.CorollariesPolynomialRings1196
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs868
import Proofs.CoreArithmetic.CorollariesNormLtPred6
import Proofs.CoreArithmetic.CorollariesCoeffNormEq

@[expose] public section

namespace Corollaries

open UpperHalfPlane

section MatrixLinearReductionNs2

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private lemma mvpoly_poly_eq_lem_206 {S : Type} [CommRing S] (φ : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map φ (mvpolyPolyDef_162 E y) = mvpolyPolyDef_162 E (φ ∘ y) := by
  simp [mvpolyPolyDef_162, map_prod, map_sub, map_sum, map_mul]

private lemma mvpoly_poly_sum_eq_lem_76 {E : Finset (Equiv.Perm ι)} {e : Equiv.Perm ι} (he : e ∉ E)
    (y : ι → R) : mvpolyPolyDef_162 (insert e E) y =
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) *
        mvpolyPolyDef_162 E y := by
  unfold mvpolyPolyDef_162
  rw [Finset.prod_insert he]

private lemma mvpoly_poly_supp_mem_lem (y : ι → R) (e : Equiv.Perm ι)
    (Q : MvPolynomial (Option ι) R) (m : Option ι →₀ ℕ) :
    ((MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) * Q).coeff m =
      (if none ∈ m.support then Q.coeff (m - Finsupp.single none 1) else 0) -
        ∑ a, y (e a) * (if some a ∈ m.support then Q.coeff (m - Finsupp.single (some a) 1)
          else 0) := by
  rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', Finset.sum_mul,
    MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (MvPolynomial.X _) (MvPolynomial.C _), mul_assoc, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X_mul']

private lemma coeff_eq_zero_of_card_lem_2 (E : Finset (Equiv.Perm ι)) (y : ι → R)
    (m : Option ι →₀ ℕ) (hm : E.card < m none) : (mvpolyPolyDef_162 E y).coeff m = 0 := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm
    simp [mvpolyPolyDef_162, MvPolynomial.coeff_one, Ne.symm hm0]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he] at hm
    rw [mvpoly_poly_sum_eq_lem_76 he, mvpoly_poly_supp_mem_lem]
    have h1 : (if none ∈ m.support then (mvpolyPolyDef_162 s y).coeff (m - Finsupp.single none 1)
        else 0) = 0 := by
      split_ifs
      · exact ih _ (by simp; omega)
      · rfl
    rw [h1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · rw [ih _ (by simp; omega), mul_zero]
    · rw [mul_zero]

private lemma card_coeff_eq_lem_8 (E : Finset (Equiv.Perm ι)) (t : R) (y : ι → R)
    (m : Option ι →₀ ℕ) :
    (mvpolyPolyDef_162 E fun i => t * y i).coeff m =
      t ^ (E.card - m none) * (mvpolyPolyDef_162 E y).coeff m := by
  induction E using Finset.induction_on generalizing m with
  | empty => simp [mvpolyPolyDef_162]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hL := mvpoly_poly_supp_mem_lem (fun i => t * y i) e (mvpolyPolyDef_162 s fun i => t * y i) m
    rw [mvpoly_poly_sum_eq_lem_76 he, mvpoly_poly_sum_eq_lem_76 he, hL, mvpoly_poly_supp_mem_lem]
    have hA : (if none ∈ m.support then
          (mvpolyPolyDef_162 s fun i => t * y i).coeff (m - Finsupp.single none 1) else 0) =
        t ^ (s.card + 1 - m none) * (if none ∈ m.support then
          (mvpolyPolyDef_162 s y).coeff (m - Finsupp.single none 1) else 0) := by
      split_ifs with h
      · rw [ih]
        have hn : m none ≠ 0 := Finsupp.mem_support_iff.1 h
        have hδ : (m - Finsupp.single none 1 : Option ι →₀ ℕ) none = m none - 1 := by simp
        rw [hδ]
        by_cases hle : m none - 1 ≤ s.card
        · rw [show s.card - (m none - 1) = s.card + 1 - m none by omega]
        · rw [coeff_eq_zero_of_card_lem_2 s y _ (by rw [hδ]; omega), mul_zero, mul_zero]
      · rw [mul_zero]
    have hB : ∀ a, t * y (e a) * (if some a ∈ m.support then
          (mvpolyPolyDef_162 s fun i => t * y i).coeff (m - Finsupp.single (some a) 1) else 0) =
        t ^ (s.card + 1 - m none) * (y (e a) * (if some a ∈ m.support then
          (mvpolyPolyDef_162 s y).coeff (m - Finsupp.single (some a) 1) else 0)) := by
      intro a
      split_ifs
      · rw [ih]
        have hδ : (m - Finsupp.single (some a) 1 : Option ι →₀ ℕ) none = m none := by simp
        rw [hδ]
        by_cases hle : m none ≤ s.card
        · rw [show s.card + 1 - m none = s.card - m none + 1 by omega, pow_succ]
          ring
        · rw [coeff_eq_zero_of_card_lem_2 s y _ (by rw [hδ]; omega)]
          ring
      · ring
    rw [hA, Finset.sum_congr rfl fun a _ => hB a, ← Finset.mul_sum, ← mul_sub]

end MatrixLinearReductionNs2

section Series

private lemma sum_mem_lem_898 {p A : ℕ} {α : Type} (s : Finset α) {f : α → ℍ → ℂ}
    {φ : α → PowerSeries ℂ} (h : ∀ i ∈ s, CoreArithmeticNs868 p A (f i) (φ i)) :
    CoreArithmeticNs868 p A (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, φ i) := by
  intro τ
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact hasSum_sum fun i hi => h i hi τ

private lemma coeff_lt_lem_12 (p : ℕ) : CoreArithmeticNs868 p 0 (fun _ => 1) 1 := by
  intro τ
  simp only [pow_zero, mul_one, PowerSeries.coeff_one]
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext n
  split_ifs <;> simp_all

private lemma CoreArithmeticNs868.combinatorics_graph_eq_lem_2012 {p : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hf : CoreArithmeticNs868 p 0 f φ) (hg : CoreArithmeticNs868 p 0 g φ) : f = g := by
  funext τ
  have h1 := hf τ
  have h2 := hg τ
  simp only [pow_zero, one_mul] at h1 h2
  exact h1.unique h2

private def combinatoricsGraphDef_262 (p : ℕ) (hp : 0 < p) : Subring (PowerSeries ℂ) where
  carrier := {φ | ∃ f : ℍ → ℂ, CoreArithmeticNs868 p 0 f φ}
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.mul hp hg⟩
  one_mem' := ⟨_, coeff_lt_lem_12 p⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  zero_mem' := ⟨fun _ => 0, fun τ => by simp⟩
  neg_mem' := by
    rintro φ ⟨f, hf⟩
    have e : PowerSeries.C (-1 : ℂ) * φ = -φ := by simp
    exact ⟨_, e ▸ hf.sum_mem_lem_8 (-1)⟩

private lemma combinatorics_graph_prop_lem_528 {p : ℕ} {hp : 0 < p} {φ : PowerSeries ℂ} :
    φ ∈ combinatoricsGraphDef_262 p hp ↔ ∃ f : ℍ → ℂ, CoreArithmeticNs868 p 0 f φ := Iff.rfl

private noncomputable def IsCombinatoricsGraphLtPred8 {p : ℕ} {hp : 0 < p} (φ : combinatoricsGraphDef_262 p hp) : ℍ → ℂ :=
  (combinatorics_graph_prop_lem_528.1 φ.2).choose

private lemma combinatorics_graph_lt_lem_446 {p : ℕ} {hp : 0 < p} (φ : combinatoricsGraphDef_262 p hp) : CoreArithmeticNs868 p 0 (IsCombinatoricsGraphLtPred8 φ) φ :=
  (combinatorics_graph_prop_lem_528.1 φ.2).choose_spec

private noncomputable def combinatoricsGraphDef_62 (p : ℕ) (hp : 0 < p) : combinatoricsGraphDef_262 p hp →+* (ℍ → ℂ) where
  toFun := IsCombinatoricsGraphLtPred8
  map_one' := (combinatorics_graph_lt_lem_446 1).combinatorics_graph_eq_lem_2012 (coeff_lt_lem_12 p)
  map_mul' φ ψ := (combinatorics_graph_lt_lem_446 (φ * ψ)).combinatorics_graph_eq_lem_2012 ((combinatorics_graph_lt_lem_446 φ).mul hp (combinatorics_graph_lt_lem_446 ψ))
  map_zero' := (combinatorics_graph_lt_lem_446 0).combinatorics_graph_eq_lem_2012 fun τ => by simp
  map_add' φ ψ := (combinatorics_graph_lt_lem_446 (φ + ψ)).combinatorics_graph_eq_lem_2012 ((combinatorics_graph_lt_lem_446 φ).add (combinatorics_graph_lt_lem_446 ψ))

private lemma combinatorics_graph_prop_lem_1334 {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : PolynomialRingsNs2194 1 1 discrMatrixDef fun n => (c n : ℂ)) :
    CoreArithmeticNs868 p p discrMatrixDef (polynomialRingsDef_1196 ℂ p c) := by
  intro τ
  set T := Function.Periodic.qParam p (τ : ℂ)
  have hq : Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) = T ^ p := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [T, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h := hc.2 τ
  rw [hq, pow_one] at h
  have hinj : Function.Injective fun n : ℕ => p * n := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hp hab
  refine (hinj.hasSum_iff fun r hr => ?_).1 ?_
  · have hd : ¬ p ∣ r := fun ⟨k, hk⟩ => hr ⟨k, hk.symm⟩
    simp [polynomialRingsDef_1196, PowerSeries.coeff_mk, hd]
  · convert h using 2 with n
    simp [polynomialRingsDef_1196, PowerSeries.coeff_mk, pow_mul, Nat.mul_div_cancel_left n hp]

end Series

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_46 {p : ℕ} (hp : 0 < p) {A : Subring ℂ} {ι : Type}
    [Fintype ι] (E : Finset (Equiv.Perm ι)) (f : ι → ℍ → ℂ) (S : ι → PowerSeries A)
    (hS : ∀ i, CoreArithmeticNs868 p p (f i) ((S i).map A.subtype))
    (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, mvpolyPolyDef_162 E (fun i => f i τ) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (discrMatrixDef τ)) H)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc : PolynomialRingsNs2194 1 1 discrMatrixDef fun n => (c n : ℂ))
    (m : Option ι →₀ ℕ) :
    (H.coeff m).natDegree ≤ E.card - m none ∧
      (mvpolyPolyDef_162 E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          polynomialRingsDef_1196 A p c ^ i := by
  classical
  set h := H.coeff m with hh
  set N := h.natDegree with hN
  set d := E.card - m none with hd
  set Φ := (mvpolyPolyDef_162 E S).coeff m with hΦ
  set J := polynomialRingsDef_1196 ℂ p c with h_log_height_sum_hyp_2
  let g : ι → ℍ → ℂ := fun i τ => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
  have hg : ∀ i, CoreArithmeticNs868 p 0 (g i) ((S i).map A.subtype) := fun i τ => by
    simpa only [g, pow_zero, one_mul] using hS i τ
  let S₀ : ι → combinatoricsGraphDef_262 p hp := fun i => ⟨(S i).map A.subtype, g i, hg i⟩
  have h_mem_hyp_2486 : ∀ i, combinatoricsGraphDef_62 p hp (S₀ i) = g i := fun i => (combinatorics_graph_lt_lem_446 (S₀ i)).combinatorics_graph_eq_lem_2012 (hg i)
  set P := mvpolyPolyDef_162 E S₀ with hP
  have h_eq_hyp_9354 : ((P.coeff m : combinatoricsGraphDef_262 p hp) : PowerSeries ℂ) = Φ.map A.subtype := by
    have e := congrArg (fun Q : MvPolynomial (Option ι) (PowerSeries ℂ) => Q.coeff m)
      ((mvpoly_poly_eq_lem_206 (combinatoricsGraphDef_262 p hp).subtype E S₀).trans
        (mvpoly_poly_eq_lem_206 (PowerSeries.map A.subtype) E S).symm)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at e
    exact e
  have zmodDef_48 : ∀ τ, (mvpolyPolyDef_162 E fun i => g i τ).coeff m = combinatoricsGraphDef_62 p hp (P.coeff m) τ := by
    intro τ
    have e : mvpolyPolyDef_162 E (fun i => g i τ) =
        MvPolynomial.map ((Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (combinatoricsGraphDef_62 p hp)) P := by
      rw [hP, mvpoly_poly_eq_lem_206]
      congr 1
      funext i
      show g i τ = combinatoricsGraphDef_62 p hp (S₀ i) τ
      rw [h_mem_hyp_2486]
    rw [e, MvPolynomial.coeff_map]
    rfl
  have h_eq_hyp_322 : CoreArithmeticNs868 p 0 (fun τ => (mvpolyPolyDef_162 E fun i => g i τ).coeff m)
      (Φ.map A.subtype) := by
    have e := combinatorics_graph_lt_lem_446 (P.coeff m)
    rw [h_eq_hyp_9354] at e
    convert e using 1
    funext τ
    exact zmodDef_48 τ
  let F : ℍ → ℂ := fun τ => Polynomial.eval₂ A.subtype (discrMatrixDef τ) h
  have hF : CoreArithmeticNs868 p (p * d) F (Φ.map A.subtype) := by
    intro τ
    have e2 : (mvpolyPolyDef_162 E fun i => g i τ).coeff m =
        (Function.Periodic.qParam p (τ : ℂ) ^ p) ^ d * F τ := by
      rw [show (fun i => g i τ) = fun i => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
        from rfl, card_coeff_eq_lem_8, hH τ, MvPolynomial.coeff_map]
      rfl
    rw [pow_mul, ← e2]
    simpa only [pow_zero, one_mul] using h_eq_hyp_322 τ
  have h_le_hyp_12206 : ∀ K, d ≤ K →
      CoreArithmeticNs868 p (p * K) F (PowerSeries.X ^ (p * (K - d)) * Φ.map A.subtype) := by
    intro K hK
    have e := hF.core_arithmetic_prop_lem_926 (p * (K - d))
    rwa [← mul_add, Nat.add_sub_cancel' hK] at e
  have matrix_eq_zero_lem_168 := combinatorics_graph_prop_lem_1334 hp hc
  have hji : ∀ K i, i ≤ K →
      CoreArithmeticNs868 p (p * K) (fun τ => discrMatrixDef τ ^ i) (PowerSeries.X ^ (p * (K - i)) * J ^ i) := by
    intro K i hi
    have e := (matrix_eq_zero_lem_168.pow hp i).core_arithmetic_prop_lem_926 (p * (K - i))
    rwa [mul_comm i p, ← mul_add, Nat.add_sub_cancel' hi] at e
  have h_sum_mem_hyp_122 : ∀ K, N ≤ K → CoreArithmeticNs868 p (p * K) F (∑ i ∈ Finset.range (N + 1),
      PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (K - i)) * J ^ i)) := by
    intro K hK
    have e := sum_mem_lem_898 (Finset.range (N + 1)) fun i hi =>
      (hji K i (by rw [Finset.mem_range] at hi; omega)).sum_mem_lem_8 (A.subtype (h.coeff i))
    convert e using 1
    funext τ
    exact Polynomial.eval₂_eq_sum_range _ _
  have h_lt_hyp_1466 : PowerSeries.constantCoeff J = 1 := by
    simp [h_log_height_sum_hyp_2, polynomialRingsDef_1196, PowerSeries.constantCoeff_mk, hc0]
  have h_tot_deg_le_hyp_6 : N ≤ d := by
    by_contra hlt'
    have hlt : d < N := not_le.1 hlt'
    have e := congrArg PowerSeries.constantCoeff
      (CoreArithmeticNs868.convex_measure_mem_lem_14 hp (h_le_hyp_12206 N hlt.le) (h_sum_mem_hyp_122 N le_rfl))
    have hpos : p * (N - d) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
    have h_abs_hyp_36 : ∀ i ∈ Finset.range N, PowerSeries.constantCoeff
        (PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (N - i)) * J ^ i)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : p * (N - i) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
      simp [hi']
    rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero h_abs_hyp_36] at e
    simp [hpos, h_lt_hyp_1466] at e
    have e' : h.coeff N = 0 := by exact_mod_cast e.symm
    have infPlaceFinPlaceDiscrDef : h = 0 := Polynomial.leadingCoeff_eq_zero.1 e'
    have : N = 0 := by rw [hN, infPlaceFinPlaceDiscrDef, Polynomial.natDegree_zero]
    omega
  refine ⟨h_tot_deg_le_hyp_6, ?_⟩
  have h_zmod_eq_hyp_14 := CoreArithmeticNs868.convex_measure_mem_lem_14 hp (h_le_hyp_12206 d le_rfl) (h_sum_mem_hyp_122 d h_tot_deg_le_hyp_6)
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul] at h_zmod_eq_hyp_14
  have h_step_hyp_5244 : PowerSeries.map A.subtype (polynomialRingsDef_1196 A p c) = J := by
    ext r
    simp only [h_log_height_sum_hyp_2, polynomialRingsDef_1196, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  apply PowerSeries.map_injective A.subtype Subtype.val_injective
  rw [h_zmod_eq_hyp_14]
  simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, h_step_hyp_5244, mul_assoc]

end Corollaries
