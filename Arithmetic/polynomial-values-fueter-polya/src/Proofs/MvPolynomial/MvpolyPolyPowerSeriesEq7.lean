module
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries8
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.PowerSeries.PowerSeriesZmodComplex
import Proofs.PowerSeries.PowerSeriesComplexNorm
import Proofs.PowerSeries.PowerSeriesComplexDeriv2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane

section AuxNs6756

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private lemma mvpoly_eq_of_ring_hom_finset_lem_2 {S : Type} [CommRing S] (φ : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map φ (mvpolyFinsetOptionDef E y) = mvpolyFinsetOptionDef E (φ ∘ y) := by
  simp [mvpolyFinsetOptionDef, map_prod, map_sub, map_sum, map_mul]

private lemma mvpoly_sum_of_finset_lem {E : Finset (Equiv.Perm ι)} {e : Equiv.Perm ι} (he : e ∉ E)
    (y : ι → R) : mvpolyFinsetOptionDef (insert e E) y =
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) *
        mvpolyFinsetOptionDef E y := by
  unfold mvpolyFinsetOptionDef
  rw [Finset.prod_insert he]

private lemma mvpoly_coeff_mem_of_option_lem (y : ι → R) (e : Equiv.Perm ι)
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

private lemma coeff_eq_zero_of_finset_card_lem (E : Finset (Equiv.Perm ι)) (y : ι → R)
    (m : Option ι →₀ ℕ) (hm : E.card < m none) : (mvpolyFinsetOptionDef E y).coeff m = 0 := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm
    simp [mvpolyFinsetOptionDef, MvPolynomial.coeff_one, Ne.symm hm0]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he] at hm
    rw [mvpoly_sum_of_finset_lem he, mvpoly_coeff_mem_of_option_lem]
    have h1 : (if none ∈ m.support then (mvpolyFinsetOptionDef s y).coeff (m - Finsupp.single none 1)
        else 0) = 0 := by
      split_ifs
      · exact ih _ (by simp; omega)
      · rfl
    rw [h1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · rw [ih _ (by simp; omega), mul_zero]
    · rw [mul_zero]

private lemma card_coeff_of_finset_lem (E : Finset (Equiv.Perm ι)) (t : R) (y : ι → R)
    (m : Option ι →₀ ℕ) :
    (mvpolyFinsetOptionDef E fun i => t * y i).coeff m =
      t ^ (E.card - m none) * (mvpolyFinsetOptionDef E y).coeff m := by
  induction E using Finset.induction_on generalizing m with
  | empty => simp [mvpolyFinsetOptionDef]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hL := mvpoly_coeff_mem_of_option_lem (fun i => t * y i) e (mvpolyFinsetOptionDef s fun i => t * y i) m
    rw [mvpoly_sum_of_finset_lem he, mvpoly_sum_of_finset_lem he, hL, mvpoly_coeff_mem_of_option_lem]
    have hA : (if none ∈ m.support then
          (mvpolyFinsetOptionDef s fun i => t * y i).coeff (m - Finsupp.single none 1) else 0) =
        t ^ (s.card + 1 - m none) * (if none ∈ m.support then
          (mvpolyFinsetOptionDef s y).coeff (m - Finsupp.single none 1) else 0) := by
      split_ifs with h
      · rw [ih]
        have hn : m none ≠ 0 := Finsupp.mem_support_iff.1 h
        have hδ : (m - Finsupp.single none 1 : Option ι →₀ ℕ) none = m none - 1 := by simp
        rw [hδ]
        by_cases hle : m none - 1 ≤ s.card
        · rw [show s.card - (m none - 1) = s.card + 1 - m none by omega]
        · rw [coeff_eq_zero_of_finset_card_lem s y _ (by rw [hδ]; omega), mul_zero, mul_zero]
      · rw [mul_zero]
    have hB : ∀ a, t * y (e a) * (if some a ∈ m.support then
          (mvpolyFinsetOptionDef s fun i => t * y i).coeff (m - Finsupp.single (some a) 1) else 0) =
        t ^ (s.card + 1 - m none) * (y (e a) * (if some a ∈ m.support then
          (mvpolyFinsetOptionDef s y).coeff (m - Finsupp.single (some a) 1) else 0)) := by
      intro a
      split_ifs
      · rw [ih]
        have hδ : (m - Finsupp.single (some a) 1 : Option ι →₀ ℕ) none = m none := by simp
        rw [hδ]
        by_cases hle : m none ≤ s.card
        · rw [show s.card + 1 - m none = s.card - m none + 1 by omega, pow_succ]
          ring
        · rw [coeff_eq_zero_of_finset_card_lem s y _ (by rw [hδ]; omega)]
          ring
      · ring
    rw [hA, Finset.sum_congr rfl fun a _ => hB a, ← Finset.mul_sum, ← mul_sub]

end AuxNs6756

section Series

private lemma sum_mem_of_power_series_complex_lem {p A : ℕ} {α : Type} (s : Finset α) {f : α → ℍ → ℂ}
    {φ : α → PowerSeries ℂ} (h : ∀ i ∈ s, AuxNs1619 p A (f i) (φ i)) :
    AuxNs1619 p A (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, φ i) := by
  intro τ
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact hasSum_sum fun i hi => h i hi τ

private lemma aux_lem_6575 (p : ℕ) : AuxNs1619 p 0 (fun _ => 1) 1 := by
  intro τ
  simp only [pow_zero, mul_one, PowerSeries.coeff_one]
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext n
  split_ifs <;> simp_all

private lemma AuxNs1619.eq_of_power_series_complex_lem_2 {p : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hf : AuxNs1619 p 0 f φ) (hg : AuxNs1619 p 0 g φ) : f = g := by
  funext τ
  have h1 := hf τ
  have h2 := hg τ
  simp only [pow_zero, one_mul] at h1 h2
  exact h1.unique h2

private def powerSeriesSubringComplexDef_2 (p : ℕ) (hp : 0 < p) : Subring (PowerSeries ℂ) where
  carrier := {φ | ∃ f : ℍ → ℂ, AuxNs1619 p 0 f φ}
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.mul hp hg⟩
  one_mem' := ⟨_, aux_lem_6575 p⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  zero_mem' := ⟨fun _ => 0, fun τ => by simp⟩
  neg_mem' := by
    rintro φ ⟨f, hf⟩
    have e : PowerSeries.C (-1 : ℂ) * φ = -φ := by simp
    exact ⟨_, e ▸ hf.aux_lem_188 (-1)⟩

private lemma complex_iff_of_power_series_lem {p : ℕ} {hp : 0 < p} {φ : PowerSeries ℂ} :
    φ ∈ powerSeriesSubringComplexDef_2 p hp ↔ ∃ f : ℍ → ℂ, AuxNs1619 p 0 f φ := Iff.rfl

private noncomputable def complexDef_237 {p : ℕ} {hp : 0 < p} (φ : powerSeriesSubringComplexDef_2 p hp) : ℍ → ℂ :=
  (complex_iff_of_power_series_lem.1 φ.2).choose

private lemma aux_lem_18293 {p : ℕ} {hp : 0 < p} (φ : powerSeriesSubringComplexDef_2 p hp) : AuxNs1619 p 0 (complexDef_237 φ) φ :=
  (complex_iff_of_power_series_lem.1 φ.2).choose_spec

private noncomputable def ringHomComplexDef_3 (p : ℕ) (hp : 0 < p) : powerSeriesSubringComplexDef_2 p hp →+* (ℍ → ℂ) where
  toFun := complexDef_237
  map_one' := (aux_lem_18293 1).eq_of_power_series_complex_lem_2 (aux_lem_6575 p)
  map_mul' φ ψ := (aux_lem_18293 (φ * ψ)).eq_of_power_series_complex_lem_2 ((aux_lem_18293 φ).mul hp (aux_lem_18293 ψ))
  map_zero' := (aux_lem_18293 0).eq_of_power_series_complex_lem_2 fun τ => by simp
  map_add' φ ψ := (aux_lem_18293 (φ + ψ)).eq_of_power_series_complex_lem_2 ((aux_lem_18293 φ).add (aux_lem_18293 ψ))

private lemma complex_lem_311 {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : AuxNs6518 1 1 aux_sym_10519 fun n => (c n : ℂ)) :
    AuxNs1619 p p aux_sym_10519 (powerSeriesDef_31 ℂ p c) := by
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
    simp [powerSeriesDef_31, PowerSeries.coeff_mk, hd]
  · convert h using 2 with n
    simp [powerSeriesDef_31, PowerSeries.coeff_mk, pow_mul, Nat.mul_div_cancel_left n hp]

end Series

theorem poly_power_series_le_of_mvpoly_lem {p : ℕ} (hp : 0 < p) {A : Subring ℂ} {ι : Type}
    [Fintype ι] (E : Finset (Equiv.Perm ι)) (f : ι → ℍ → ℂ) (S : ι → PowerSeries A)
    (hS : ∀ i, AuxNs1619 p p (f i) ((S i).map A.subtype))
    (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, mvpolyFinsetOptionDef E (fun i => f i τ) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (aux_sym_10519 τ)) H)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc : AuxNs6518 1 1 aux_sym_10519 fun n => (c n : ℂ))
    (m : Option ι →₀ ℕ) :
    (H.coeff m).natDegree ≤ E.card - m none ∧
      (mvpolyFinsetOptionDef E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          powerSeriesDef_31 A p c ^ i := by
  classical
  set h := H.coeff m with hh
  set N := h.natDegree with hN
  set d := E.card - m none with hd
  set Φ := (mvpolyFinsetOptionDef E S).coeff m with hΦ
  set J := powerSeriesDef_31 ℂ p c with h_step_5234
  let g : ι → ℍ → ℂ := fun i τ => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
  have hg : ∀ i, AuxNs1619 p 0 (g i) ((S i).map A.subtype) := fun i τ => by
    simpa only [g, pow_zero, one_mul] using hS i τ
  let S₀ : ι → powerSeriesSubringComplexDef_2 p hp := fun i => ⟨(S i).map A.subtype, g i, hg i⟩
  have h_step_32101 : ∀ i, ringHomComplexDef_3 p hp (S₀ i) = g i := fun i => (aux_lem_18293 (S₀ i)).eq_of_power_series_complex_lem_2 (hg i)
  set P := mvpolyFinsetOptionDef E S₀ with hP
  have h_step_53481 : ((P.coeff m : powerSeriesSubringComplexDef_2 p hp) : PowerSeries ℂ) = Φ.map A.subtype := by
    have e := congrArg (fun Q : MvPolynomial (Option ι) (PowerSeries ℂ) => Q.coeff m)
      ((mvpoly_eq_of_ring_hom_finset_lem_2 (powerSeriesSubringComplexDef_2 p hp).subtype E S₀).trans
        (mvpoly_eq_of_ring_hom_finset_lem_2 (PowerSeries.map A.subtype) E S).symm)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at e
    exact e
  have aux_sym_1515 : ∀ τ, (mvpolyFinsetOptionDef E fun i => g i τ).coeff m = ringHomComplexDef_3 p hp (P.coeff m) τ := by
    intro τ
    have e : mvpolyFinsetOptionDef E (fun i => g i τ) =
        MvPolynomial.map ((Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (ringHomComplexDef_3 p hp)) P := by
      rw [hP, mvpoly_eq_of_ring_hom_finset_lem_2]
      congr 1
      funext i
      show g i τ = ringHomComplexDef_3 p hp (S₀ i) τ
      rw [h_step_32101]
    rw [e, MvPolynomial.coeff_map]
    rfl
  have h_step_2030 : AuxNs1619 p 0 (fun τ => (mvpolyFinsetOptionDef E fun i => g i τ).coeff m)
      (Φ.map A.subtype) := by
    have e := aux_lem_18293 (P.coeff m)
    rw [h_step_53481] at e
    convert e using 1
    funext τ
    exact aux_sym_1515 τ
  let F : ℍ → ℂ := fun τ => Polynomial.eval₂ A.subtype (aux_sym_10519 τ) h
  have hF : AuxNs1619 p (p * d) F (Φ.map A.subtype) := by
    intro τ
    have e2 : (mvpolyFinsetOptionDef E fun i => g i τ).coeff m =
        (Function.Periodic.qParam p (τ : ℂ) ^ p) ^ d * F τ := by
      rw [show (fun i => g i τ) = fun i => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
        from rfl, card_coeff_of_finset_lem, hH τ, MvPolynomial.coeff_map]
      rfl
    rw [pow_mul, ← e2]
    simpa only [pow_zero, one_mul] using h_step_2030 τ
  have h_step_43857 : ∀ K, d ≤ K →
      AuxNs1619 p (p * K) F (PowerSeries.X ^ (p * (K - d)) * Φ.map A.subtype) := by
    intro K hK
    have e := hF.power_series_of_complex_lem_3 (p * (K - d))
    rwa [← mul_add, Nat.add_sub_cancel' hK] at e
  have aux_sym_5952 := complex_lem_311 hp hc
  have hji : ∀ K i, i ≤ K →
      AuxNs1619 p (p * K) (fun τ => aux_sym_10519 τ ^ i) (PowerSeries.X ^ (p * (K - i)) * J ^ i) := by
    intro K i hi
    have e := (aux_sym_5952.pow hp i).power_series_of_complex_lem_3 (p * (K - i))
    rwa [mul_comm i p, ← mul_add, Nat.add_sub_cancel' hi] at e
  have h_step_40372 : ∀ K, N ≤ K → AuxNs1619 p (p * K) F (∑ i ∈ Finset.range (N + 1),
      PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (K - i)) * J ^ i)) := by
    intro K hK
    have e := sum_mem_of_power_series_complex_lem (Finset.range (N + 1)) fun i hi =>
      (hji K i (by rw [Finset.mem_range] at hi; omega)).aux_lem_188 (A.subtype (h.coeff i))
    convert e using 1
    funext τ
    exact Polynomial.eval₂_eq_sum_range _ _
  have h_step_35628 : PowerSeries.constantCoeff J = 1 := by
    simp [h_step_5234, powerSeriesDef_31, PowerSeries.constantCoeff_mk, hc0]
  have h_step_3918 : N ≤ d := by
    by_contra hlt'
    have hlt : d < N := not_le.1 hlt'
    have e := congrArg PowerSeries.constantCoeff
      (AuxNs1619.aux_lem_392 hp (h_step_43857 N hlt.le) (h_step_40372 N le_rfl))
    have hpos : p * (N - d) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
    have h_step_12338 : ∀ i ∈ Finset.range N, PowerSeries.constantCoeff
        (PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (N - i)) * J ^ i)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : p * (N - i) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
      simp [hi']
    rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero h_step_12338] at e
    simp [hpos, h_step_35628] at e
    have e' : h.coeff N = 0 := by exact_mod_cast e.symm
    have aux_sym_8602 : h = 0 := Polynomial.leadingCoeff_eq_zero.1 e'
    have : N = 0 := by rw [hN, aux_sym_8602, Polynomial.natDegree_zero]
    omega
  refine ⟨h_step_3918, ?_⟩
  have h_step_12015 := AuxNs1619.aux_lem_392 hp (h_step_43857 d le_rfl) (h_step_40372 d h_step_3918)
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul] at h_step_12015
  have h_step_4603 : PowerSeries.map A.subtype (powerSeriesDef_31 A p c) = J := by
    ext r
    simp only [h_step_5234, powerSeriesDef_31, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  apply PowerSeries.map_injective A.subtype Subtype.val_injective
  rw [h_step_12015]
  simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, h_step_4603, mul_assoc]

end AuxNs3019
