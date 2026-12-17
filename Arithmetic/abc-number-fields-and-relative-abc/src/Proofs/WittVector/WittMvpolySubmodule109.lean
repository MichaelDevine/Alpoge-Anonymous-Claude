import Proofs.WittVector.WittNumberFieldPlace23
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated
import Proofs.MvPolynomial.MvpolyCoeff

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V

namespace AuxNs5150
open aux_sym_280

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem of_witt_lem_48 (hL : wittPrimeDef_11) {c c' : ℝ} {a : WittVector p S} (h : AuxNs1362 p K n x c a)
    (hc : c ≤ c') : AuxNs1362 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem of_witt_lem_9 (hL : wittPrimeDef_11) {c c' : ℕ} {a : WittVector p S}
    (h : AuxNs1362 p K n x c a)
    (hc : c ≤ c') : AuxNs1362 p K n x c' a :=
  of_witt_lem_48 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem aux_lem_13488 (c : ℝ) : AuxNs1362 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem witt_lem_67 (hL : wittPrimeDef_11) (c : ℕ) (m : ℤ) :
    AuxNs1362 p K n x c (m : WittVector p S) :=
  of_witt_lem_48 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem of_witt_lem_13 (hL : wittPrimeDef_11) {c : ℕ} {a b : WittVector p S} (ha : AuxNs1362 p K n x c a)
    (hb : AuxNs1362 p K n x c b) : AuxNs1362 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem of_witt_lem_8 (hL : wittPrimeDef_11) {c : ℕ} {a : WittVector p S} (ha : AuxNs1362 p K n x c a) :
    AuxNs1362 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem of_witt_lem_25 (hL : wittPrimeDef_11) {c c' : ℕ} {a b : WittVector p S}
    (ha : AuxNs1362 p K n x c a)
    (hb : AuxNs1362 p K n x c' b) : AuxNs1362 p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sum_mem_of_finset_lem_37 (hL : wittPrimeDef_11) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, AuxNs1362 p K n x c (f i)) : AuxNs1362 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (AuxNs1362 p K n x c) (fun _ _ => of_witt_lem_13 hL) (aux_lem_13488 _) h

private theorem of_witt_lem_43 (hL : wittPrimeDef_11) {c : ℕ} {a : WittVector p S} (ha : AuxNs1362 p K n x c a)
    (m : ℕ) :
    AuxNs1362 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_lem_67 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact of_witt_lem_25 hL ih ha

end Laws

section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_coeff_lem_2 (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h

private theorem witt_eq_of_coeff_lem_6 [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0)
    (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩

end Verschiebung
end AuxNs5150

open AuxNs5150 in
theorem of_witt_prime_lem (hL : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ}
    {u a : WittVector p S}
    (hu : aux_sym_280.AuxNs1362 p K n x c u) (ha : a.coeff 0 ∈ aux_sym_280.submoduleDef_114 p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : aux_sym_280.AuxNs1362 p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have aux_sym_6653 : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua,
        WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := witt_eq_of_coeff_lem_6 aux_sym_6653 (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left,
      witt_coeff_lem_2 _ _ hj]
  have h_step_52148 : aux_sym_280.AuxNs1362 p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | aux_sym_8999
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ aux_sym_8999]; exact Submodule.zero_mem _
  have hds : aux_sym_280.AuxNs1362 p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := witt_lem_67 hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact of_witt_lem_13 hL h1 (of_witt_lem_8 hL (of_witt_lem_25 hL hu h_step_52148))
  have hsum : aux_sym_280.AuxNs1362 p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    sum_mem_of_finset_lem_37 hL _ _ fun i hi => of_witt_lem_9 hL (of_witt_lem_43 hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact of_witt_lem_9 hL (of_witt_lem_25 hL h_step_52148 hsum) hle j hj

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)

private theorem mvpoly_sum_le_lem_6 {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))

private theorem exists_of_localization_alg_hom_lem {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem mvpoly_ring_hom_lem_7 {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      aux_sym_636 (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, aux_sym_636, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl

theorem mvpoly_alg_hom_le_lem_7 {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hden : aux_sym_388 g den)
    (hP : aux_sym_388 g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (aux_sym_636 c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R)
        (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (aux_sym_636 c' x den) → IsUnit (aux_sym_636 c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤
        (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        aux_sym_636 (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        aux_sym_636 (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set h_step_31499 : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with h_step_32322
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) h_step_31499 den with h_step_42880
  have h_step_21337 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = aux_sym_636 (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    mvpoly_ring_hom_lem_7 den h_step_31499 k
  have h_step_17771 : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = aux_sym_636 (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, h_step_21337]
    congr 1
    simp
  by_cases aux_sym_6653 : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← h_step_17771, aux_sym_6653, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have h_step_36857 : d.totalDegree ≤ g := by
    rw [h_step_42880, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (mvpoly_sum_le_lem_6 h_step_31499 (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [h_step_31499, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have aux_sym_5302 : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := aux_sym_5302.exists_right_inv
  have h_step_51531 : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← h_step_21337]; exact aux_sym_5302)
  obtain ⟨n0, aux_sym_1930⟩ := exists_of_localization_alg_hom_lem aux_sym_6653 h_step_51531
  have h1 := mvpoly_lem_71 aux_sym_6653 aux_sym_1930
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, aux_sym_6589⟩ := h1
  have h_step_36563 : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ aux_sym_6589.symm) aux_sym_6653).trans h_step_36857
  set h_step_38107 : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with h_step_1255
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, h_step_38107 i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with h_step_42297
  have h_step_41780 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        aux_sym_636 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (h_step_38107 i) * ε := by
      rintro (a | l)
      · simp only [h_step_1255, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [aux_sym_636, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, h_step_42297, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have aux_sym_4289 : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel aux_sym_4289, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have aux_sym_8200 : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (h_step_38107 i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [aux_sym_8200]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have h_step_37001 : ∀ i, (h_step_38107 i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have h_step_45982 : b.totalDegree ≤ g * (g + 1) := by
    rw [h_step_42297]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have aux_sym_4289 : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (mvpoly_sum_le_lem_6 h_step_38107 h_step_37001 s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ h_step_36857))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le aux_sym_4289
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have h_step_32599 : IsUnit (aux_sym_636 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have aux_sym_5488 : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← aux_sym_6589]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [aux_sym_5488, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← h_step_21337]
      exact aux_sym_5302
  have hbu : IsUnit (k b) := by
    rw [h_step_41780 R k ε hε]
    exact (aux_sym_5302.pow _).mul h_step_32599
  obtain ⟨N, hN⟩ := exists_of_localization_alg_hom_lem aux_sym_6653 hbu
  obtain ⟨w₀, hw₀⟩ := mvpoly_lem_71 aux_sym_6653 hN
  have h_step_44994 : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ aux_sym_6653)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_step_36857))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, h_step_36563, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add h_step_44994 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ h_step_36857))).trans ?_)
    have h1 := Nat.mul_le_mul_right g h_step_45982
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [h_step_17771]
      exact hde
    have h_step_21455 : x (.inl none) * aeval x v = aeval x d := by
      rw [aux_sym_6589, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, h_step_21455, hd'], ?_⟩
    have hb' := h_step_41780 S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]

end aux_sym_5167.AuxNs1036

end
