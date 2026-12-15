module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core

variable {ι : Type}

theorem polynomial_rings_eq_lem_2312 (d : Option ι →₀ ℕ) :
    (d.sum fun _ n => n) = d none + d.some.sum fun _ n => n :=
  Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl

theorem mvpoly_poly_deg_lt_lem (a : ι →₀ ℕ) : a.degree = a.sum fun _ n => n := rfl

theorem polynomial_rings_eq_lem_5938 {S : Type} [CommMonoid S] (a : ι →₀ ℕ) (c : S) (t : ι → S) :
    (a.prod fun l n => (c * t l) ^ n) = c ^ (a.sum fun _ n => n) * a.prod fun l n => t l ^ n := by
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

theorem polynomial_rings_eq_lem_1670 {S : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (d : Option ι →₀ ℕ) (c : ℤ) :
    aeval x (monomial d c) = x none ^ (d.sum fun _ n => n) * aeval t (monomial d.some c) := by
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), polynomial_rings_eq_lem_2312]
  simp only [hx, polynomial_rings_eq_lem_5938]
  ring

theorem sum_mem_lem_1920 {S α : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (k : ℕ) (s : Finset α) (e : α → Option ι →₀ ℕ) (c : α → ℤ)
    (he : ∀ a ∈ s, ((e a).sum fun _ n => n) = k) :
    aeval x (∑ a ∈ s, monomial (e a) (c a)) =
      x none ^ k * aeval t (∑ a ∈ s, monomial (e a).some (c a)) := by
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [polynomial_rings_eq_lem_1670 x t hx, he a ha]

theorem tot_deg_sum_le_lem_14 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (c : α → ℤ) {k : ℕ}
    (h : ∀ a ∈ s, ((e a).sum fun _ n => n) ≤ k) : (∑ a ∈ s, monomial (e a) (c a)).totalDegree ≤ k :=
  (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans (h a ha))

theorem coeff_sum_mem_lem_112 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (he : Set.InjOn e s)
    (c : α → ℤ) {a : α} (ha : a ∈ s) : (∑ b ∈ s, monomial (e b) (c b)).coeff (e a) = c a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b hb coeff_ne_zero_of_val_lem
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (he (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha) h) coeff_ne_zero_of_val_lem
  · exact fun h => absurd ha h

theorem coeff_sum_exists_lem_14 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ}
    (he : Set.InjOn e s) (c : α → ℤ) (d : σ →₀ ℕ) :
    (∑ b ∈ s, monomial (e b) (c b)).coeff d = 0 ∨
      ∃ a, (∑ b ∈ s, monomial (e b) (c b)).coeff d = c a := by
  classical
  by_cases h : ∃ a ∈ s, e a = d
  · obtain ⟨a, ha, rfl⟩ := h
    exact Or.inr ⟨a, coeff_sum_mem_lem_112 he c ha⟩
  · refine Or.inl ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd ⟨b, hb, h'⟩ h

def polynomialRingsDef_962 (k : ℕ) (a : ι →₀ ℕ) : Option ι →₀ ℕ :=
  a.mapDomain some + Finsupp.single none (k - a.degree)

theorem integral_eq_of_cont_lem_12 (k : ℕ) (F : MvPolynomial ι ℤ) :
    hom k F = ∑ a ∈ F.support, monomial (polynomialRingsDef_962 k a) (F.coeff a) := rfl

theorem deg_eq_lem_102 (k : ℕ) (a : ι →₀ ℕ) : (polynomialRingsDef_962 k a).some = a := by
  ext l
  simp [polynomialRingsDef_962, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)]

theorem inj_deg_eq_lem (k : ℕ) (a : ι →₀ ℕ) : polynomialRingsDef_962 k a none = k - a.degree := by
  rw [polynomialRingsDef_962, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.single_eq_same, zero_add]

theorem polynomial_rings_prop_lem_416 (k : ℕ) : Function.Injective (polynomialRingsDef_962 (ι := ι) k) := fun a b h => by
  rw [← deg_eq_lem_102 k a, h, deg_eq_lem_102]

theorem polynomial_rings_eq_lem_4042 (k : ℕ) {a : ι →₀ ℕ} (ha : (a.sum fun _ n => n) ≤ k) :
    ((polynomialRingsDef_962 k a).sum fun _ n => n) = k := by
  rw [polynomial_rings_eq_lem_2312, inj_deg_eq_lem, deg_eq_lem_102, mvpoly_poly_deg_lt_lem]
  omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1000 {σ : Type} {H : MvPolynomial σ ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {d : σ →₀ ℕ} (hd : d ∈ H.support) : (d.sum fun _ n => n) = k := by
  have h := hH (mem_support_iff.1 hd)
  simpa [Finsupp.weight_apply, Finsupp.sum] using h

theorem supp_eq_of_mvpoly_poly_lem_6 {H : MvPolynomial (Option ι) ℤ} {k : ℕ} (hH : H.IsHomogeneous k) :
    Set.InjOn (fun d : Option ι →₀ ℕ => d.some) (H.support : Set (Option ι →₀ ℕ)) := by
  intro d hd d' hd' h
  dsimp only at h
  have e₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1000 hH (Finset.mem_coe.1 hd)
  have e₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1000 hH (Finset.mem_coe.1 hd')
  rw [polynomial_rings_eq_lem_2312, h] at e₁
  rw [polynomial_rings_eq_lem_2312] at e₂
  ext o
  cases o with
  | none => omega
  | some l => simpa using DFunLike.congr_fun h l

def polynomial_rings_eq_of_mvpoly_poly_lem_1040 (H : MvPolynomial (Option ι) ℤ) : MvPolynomial ι ℤ :=
  ∑ d ∈ H.support, monomial d.some (H.coeff d)

theorem witt_subspace_eq_lem_1580 {σ : Type} (x : σ → ℤ) (H : MvPolynomial σ ℤ) :
    aeval (fun o => (x o : ℚ)) H = ((eval x H : ℤ) : ℚ) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem tot_deg_eq_lem_40 : MvpolyPolyCoeffStruct40 := by
  intro ι k
  refine ⟨fun F hF => ⟨?_, fun d => ?_, fun S _ x t hx => ?_⟩, ?_⟩
  · rw [integral_eq_of_cont_lem_12]
    exact tot_deg_sum_le_lem_14 _ fun a ha => (polynomial_rings_eq_lem_4042 k ((le_totalDegree ha).trans hF)).le
  · rw [integral_eq_of_cont_lem_12]
    rcases coeff_sum_exists_lem_14 (e := polynomialRingsDef_962 k) (fun _ _ _ _ h => polynomial_rings_prop_lem_416 k h)
      (fun a => F.coeff a) d with h | ⟨a, h⟩
    exacts [Or.inl h, Or.inr ⟨a, h⟩]
  · rw [integral_eq_of_cont_lem_12, sum_mem_lem_1920 x t hx k F.support (polynomialRingsDef_962 k) (fun a => F.coeff a)
      fun a ha => polynomial_rings_eq_lem_4042 k ((le_totalDegree ha).trans hF)]
    simp only [deg_eq_lem_102]
    conv_rhs => rw [F.as_sum]
  · intro H x t m J matrix_eq_zero_lem_168 h_ne_zero_hyp_280 h_step_hyp_46282 h_le_hyp_3290 hx0 hx matrix_linear_eq_of_mvpoly_poly_lem_12
    obtain ⟨IsPolyCoeffNatDegLePred6, hcoeff⟩ := h_le_hyp_3290
    have hinj := supp_eq_of_mvpoly_poly_lem_6 h_step_hyp_46282
    unfold Arithmetic2.WittSubspaceWeightNs10.Core.MatrixLinearNs100 ArtinGaloisNs60
    refine ⟨polynomial_rings_eq_of_mvpoly_poly_lem_1040 H, ?_, ⟨?_, fun a => ?_⟩, ?_⟩
    · obtain ⟨d, hd⟩ := ne_zero_iff.1 h_ne_zero_hyp_280
      rw [ne_zero_iff]
      refine ⟨d.some, ?_⟩
      rwa [show (polynomial_rings_eq_of_mvpoly_poly_lem_1040 H).coeff d.some = H.coeff d from
        coeff_sum_mem_lem_112 hinj (fun d => H.coeff d) (mem_support_iff.2 hd)]
    · refine tot_deg_sum_le_lem_14 _ fun d hd => ?_
      have h := polynomial_rings_eq_of_mvpoly_poly_lem_1000 h_step_hyp_46282 hd
      rw [polynomial_rings_eq_lem_2312] at h
      omega
    · rcases (show (polynomial_rings_eq_of_mvpoly_poly_lem_1040 H).coeff a = 0 ∨ ∃ d, (polynomial_rings_eq_of_mvpoly_poly_lem_1040 H).coeff a = H.coeff d from
        coeff_sum_exists_lem_14 hinj (fun d => H.coeff d) a) with h | ⟨d, h⟩
      · rw [h]
        simp [artinGaloisDef, matrix_eq_zero_lem_168]
      · rw [h]
        exact hcoeff d
    · have key := sum_mem_lem_1920 (fun o => (x o : ℚ)) t hx k H.support (fun d => d)
        (fun d => H.coeff d) fun d hd => polynomial_rings_eq_of_mvpoly_poly_lem_1000 h_step_hyp_46282 hd
      rw [← H.as_sum, witt_subspace_eq_lem_1580, matrix_linear_eq_of_mvpoly_poly_lem_12, Int.cast_zero] at key
      have h_ne_zero_hyp_2016 : ((x none : ℤ) : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 hx0)
      exact (mul_eq_zero.1 key.symm).resolve_left h_ne_zero_hyp_2016

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
