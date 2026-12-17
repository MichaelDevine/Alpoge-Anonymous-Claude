module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open MvPolynomial aux_sym_5167.aux_sym_10678.Core

variable {ι : Type}

theorem sum_eq_of_option_lem_2 (d : Option ι →₀ ℕ) :
    (d.sum fun _ n => n) = d none + d.some.sum fun _ n => n :=
  Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl

theorem sum_eq_lem_348 (a : ι →₀ ℕ) : a.degree = a.sum fun _ n => n := rfl

theorem sum_prod_eq_lem_36 {S : Type} [CommMonoid S] (a : ι →₀ ℕ) (c : S) (t : ι → S) :
    (a.prod fun l n => (c * t l) ^ n) = c ^ (a.sum fun _ n => n) * a.prod fun l n => t l ^ n := by
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

theorem aeval_sum_eq_of_option_lem_3 {S : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (d : Option ι →₀ ℕ) (c : ℤ) :
    aeval x (monomial d c) = x none ^ (d.sum fun _ n => n) * aeval t (monomial d.some c) := by
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), sum_eq_of_option_lem_2]
  simp only [hx, sum_prod_eq_lem_36]
  ring

theorem aeval_sum_mem_of_finset_lem_2 {S α : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (k : ℕ) (s : Finset α) (e : α → Option ι →₀ ℕ) (c : α → ℤ)
    (he : ∀ a ∈ s, ((e a).sum fun _ n => n) = k) :
    aeval x (∑ a ∈ s, monomial (e a) (c a)) =
      x none ^ k * aeval t (∑ a ∈ s, monomial (e a).some (c a)) := by
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aeval_sum_eq_of_option_lem_3 x t hx, he a ha]

theorem mvpoly_sum_le_of_finset_lem_7 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (c : α → ℤ) {k : ℕ}
    (h : ∀ a ∈ s, ((e a).sum fun _ n => n) ≤ k) : (∑ a ∈ s, monomial (e a) (c a)).totalDegree ≤ k :=
  (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans (h a ha))

theorem coeff_sum_eq_of_finset_lem_11 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (he : Set.InjOn e s)
    (c : α → ℤ) {a : α} (ha : a ∈ s) : (∑ b ∈ s, monomial (e b) (c b)).coeff (e a) = c a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b hb aux_sym_8036
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (he (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha) h) aux_sym_8036
  · exact fun h => absurd ha h

theorem aux_sym_10272 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ}
    (he : Set.InjOn e s) (c : α → ℤ) (d : σ →₀ ℕ) :
    (∑ b ∈ s, monomial (e b) (c b)).coeff d = 0 ∨
      ∃ a, (∑ b ∈ s, monomial (e b) (c b)).coeff d = c a := by
  classical
  by_cases h : ∃ a ∈ s, e a = d
  · obtain ⟨a, ha, rfl⟩ := h
    exact Or.inr ⟨a, coeff_sum_eq_of_finset_lem_11 he c ha⟩
  · refine Or.inl ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd ⟨b, hb, h'⟩ h

def finsuppDef_43 (k : ℕ) (a : ι →₀ ℕ) : Option ι →₀ ℕ :=
  a.mapDomain some + Finsupp.single none (k - a.degree)

theorem aux_eq_lem_14902 (k : ℕ) (F : MvPolynomial ι ℤ) :
    hom k F = ∑ a ∈ F.support, monomial (finsuppDef_43 k a) (F.coeff a) := rfl

theorem aux_eq_lem_13374 (k : ℕ) (a : ι →₀ ℕ) : (finsuppDef_43 k a).some = a := by
  ext l
  simp [finsuppDef_43, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)]

theorem aux_eq_lem_598 (k : ℕ) (a : ι →₀ ℕ) : finsuppDef_43 k a none = k - a.degree := by
  rw [finsuppDef_43, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.single_eq_same, zero_add]

theorem aux_lem_6772 (k : ℕ) : Function.Injective (finsuppDef_43 (ι := ι) k) := fun a b h => by
  rw [← aux_eq_lem_13374 k a, h, aux_eq_lem_13374]

theorem sum_eq_lem_501 (k : ℕ) {a : ι →₀ ℕ} (ha : (a.sum fun _ n => n) ≤ k) :
    ((finsuppDef_43 k a).sum fun _ n => n) = k := by
  rw [sum_eq_of_option_lem_2, aux_eq_lem_598, aux_eq_lem_13374, sum_eq_lem_348]
  omega

theorem sum_eq_of_mvpoly_lem_9 {σ : Type} {H : MvPolynomial σ ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {d : σ →₀ ℕ} (hd : d ∈ H.support) : (d.sum fun _ n => n) = k := by
  have h := hH (mem_support_iff.1 hd)
  simpa [Finsupp.weight_apply, Finsupp.sum] using h

theorem option_of_mvpoly_lem_4 {H : MvPolynomial (Option ι) ℤ} {k : ℕ} (hH : H.IsHomogeneous k) :
    Set.InjOn (fun d : Option ι →₀ ℕ => d.some) (H.support : Set (Option ι →₀ ℕ)) := by
  intro d hd d' hd' h
  dsimp only at h
  have e₁ := sum_eq_of_mvpoly_lem_9 hH (Finset.mem_coe.1 hd)
  have e₂ := sum_eq_of_mvpoly_lem_9 hH (Finset.mem_coe.1 hd')
  rw [sum_eq_of_option_lem_2, h] at e₁
  rw [sum_eq_of_option_lem_2] at e₂
  ext o
  cases o with
  | none => omega
  | some l => simpa using DFunLike.congr_fun h l

def aux_sym_8476 (H : MvPolynomial (Option ι) ℤ) : MvPolynomial ι ℤ :=
  ∑ d ∈ H.support, monomial d.some (H.coeff d)

theorem aux_sym_5101 {σ : Type} (x : σ → ℤ) (H : MvPolynomial σ ℤ) :
    aeval (fun o => (x o : ℚ)) H = ((eval x H : ℤ) : ℚ) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aux_lem_33052 : mvpolyCoeffOptionDef_2 := by
  intro ι k
  refine ⟨fun F hF => ⟨?_, fun d => ?_, fun S _ x t hx => ?_⟩, ?_⟩
  · rw [aux_eq_lem_14902]
    exact mvpoly_sum_le_of_finset_lem_7 _ fun a ha => (sum_eq_lem_501 k ((le_totalDegree ha).trans hF)).le
  · rw [aux_eq_lem_14902]
    rcases aux_sym_10272 (e := finsuppDef_43 k) (fun _ _ _ _ h => aux_lem_6772 k h)
      (fun a => F.coeff a) d with h | ⟨a, h⟩
    exacts [Or.inl h, Or.inr ⟨a, h⟩]
  · rw [aux_eq_lem_14902, aeval_sum_mem_of_finset_lem_2 x t hx k F.support (finsuppDef_43 k) (fun a => F.coeff a)
      fun a ha => sum_eq_lem_501 k ((le_totalDegree ha).trans hF)]
    simp only [aux_eq_lem_13374]
    conv_rhs => rw [F.as_sum]
  · intro H x t m J aux_sym_5952 h_step_8519 h_step_40869 h_step_12022 hx0 hx aux_sym_398
    obtain ⟨aux_sym_8921, hcoeff⟩ := h_step_12022
    have hinj := option_of_mvpoly_lem_4 h_step_40869
    unfold aux_sym_5167.aux_sym_10678.Core.AuxNs297 AuxNs296
    refine ⟨aux_sym_8476 H, ?_, ⟨?_, fun a => ?_⟩, ?_⟩
    · obtain ⟨d, hd⟩ := ne_zero_iff.1 h_step_8519
      rw [ne_zero_iff]
      refine ⟨d.some, ?_⟩
      rwa [show (aux_sym_8476 H).coeff d.some = H.coeff d from
        coeff_sum_eq_of_finset_lem_11 hinj (fun d => H.coeff d) (mem_support_iff.2 hd)]
    · refine mvpoly_sum_le_of_finset_lem_7 _ fun d hd => ?_
      have h := sum_eq_of_mvpoly_lem_9 h_step_40869 hd
      rw [sum_eq_of_option_lem_2] at h
      omega
    · rcases (show (aux_sym_8476 H).coeff a = 0 ∨ ∃ d, (aux_sym_8476 H).coeff a = H.coeff d from
        aux_sym_10272 hinj (fun d => H.coeff d) a) with h | ⟨d, h⟩
      · rw [h]
        simp [aux_sym_17, aux_sym_5952]
      · rw [h]
        exact hcoeff d
    · have key := aeval_sum_mem_of_finset_lem_2 (fun o => (x o : ℚ)) t hx k H.support (fun d => d)
        (fun d => H.coeff d) fun d hd => sum_eq_of_mvpoly_lem_9 h_step_40869 hd
      rw [← H.as_sum, aux_sym_5101, aux_sym_398, Int.cast_zero] at key
      have h_step_54125 : ((x none : ℤ) : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 hx0)
      exact (mul_eq_zero.1 key.symm).resolve_left h_step_54125

end aux_sym_5167.aux_sym_10678.AuxNs2143
