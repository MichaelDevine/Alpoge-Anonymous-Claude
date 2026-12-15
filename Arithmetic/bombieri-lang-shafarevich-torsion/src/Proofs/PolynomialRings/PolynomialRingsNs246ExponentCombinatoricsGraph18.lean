module

public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open MvPolynomial
open Fintype (card)

namespace PolynomialRingsExponentNs

section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}

def combinatoricsGraphDef_18 (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem deg_le_lem_66 (m : ν → Fin (n + 1)) (i : ν) : combinatoricsGraphDef_18 m i = m i := rfl

theorem inj_prop_lem_198 : Function.Injective (combinatoricsGraphDef_18 (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [deg_le_lem_66] using DFunLike.congr_fun h i)

theorem sum_exists_lem_244 (m : ν → Fin (n + 1)) : ((combinatoricsGraphDef_18 m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem sum_le_lem_1420 (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ combinatoricsGraphDef_18 m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl

end Exponent

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : PolynomialRingsStruct292 γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)

theorem sum_le_lem_1044 : IsMvpolyPolySumLePred u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (combinatoricsGraphDef_18 m) (u (.inr (.inl (b, I, l, k, m)))) := rfl

theorem coeff_eq_of_sum_lem_6 (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (IsMvpolyPolySumLePred u b I l k).coeff (combinatoricsGraphDef_18 m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [sum_le_lem_1044, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ coeff_ne_zero_of_val_lem
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (coeff_ne_zero_of_val_lem (inj_prop_lem_198 h)).elim
  · intro hm'
    simp [hm] at hm'

theorem coeff_eq_zero_of_sum_lem_2 (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → combinatoricsGraphDef_18 m ≠ α) :
    (IsMvpolyPolySumLePred u b I l k).coeff α = 0 := by
  rw [sum_le_lem_1044, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim

theorem coeff_tot_deg_le_lem_2 : (IsMvpolyPolySumLePred u b I l k).totalDegree ≤ n := by
  rw [sum_le_lem_1044]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sum_exists_lem_244 m).le.trans (Finset.mem_filter.1 hm).2)

theorem coeff_mem_lem_136 (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (IsMvpolyPolySumLePred u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ combinatoricsGraphDef_18 m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_eq_of_sum_lem_6 u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [coeff_eq_zero_of_sum_lem_2 u b I l k α h]
    exact Set.mem_insert _ _

end Decode

section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}

def computable_eq_lem_12 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (h_step_hyp_47282 : S) : PolynomialRingsStruct292 γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (combinatoricsGraphDef_18 m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => h_step_hyp_47282

theorem polynomial_rings_prop_of_mvpoly_poly_lem_758 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (h_step_hyp_47282 : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    IsMvpolyPolySumLePred (computable_eq_lem_12 (γ := γ) z q t₀ h_step_hyp_47282) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ combinatoricsGraphDef_18 m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_eq_of_sum_lem_6 _ b I l k m hm]
    rfl
  · push Not at h
    rw [coeff_eq_zero_of_sum_lem_2 _ b I l k α h]
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨m, hm, he⟩ := sum_le_lem_1420 α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm coeff_ne_zero_of_val_lem))).trans (hq b I l k))
    exact h m hm he

end Encode

end PolynomialRingsExponentNs

theorem polynomial_rings_eq_lem_1710 : MvpolyPolyCoeffStruct44 := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨PolynomialRingsExponentNs.coeff_tot_deg_le_lem_2 u b I l k, PolynomialRingsExponentNs.coeff_mem_lem_136 u b I l k⟩,
    fun z q t₀ h_step_hyp_47282 hq => ⟨PolynomialRingsExponentNs.computable_eq_lem_12 z q t₀ h_step_hyp_47282, rfl, PolynomialRingsExponentNs.polynomial_rings_prop_of_mvpoly_poly_lem_758 z q t₀ h_step_hyp_47282 hq, rfl, rfl⟩⟩

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
