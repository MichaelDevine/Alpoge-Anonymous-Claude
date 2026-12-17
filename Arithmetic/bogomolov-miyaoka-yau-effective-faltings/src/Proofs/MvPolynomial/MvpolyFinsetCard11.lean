module

public import Proofs.MvPolynomial.MvpolyPolyAlgHom7

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open MvPolynomial
open Fintype (card)

namespace MvpolyFinsetNs

section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}

def aux_sym_203 (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem aux_eq_lem_13687 (m : ν → Fin (n + 1)) (i : ν) : aux_sym_203 m i = m i := rfl

theorem aux_injective_lem_295 : Function.Injective (aux_sym_203 (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [aux_eq_lem_13687] using DFunLike.congr_fun h i)

theorem sum_eq_lem_652 (m : ν → Fin (n + 1)) : ((aux_sym_203 m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem sum_le_lem_422 (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ aux_sym_203 m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl

end Exponent

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : cardDef_95 γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)

theorem finset_sum_le_lem_93 : mvpolyFinsetCardDef_3 u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (aux_sym_203 m) (u (.inr (.inl (b, I, l, k, m)))) := rfl

theorem coeff_eq_of_sum_lem_3 (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (mvpolyFinsetCardDef_3 u b I l k).coeff (aux_sym_203 m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [finset_sum_le_lem_93, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ aux_sym_8036
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (aux_sym_8036 (aux_injective_lem_295 h)).elim
  · intro hm'
    simp [hm] at hm'

theorem coeff_eq_zero_of_sum_lem (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → aux_sym_203 m ≠ α) :
    (mvpolyFinsetCardDef_3 u b I l k).coeff α = 0 := by
  rw [finset_sum_le_lem_93, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim

theorem mvpoly_le_lem_205 : (mvpolyFinsetCardDef_3 u b I l k).totalDegree ≤ n := by
  rw [finset_sum_le_lem_93]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sum_eq_lem_652 m).le.trans (Finset.mem_filter.1 hm).2)

theorem coeff_mem_lem_39 (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (mvpolyFinsetCardDef_3 u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ aux_sym_203 m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_eq_of_sum_lem_3 u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [coeff_eq_zero_of_sum_lem u b I l k α h]
    exact Set.mem_insert _ _

end Decode

section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}

def aux_decl_126 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (h_step_41793 : S) : cardDef_95 γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (aux_sym_203 m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => h_step_41793

theorem eq_of_mvpoly_card_lem_2 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (h_step_41793 : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    mvpolyFinsetCardDef_3 (aux_decl_126 (γ := γ) z q t₀ h_step_41793) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ aux_sym_203 m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_eq_of_sum_lem_3 _ b I l k m hm]
    rfl
  · push Not at h
    rw [coeff_eq_zero_of_sum_lem _ b I l k α h]
    by_contra aux_sym_8036
    obtain ⟨m, hm, he⟩ := sum_le_lem_422 α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm aux_sym_8036))).trans (hq b I l k))
    exact h m hm he

end Encode

end MvpolyFinsetNs

theorem aux_lem_8036 : mvpolyCardCoeffDef_4 := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨MvpolyFinsetNs.mvpoly_le_lem_205 u b I l k, MvpolyFinsetNs.coeff_mem_lem_39 u b I l k⟩,
    fun z q t₀ h_step_41793 hq => ⟨MvpolyFinsetNs.aux_decl_126 z q t₀ h_step_41793, rfl, MvpolyFinsetNs.eq_of_mvpoly_card_lem_2 z q t₀ h_step_41793 hq, rfl, rfl⟩⟩

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
