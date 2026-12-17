import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (auxDef_263)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs719

variable {A : AuxStruct6} {n : ℕ} {ι : Type}

theorem aux_eq_lem_3954 {σ : Type} {r : ℕ} (φ ψ : (σ → ℤ) → σ → ℤ) : finsetDef_372 (r := r) (ψ ∘ φ) = finsetDef_372 ψ ∘ finsetDef_372 φ := by
  funext v l
  by_cases h : l.2 = ∅ <;> simp [finsetDef_372, h]

theorem aux_eq_lem_12061 {σ : Type} {r : ℕ} : finsetDef_372 (r := r) (id : (σ → ℤ) → σ → ℤ) = id := by
  funext v ⟨α, I⟩
  by_cases h : I = ∅ <;> simp [finsetDef_372, h]

section
variable (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

def auxDef_13106 (u : ℤ) (c : aux_sym_788 dep → ℕ) (v : aux_sym_6119 K dep → ℤ) : aux_sym_6119 K dep → ℤ
  | .inl x => if top K τ (G.aux_sym_788.aux_sym_73 x.1) ≤ c x.1 + x.2 then aux_sym_3809 K dep τ u v (.inl x) else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep τ}

theorem aux_eq_lem_2355 (u : ℤ) : auxDef_13106 K dep τ u 0 = id := by
  funext v x
  cases x with
  | inl x => simp +contextual [auxDef_13106, aux_sym_3809, not_lt.2]
  | inr x => rfl

theorem aux_eq_lem_5861 (u : ℤ) : auxDef_13106 K dep τ u (fun β => top K τ (G.aux_sym_788.aux_sym_73 β)) = aux_sym_3809 K dep τ u := by
  funext v x
  cases x with
  | inl x => exact if_pos (Nat.le_add_right _ _)
  | inr x => rfl

variable [Fintype ι] (aux_sym_8186 : AuxNs2081 K dep τ)
include aux_sym_8186

theorem finset_sum_lem_3 (u : ℤ) (c : aux_sym_788 dep → ℕ) (v : aux_sym_6119 K dep → ℤ) (β : aux_sym_788 dep) {i : ℕ}
    (hT : i ≤ top K τ (G.aux_sym_788.aux_sym_73 β)) : auxDef_13106 K dep τ u c v (aux_decl_713 K dep τ β i) =
      if i ≤ c β then ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (aux_decl_713 K dep τ β k) else v (aux_decl_713 K dep τ β i) := by
  cases i with
  | zero => simp [auxDef_13106, aux_decl_713]
  | succ j =>
    obtain ⟨x, hx⟩ : ∃ x, aux_decl_713 K dep τ β (j + 1) = .inl x := ⟨_, rfl⟩
    obtain ⟨rfl, -, e⟩ := aux_sym_8186.fld_470 _ _ x hT hx
    simp only [hx, auxDef_13106, aux_sym_3809, ← e, Nat.add_le_add_iff_right, Nat.add_sub_cancel,
      show (x.2 : ℕ) < j + 1 + x.2 by omega, ↓reduceIte]

theorem aux_lem_32338 [DecidableEq ι] (u : ℤ) (c : aux_sym_788 dep → ℕ) (β : aux_sym_788 dep)
    (hc : c β + 1 ≤ top K τ (G.aux_sym_788.aux_sym_73 β)) : auxDef_13106 K dep τ u (c + Pi.single β 1) =
      auxDef_2226 (aux_decl_713 K dep τ β (c β + 1)) (aux_decl_713 K dep τ β (c β)) u ∘ auxDef_13106 K dep τ u c := by
  funext v x
  simp only [Function.comp_apply, auxDef_2226]
  by_cases hx : x = aux_decl_713 K dep τ β (c β + 1)
  · subst hx
    rw [Function.update_self, finset_sum_lem_3 aux_sym_8186 u c v β hc, finset_sum_lem_3 aux_sym_8186 u _ v β hc,
      finset_sum_lem_3 aux_sym_8186 u c v β (by omega), if_pos (by simp), if_neg (by omega), if_pos le_rfl,
      Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      refine if_congr ?_ rfl rfl
      by_cases hb : x.1 = β
      · subst hb
        have aux_sym_8036 : top K τ (G.aux_sym_788.aux_sym_73 x.1) ≠ c x.1 + 1 + x.2 := fun he => hx (by
          rw [← aux_sym_8186.fld_261 x (by omega), he, Nat.add_sub_cancel])
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hb]

end

theorem sum_le_of_nnreal_lem_3 [Fintype ι] [DecidableEq ι] (h_step_38888 : distDef_3) {K : aux_sym_190 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (aux_sym_8186 : AuxNs2081 K dep τ) {q : Nat.Primes}
    (Z : aux_sym_6119 K dep × K.C → auxDef_263) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (aux_sym_5944 : ∀ α, Loc (Z α))
    (aux_sym_5024 : ∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ top K τ (G.aux_sym_788.aux_sym_73 β) →
      aux_sym_8306 Z pt (finsetDef_372 (auxDef_2226 (aux_decl_713 K dep τ β (i + 1)) (aux_decl_713 K dep τ β i) u)) p δ) :
    ∀ (N : ℕ) (c : aux_sym_788 dep → ℕ), (∀ β, c β ≤ top K τ (G.aux_sym_788.aux_sym_73 β)) → ∑ β, c β = N →
      aux_sym_8306 Z pt (finsetDef_372 (auxDef_13106 K dep τ u c)) (N * p) (N * δ) := by
  obtain ⟨aux_sym_8526, -, hcomp, -⟩ := h_step_38888 Z pt aux_sym_5944
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [aux_eq_lem_2355, aux_eq_lem_12061] using aux_sym_8526
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      simp [aux_sym_3246] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_step_24555 : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have h_step_407 : ∀ β', c₀ β' ≤ top K τ (G.aux_sym_788.aux_sym_73 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_step_41560 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ top K τ (G.aux_sym_788.aux_sym_73 β) := h_step_41560 ▸ hle β
    have h_step_27897 := hcomp _ _ _ _ _ _ (ih c₀ h_step_407 h_step_24555) (aux_sym_5024 β (c₀ β) htop)
    rw [← aux_eq_lem_3954, ← aux_lem_32338 aux_sym_8186 u c₀ β htop, ← hsplit] at h_step_27897
    convert h_step_27897 using 1 <;> push_cast <;> ring

end AuxNs719

open AuxNs719 in
theorem aux_lem_11909 : auxDef_13818 := by
  intro h_step_14993 h_step_38888 A n ι _ _ K dep τ h_step_39464 h_step_19888 q Z pt u p δ aux_sym_5944 hp hδ aux_sym_5024
  have aux_sym_8186 := h_step_14993 K dep τ h_step_39464 h_step_19888
  obtain ⟨-, hmono, -, -⟩ := h_step_38888 Z pt aux_sym_5944
  have hN : ∑ β : aux_sym_788 dep, top K τ (G.aux_sym_788.aux_sym_73 β) ≤ K.Q ^ 15 :=
    calc ∑ β : aux_sym_788 dep, top K τ (G.aux_sym_788.aux_sym_73 β) ≤ ∑ _β : aux_sym_788 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (aux_sym_8186.top_mem _).2.2.1
      _ = Fintype.card (aux_sym_404 K dep) := by simp [aux_sym_404, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := aux_sym_8186.card.2.1
  have hN' : ((∑ β : aux_sym_788 dep, top K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_step_27897 := sum_le_of_nnreal_lem_3 h_step_38888 aux_sym_8186 Z pt u aux_sym_5944 (fun β i hi => aux_sym_5024 β i hi) _
    (fun β => top K τ (G.aux_sym_788.aux_sym_73 β)) (fun _ => le_rfl) rfl
  rw [aux_eq_lem_5861] at h_step_27897
  exact hmono _ _ _ _ _ h_step_27897 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
