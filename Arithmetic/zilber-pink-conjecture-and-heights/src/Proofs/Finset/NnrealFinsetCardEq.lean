import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (auxDef_263)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs719

variable {A : AuxStruct6} {n : ℕ} {ι : Type}

theorem aux_eq_lem_14892 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    aux_sym_805 (C := C) (ψ ∘ φ) = aux_sym_805 ψ ∘ aux_sym_805 φ := rfl

theorem aux_eq_lem_14281 {σ C : Type} : aux_sym_805 (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : aux_sym_190 A n) (dep : ι → ℕ)

def auxDef_13106 (u : ℤ) (c : aux_sym_788 dep → ℕ) (v : aux_sym_6119 K dep → ℤ) : aux_sym_6119 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (aux_decl_713 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem aux_eq_lem_2355 (u : ℤ) : auxDef_13106 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [auxDef_13106]
  | inr x => rfl

theorem eq_of_nnreal_lem_546 (τ : ι → ℝ≥0) (u : ℤ) :
    auxDef_13106 K dep u (fun β => aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) = aux_sym_3809 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem aux_eq_lem_15801 (β : aux_sym_788 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    aux_decl_713 K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem finset_sum_lem_3 (u : ℤ) (c : aux_sym_788 dep → ℕ) (v : aux_sym_6119 K dep → ℤ)
    (β : aux_sym_788 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    auxDef_13106 K dep u c v (aux_decl_713 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (aux_decl_713 K dep β k) := by
  cases i with
  | zero => simp [auxDef_13106, aux_decl_713]
  | succ j =>
    rw [aux_eq_lem_15801 β (by omega)]
    simp only [auxDef_13106]
    simp only [hi, ↓reduceIte]

theorem aux_lem_32338 [DecidableEq ι] (u : ℤ) (c : aux_sym_788 dep → ℕ) (β : aux_sym_788 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    auxDef_13106 K dep u (c + Pi.single β 1) =
      auxDef_2226 (aux_decl_713 K dep β (c β + 1)) (aux_decl_713 K dep β (c β)) u ∘ auxDef_13106 K dep u c := by
  funext v x
  have hr := aux_eq_lem_15801 (K := K) β hc
  simp only [Function.comp_apply, auxDef_2226]
  by_cases hx : x = aux_decl_713 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, finset_sum_lem_3 u c v β le_rfl hc.le, hr]
    simp only [auxDef_13106, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have h_step_28198 : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : aux_sym_788 dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have aux_sym_8036 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [auxDef_13106]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, h_step_28198.mpr h1, ↓reduceIte]
      · have h2 := mt h_step_28198.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem sum_le_of_nnreal_lem_3 [Fintype ι] [DecidableEq ι] (h_step_38888 : distDef_3) {K : aux_sym_190 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (aux_sym_8186 : AuxNs2081 K dep τ) {q : Nat.Primes}
    (Z : aux_sym_6119 K dep × K.C → auxDef_263) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (aux_sym_5944 : ∀ α, Loc (Z α))
    (aux_sym_5024 : ∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) →
      aux_sym_8306 Z pt (aux_sym_805 (auxDef_2226 (aux_decl_713 K dep β (i + 1)) (aux_decl_713 K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : aux_sym_788 dep → ℕ), (∀ β, c β ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) → ∑ β, c β = N →
      aux_sym_8306 Z pt (aux_sym_805 (auxDef_13106 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨aux_sym_8526, -, hcomp, -⟩ := h_step_38888 Z pt aux_sym_5944
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [aux_eq_lem_2355, aux_eq_lem_14281] using aux_sym_8526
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
    have h_step_407 : ∀ β', c₀ β' ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_step_41560 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) := h_step_41560 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (aux_sym_8186.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1
      omega
    have h_step_27897 := hcomp _ _ _ _ _ _ (ih c₀ h_step_407 h_step_24555) (aux_sym_5024 β (c₀ β) htop)
    rw [← aux_eq_lem_14892, ← aux_lem_32338 u c₀ β hQ, ← hsplit] at h_step_27897
    convert h_step_27897 using 1 <;> push_cast <;> ring

end AuxNs719

open AuxNs719 in
theorem aux_lem_11909 : auxDef_13818 := by
  intro h_step_14993 h_step_38888 A n ι _ _ K dep τ h_step_39464 h_step_19888 q Z pt u p δ aux_sym_5944 hp hδ aux_sym_5024
  have aux_sym_8186 := h_step_14993 K dep τ h_step_39464 h_step_19888
  obtain ⟨-, hmono, -, -⟩ := h_step_38888 Z pt aux_sym_5944
  have hN : ∑ β : aux_sym_788 dep, aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) ≤ K.Q ^ 15 :=
    calc ∑ β : aux_sym_788 dep, aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) ≤ ∑ _β : aux_sym_788 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (aux_sym_8186.aux_sym_9259 _).2.1
      _ = Fintype.card (aux_sym_404 K dep) := by simp [aux_sym_404, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := aux_sym_8186.card.2.1
  have hN' : ((∑ β : aux_sym_788 dep, aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_step_27897 := sum_le_of_nnreal_lem_3 h_step_38888 aux_sym_8186 Z pt u aux_sym_5944 (fun β i hi => aux_sym_5024 β i hi) _
    (fun β => aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) (fun _ => le_rfl) rfl
  rw [eq_of_nnreal_lem_546] at h_step_27897
  exact hmono _ _ _ _ _ h_step_27897 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
