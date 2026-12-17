import Mathlib
import Proofs.Polynomial.PolyFinrankSubmodule3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs831

open MvPowerSeries aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs4676 aux_sym_8266.aux_sym_6392.AuxNs1321

noncomputable section

theorem aux_le_lem_100 {l : ℂ} (Λ : AuxNs420 l) (J : Finset (Fin 4)) (N w : ℕ) {m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (Φ : ι → aux_sym_7951 →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ x (c : ℂ) q, Φ x (c • q) = c • Φ x q)
    (h_step_25907 : ∀ x, ∀ i ∈ J, Φ x (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0)
    (μ : κ → Fin m →₀ ℕ) (hμ : Function.Injective μ) (aux_sym_9956 : Fin m → ℕ)
    (h_step_53648 : ∀ ν, Finsupp.weight aux_sym_9956 (μ ν) < w)
    (h_step_52168 : ∀ t : ι → MvPowerSeries (Fin m) ℂ, ∃ q ∈ aux_sym_1797 J N, ∀ x, t x - Φ x q ∈ AuxNs3503 aux_sym_9956 w) :
    Fintype.card ι * Fintype.card κ ≤ (N + 1) ^ J.card := by
  classical
  let Ψ : aux_sym_7951 →ₗ[ℂ] (ι × κ → ℂ) :=
    { toFun := fun q p => coeff (μ p.2) (Φ p.1 q)
      map_add' := fun a b => by
        funext p
        simp [map_add]
      map_smul' := fun c q => by
        funext p
        simp [hΦ] }
  have hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i))) = 0 := by
    intro q i hi
    funext p
    show coeff (μ p.2) (Φ p.1 _) = 0
    rw [map_mul, h_step_25907 p.1 i hi, mul_zero, map_zero]
  have h_step_10452 : ∀ q ∈ aux_sym_1797 J N, Ψ q ∈ Submodule.span ℂ (Set.range fun n => Ψ (aux_sym_27 J N n)) := by
    intro q hq
    have hle : Submodule.map Ψ (aux_sym_1797 J N) ≤ Submodule.span ℂ (Set.range fun n => Ψ (aux_sym_27 J N n)) := by
      rw [aux_sym_1797, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact reduce Λ J N Ψ hΨ a b h
    exact hle (Submodule.mem_map_of_mem hq)
  have htop : Submodule.span ℂ (Set.range fun n => Ψ (aux_sym_27 J N n)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨q, hq, hqt⟩ := h_step_52168 fun x => ∑ ν, v (x, ν) • monomial (μ ν) (1 : ℂ)
    have aux_sym_6589 : Ψ q = v := by
      funext p
      obtain ⟨x, h_step_5294⟩ := p
      have h1 := hqt x (μ h_step_5294) (h_step_53648 h_step_5294)
      rw [map_sub, sub_eq_zero] at h1
      show coeff (μ h_step_5294) (Φ x q) = v (x, h_step_5294)
      rw [← h1, map_sum, Finset.sum_eq_single h_step_5294]
      · rw [coeff_smul, coeff_monomial_same, mul_one]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomial, if_neg (fun h => hν (hμ h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← aux_sym_6589]
    exact h_step_10452 q hq
  have := finrank_submodule_le_of_linear_map_lem J N Ψ
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at this
  exact this

variable {l : ℂ} (Λ : AuxNs420 l) {m : ℕ}

def aux_decl_173 (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (aux_sym_9956 : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ aux_sym_1797 J N, ∀ γ ∈ Γ, t γ - AuxNs3026 Λ u (p1 + γ) q ∈ AuxNs3503 aux_sym_9956 W

section aux_sym_8606

variable (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
  (N : ℕ) (aux_sym_9956 : Fin m → ℕ) (W : ℕ)

theorem aux_lem_2297 (t1 t2 : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h1 : aux_decl_173 Λ u p1 Γ J N aux_sym_9956 W t1) (h2 : aux_decl_173 Λ u p1 Γ J N aux_sym_9956 W t2) :
    aux_decl_173 Λ u p1 Γ J N aux_sym_9956 W (t1 + t2) := by
  obtain ⟨aux_sym_1323, aux_sym_1386, e1⟩ := h1
  obtain ⟨aux_sym_1492, aux_sym_5010, e2⟩ := h2
  refine ⟨aux_sym_1323 + aux_sym_1492, Submodule.add_mem _ aux_sym_1386 aux_sym_5010, fun γ hγ => ?_⟩
  rw [Pi.add_apply, map_add, show ∀ a b c d : MvPowerSeries (Fin m) ℂ,
    a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by ring]
  exact Ideal.add_mem _ (e1 γ hγ) (e2 γ hγ)

theorem aux_lem_3329 : aux_decl_173 Λ u p1 Γ J N aux_sym_9956 W 0 :=
  ⟨0, Submodule.zero_mem _, fun γ _ => by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩

theorem sum_mem_of_finset_lem_58 {α : Type} (s : Finset α) (t : α → (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : ∀ a ∈ s, aux_decl_173 Λ u p1 Γ J N aux_sym_9956 W (t a)) : aux_decl_173 Λ u p1 Γ J N aux_sym_9956 W (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_3329 Λ u p1 Γ J N aux_sym_9956 W
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact aux_lem_2297 Λ u p1 Γ J N aux_sym_9956 W _ _ (h x (Finset.mem_insert_self x s))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem of_complex_lem_19 (t t' : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : aux_decl_173 Λ u p1 Γ J N aux_sym_9956 W t') (he : ∀ γ ∈ Γ, t γ = t' γ) : aux_decl_173 Λ u p1 Γ J N aux_sym_9956 W t := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, fun γ hγ => by rw [he γ hγ]; exact e γ hγ⟩

end aux_sym_8606

end

end aux_sym_8266.aux_sym_6392.AuxNs831

