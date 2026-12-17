module
public import Proofs.WittVector.WittMvpolySubmodule53

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

private theorem mem_of_submodule_lem_61 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
    (M : Submodule K (AuxNs536 K n ι)) {k₁ κ k₂ : ℝ} (hk : k₁ + κ ≤ k₂) {x y : AuxNs536 K n ι}
    (hx : x ∈ M * submoduleDef_45 p (fun _ : ι => n) K 1 k₁) (hy : y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 κ) :
    x * y ∈ M * submoduleDef_45 p (fun _ : ι => n) K 1 k₂ := by
  have hle : M * submoduleDef_45 p (fun _ : ι => n) K 1 k₁ * submoduleDef_45 p (fun _ : ι => n) K 1 κ ≤
      M * submoduleDef_45 p (fun _ : ι => n) K 1 k₂ := by
    rw [mul_assoc]
    refine Submodule.mul_le.2 fun m hm z hz => Submodule.mul_mem_mul hm ?_
    exact (Submodule.mul_le.2 fun u hu v aux_sym_6589 =>
      aux_sym_6919.2 fun b hb => (aux_sym_6919.1 (aux_sym_3570 hu aux_sym_6589) b hb).trans hk) hz
  exact hle (Submodule.mul_mem_mul hx hy)

end aux_sym_5167.aux_sym_10678.AuxNs2322

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 in
theorem aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_12512 : aux_sym_5167.aux_sym_10678.AuxNs2322.wittMvpolySubmoduleDef_15 := by
  intro s n k θ a κ h_step_36959 p _ h_step_27824 K _ _ _ α β _ _ den num σ _ _ e M E k₁ k₂ Q γ hn hcard hθ he h_step_50015 h_step_17208 hQ hγ hk hH
  classical
  have aux_sym_7719 : Function.Injective fun x : σ => (Sum.inl (e x) : α ⊕ β) := Sum.inl_injective.comp he
  have h1 : ∀ _ : σ, 1 ≤ n := fun _ => hn
  have hsum : ∑ _l : σ, (n - 1) ≤ s * (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hγ' : ((a + θ : ℕ) : ℝ) * γ ≤ (((a + θ) * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg _)
  obtain ⟨h₀, δ, hh₀, hhom, hδ, h_step_26455⟩ := h_step_36959 p h_step_27824 K σ (fun _ => n) (Q ^ (a + θ)) ((a + θ : ℕ) * γ) h1 hsum
    (pow_ne_zero _ h_step_17208) (aux_mem_lem_1686 hQ _) hγ'
  have h_step_36098 : aux_sym_2528 p (fun _ : σ => n) K h₀ ∈ submoduleDef_85 p (fun _ : σ => n) K 1 δ := mem_of_mvpoly_lem_114 h1 hhom
  have hG := submodule_le_lem_8 (aux_mem_lem_1686 hQ _) h_step_36098 h_step_26455
  obtain ⟨s₀⟩ := ‹Nonempty σ›
  set B := aux_sym_2528 p (fun _ : σ => n) K (X s₀ ^ (κ - δ)) with h_step_18648
  have hB : B ∈ submoduleDef_45 p (fun _ : σ => n) K 1 (κ - δ : ℕ) :=
    aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 (mem_of_mvpoly_lem_114 h1 (isHomogeneous_X_pow s₀ (κ - δ))) b hb).le
  have h_step_44076 : ((κ - δ : ℕ) : ℝ) + δ = κ := by rw [← Nat.cast_add, Nat.sub_add_cancel hδ]
  have h_step_23956 : (2 * ((s * (n - 1) : ℕ) : ℝ)) ≤ (θ : ℝ) - 1 := by
    have h2 : ((2 * (s * (n - 1)) + 1 : ℕ) : ℝ) ≤ θ := by
      exact_mod_cast (show 2 * (s * (n - 1)) + 1 ≤ θ by rw [← mul_assoc]; exact hθ)
    push_cast at h2 ⊢
    linarith
  let Φ : AuxNs536 K n σ →ₗ[K] AuxNs536 K n (α ⊕ β) :=
    (LinearMap.mulLeft K (aux_sym_5221 p K n (β := β) den ^ E)).comp
      ((pull p K n fun x : σ => (Sum.inl (e x) : α ⊕ β)).toLinearMap.comp (LinearMap.mulLeft K B))
  have hΦ : Φ (aux_sym_2528 p (fun _ : σ => n) K h₀) ∈ M * submoduleDef_45 p _ K 1 (k₂ : ℝ) := by
    refine (Submodule.span_le (p := (M * submoduleDef_45 p _ K 1 (k₂ : ℝ)).comap Φ)).2 ?_ hG
    rintro x ⟨I, hI, A, hA, rfl⟩
    have h_step_24053 : aux_sym_377 p 1 I ≤ (θ : ℝ) - 1 := by
      push_cast at hI h_step_23956 ⊢
      linarith
    have hBA : B * A ∈ submoduleDef_45 p (fun _ : σ => n) K 1 κ := by
      have := aux_sym_3570 hB hA
      rwa [h_step_44076] at this
    have aux_sym_3375 := (h_step_50015 _ aux_sym_7719).1 1 κ (B * A) hBA
    have hk' : (k₁ : ℝ) + κ ≤ k₂ := by exact_mod_cast hk
    have hmem := mem_of_submodule_lem_61 M hk' (hH I h_step_24053) aux_sym_3375
    show Φ (D p K I (Q ^ (a + θ)) * A) ∈ M * submoduleDef_45 p _ K 1 (k₂ : ℝ)
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    convert hmem using 1
    rw [map_mul, map_mul, map_mul]
    ring
  refine ⟨X s₀ ^ (κ - δ) * h₀, mul_ne_zero (pow_ne_zero _ (X_ne_zero s₀)) hh₀, ?_, ?_⟩
  · have := (isHomogeneous_X_pow s₀ (κ - δ)).mul hhom
    rwa [Nat.sub_add_cancel hδ] at this
  · rw [← (h_step_50015 _ aux_sym_7719).2.2.2.1, map_mul]
    exact hΦ
