import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

namespace AuxNs1395

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem aux_mem_lem_829 {A B : Set F} (f : F → F) (aux_sym_1264 : ∀ a a', f (a + a') = f a + f a')
    (aux_sym_2955 : ∀ (c : Ω) a, f (c • a) = c • f a) (hf : ∀ a ∈ A, f a ∈ aux_sym_113 (aux_decl_53 b) B) {a : F}
    (h : a ∈ aux_sym_113 (aux_decl_53 b) A) : f a ∈ aux_sym_113 (aux_decl_53 b) B :=
  aux_lem_1107 (b := b) { toFun := f, map_add' := aux_sym_1264, map_smul' := aux_sym_2955 } hf h

theorem aux_mem_lem_1230 (D : Derivation Ω F F) {ι ι' : Type} (e : ι → F) (e' : ι' → F) (T : Set F)
    (hT : ∀ i i' l, (e i * D (e i') - e i' * D (e i)) * e' l ∈ T) {x y z : F}
    (hx : x ∈ aux_sym_113 (aux_decl_53 b) (.range e)) (hy : y ∈ aux_sym_113 (aux_decl_53 b) (.range e))
    (hz : z ∈ aux_sym_113 (aux_decl_53 b) (.range e')) : (x * D y - y * D x) * z ∈ aux_sym_113 (aux_decl_53 b) T := by
  refine aux_mem_lem_829 (fun x => (x * D y - y * D x) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hx
  rintro _ ⟨i, rfl⟩
  refine aux_mem_lem_829 (fun y => (e i * D y - y * D (e i)) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hy
  rintro _ ⟨i', rfl⟩
  refine aux_mem_lem_829 (fun z => (e i * D (e i') - e i' * D (e i)) * z)
    (fun a a' => mul_add _ a a') (fun c a => mul_smul_comm c _ a) ?_ hz
  rintro _ ⟨l, rfl⟩
  exact aux_mem_lem_519 (hT i i' l)

theorem aux_mem_lem_20 {ι : Type} (c : F) (e : ι → F) (T : Set F) (hT : ∀ l, c * e l ∈ T) {y : F}
    (hy : y ∈ aux_sym_113 (aux_decl_53 b) (.range e)) : c * y ∈ aux_sym_113 (aux_decl_53 b) T := by
  refine aux_mem_lem_829 (fun y => c * y) (fun a a' => mul_add c a a')
    (fun t a => mul_smul_comm t c a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact aux_mem_lem_519 (hT l)

theorem aux_lem_590 {ι : Type} (q : Ω) (e : ι → F) (T : Set F) (hT : ∀ l, q • e l ∈ T) {y : F}
    (hy : y ∈ aux_sym_113 (aux_decl_53 b) (.range e)) : q • y ∈ aux_sym_113 (aux_decl_53 b) T := by
  refine aux_mem_lem_829 (fun y => q • y) (fun a a' => smul_add q a a')
    (fun t a => smul_comm q t a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact aux_mem_lem_519 (hT l)

theorem aux_lem_507 {x y : Ω} (hx : b x ≤ 1) (hy : b y ≤ 1) : b (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem aux_sym_32 {x : Ω} (hx : b x ≤ 1) (n : ℕ) : b (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' hx n

end AuxNs1395

open AuxNs1395 in
theorem aux_lem_7766 : AuxNs1395 := by
  intro Ω F _ _ _ X b g ν G q q' κ μ φ hκ hμ hq hG aux_sym_8200 hφ h_step_10612
  have h2 := hG 2 (by simp)
  have h7 := hG 7 (by simp)
  have h_step_16774 := hG 17 (by simp)
  have h_step_38790 := hG 30 (by simp)
  have h32 := hG 32 (by simp)
  have h_step_28503 : b (κ ^ 3) ≤ 1 := aux_sym_32 hκ 3
  unfold aux_decl_334
  refine ⟨?_, fun j => ?_⟩
  · have e : (μ * κ ^ 4) • φ = (μ * κ ^ 3) • (κ • φ) := by rw [smul_smul]; ring_nf
    rw [e]
    exact aux_sym_9718 (aux_lem_507 hμ h_step_28503) (h2.2 φ hφ)
  · have e : (μ * κ ^ 4) • φ * G 30 j = κ ^ 3 • (μ • (φ * (κ • G 30 j))) := by
      simp only [Algebra.smul_def, map_mul, map_pow]; ring
    have H := h_step_10612 _ (h_step_38790.1 j)
    change (μ * κ ^ 4) • φ * G 30 j ∈ _
    rw [e]
    refine aux_mem_lem_829 (fun x => κ ^ 3 • x) (fun a a' => smul_add _ a a') (fun t a => smul_comm _ t a) ?_ H
    rintro _ (⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, h, hh, rfl⟩ | ⟨_, ⟨i, rfl⟩, h, hh, rfl⟩)
    · have e' : κ ^ 3 • ((a₁ * X.D a₂ - a₂ * X.D a₁) * h) =
          ((κ • a₁) * X.D (κ • a₂) - (κ • a₂) * X.D (κ • a₁)) * (κ • h) := by
        simp only [Derivation.map_smul]; simp only [Algebra.smul_def, map_pow]; ring
      simp only [e']
      exact aux_mem_lem_1230 X.D (G 7) (G 17) _ (fun i i' l => Or.inl (Or.inl ⟨i, i', l, rfl⟩))
        (h7.2 _ ha₁) (h7.2 _ ha₂) (h_step_16774.2 _ hh)
    · by_cases hi : ν ≤ (i : ℕ)
      · have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else q' * κ) • G 2 i * h) =
            κ ^ 3 • (G 2 i * (κ • h)) := by
          simp only [hi, ↓reduceIte, Algebra.smul_def]; ring
        simp only [e']
        exact aux_sym_9718 h_step_28503 (aux_mem_lem_20 (G 2 i) (G 30) _
          (fun l => Or.inl (Or.inr ⟨i, l, hi, rfl⟩)) (h_step_38790.2 _ hh))
      · by_cases aux_sym_2439 : q = 0
        · have hq' : q' = 0 := by
            rw [aux_sym_2439, map_zero] at hq
            exact (Valuation.zero_iff b).mp (le_antisymm hq zero_le)
          simp only [hi, ↓reduceIte, hq', zero_mul, zero_smul, smul_zero]
          exact aux_sym_6338
        · obtain ⟨t, ht, rfl⟩ : ∃ t, b t ≤ 1 ∧ q' = t * q := by
            refine ⟨q' / q, ?_, (div_mul_cancel₀ q' aux_sym_2439).symm⟩
            rw [map_div₀]
            exact div_le_one_of_le₀ hq zero_le
          have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else t * q * κ) • G 2 i * h) =
              (t * κ ^ 2) • (q • (κ • ((κ • G 2 i) * h))) := by
            simp only [hi, ↓reduceIte, Algebra.smul_def, map_mul, map_pow]; ring
          simp only [e']
          have hp : (κ • G 2 i) * h ∈ aux_decl_65 X b 32 := aux_sym_8200 ⟨_, h2.1 i, h, hh, rfl⟩
          exact aux_sym_9718 (aux_lem_507 ht (aux_sym_32 hκ 2)) (aux_lem_590 q (G 32) _
            (fun l => Or.inr ⟨l, rfl⟩) (h32.2 _ hp))

end aux_sym_5167.AuxNs6225.Loc
