import Proofs.WittSubspace.WittSubspaceNs940AbsPred40

noncomputable section

namespace ExplicitBounds.WittSubspaceNs940

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem matrix_linear_le_lem_914 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem matrix_linear_mem_lem_1504 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  refine matrix_linear_le_lem_914 h ?_
  simpa using abs_mem_lem_232 (p := p) (ω := ω) (γ := 0) (Q := (0 : CoreArithmeticNs16 K dep)) (zero_mem _) 0

private theorem witt_subspace_mem_of_submodule_lem_22 {M M' N N' : Submodule K (CoreArithmeticNs16 K dep)} (hM : M ≤ M') (hN : N ≤ N')
    {x : CoreArithmeticNs16 K dep} (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

private theorem matrix_linear_le_lem_456 {ω : ι → ℝ} (γ γ' : ℝ) :
    IsSubmoduleAbsLePred p dep K ω γ * IsSubmoduleAbsLePred p dep K ω γ' ≤ IsSubmoduleAbsLePred p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => witt_subspace_mem_lem_190 hQ hR

theorem matrix_linear_mem_of_submodule_lem_18 {ω : ι → ℝ} {M : Submodule K (CoreArithmeticNs16 K dep)} {s t : ℝ} {x y : CoreArithmeticNs16 K dep}
    (hx : x ∈ M * IsSubmoduleAbsLePred p dep K ω s) (hy : y ∈ IsSubmoduleAbsLePred p dep K ω t) :
    x * y ∈ M * IsSubmoduleAbsLePred p dep K ω (s + t) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (matrix_linear_le_lem_456 s t) h

theorem matrix_linear_mem_of_submodule_lem_152 {ω : ι → ℝ} {M M' : Submodule K (CoreArithmeticNs16 K dep)} {s s' : ℝ} {x : CoreArithmeticNs16 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * IsSubmoduleAbsLePred p dep K ω s) : x ∈ M' * IsSubmoduleAbsLePred p dep K ω s' :=
  mul_le_mul' hM (matrix_linear_le_lem_914 hs) hx

theorem matrix_linear_mem_of_submodule_lem_42 {ω : ι → ℝ} {M : Submodule K (CoreArithmeticNs16 K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : CoreArithmeticNs16 K dep} (hx : x ∈ M) : x ∈ M * IsSubmoduleAbsLePred p dep K ω s := by
  simpa using Submodule.mul_mem_mul hx (matrix_linear_mem_lem_1504 (p := p) (ω := ω) hs)

omit [Fact p.Prime] in
theorem submodule_mem_lem_230 {ω : ι → ℝ} (S S' : Submodule K (CoreArithmeticNs16 K dep)) {s : ℝ} {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ IsSubmoduleAbsLePred p dep K ω s) :
    x ∈ (Submodule.span K {(1 : CoreArithmeticNs16 K dep)} ⊔ S ⊔ S') * IsSubmoduleAbsLePred p dep K ω s := by
  have h1 : (1 : CoreArithmeticNs16 K dep) ∈ Submodule.span K {(1 : CoreArithmeticNs16 K dep)} ⊔ S ⊔ S' :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  simpa using Submodule.mul_mem_mul h1 hx

private theorem submodule_mem_lem_118 {N M : Submodule K (CoreArithmeticNs16 K dep)} (hNM : N ≤ M)
    {v a g Y : CoreArithmeticNs16 K dep} {k q s b : ℝ} (core_arithmetic_eq_lem_15176 : v - (1 + a * g) ∈ N * IsSubmoduleAbsLePred p dep K 1 k)
    (ha : a ∈ IsSubmoduleAbsLePred p dep K 1 1) (hY : Y ∈ IsSubmoduleAbsLePred p dep K 1 q) (h_step_hyp_6388 : g * Y ∈ M * IsSubmoduleAbsLePred p dep K 1 s)
    (hq : q ≤ b) (hs : s + 1 ≤ b) (h_le_hyp_10258 : k + q ≤ b) :
    Y ∈ (Submodule.span K {v} ⊔ M) * IsSubmoduleAbsLePred p dep K 1 b := by
  rw [show Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y by ring]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact witt_subspace_mem_of_submodule_lem_22 le_sup_left (matrix_linear_le_lem_914 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact matrix_linear_mem_of_submodule_lem_152 le_sup_right hs (matrix_linear_mem_of_submodule_lem_18 h_step_hyp_6388 ha)
  · exact matrix_linear_mem_of_submodule_lem_152 (hNM.trans le_sup_right) h_le_hyp_10258 (matrix_linear_mem_of_submodule_lem_18 core_arithmetic_eq_lem_15176 hY)

end

theorem matrix_linear_mem_of_submodule_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n}
    {j : ℕ} {x : CoreArithmeticNs16 K fun _ : ι => n} (h1 : x ∈ IsSubmoduleAbsLePred p _ K 1 k) (h2 : x ∈ IsSubmoduleAbsLePred p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic2.submoduleAbsDef_20 p K n k r ⊔ Arithmetic2.null p K n k r τ γ U
        j) *
      IsSubmoduleAbsLePred p _ K 1 k) :
    x ∈ Arithmetic2.null p K n k r τ γ U (j + 1) := by
  rw [Arithmetic2.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem matrix_linear_le_of_prime_lem_28 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k') (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K
        fun _ : ι => n)) : Arithmetic2.submoduleAbsDef_20 p K n k r ≤ Arithmetic2.submoduleAbsDef_20 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (matrix_linear_le_lem_914 (Nat.cast_le.2 hk)))

theorem matrix_linear_le_lem_1230 : IsSubmodulePrimeLePred := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ core_arithmetic_eq_lem_15176 ha hg ht hw _ hℓ h_mem_hyp_604 h_mem_hyp_1302 h_step_hyp_3118 hX hgh h_step_hyp_50208
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := matrix_linear_le_of_prime_lem_28 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have h_mem_hyp_694 : ∀ Y, Y ∈ IsSubmoduleAbsLePred p _ K 1 k → Y ∈ IsSubmoduleAbsLePred p _ K τ (γ 0) →
      g * Y ∈ Arithmetic2.submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 k → Y ∈ Arithmetic2.null p K n k' r τ γ (IsAbsPropPred40 v
          u) 1 := by
    intro Y hY h_eq_hyp_6040 h_step_hyp_6388
    refine matrix_linear_mem_of_submodule_prime_lem_2 (j := 0) (matrix_linear_le_lem_914 (by linarith) hY) h_eq_hyp_6040 ?_
    rintro (_ | _)
    · refine matrix_linear_mem_of_submodule_lem_152 (sup_le (le_sup_left.trans le_sup_left)
        (hN.trans (le_sup_right.trans le_sup_left))) le_rfl ?_
      exact submodule_mem_lem_118 le_rfl core_arithmetic_eq_lem_15176 ha hY h_step_hyp_6388 (by linarith) (by linarith)
        (by linarith)
    · exact submodule_mem_lem_230 _ _ (matrix_linear_le_lem_914 (by linarith) hY)
  have h_le_hyp_8442 : 𝒳 ≤ Arithmetic2.null p K n k' r τ γ (IsAbsPropPred40 v u) 2 := by
    intro X h_step_hyp_27982
    refine matrix_linear_mem_of_submodule_prime_lem_2 (j := 1) (matrix_linear_le_lem_914 (by linarith) (h_mem_hyp_1302 h_step_hyp_27982)) (h_step_hyp_3118 h_step_hyp_27982) ?_
    rintro (_ | f)
    · exact submodule_mem_lem_230 _ _ (matrix_linear_le_lem_914 (by linarith) (h_mem_hyp_1302 h_step_hyp_27982))
    obtain ⟨B, hB, hY, h_eq_hyp_6040, h_step_hyp_6388⟩ := hX f X h_step_hyp_27982
    rw [show X = u f * B + (X - u f * B) by ring]
    refine add_mem ?_ (matrix_linear_mem_of_submodule_lem_152 le_sup_right le_rfl
      (matrix_linear_mem_of_submodule_lem_42 (by linarith) (h_mem_hyp_694 _ hY h_eq_hyp_6040 h_step_hyp_6388)))
    exact witt_subspace_mem_of_submodule_lem_22 (le_sup_left.trans le_sup_left) (matrix_linear_le_lem_914 (by linarith))
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
  refine matrix_linear_mem_of_submodule_prime_lem_2 (j := 2) (matrix_linear_le_lem_914 (by linarith) hℓ) h_mem_hyp_604 ?_
  rintro (_ | _)
  · have h_mem_hyp_4372 : g * ℓ ∈ (𝒳 ⊔ Arithmetic2.submoduleAbsDef_20 p K n k r ⊔ Submodule.span K {v}) * IsSubmoduleAbsLePred p _ K 1 (k +
      1) := by
      rw [show g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g by ring]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact matrix_linear_mem_of_submodule_lem_152 le_sup_left le_rfl (matrix_linear_mem_of_submodule_lem_18 hgh ht)
      · exact witt_subspace_mem_of_submodule_lem_22 le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (witt_subspace_mem_lem_190 hg hw))
      · exact matrix_linear_mem_of_submodule_lem_152 (le_sup_right.trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul h_step_hyp_50208 hg)
    refine matrix_linear_mem_of_submodule_lem_152 ?_ le_rfl (submodule_mem_lem_118
      (le_sup_right.trans le_sup_left) core_arithmetic_eq_lem_15176 ha hℓ h_mem_hyp_4372 (by linarith) (by linarith) (by linarith))
    exact sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le (h_le_hyp_8442.trans le_sup_right)
      (hN.trans (le_sup_right.trans le_sup_left))) (le_sup_left.trans le_sup_left))
  · exact submodule_mem_lem_230 _ _ (matrix_linear_le_lem_914 (by linarith) hℓ)

end ExplicitBounds.WittSubspaceNs940
