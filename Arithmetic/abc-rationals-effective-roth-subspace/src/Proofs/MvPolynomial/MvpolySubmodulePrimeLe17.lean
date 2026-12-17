import Proofs.MvPolynomial.MvpolySubmodulePrime14

noncomputable section

namespace aux_sym_4781.aux_sym_8528

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_le_lem_3956 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_mem_lem_1488 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ := by
  refine aux_le_lem_3956 h ?_
  simpa using aux_mem_lem_1507 (p := p) (ω := ω) (γ := 0) (Q := (0 : AuxStruct4 K dep)) (zero_mem _) 0

private theorem mem_of_submodule_lem_58 {M M' N N' : Submodule K (AuxStruct4 K dep)} (hM : M ≤ M') (hN : N ≤ N')
    {x : AuxStruct4 K dep} (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

private theorem aux_le_lem_1840 {ω : ι → ℝ} (γ γ' : ℝ) :
    submoduleDef_45 p dep K ω γ * submoduleDef_45 p dep K ω γ' ≤ submoduleDef_45 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => aux_sym_3570 hQ hR

theorem mem_of_submodule_lem_10 {ω : ι → ℝ} {M : Submodule K (AuxStruct4 K dep)} {s t : ℝ} {x y : AuxStruct4 K dep}
    (hx : x ∈ M * submoduleDef_45 p dep K ω s) (hy : y ∈ submoduleDef_45 p dep K ω t) :
    x * y ∈ M * submoduleDef_45 p dep K ω (s + t) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (aux_le_lem_1840 s t) h

theorem mem_of_submodule_lem_81 {ω : ι → ℝ} {M M' : Submodule K (AuxStruct4 K dep)} {s s' : ℝ} {x : AuxStruct4 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * submoduleDef_45 p dep K ω s) : x ∈ M' * submoduleDef_45 p dep K ω s' :=
  mul_le_mul' hM (aux_le_lem_3956 hs) hx

theorem mem_of_submodule_lem_17 {ω : ι → ℝ} {M : Submodule K (AuxStruct4 K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : AuxStruct4 K dep} (hx : x ∈ M) : x ∈ M * submoduleDef_45 p dep K ω s := by
  simpa using Submodule.mul_mem_mul hx (aux_mem_lem_1488 (p := p) (ω := ω) hs)

omit [Fact p.Prime] in
theorem submodule_mem_lem_30 {ω : ι → ℝ} (S S' : Submodule K (AuxStruct4 K dep)) {s : ℝ} {x : AuxStruct4 K dep}
    (hx : x ∈ submoduleDef_45 p dep K ω s) :
    x ∈ (Submodule.span K {(1 : AuxStruct4 K dep)} ⊔ S ⊔ S') * submoduleDef_45 p dep K ω s := by
  have h1 : (1 : AuxStruct4 K dep) ∈ Submodule.span K {(1 : AuxStruct4 K dep)} ⊔ S ⊔ S' :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  simpa using Submodule.mul_mem_mul h1 hx

private theorem submodule_mem_lem_14 {N M : Submodule K (AuxStruct4 K dep)} (hNM : N ≤ M)
    {v a g Y : AuxStruct4 K dep} {k q s b : ℝ} (aux_sym_6589 : v - (1 + a * g) ∈ N * submoduleDef_45 p dep K 1 k)
    (ha : a ∈ submoduleDef_45 p dep K 1 1) (hY : Y ∈ submoduleDef_45 p dep K 1 q) (h_step_5591 : g * Y ∈ M * submoduleDef_45 p dep K 1 s)
    (hq : q ≤ b) (hs : s + 1 ≤ b) (h_step_36560 : k + q ≤ b) :
    Y ∈ (Submodule.span K {v} ⊔ M) * submoduleDef_45 p dep K 1 b := by
  rw [show Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y by ring]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_of_submodule_lem_58 le_sup_left (aux_le_lem_3956 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_of_submodule_lem_81 le_sup_right hs (mem_of_submodule_lem_10 h_step_5591 ha)
  · exact mem_of_submodule_lem_81 (hNM.trans le_sup_right) h_step_36560 (mem_of_submodule_lem_10 aux_sym_6589 hY)

end

theorem mem_of_submodule_prime_lem_3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n}
    {j : ℕ} {x : AuxStruct4 K fun _ : ι => n} (h1 : x ∈ submoduleDef_45 p _ K 1 k) (h2 : x ∈ submoduleDef_45 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_5167.aux_sym_8787 p K n k r ⊔ aux_sym_5167.null p K n k r τ γ U
        j) *
      submoduleDef_45 p _ K 1 k) :
    x ∈ aux_sym_5167.null p K n k r τ γ U (j + 1) := by
  rw [aux_sym_5167.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem le_of_prime_lem_54 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k') (r : aux_sym_3628 p κ (AuxStruct4 K
        fun _ : ι => n)) : aux_sym_5167.aux_sym_8787 p K n k r ≤ aux_sym_5167.aux_sym_8787 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_3956 (Nat.cast_le.2 hk)))

theorem aux_lem_16787 : submodulePrimeDef_3 := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ aux_sym_6589 ha hg ht hw _ hℓ h_step_7469 h_step_15878 h_step_2697 hX hgh h_step_44440
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := le_of_prime_lem_54 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have h_step_8391 : ∀ Y, Y ∈ submoduleDef_45 p _ K 1 k → Y ∈ submoduleDef_45 p _ K τ (γ 0) →
      g * Y ∈ aux_sym_5167.aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 k → Y ∈ aux_sym_5167.null p K n k' r τ γ (optionDef_99 v
          u) 1 := by
    intro Y hY h_step_34694 h_step_5591
    refine mem_of_submodule_prime_lem_3 (j := 0) (aux_le_lem_3956 (by linarith) hY) h_step_34694 ?_
    rintro (_ | _)
    · refine mem_of_submodule_lem_81 (sup_le (le_sup_left.trans le_sup_left)
        (hN.trans (le_sup_right.trans le_sup_left))) le_rfl ?_
      exact submodule_mem_lem_14 le_rfl aux_sym_6589 ha hY h_step_5591 (by linarith) (by linarith)
        (by linarith)
    · exact submodule_mem_lem_30 _ _ (aux_le_lem_3956 (by linarith) hY)
  have h_step_30262 : 𝒳 ≤ aux_sym_5167.null p K n k' r τ γ (optionDef_99 v u) 2 := by
    intro X h_step_24734
    refine mem_of_submodule_prime_lem_3 (j := 1) (aux_le_lem_3956 (by linarith) (h_step_15878 h_step_24734)) (h_step_2697 h_step_24734) ?_
    rintro (_ | f)
    · exact submodule_mem_lem_30 _ _ (aux_le_lem_3956 (by linarith) (h_step_15878 h_step_24734))
    obtain ⟨B, hB, hY, h_step_34694, h_step_5591⟩ := hX f X h_step_24734
    rw [show X = u f * B + (X - u f * B) by ring]
    refine add_mem ?_ (mem_of_submodule_lem_81 le_sup_right le_rfl
      (mem_of_submodule_lem_17 (by linarith) (h_step_8391 _ hY h_step_34694 h_step_5591)))
    exact mem_of_submodule_lem_58 (le_sup_left.trans le_sup_left) (aux_le_lem_3956 (by linarith))
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
  refine mem_of_submodule_prime_lem_3 (j := 2) (aux_le_lem_3956 (by linarith) hℓ) h_step_7469 ?_
  rintro (_ | _)
  · have h_step_55977 : g * ℓ ∈ (𝒳 ⊔ aux_sym_5167.aux_sym_8787 p K n k r ⊔ Submodule.span K {v}) * submoduleDef_45 p _ K 1 (k +
      1) := by
      rw [show g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g by ring]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mem_of_submodule_lem_81 le_sup_left le_rfl (mem_of_submodule_lem_10 hgh ht)
      · exact mem_of_submodule_lem_58 le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (aux_sym_3570 hg hw))
      · exact mem_of_submodule_lem_81 (le_sup_right.trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul h_step_44440 hg)
    refine mem_of_submodule_lem_81 ?_ le_rfl (submodule_mem_lem_14
      (le_sup_right.trans le_sup_left) aux_sym_6589 ha hℓ h_step_55977 (by linarith) (by linarith) (by linarith))
    exact sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le (h_step_30262.trans le_sup_right)
      (hN.trans (le_sup_right.trans le_sup_left))) (le_sup_left.trans le_sup_left))
  · exact submodule_mem_lem_30 _ _ (aux_le_lem_3956 (by linarith) hℓ)

end aux_sym_4781.aux_sym_8528
