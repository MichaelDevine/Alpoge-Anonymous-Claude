module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_le_lem_9650 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_mem_lem_2416 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ := by
  have h0 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
    simpa using aux_mem_lem_1507 (p := p) (ω := ω) (γ := 0) (Q := (0 : AuxStruct4 K dep)) (zero_mem _) 0
  exact aux_le_lem_9650 h h0

theorem mem_of_submodule_lem_58 {M M' N N' : Submodule K (AuxStruct4 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : AuxStruct4 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem aux_le_lem_786 {ω : ι → ℝ} (γ γ' : ℝ) :
    submoduleDef_45 p dep K ω γ * submoduleDef_45 p dep K ω γ' ≤ submoduleDef_45 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => aux_sym_3570 hQ hR

theorem mem_of_submodule_lem_61 {ω : ι → ℝ} {M : Submodule K (AuxStruct4 K dep)} {s t : ℝ} {x y : AuxStruct4 K dep}
    (hx : x ∈ M * submoduleDef_45 p dep K ω s) (hy : y ∈ submoduleDef_45 p dep K ω t) : x * y ∈ M * submoduleDef_45 p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_786 s t) this

theorem mem_of_submodule_lem_71 {ω : ι → ℝ} {M M' : Submodule K (AuxStruct4 K dep)} {s s' : ℝ} {x : AuxStruct4 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * submoduleDef_45 p dep K ω s) : x ∈ M' * submoduleDef_45 p dep K ω s' :=
  mem_of_submodule_lem_58 hM (aux_le_lem_9650 hs) hx

theorem mem_of_submodule_lem_53 {ω : ι → ℝ} {M : Submodule K (AuxStruct4 K dep)} {s : ℝ} (hs : 0 ≤ s) {x : AuxStruct4 K dep}
    (hx : x ∈ M) : x ∈ M * submoduleDef_45 p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (aux_mem_lem_2416 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

omit [Fact p.Prime] in
theorem submodule_mem_lem_30 {ω : ι → ℝ} (S S' : Submodule K (AuxStruct4 K dep)) {s : ℝ} {x : AuxStruct4 K dep}
    (hx : x ∈ submoduleDef_45 p dep K ω s) : x ∈ (Submodule.span K {(1 : AuxStruct4 K dep)} ⊔ S ⊔ S') * submoduleDef_45 p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : AuxStruct4 K dep)))) hx
  rwa [one_mul] at h

theorem submodule_mem_lem_14 {N M : Submodule K (AuxStruct4 K dep)} (hNM : N ≤ M) {v a g Y : AuxStruct4 K dep}
    {k q s b : ℝ} (aux_sym_6589 : v - (1 + a * g) ∈ N * submoduleDef_45 p dep K 1 k) (ha : a ∈ submoduleDef_45 p dep K 1 1)
    (hY : Y ∈ submoduleDef_45 p dep K 1 q) (h_step_5591 : g * Y ∈ M * submoduleDef_45 p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (h_step_36560 : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * submoduleDef_45 p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_of_submodule_lem_58 le_sup_left (aux_le_lem_9650 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_of_submodule_lem_71 le_sup_right hs (mem_of_submodule_lem_61 h_step_5591 ha)
  · exact mem_of_submodule_lem_71 (hNM.trans le_sup_right) h_step_36560 (mem_of_submodule_lem_61 aux_sym_6589 hY)
end

section aux_sym_7738
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
theorem aux_eq_lem_7640 : aux_sym_7738 v u 0 none = v := rfl
theorem aux_eq_lem_12415 : aux_sym_7738 v u 0 (some f) = 1 := rfl
theorem aux_eq_lem_15896 : aux_sym_7738 v u 1 none = 1 := rfl
theorem aux_eq_lem_2676 : aux_sym_7738 v u 1 (some f) = u f := rfl
theorem aux_eq_lem_11758 : aux_sym_7738 v u 2 none = v := rfl
theorem aux_eq_lem_14328 : aux_sym_7738 v u 2 (some f) = 1 := rfl
end aux_sym_7738

theorem mem_of_submodule_lem_63 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n} {j : ℕ}
    {x : AuxStruct4 K fun _ : ι => n} (h1 : x ∈ submoduleDef_45 p _ K 1 k) (h2 : x ∈ submoduleDef_45 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_8787 p K n k r ⊔ null p K n k r τ γ U j) * submoduleDef_45 p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem aux_le_lem_3350 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_9650 (Nat.cast_le.2 hk)))

theorem aux_lem_16787 : submodulePrimeDef_3 := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ aux_sym_6589 ha hg ht hw _ hℓ h_step_7469 h_step_15878 h_step_2697 hX hgh h_step_44440
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := aux_le_lem_3350 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have h_step_8391 : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ submoduleDef_45 p _ K 1 k, X - u f * B ∈ submoduleDef_45 p _ K 1 k →
      X - u f * B ∈ submoduleDef_45 p _ K τ (γ 0) → g * (X - u f * B) ∈ aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (aux_sym_7738 v u) 1 := by
    intro f X _ B _ hY h_step_34694 h_step_5591
    refine mem_of_submodule_lem_63 (j := 0) (aux_le_lem_9650 (by linarith) hY) h_step_34694 ?_
    rintro (_ | f')
    · rw [aux_eq_lem_7640]
      have := submodule_mem_lem_14 (b := k') le_rfl aux_sym_6589 ha hY h_step_5591 (by linarith) (by linarith) (by linarith)
      exact mem_of_submodule_lem_71 (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [aux_eq_lem_12415]
      exact submodule_mem_lem_30 _ _ (aux_le_lem_9650 (by linarith) hY)
  have h_step_30262 : 𝒳 ≤ null p K n k' r τ γ (aux_sym_7738 v u) 2 := by
    intro X h_step_24734
    refine mem_of_submodule_lem_63 (j := 1) (aux_le_lem_9650 (by linarith) (h_step_15878 h_step_24734)) (h_step_2697 h_step_24734) ?_
    rintro (_ | f)
    · rw [aux_eq_lem_15896]
      exact submodule_mem_lem_30 _ _ (aux_le_lem_9650 (by linarith) (h_step_15878 h_step_24734))
    · obtain ⟨B, hB, hY, h_step_34694, h_step_5591⟩ := hX f X h_step_24734
      rw [aux_eq_lem_2676]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact mem_of_submodule_lem_58 (le_sup_left.trans le_sup_left) (aux_le_lem_9650 (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact mem_of_submodule_lem_71 le_sup_right le_rfl
          (mem_of_submodule_lem_53 (by linarith) (h_step_8391 f X h_step_24734 B hB hY h_step_34694 h_step_5591))
  refine mem_of_submodule_lem_63 (j := 2) (aux_le_lem_9650 (by linarith) hℓ) h_step_7469 ?_
  rintro (_ | f)
  · rw [aux_eq_lem_11758]
    have h_step_55977 : g * ℓ ∈ (𝒳 ⊔ aux_sym_8787 p K n k r ⊔ Submodule.span K {v}) * submoduleDef_45 p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mem_of_submodule_lem_71 le_sup_left le_rfl (mem_of_submodule_lem_61 hgh ht)
      · exact mem_of_submodule_lem_58 le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (aux_sym_3570 hg hw))
      · exact mem_of_submodule_lem_71 ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul h_step_44440 hg)
    have := submodule_mem_lem_14 (b := k') (le_sup_right.trans le_sup_left) aux_sym_6589 ha hℓ h_step_55977
      (by linarith) (by linarith) (by linarith)
    refine mem_of_submodule_lem_71 ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact h_step_30262.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [aux_eq_lem_14328]
    exact submodule_mem_lem_30 _ _ (aux_le_lem_9650 (by linarith) hℓ)

end aux_sym_5167.aux_sym_10678.AuxNs2143
