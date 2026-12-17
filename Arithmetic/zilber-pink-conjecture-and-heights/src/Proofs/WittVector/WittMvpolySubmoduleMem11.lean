import Proofs.WittVector.WittMvpolySubmodule26

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section aux_sym_7162
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem aux_sym_3449 {Q : AuxStruct4 K dep} {γ γ' : ℝ} (h : Q ∈ submoduleDef_45 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ submoduleDef_45 p dep K 1 γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ

private theorem aux_mem_lem_1404 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 0 := by
  simpa using aux_mem_lem_1507 (p := p) (ω := 1) (γ := 0) (Q := (0 : AuxStruct4 K dep)) (zero_mem _) 0

private theorem aux_eq_lem_3628 {S T C V : AuxStruct4 K dep} (hS : S ∈ submoduleDef_45 p dep K 1 1) (hT : T ∈ submoduleDef_45 p dep K 1 1)
    (hC : C ∈ submoduleDef_45 p dep K 1 1) (hV : V ∈ submoduleDef_45 p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : AuxStruct4 K dep, α ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ submoduleDef_45 p dep K 1 2 := aux_sym_3449 (aux_sym_3570 hS hT) (by norm_num)
  have h_step_35719 : C * V ∈ submoduleDef_45 p dep K 1 2 := aux_sym_3449 (aux_sym_3570 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ submoduleDef_45 p dep K 1 2 := Submodule.add_mem _ hST h_step_35719
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, aux_sym_3449 (aux_mem_lem_1507 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        aux_sym_3449 (aux_mem_lem_1507 hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G h_step_56091 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_step_44594, e₂⟩ := h_step_56091
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hS hα₁) ?_) (aux_sym_3449 (aux_sym_3570 h_step_35719 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hST hβ₁) ?_) (aux_sym_3449 (aux_sym_3570 hC h_step_44594) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem aux_eq_lem_1672 {B : AuxStruct4 K dep} (hB : B ∈ submoduleDef_45 p dep K 1 2) (N : ℕ) :
    ∃ γ : AuxStruct4 K dep, γ ∈ submoduleDef_45 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ submoduleDef_45 p dep K 1 2 :=
    Submodule.add_mem _ (aux_sym_3449 aux_mem_lem_1404 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (aux_sym_3449 hγ (by push_cast; linarith))
      (aux_sym_3449 (aux_mem_lem_1507 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem aux_eq_lem_8232 {S T C V B : AuxStruct4 K dep} (hS : S ∈ submoduleDef_45 p dep K 1 1) (hT : T ∈ submoduleDef_45 p dep K 1 1)
    (hC : C ∈ submoduleDef_45 p dep K 1 1) (hV : V ∈ submoduleDef_45 p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : AuxStruct4 K dep, α ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ submoduleDef_45 p dep K 1 2 :=
    Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hS hT) (by norm_num)) (aux_sym_3449 (aux_sym_3570 hC hV) (by norm_num))
  have hB' : B ∈ submoduleDef_45 p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (aux_sym_3449 aux_mem_lem_1404 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := aux_eq_lem_3628 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := aux_eq_lem_1672 hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (aux_sym_3449 hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem aux_mem_lem_1936 (v : aux_sym_384 dep) (k : ℕ) (hk : (k : ℝ) * aux_sym_3308 p v ≤ 1) :
    (X v ^ k : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 1 := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold aux_sym_377
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end aux_sym_7162

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem coeff_lem_89 (hn : 0 < n) (l : auxDef_1121 ι φ s) :
    (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : aux_sym_384 fun _ : auxDef_1121 ι φ s => n) := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  exact dif_pos hn

private theorem aux_mem_lem_1102 (hn : 0 < n) (l : auxDef_1121 ι φ s) :
    (X (⟨(l, 0), hn⟩ : aux_sym_384 fun _ : auxDef_1121 ι φ s => n) ^ p ^ (n - 1) : AuxStruct4 K fun _ : auxDef_1121 ι φ s => n) ∈
      submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine aux_mem_lem_1936 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem aux_lem_26186 : mvpolyPrimeCoeffDef_21 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  haveI : CharP (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (aux_sym_1256.aux_sym_7932 p)) p
  haveI : ExpChar (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : auxDef_1121 ι φ s → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : aux_sym_384 fun _ : auxDef_1121 ι φ s => n)
  have h_step_36098 : aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (aux_sym_1981 j f 0)) = x (aux_sym_1981 j f 0) ^ p ^ (n - 1) := by
    rw [aux_sym_2528, aeval_X, coeff_lem_89 p (aux_sym_1256.aux_sym_7932 p) hn]
    rfl
  have h_step_5991 : auxDef_12315 p (aux_sym_1256.aux_sym_7932 p) n hn = x aux_sym_6521 ^ p ^ (n - 1) := rfl
  have h_step_40165 : mvpolyDef_326 (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1 := rfl
  have hcoeff : (mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (aux_sym_1981 j f 2) * x aux_sym_6521 + x (aux_sym_1981 j f 3) * x (aux_sym_1981 j f 0) - 1 := by
    have e : (mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p))
          (X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1 : MvPolynomial (auxDef_1121 ι φ s) ℤ)) := by
      rw [mvpolyAevalDef_29, h_step_40165]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) l) = x l :=
      fun l => coeff_lem_89 p (aux_sym_1256.aux_sym_7932 p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (aux_sym_1981 j f 2) ^ p ^ (n - 1) * auxDef_12315 p (aux_sym_1256.aux_sym_7932 p) n hn +
        x (aux_sym_1981 j f 3) ^ p ^ (n - 1) * aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (aux_sym_1981 j f 0)) - 1 := by
    rw [hcoeff, h_step_36098, h_step_5991, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 1 :=
    fun l => aux_mem_lem_1102 p (aux_sym_1256.aux_sym_7932 p) hn l
  have hT : auxDef_12315 p (aux_sym_1256.aux_sym_7932 p) n hn ∈ submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 1 := hx aux_sym_6521
  have hV : aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (aux_sym_1981 j f 0)) ∈ submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 1 := by
    rw [h_step_36098]
    exact hx _
  exact aux_eq_lem_8232 (hx _) hT (hx _) hV hB a G

end aux_sym_5167.E.AuxNs5223
