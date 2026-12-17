import Proofs.WittVector.WittMvpolySubmodule107

section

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

private theorem aux_eq_lem_3628 {S T C V : AuxStruct4 K dep} (hS : S ∈ submoduleDef_45 p dep K 1 1)
    (hT : T ∈ submoduleDef_45 p dep K 1 1)
    (hC : C ∈ submoduleDef_45 p dep K 1 1) (hV : V ∈ submoduleDef_45 p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : AuxStruct4 K dep, α ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ submoduleDef_45 p dep K 1 2 := aux_sym_3449 (aux_sym_3570 hS hT) (by norm_num)
  have h_step_35719 : C * V ∈ submoduleDef_45 p dep K 1 2 := aux_sym_3449 (aux_sym_3570 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ submoduleDef_45 p dep K 1 2 := Submodule.add_mem _ hST h_step_35719
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, aux_sym_3449 (aux_mem_lem_1507 hx G) (by push_cast; linarith),
        zero_mem _, by simp⟩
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
      · refine Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hS hα₁) ?_)
            (aux_sym_3449 (aux_sym_3570 h_step_35719 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hST hβ₁) ?_)
            (aux_sym_3449 (aux_sym_3570 hC h_step_44594) ?_) <;>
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

private theorem aux_eq_lem_8232 {S T C V B : AuxStruct4 K dep} (hS : S ∈ submoduleDef_45 p dep K 1 1)
    (hT : T ∈ submoduleDef_45 p dep K 1 1)
    (hC : C ∈ submoduleDef_45 p dep K 1 1) (hV : V ∈ submoduleDef_45 p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : AuxStruct4 K dep, α ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ submoduleDef_45 p dep K 1 2 :=
    Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hS hT) (by norm_num))
        (aux_sym_3449 (aux_sym_3570 hC hV) (by norm_num))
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
    (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : aux_sym_384 fun _ : auxDef_1121 ι φ s => n) := by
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
  haveI : ExpChar (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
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
          (X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1 :
              MvPolynomial (auxDef_1121 ι φ s) ℤ)) := by
      rw [mvpolyAevalDef_29, h_step_40165]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff
        (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) l) = x l :=
      fun l => coeff_lem_89 p (aux_sym_1256.aux_sym_7932 p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (aux_sym_1981 j f 2) ^ p ^ (n - 1) * auxDef_12315 p (aux_sym_1256.aux_sym_7932 p) n hn +
        x (aux_sym_1981 j f 3) ^ p ^ (n - 1) * aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (aux_sym_1981 j f 0)) - 1 := by
    rw [hcoeff, h_step_36098, h_step_5991, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 1 :=
    fun l => aux_mem_lem_1102 p (aux_sym_1256.aux_sym_7932 p) hn l
  have hT : auxDef_12315 p (aux_sym_1256.aux_sym_7932 p) n hn ∈ submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n)
      (aux_sym_1256.aux_sym_7932 p) 1 1 := hx aux_sym_6521
  have hV : aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (aux_sym_1981 j f 0)) ∈ submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n)
      (aux_sym_1256.aux_sym_7932 p) 1 1 := by
    rw [h_step_36098]
    exact hx _
  exact aux_eq_lem_8232 (hx _) hT (hx _) hV hB a G

end aux_sym_5167.E.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem finsupp_eq_lem_119 (m : ℕ) :
    aux_sym_6278 (φ := φ) (s := s) p n k τ (Finsupp.single (aux_decl_148 n hn) m) = m := by
  unfold aux_sym_6278
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [aux_decl_148, aux_sym_6521, aux_sym_6459]

theorem aux_eq_lem_6543 (a b : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) :
    aux_sym_6278 p n k τ (a + b) = aux_sym_6278 p n k τ a + aux_sym_6278 p n k τ b := by
  unfold aux_sym_6278
  exact map_add _ a b

theorem coeff_finsupp_eq_of_finset_lem_5 (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n))
    (S : Finset (aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)))
    (hS : F.support ⊆ S) :
    aux_sym_10033 p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a))
        (F.coeff a) := by
  unfold aux_sym_10033
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem aux_eq_lem_10033 (F G : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :
    aux_sym_10033 p K n k hn τ N (F + G) = aux_sym_10033 p K n k hn τ N F + aux_sym_10033 p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [coeff_finsupp_eq_of_finset_lem_5 p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    coeff_finsupp_eq_of_finset_lem_5 p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    coeff_finsupp_eq_of_finset_lem_5 p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem aux_eq_lem_755 (c : K) (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :
    aux_sym_10033 p K n k hn τ N (c • F) = c • aux_sym_10033 p K n k hn τ N F := by
  rw [coeff_finsupp_eq_of_finset_lem_5 p K n k hn τ N (c • F) F.support support_smul, aux_sym_10033, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def aux_sym_10033.linearMapDef : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) →ₗ[K] AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) where
  toFun := aux_sym_10033 p K n k hn τ N
  map_add' := aux_eq_lem_10033 p K n k hn τ N
  map_smul' := aux_eq_lem_755 p K n k hn τ N

theorem sum_eq_of_finset_lem_99 {α : Type*} (S : Finset α) (f : α → AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :
    aux_sym_10033 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, aux_sym_10033 p K n k hn τ N (f i) :=
  map_sum (aux_sym_10033.linearMapDef p K n k hn τ N) f S

theorem finsupp_eq_lem_3 (b : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) (c : K) :
    aux_sym_10033 p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ b)) c := by
  classical
  rw [coeff_finsupp_eq_of_finset_lem_5 p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem mem_of_finsupp_lem_2 (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n))
    (S : Set (aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a) ∈ S) :
    aux_sym_10033 p K n k hn τ N F ∈ restrictSupport K S := by
  unfold aux_sym_10033
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem aux_le_lem_7496 {F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} (hF : F ∈ submoduleDef_113 p K n k τ N)
    {a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)} (ha : a ∈ F.support) : aux_sym_6278 p n k τ a ≤ N := by
  unfold submoduleDef_113 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem aux_eq_lem_12034 (N' : ℕ) {F G : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} (hF : F ∈ submoduleDef_113 p K n k τ N)
    (hG : G ∈ submoduleDef_113 p K n k τ N') :
    aux_sym_10033 p K n k hn τ (N + N') (F * G) = aux_sym_10033 p K n k hn τ N F * aux_sym_10033 p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, coeff_finsupp_eq_of_finset_lem_5 p K n k hn τ N F F.support subset_rfl,
    coeff_finsupp_eq_of_finset_lem_5 p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [sum_eq_of_finset_lem_99, finsupp_eq_lem_3]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := aux_le_lem_7496 p K n k τ N hF ha
  have h2 := aux_le_lem_7496 p K n k τ N' hG hb
  rw [monomial_mul, aux_eq_lem_6543,
    show N + N' - (aux_sym_6278 p n k τ a + aux_sym_6278 p n k τ b) =
        (N - aux_sym_6278 p n k τ a) + (N' - aux_sym_6278 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem aux_eq_lem_2343 : aux_sym_10033 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (aux_decl_148 n hn) ^ N := by
  rw [← C_1, C_apply, finsupp_eq_lem_3, X_pow_eq_monomial]
  congr 1
  simp [aux_sym_6278]

theorem aux_mem_lem_2761 {F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} (hF : F ∈ submoduleDef_113 p K n k τ N) :
    aux_sym_10033 p K n k hn τ N F ∈ submoduleDef_14 p K n k τ N := by
  unfold submoduleDef_14
  refine mem_of_finsupp_lem_2 p K n k hn τ N F _ fun a ha => ?_
  show aux_sym_6278 p n k τ (a + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a)) = N
  rw [aux_eq_lem_6543, finsupp_eq_lem_119]
  have := aux_le_lem_7496 p K n k τ N hF ha
  omega

theorem finsupp_lem_60 (ω : auxDef_1121 ι φ s → ℝ) (a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) (m : ℕ) :
    aux_sym_377 p ω (a + Finsupp.single (aux_decl_148 n hn) m) =
            aux_sym_377 p ω a + m * (ω aux_sym_6521 * aux_sym_3308 p (aux_decl_148 (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold aux_sym_377
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem aux_eq_lem_10703 : aux_sym_3308 p (aux_decl_148 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [aux_sym_3308, aux_decl_148, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem aux_mem_lem_1289 {F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} (d : ℝ) (hF : F ∈ submoduleDef_45 p _ K 1 d) :
    aux_sym_10033 p K n k hn τ N F ∈ submoduleDef_45 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold submoduleDef_45 at hF ⊢
  refine mem_of_finsupp_lem_2 p K n k hn τ N F _ fun a ha => ?_
  have h1 : aux_sym_377 p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show aux_sym_377 p 1 (a + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [finsupp_lem_60, aux_eq_lem_10703 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - aux_sym_6278 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - aux_sym_6278 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem aux_mem_lem_2057 {F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} (d : ℝ)
    (hF : F ∈ submoduleDef_45 p _ K (aux_sym_1220 (ι := ι) (φ := φ) (s := s)) d) :
    aux_sym_10033 p K n k hn τ N F ∈ submoduleDef_45 p _ K (aux_sym_1220 (ι := ι) (φ := φ) (s := s)) d := by
  unfold submoduleDef_45 at hF ⊢
  refine mem_of_finsupp_lem_2 p K n k hn τ N F _ fun a ha => ?_
  have h1 : aux_sym_377 p aux_sym_1220 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show aux_sym_377 p aux_sym_1220 (a + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a)) ≤ d
  have h0 : aux_sym_1220 (ι := ι) (φ := φ) (s := s) aux_sym_6521 = 0 := rfl
  rw [finsupp_lem_60, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem aux_eq_lem_4491 (a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) :
    aux_sym_377 p (aux_sym_2376 n k τ) a = (aux_sym_6278 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [aux_sym_377, aux_sym_6278, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : aux_sym_2376 n k τ l = (aux_sym_6459 n k τ l : ℝ) := by rcases l with l | u | q <;> simp [aux_sym_2376, aux_sym_6459]
  simp only [aux_sym_3308, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem aux_iff_lem_196 (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) (E : ℕ) :
    F ∈ submoduleDef_45 p _ K (aux_sym_2376 n k τ) E ↔ F ∈ submoduleDef_113 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have h_step_10179 : {a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n) | aux_sym_377 p (aux_sym_2376 n k τ) a ≤ (E : ℝ)} =
      {a | aux_sym_6278 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, aux_eq_lem_4491 p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold submoduleDef_45 submoduleDef_113
  rw [h_step_10179]

theorem finsupp_eq_lem_62 (e : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) (he : e (aux_decl_148 n hn) = 0) (m : ℕ)
    (c : K) :
    aux_sym_8476 K n hn (monomial (e + Finsupp.single (aux_decl_148 n hn) m) c) = monomial e c := by
  have h1 : aux_sym_8476 K n hn (X (aux_decl_148 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [aux_sym_8476]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold aux_sym_8476
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v aux_sym_6589 => ?_
  have hv' : v ≠ aux_decl_148 n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp aux_sym_6589) he
  simp [hv']

theorem aux_eq_lem_15674 {G : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} (hG : G ∈ submoduleDef_14 p K n k τ N) :
    aux_sym_10033 p K n k hn τ N (aux_sym_8476 K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, aux_sym_6278 p n k τ b = N := fun b hb => by
    unfold submoduleDef_14 at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, sum_eq_of_finset_lem_99]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := aux_eq_lem_6543 p n k τ (b.erase (aux_decl_148 n hn)) (Finsupp.single (aux_decl_148 n hn) (b (aux_decl_148 n hn)))
  rw [Finsupp.erase_add_single, finsupp_eq_lem_119, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (aux_decl_148 n hn) + Finsupp.single (aux_decl_148 n hn) (b (aux_decl_148 n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [finsupp_eq_lem_62 K n hn _ Finsupp.erase_same, finsupp_eq_lem_3,
    show N - aux_sym_6278 p n k τ (b.erase (aux_decl_148 n hn)) = b (aux_decl_148 n hn) by omega]

end

theorem aux_lem_31158 : AuxNs5244 := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact aux_eq_lem_12034 p K n k hn τ N N' hF hG
  · exact aux_eq_lem_2343 p K n k hn τ N'
  · exact aux_eq_lem_10033 p K n k hn τ N F G
  · exact aux_eq_lem_755 p K n k hn τ N c F
  · exact aux_mem_lem_2761 p K n k hn τ N hF
  · exact aux_mem_lem_1289 p K n k hn τ N d hF
  · exact aux_mem_lem_2057 p K n k hn τ N d hF
  · exact aux_iff_lem_196 p K n k hn τ F E
  · exact aux_eq_lem_15674 p K n k hn τ N hG

end aux_sym_5167.E.AuxNs5223

end

end
