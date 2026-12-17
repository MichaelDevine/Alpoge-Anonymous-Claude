import Proofs.WittVector.WittMvpolySubmodule26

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

theorem coeff_finsupp_eq_of_finset_lem_5 (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) (S : Finset (aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)))
    (hS : F.support ⊆ S) :
    aux_sym_10033 p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a)) (F.coeff a) := by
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
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1, notMem_support_iff.mp h.2, add_zero] at ha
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
    aux_sym_10033 p K n k hn τ N (monomial b c) = monomial (b + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ b)) c := by
  classical
  rw [coeff_finsupp_eq_of_finset_lem_5 p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem mem_of_finsupp_lem_2 (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) (S : Set (aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)))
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
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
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
    show N + N' - (aux_sym_6278 p n k τ a + aux_sym_6278 p n k τ b) = (N - aux_sym_6278 p n k τ a) + (N' - aux_sym_6278 p n k τ b) by omega,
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
    aux_sym_377 p ω (a + Finsupp.single (aux_decl_148 n hn) m) = aux_sym_377 p ω a + m * (ω aux_sym_6521 * aux_sym_3308 p (aux_decl_148 (ι := ι) (φ := φ) (s := s) n hn)) := by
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

theorem finsupp_eq_lem_62 (e : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) (he : e (aux_decl_148 n hn) = 0) (m : ℕ) (c : K) :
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
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_, fun E => ?_,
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
