import Proofs.WittVector.WittMvpolySubmodule93

open scoped BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_81 (m : ℕ) :
    auxDef_3497 (φ := φ) (s := s) p n k τ (Finsupp.single (auxDef_10509 n hn) m) = m := by
  rw [auxDef_3497, Finsupp.weight_single]
  simp [auxDef_10509, auxDef_3010, aux_sym_10334]

omit [Fact p.Prime] in
private theorem aux_eq_lem_10544 (a b : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)) :
    auxDef_3497 p n k τ (a + b) = auxDef_3497 p n k τ a + auxDef_3497 p n k τ b :=
  map_add _ a b

omit [Fact p.Prime] in
private theorem coeff_finsupp_eq_of_finset_lem_2 (N : ℕ) (F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n))
    {S : Finset (aux_sym_87 (fun _ : auxDef_6520 ι φ s => n))} (hS : F.support ⊆ S) :
    coeffFinsuppSumDef p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (auxDef_10509 n hn) (N - auxDef_3497 p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

omit [Fact p.Prime] in
theorem aux_lem_17306 (N : ℕ) (F G : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :
    coeffFinsuppSumDef p K n k hn τ N (F + G) =
      coeffFinsuppSumDef p K n k hn τ N F + coeffFinsuppSumDef p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [coeff_finsupp_eq_of_finset_lem_2 N _ hS,
    coeff_finsupp_eq_of_finset_lem_2 N F Finset.subset_union_left,
    coeff_finsupp_eq_of_finset_lem_2 N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

omit [Fact p.Prime] in
theorem aux_eq_lem_14415 (N : ℕ) (c : K) (F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :
    coeffFinsuppSumDef p K n k hn τ N (c • F) = c • coeffFinsuppSumDef p K n k hn τ N F := by
  rw [coeff_finsupp_eq_of_finset_lem_2 N _ support_smul, coeffFinsuppSumDef, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

private def linearMapDef_67 (N : ℕ) :
    AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n) →ₗ[K] AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n) where
  toFun := coeffFinsuppSumDef p K n k hn τ N
  map_add' := aux_lem_17306 N
  map_smul' := aux_eq_lem_14415 N

omit [Fact p.Prime] in
private theorem sum_eq_of_finset_lem_49 {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :
    coeffFinsuppSumDef p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, coeffFinsuppSumDef p K n k hn τ N (f i) :=
  map_sum (linearMapDef_67 (p := p) (k := k) (hn := hn) (τ := τ) N) f S

omit [Fact p.Prime] in
private theorem finsupp_lem_54 (N : ℕ) (b : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)) (c : K) :
    coeffFinsuppSumDef p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (auxDef_10509 n hn) (N - auxDef_3497 p n k τ b)) c := by
  classical
  rw [coeff_finsupp_eq_of_finset_lem_2 N _ support_monomial_subset, Finset.sum_singleton]
  simp

omit [Fact p.Prime] in
private theorem mem_of_finsupp_lem (N : ℕ) (F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n))
    {S : Set (aux_sym_87 (fun _ : auxDef_6520 ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (auxDef_10509 n hn) (N - auxDef_3497 p n k τ a) ∈ S) :
    coeffFinsuppSumDef p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

omit [Fact p.Prime] in
private theorem aux_le_lem_9623 {N : ℕ}
    {F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)} (hF : F ∈ auxDef_8765 p K n k τ N)
    {a : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)} (ha : a ∈ F.support) :
    auxDef_3497 p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
theorem aux_lem_890 {N N' : ℕ} {F G : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)}
    (hF : F ∈ auxDef_8765 p K n k τ N) (hG : G ∈ auxDef_8765 p K n k τ N') :
    coeffFinsuppSumDef p K n k hn τ (N + N') (F * G) =
      coeffFinsuppSumDef p K n k hn τ N F * coeffFinsuppSumDef p K n k hn τ N' G := by
  have hFG : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, coeff_finsupp_eq_of_finset_lem_2 N F subset_rfl,
    coeff_finsupp_eq_of_finset_lem_2 N' G subset_rfl, Finset.sum_mul_sum, sum_eq_of_finset_lem_49]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sum_eq_of_finset_lem_49]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [finsupp_lem_54]
  have := aux_le_lem_9623 hF ha
  have := aux_le_lem_9623 hG hb
  rw [monomial_mul_monomial, aux_eq_lem_10544,
    show N + N' - (auxDef_3497 p n k τ a + auxDef_3497 p n k τ b) =
      (N - auxDef_3497 p n k τ a) + (N' - auxDef_3497 p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

omit [Fact p.Prime] in
theorem aux_eq_lem_13152 (N : ℕ) :
    coeffFinsuppSumDef (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (auxDef_10509 n hn) ^ N := by
  rw [← C_1, C_apply, finsupp_lem_54, X_pow_eq_monomial]
  simp [auxDef_3497]

omit [Fact p.Prime] in
theorem aux_mem_lem_2697 {N : ℕ} {F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)}
    (hF : F ∈ auxDef_8765 p K n k τ N) :
    coeffFinsuppSumDef p K n k hn τ N F ∈ submoduleDef_22 p K n k τ N := by
  refine mem_of_finsupp_lem N F fun a ha => ?_
  have := aux_le_lem_9623 hF ha
  simp only [Set.mem_ofPred_eq, aux_eq_lem_10544, finsupp_eq_lem_81]
  omega

private theorem finsupp_lem_11 (ω : auxDef_6520 ι φ s → ℝ)
    (a : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)) (m : ℕ) :
    aux_sym_377 p ω (a + Finsupp.single (auxDef_10509 n hn) m) =
      aux_sym_377 p ω a + m * (ω auxDef_3010 / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have h_step_37899 : aux_sym_3308 p (auxDef_10509 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [aux_sym_3308, auxDef_10509, zero_add, pow_one, hpn]
    field_simp
  rw [aux_sym_377, aux_sym_377, map_add, Finsupp.weight_single, nsmul_eq_mul, h_step_37899, mul_one_div]
  rfl

theorem aux_mem_lem_1869 {N : ℕ} {F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)} {d : ℝ}
    (hF : F ∈ submoduleDef_45 p _ K 1 d) :
    coeffFinsuppSumDef p K n k hn τ N F ∈ submoduleDef_45 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine mem_of_finsupp_lem N F fun a ha => ?_
  have h1 : aux_sym_377 p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - auxDef_3497 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, finsupp_lem_11, Pi.one_apply, mul_one_div]
  gcongr

theorem aux_mem_lem_1150 {N : ℕ} {F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ submoduleDef_45 p _ K (aux_sym_4783 (ι := ι) (φ := φ) (s := s)) d) :
    coeffFinsuppSumDef p K n k hn τ N F ∈ submoduleDef_45 p _ K aux_sym_4783 d := by
  refine mem_of_finsupp_lem N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, finsupp_lem_11]
  simpa [aux_sym_4783, auxDef_3010] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
private theorem aux_eq_lem_11779 (l : auxDef_6520 ι φ s) :
    aux_sym_7156 n k τ l = aux_sym_10334 n k τ l := by
  rcases l with l | _ | _ <;> simp [aux_sym_7156, aux_sym_10334]

private theorem aux_eq_lem_4345 (a : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)) :
    aux_sym_377 p (aux_sym_7156 n k τ) a = (auxDef_3497 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, auxDef_3497, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [aux_sym_3308, aux_eq_lem_11779, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

theorem aux_iff_lem_1394 (E : ℕ) (F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :
    F ∈ submoduleDef_45 p _ K (aux_sym_7156 n k τ) E ↔ F ∈ auxDef_8765 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have h_step_10179 : {a : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n) | aux_sym_377 p (aux_sym_7156 n k τ) a ≤ E} =
      {a | auxDef_3497 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, aux_eq_lem_4345, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [submoduleDef_45, auxDef_8765, h_step_10179]

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_68 (e : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n))
    (he : e (auxDef_10509 n hn) = 0) (m : ℕ) (c : K) :
    aux_sym_3584 K n hn (monomial (e + Finsupp.single (auxDef_10509 n hn) m) c) = monomial e c := by
  have h1 : aux_sym_3584 K n hn (X (auxDef_10509 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [aux_sym_3584]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, aux_sym_3584, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v aux_sym_6589 => ?_
  have : v ≠ auxDef_10509 n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp aux_sym_6589 he
  simp [this]

omit [Fact p.Prime] in
theorem aux_eq_lem_16196 {N : ℕ} {G : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)}
    (hG : G ∈ submoduleDef_22 p K n k τ N) :
    coeffFinsuppSumDef p K n k hn τ N (aux_sym_3584 K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, sum_eq_of_finset_lem_49]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : auxDef_3497 p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (auxDef_10509 n hn) b
  rw [← hsplit, aux_eq_lem_10544, finsupp_eq_lem_81] at hw
  conv_lhs => rw [← hsplit]
  rw [finsupp_eq_lem_68 _ Finsupp.erase_same, finsupp_lem_54,
    show N - auxDef_3497 p n k τ (b.erase (auxDef_10509 n hn)) = b (auxDef_10509 n hn) by omega,
    hsplit]

end

end aux_sym_4781.AuxNs1107
