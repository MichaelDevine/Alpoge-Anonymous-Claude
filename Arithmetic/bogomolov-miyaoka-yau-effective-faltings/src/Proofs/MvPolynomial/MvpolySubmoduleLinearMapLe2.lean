module
public import Proofs.MvPolynomial.MvpolyPolyMatrix28

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_9444
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem aux_le_lem_5763 {c c' : ℝ} (h : c ≤ c') (Q : AuxStruct4 K dep) : aux_sym_7393 p c Q ≤ aux_sym_7393 p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_6734 {c : ℝ} {I : aux_sym_87 dep} (h : aux_sym_377 p 1 I ≤ c) (Q : AuxStruct4 K dep) : D p K I Q ∈ aux_sym_7393 p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_lem_3835 (ω : ι → ℝ) : aux_sym_377 p ω (0 : aux_sym_87 dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem finsupp_eq_lem_38 (v : aux_sym_384 dep) (k : ℕ) : aux_sym_377 p 1 (Finsupp.single v k) = k * aux_sym_3308 p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_8657 {c : ℝ} (h : 0 ≤ c) (Q : AuxStruct4 K dep) : Q ∈ aux_sym_7393 p c Q := by
  have h0 : D p K (0 : aux_sym_87 dep) Q ∈ aux_sym_7393 p c Q := aux_sym_6734 (by rw [aux_lem_3835]; exact h) Q
  rwa [aux_lem_13119] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem aux_le_lem_1892 (a : aux_sym_87 dep) : 0 ≤ aux_sym_377 p 1 a := aux_le_lem_931 (fun _ => zero_le_one) a

theorem aux_eq_lem_14112 {I J L : aux_sym_87 dep} (h : aux_sym_8248 p L = aux_sym_8248 p I + aux_sym_8248 p J) : aux_sym_377 p 1 L = aux_sym_377 p 1 I + aux_sym_377 p 1 J := by
  rw [sum_eq_lem_677, sum_eq_lem_677, sum_eq_lem_677, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem aux_mem_lem_445 (I J : aux_sym_87 dep) (Q : AuxStruct4 K dep) : D p K I (D p K J Q) ∈ aux_sym_7393 p (aux_sym_377 p 1 J + aux_sym_377 p 1 I) Q := by
  rw [← Module.End.mul_apply, coeff_sum_mem_lem_7, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (aux_sym_6734 (by rw [aux_eq_lem_14112 hL, add_comm]) Q)

theorem aux_mem_lem_2395 {c : ℝ} {Q R : AuxStruct4 K dep} (h : R ∈ aux_sym_7393 p c Q) (I : aux_sym_87 dep) :
    D p K I R ∈ aux_sym_7393 p (c + aux_sym_377 p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, aux_sym_5952, rfl⟩ := hx
    exact aux_le_lem_5763 (by linarith) Q (aux_mem_lem_445 I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, aux_lem_3213]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (aux_le_lem_5763 ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, aux_lem_25787]
    linarith [aux_le_lem_1892 (p := p) q.1]

theorem aux_mem_lem_442 (I : aux_sym_87 dep) (k : ℕ) (Q : AuxStruct4 K dep) : (D p K I ^ k) Q ∈ aux_sym_7393 p (k * aux_sym_377 p 1 I) Q := by
  induction k with
  | zero => simpa using aux_sym_8657 le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact aux_mem_lem_2395 ih I

theorem aux_mem_lem_887 (I : aux_sym_87 dep) (k : ℕ) {Q : AuxStruct4 K dep} {γ : ℝ} (h : Q ∈ submoduleDef_85 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ submoduleDef_85 p dep K 1 (γ - k * aux_sym_377 p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact aux_mem_lem_504 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem aux_le_lem_6028 {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ submoduleDef_85 p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← aux_iff_lem_956.1 h a ha]
  exact aux_le_lem_1892 a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_mem_lem_1791 (ω : ι → ℝ) (a : aux_sym_87 dep) (c : K) : monomial a c ∈ submoduleDef_85 p dep K ω (aux_sym_377 p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

section aux_sym_6678
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : AuxStruct4 K dep →ₗ[K] AuxStruct4 K dep :=
  weightedHomogeneousComponent (fun v : aux_sym_384 dep => (1 : ι → ℝ) v.1.1 * aux_sym_3308 p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_10902 {Q : AuxStruct4 K dep} {γ : ℝ} (h : Q ∈ submoduleDef_85 p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : aux_sym_384 dep => (1 : ι → ℝ) v.1.1 * aux_sym_3308 p v) Q γ :=
  fun a ha => aux_iff_lem_956.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem aux_lem_27408 {Q : AuxStruct4 K dep} {γ : ℝ} (h : Q ∈ submoduleDef_85 p dep K 1 γ) : comp p dep K γ Q = Q :=
  (aux_sym_10902 h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_zero_lem_622 {Q : AuxStruct4 K dep} {γ δ : ℝ} (h : Q ∈ submoduleDef_85 p dep K 1 γ) (hδ : δ ≠ γ) : comp p dep K δ Q = 0 :=
  (aux_sym_10902 h).weightedHomogeneousComponent_ne δ hδ

theorem submodule_lem_16 {c γ δ : ℝ} {Q R : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_85 p dep K 1 γ) (h : R ∈ aux_sym_7393 p c Q) (B : AuxStruct4 K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : aux_sym_87 dep, aux_sym_377 p 1 I ≤ c ∧ ∃ A ∈ submoduleDef_45 p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := aux_mem_lem_504 I hQ
      have hx := aux_mem_lem_745 hD (aux_mem_lem_1791 1 a b)
      by_cases hδ : δ = γ - aux_sym_377 p 1 I + aux_sym_377 p 1 a
      · rw [← hδ] at hx
        rw [aux_lem_27408 hx]
        refine Submodule.subset_span ⟨I, hI, _, aux_sym_6919.2 fun a' ha' => ?_, rfl⟩
        linarith [aux_iff_lem_956.1 (aux_mem_lem_1791 (p := p) 1 a b) a' ha', aux_le_lem_6028 h0 hD]
      · rw [aux_eq_zero_lem_622 hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end aux_sym_6678

end aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_9444
