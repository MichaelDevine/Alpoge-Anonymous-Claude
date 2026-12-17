module
public import Proofs.MvPolynomial.MvpolyPolyMatrix222

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3267
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : aux_sym_384 dep}

theorem finsupp_lem_14 (x : aux_sym_384 dep) (Q R : AuxStruct4 K dep) :
    D p K (Finsupp.single x 1) (Q * R) =
      Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  simp only [mvpoly_finsupp_lem_7 x (Q * R), mvpoly_finsupp_lem_7 x Q, mvpoly_finsupp_lem_7 x R, pderiv_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun u => by ring

omit [Fintype ι] in
theorem finsupp_mem_lem (hy : y.1.2 + 1 = dep y.1.1) (x u : aux_sym_384 dep) :
    D p K (Finsupp.single x 1) (X u) ∈ aux_sym_10349 K y := by
  refine supported_mono ?_ (finsupp_eq_zero_lem_9 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have hu := u.2
  rw [← h1] at hu
  omega

theorem finsupp_mem_lem_9 (hy : y.1.2 + 1 = dep y.1.1) (x : aux_sym_384 dep) {a : AuxStruct4 K dep}
    (ha : a ∈ aux_sym_10349 K y) : D p K (Finsupp.single x 1) a ∈ aux_sym_10349 K y := by
  have h1 := finsupp_lem_14 (p := p) x (1 : AuxStruct4 K dep) 1
  rw [mul_one, one_mul] at h1
  have h0 : D p K (Finsupp.single x 1) 1 = 0 := by linear_combination -h1
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact finsupp_mem_lem hy x u
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, h0, smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [finsupp_lem_14]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem mvpoly_finsupp_eq_lem_3 (hy : y.1.2 + 1 = dep y.1.1) (Q : AuxStruct4 K dep) :
    D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [mvpoly_finsupp_lem_7, Fintype.sum_eq_single y, (finsupp_eq_zero_lem_9 y y).1 rfl, one_mul]
  intro u hu
  refine mul_eq_zero_of_left ((finsupp_eq_zero_lem_9 y u).2.1 (or_iff_not_imp_left.2 fun h => ?_)) _
  have hl := not_not.1 h
  have hu' := u.2
  rw [hl] at hu'
  exact lt_of_le_of_ne (by omega) fun e => hu (Subtype.ext (Prod.ext hl e))

variable (K y) in
def conj (E : Module.End K (AuxStruct4 K dep)) : Polynomial (aux_sym_10349 K y) →+ Polynomial (aux_sym_10349 K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem aux_eq_lem_202 (E : Module.End K (AuxStruct4 K dep)) (f : Polynomial (aux_sym_10349 K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem aux_eq_lem_11138 (E : Module.End K (AuxStruct4 K dep)) (i : ℕ) (Q : AuxStruct4 K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  have h : Function.Semiconj (θ K y) E (conj K y E) := fun Q => by rw [aux_eq_lem_202, eq_of_mvpoly_lem_8]
  rw [← (h.iterate_right i).eq, Module.End.pow_apply]

theorem finsupp_lem_10 (hy : y.1.2 + 1 = dep y.1.1) (x : aux_sym_384 dep) :
    AuxNs2322 (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by simp only [aux_eq_lem_202, map_mul, finsupp_lem_14, map_add, eq_of_poly_lem_185]
  const a := ⟨⟨_, finsupp_mem_lem_9 hy x a.2⟩, by rw [aux_eq_lem_202, poly_eq_lem_116]; exact poly_eq_lem_93 ⟨_, _⟩⟩
  var := ⟨⟨_, finsupp_mem_lem hy x y⟩, by rw [aux_eq_lem_202, poly_eq_lem_62]; exact poly_eq_lem_93 ⟨_, _⟩⟩

theorem aux_mem_lem_1771 {ω : ι → ℝ} {γ : ℝ} {Q : AuxStruct4 K dep} (h : Q ∈ submoduleDef_85 p dep K ω γ) (I : aux_sym_87 dep)
    (i : ℕ) : (D p K I ^ i) Q ∈ submoduleDef_85 p dep K ω (γ - i * aux_sym_377 p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have e : γ - ↑(i + 1) * aux_sym_377 p ω I = γ - i * aux_sym_377 p ω I - aux_sym_377 p ω I := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, e]
    exact aux_mem_lem_504 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_14356 (hy : y.1.2 + 1 = dep y.1.1) : aux_sym_3308 p y = 1 := by
  rw [aux_sym_3308, hy]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem aux_eq_lem_2853 {ω : ι → ℝ} {I J : aux_sym_87 dep} {k : ℕ} (h : aux_sym_8248 p J = k • aux_sym_8248 p I) :
    aux_sym_377 p ω J = k * aux_sym_377 p ω I := by
  rw [sum_eq_lem_677, sum_eq_lem_677, h, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun l => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem ideal_le_lem_39 (I : aux_sym_87 dep) (i : ℕ) {c : ℝ} (h : i * aux_sym_377 p 1 I ≤ c) (Q : AuxStruct4 K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : aux_sym_87 dep, aux_sym_377 p 1 J ≤ c ∧ x = D p K J Q} := by
  have hS : {E | ∃ J : aux_sym_87 dep, aux_sym_8248 p J = i • aux_sym_8248 p I ∧ E = D p K J} ⊆
      ((Ideal.span {x | ∃ J : aux_sym_87 dep, aux_sym_377 p 1 J ≤ c ∧ x = D p K J Q}).restrictScalars K).comap
        (LinearMap.applyₗ Q) := by
    rintro _ ⟨J, aux_sym_5952, rfl⟩
    show D p K J Q ∈ Ideal.span _
    exact Ideal.subset_span ⟨J, (aux_eq_lem_2853 aux_sym_5952).trans_le h, rfl⟩
  exact Submodule.span_le.2 hS (submodule_lem_12 (p := p) (K := K) I i)

theorem aux_lem_159 [CharP K p] {y : aux_sym_384 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : aux_sym_384 dep, aux_sym_3308 p x * p = 1 ∧
      ∀ Q : AuxStruct4 K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, _ | j⟩, hj⟩ := y
  · exact (hy0 rfl).elim
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · rw [← aux_eq_lem_14356 (p := p) hy]
    simp only [aux_sym_3308, div_mul_eq_mul_div, ← pow_succ]
  · rw [finsupp_lem_36 l j 1 hj]
    exact mvpoly_finsupp_eq_lem_3 hy Q

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3267
