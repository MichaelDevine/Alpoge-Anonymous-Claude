module
public import Proofs.MvPolynomial.MvpolyPolyMatrix58

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3267
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : aux_sym_384 dep}

theorem finsupp_lem_14 (x : aux_sym_384 dep) (Q R : AuxStruct4 K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [mvpoly_finsupp_lem_7 x (Q * R), mvpoly_finsupp_lem_7 x Q, mvpoly_finsupp_lem_7 x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem finsupp_mem_lem (hy : y.1.2 + 1 = dep y.1.1) (x u : aux_sym_384 dep) :
    D p K (Finsupp.single x 1) (X u) ∈ aux_sym_10349 K y := by
  refine supported_mono ?_ (finsupp_eq_zero_lem_9 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem finsupp_mem_lem_9 (hy : y.1.2 + 1 = dep y.1.1) (x : aux_sym_384 dep) {a : AuxStruct4 K dep} (ha : a ∈ aux_sym_10349 K y) :
    D p K (Finsupp.single x 1) a ∈ aux_sym_10349 K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact finsupp_mem_lem hy x u
  | algebraMap c =>
    rw [mvpoly_finsupp_lem_7]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [finsupp_lem_14]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem mvpoly_finsupp_eq_lem_3 (hy : y.1.2 + 1 = dep y.1.1) (Q : AuxStruct4 K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [mvpoly_finsupp_lem_7, Finset.sum_eq_single y, (finsupp_eq_zero_lem_9 y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(finsupp_eq_zero_lem_9 y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (AuxStruct4 K dep)) : Polynomial (aux_sym_10349 K y) →+ Polynomial (aux_sym_10349 K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem aux_eq_lem_202 (E : Module.End K (AuxStruct4 K dep)) (f : Polynomial (aux_sym_10349 K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem aux_eq_lem_11138 (E : Module.End K (AuxStruct4 K dep)) (i : ℕ) (Q : AuxStruct4 K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, aux_eq_lem_202, eq_of_mvpoly_lem_8, pow_succ', Module.End.mul_apply]

theorem finsupp_lem_10 (hy : y.1.2 + 1 = dep y.1.1) (x : aux_sym_384 dep) : AuxNs2322 (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [aux_eq_lem_202, aux_eq_lem_202, aux_eq_lem_202, map_mul, finsupp_lem_14, map_add, map_mul, map_mul, eq_of_poly_lem_185, eq_of_poly_lem_185]
  const a := ⟨⟨_, finsupp_mem_lem_9 hy x a.2⟩, by rw [aux_eq_lem_202, poly_eq_lem_116]; exact poly_eq_lem_93 ⟨_, finsupp_mem_lem_9 hy x a.2⟩⟩
  var := ⟨⟨_, finsupp_mem_lem hy x y⟩, by rw [aux_eq_lem_202, poly_eq_lem_62]; exact poly_eq_lem_93 ⟨_, finsupp_mem_lem hy x y⟩⟩

theorem aux_mem_lem_1771 {ω : ι → ℝ} {γ : ℝ} {Q : AuxStruct4 K dep} (h : Q ∈ submoduleDef_85 p dep K ω γ) (I : aux_sym_87 dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ submoduleDef_85 p dep K ω (γ - i * aux_sym_377 p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact aux_mem_lem_504 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_14356 (hy : y.1.2 + 1 = dep y.1.1) : aux_sym_3308 p y = 1 := by
  rw [aux_sym_3308, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem aux_eq_lem_2853 {ω : ι → ℝ} {I J : aux_sym_87 dep} {k : ℕ} (h : aux_sym_8248 p J = k • aux_sym_8248 p I) :
    aux_sym_377 p ω J = k * aux_sym_377 p ω I := by
  rw [sum_eq_lem_677, sum_eq_lem_677, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem ideal_le_lem_39 (I : aux_sym_87 dep) (i : ℕ) {c : ℝ} (h : i * aux_sym_377 p 1 I ≤ c) (Q : AuxStruct4 K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : aux_sym_87 dep, aux_sym_377 p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := submodule_lem_12 (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, aux_sym_5952, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (aux_eq_lem_2853 aux_sym_5952).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE h_step_42058 => exact add_mem hE h_step_42058
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem aux_lem_159 [CharP K p] {y : aux_sym_384 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : aux_sym_384 dep, aux_sym_3308 p x * p = 1 ∧ ∀ Q : AuxStruct4 K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [finsupp_lem_36 l j 1 hj]
    exact mvpoly_finsupp_eq_lem_3 hy Q

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3267
