module

public import Proofs.WittVector.WittMvpolyLinearMapEq

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4229
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev aux_sym_192 (ξ : aux_sym_9450.aux_sym_3628 p ι K) (I : aux_sym_9450.aux_sym_87 dep) : K := aux_sym_9450.ev K dep ξ (monomial I 1)

def aux_sym_2124 (ξ : aux_sym_9450.aux_sym_3628 p ι K) : (aux_sym_9450.aux_sym_87 dep →₀ V) →ₗ[K] V := Finsupp.lsum K fun I => aux_sym_192 ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem sum_eq_lem_248 (ξ : aux_sym_9450.aux_sym_3628 p ι K) (x : aux_sym_9450.aux_sym_87 dep →₀ V) : aux_sym_2124 ξ x = x.sum fun I v => aux_sym_192 ξ I • v := rfl

omit [Fact p.Prime] in
theorem finsupp_eq_lem_27 (ξ : aux_sym_9450.aux_sym_3628 p ι K) (I : aux_sym_9450.aux_sym_87 dep) (v : V) : aux_sym_2124 ξ (Finsupp.single I v) = aux_sym_192 ξ I • v := by
  rw [sum_eq_lem_248]
  exact Finsupp.sum_single_index (smul_zero _)

omit [Fact p.Prime] in
theorem finsupp_sum_eq_of_finset_lem_2 (ξ : aux_sym_9450.aux_sym_3628 p ι K) (s : Finset (aux_sym_9450.aux_sym_87 dep)) (f : aux_sym_9450.aux_sym_87 dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    aux_sym_2124 ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, aux_sym_192 ξ I • f I := by
  rw [sum_eq_lem_248, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem finsupp_eq_of_linear_map_lem (φ : V →ₗ[K] V') (ξ : aux_sym_9450.aux_sym_3628 p ι K) (x : aux_sym_9450.aux_sym_87 dep →₀ V) :
    φ (aux_sym_2124 ξ x) = aux_sym_2124 ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [sum_eq_lem_248, sum_eq_lem_248, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem mem_of_submodule_linear_map_lem_5 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : aux_sym_9450.aux_sym_87 dep →₀ V'} (h : ∀ I, φ (x I) ∈ N)
    (ξ : aux_sym_9450.aux_sym_3628 p ι K) : φ (aux_sym_2124 ξ x) ∈ N := by
  rw [sum_eq_lem_248, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)

theorem aux_eq_lem_3834 (x : aux_sym_9450.aux_sym_87 dep →₀ V) : aux_sym_2124 (0 : aux_sym_9450.aux_sym_3628 p ι K) x = x 0 := by
  classical
  rw [sum_eq_lem_248, Finsupp.sum_eq_single 0]
  · rw [aux_sym_192, aux_sym_9450.aux_lem_19101, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [aux_sym_192, aux_sym_9450.aux_lem_19101, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _

def aux_sym_10448 (Q : aux_sym_9450.AuxStruct4 K dep) (v : V) : aux_sym_9450.aux_sym_87 dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)

theorem coeff_eq_lem_30 (Q : aux_sym_9450.AuxStruct4 K dep) (v : V) (I : aux_sym_9450.aux_sym_87 dep) : aux_sym_10448 Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
theorem aux_eq_lem_16009 (ξ : aux_sym_9450.aux_sym_3628 p ι K) (Q : aux_sym_9450.AuxStruct4 K dep) (v : V) : aux_sym_2124 ξ (aux_sym_10448 Q v) = aux_sym_9450.ev K dep ξ Q • v := by
  rw [aux_sym_10448, finsupp_sum_eq_of_finset_lem_2]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]

def shift (p : ℕ) [Fact p.Prime] (a : aux_sym_9450.aux_sym_87 dep) (Q : aux_sym_9450.AuxStruct4 K dep) (v : V) : aux_sym_9450.aux_sym_87 dep →₀ aux_sym_9450.aux_sym_87 dep →₀ V :=
  Finsupp.onFinset (aux_sym_9450.aux_sym_1175 p dep K Q).support (fun J => aux_sym_10448 (monomial a 1 * aux_sym_9450.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [coeff_eq_lem_30, aux_sym_9450.aux_eq_lem_4613, h0])

theorem aux_lem_30880 (a J I : aux_sym_9450.aux_sym_87 dep) (Q : aux_sym_9450.AuxStruct4 K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * aux_sym_9450.D p K J Q).coeff I • v := rfl

theorem aux_eq_lem_7700 (ξ ε : aux_sym_9450.aux_sym_3628 p ι K) (a : aux_sym_9450.aux_sym_87 dep) (Q : aux_sym_9450.AuxStruct4 K dep) (v : V) :
    aux_sym_2124 ξ (aux_sym_2124 ε (shift p a Q v)) = (aux_sym_192 ξ a * aux_sym_9450.ev K dep (ξ + ε) Q) • v := by
  rw [shift, finsupp_sum_eq_of_finset_lem_2, map_sum, aux_sym_9450.aux_decl_174 ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, aux_eq_lem_16009, smul_smul, map_mul]
  congr 1
  ring

omit [Fact p.Prime] in
theorem aux_eq_lem_7971 [DecidableEq ι] (a b : aux_sym_9450.aux_sym_87 dep) : aux_sym_9450.aux_sym_8248 p (a + b) = aux_sym_9450.aux_sym_8248 p a + aux_sym_9450.aux_sym_8248 p b :=
  funext fun _ => map_add _ _ _

theorem aux_lem_7484 [DecidableEq ι] {a b J I : aux_sym_9450.aux_sym_87 dep} {v : V} (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    aux_sym_9450.aux_sym_8248 p a + aux_sym_9450.aux_sym_8248 p b = aux_sym_9450.aux_sym_8248 p I + aux_sym_9450.aux_sym_8248 p J := by
  have h1 : I ∈ (monomial a (1 : K) * aux_sym_9450.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := aux_sym_9450.aux_eq_lem_3130 hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), aux_eq_lem_7971, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem aux_eq_zero_lem_444 {Q : aux_sym_9450.AuxStruct4 K dep} (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p ι K, aux_sym_9450.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ : aux_sym_9450.aux_sym_3628 p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ : aux_sym_9450.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [aux_sym_9450.aux_lem_23598, aeval_X]
    simp only [ξ, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_20 (φ : V →ₗ[K] V') {x : aux_sym_9450.aux_sym_87 dep →₀ V} (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p ι K, φ (aux_sym_2124 ξ x) = 0)
    (I : aux_sym_9450.aux_sym_87 dep) : φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0 : (∑ L ∈ x.support, monomial L (ℓ (φ (x L))) : aux_sym_9450.AuxStruct4 K dep) = 0 := by
    refine aux_eq_zero_lem_444 (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, sum_eq_lem_248, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q : aux_sym_9450.AuxStruct4 K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]

omit [Fact p.Prime] in
theorem aux_lem_381 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : aux_sym_9450.aux_sym_87 dep →₀ V'}
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p ι K, φ (aux_sym_2124 ξ x) ∈ N) (I : aux_sym_9450.aux_sym_87 dep) : φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    aux_eq_zero_lem_20 (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I

omit [Fact p.Prime] in
theorem aux_eq_lem_11892 {x y : aux_sym_9450.aux_sym_87 dep →₀ V} (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p ι K, aux_sym_2124 ξ x = aux_sym_2124 ξ y) : x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact aux_eq_zero_lem_20 (p := p) (LinearMap.id (R := K)) (x := x - y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4229
