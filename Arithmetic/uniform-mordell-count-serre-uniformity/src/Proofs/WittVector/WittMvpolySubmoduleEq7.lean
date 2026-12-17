module
public import Proofs.MvPolynomial.MvpolySubmoduleRingHom4
public import Proofs.MvPolynomial.MvpolyPolySubmodule18

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem aux_eq_lem_10514 [Infinite K] {P Q : AuxStruct4 K dep} (h : ∀ y : aux_sym_3628 p ι K, ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : aux_sym_3628 p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : aux_sym_87 dep →₀ E}

def aux_sym_5331 (t : aux_sym_87 dep →₀ E) (φ : Module.Dual K E) : AuxStruct4 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeff_lem_57 (φ : Module.Dual K E) (I : aux_sym_87 dep) : (aux_sym_5331 t φ).coeff I = φ (t I) := by
  classical
  rw [aux_sym_5331, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem aux_subset_lem_15 (φ : Module.Dual K E) : (aux_sym_5331 t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, coeff_lem_57] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem aux_eq_lem_884 (φ : Module.Dual K E) (y : aux_sym_3628 p ι K) : ev K dep y (aux_sym_5331 t φ) = φ (val t y) := by
  rw [coeff_sum_eq_lem_11 y _ (aux_subset_lem_15 φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [coeff_lem_57, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem alg_hom_eq_lem_342 (y : aux_sym_3628 p ι K) : aux_sym_3628.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [aux_sym_3628.map]

theorem aux_lem_477 {A : Type} [CommRing A] (t : aux_sym_87 dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : AuxStruct4 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : AuxStruct4 A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem linear_map_eq_lem_40 (h : AuxNs5071 p K t) (φ : Module.Dual K E) (y : aux_sym_3628 p ι K) :
    aux_sym_79 dep K y (aux_sym_5331 t φ) = aux_sym_5331 t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  aux_eq_lem_10514 (p := p) fun x => by
    rw [alg_hom_eq_lem_264, alg_hom_eq_lem_342, aux_eq_lem_884, aux_eq_lem_884, h.add]
    rfl

theorem linear_map_eq_lem_51 (h : AuxNs5071 p K t) (φ : Module.Dual K E) (J : aux_sym_87 dep) :
    D p K J (aux_sym_5331 t φ) = aux_sym_5331 t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  aux_eq_lem_10514 (p := p) fun y => by
    rw [← coeff_lem_5, linear_map_eq_lem_40 h, coeff_lem_57, aux_eq_lem_884]
    rfl

theorem aux_sym_684 (h : AuxNs5071 p K t) (I J : aux_sym_87 dep) : t I * t J = ∑ L ∈ t.support, aux_sym_43 p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := coeff_sum_eq_of_finset_lem (p := p) I J (aux_sym_5331 t φ) (aux_subset_lem_15 φ)
  rw [linear_map_eq_lem_51 h, coeff_lem_57] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeff_lem_57, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem aux_mem_lem_333 {γ : ℝ} {Q : AuxStruct4 K dep} (I : aux_sym_87 dep) (h : Q ∈ submoduleDef_41 p dep K 1 γ) :
    D p K I Q ∈ submoduleDef_41 p dep K 1 (γ - aux_sym_377 p 1 I) := by
  refine aux_iff_lem_1151.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := aux_eq_lem_3130 ha
  have aux_sym_8921 : aux_sym_377 p 1 b = aux_sym_377 p 1 a + aux_sym_377 p 1 I := by
    rw [← aux_lem_25787, sum_eq_lem_677, sum_eq_lem_677, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [aux_sym_8248, map_add, Pi.add_apply]
  have := aux_iff_lem_1151.mp h b hb
  linarith

theorem aux_mem_lem_2474 {N : ℝ} (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) (h : Q ∈ aux_sym_8139 p dep K N) : D p K I Q ∈ aux_sym_8139 p dep K N := by
  refine aux_iff_lem_1151.mpr fun a ha => ?_
  have h1 := aux_iff_lem_1151.mp (aux_mem_lem_333 I h) a ha
  have h2 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  linarith

theorem aux_eq_zero_lem_1921 {N : ℝ} {I : aux_sym_87 dep} (hI : N < aux_sym_377 p 1 I) {Q : AuxStruct4 K dep} (h : Q ∈ aux_sym_8139 p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := aux_iff_lem_1151.mp (aux_mem_lem_333 I h) a ha
  have h2 : 0 ≤ aux_sym_377 p 1 a := aux_le_lem_931 (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def aux_decl_305 (N : ℝ) : aux_sym_87 dep →₀ Module.End K (aux_sym_8139 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (aux_mem_lem_2474 I)) <|
    (aux_le_lem_6122 (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (aux_eq_zero_lem_1921 (not_le.mp hlt) Q.2))

theorem aux_eq_lem_8086 {N : ℝ} (I : aux_sym_87 dep) (Q : aux_sym_8139 p dep K N) : (aux_decl_305 p dep K N I Q : AuxStruct4 K dep) = D p K I Q := rfl

theorem aux_eq_lem_10623 {N : ℝ} (I : aux_sym_87 dep) (k : ℕ) (Q : aux_sym_8139 p dep K N) :
    ((aux_decl_305 p dep K N I ^ k) Q : AuxStruct4 K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, aux_eq_lem_8086, ih]

theorem aux_eq_lem_16340 {N : ℝ} (y : aux_sym_3628 p ι K) (Q : aux_sym_8139 p dep K N) :
    (val (aux_decl_305 p dep K N) y Q : AuxStruct4 K dep) = aux_sym_79 dep K y Q := by
  have hs : (aux_sym_1175 p dep K (Q : AuxStruct4 K dep)).support ⊆ (aux_decl_305 p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← aux_eq_lem_4613, ← aux_eq_lem_8086] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [aux_sym_79, add_comm, aux_decl_174 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [aux_eq_lem_5603, ← algebraMap_eq, alg_hom_lem_190, LinearMap.smul_apply, Submodule.coe_smul, aux_eq_lem_8086, mul_comm,
    Algebra.smul_def]

theorem aux_lem_6991 (N : ℝ) : AuxNs5071 p K (aux_decl_305 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [aux_eq_lem_8086, aux_lem_13119]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, aux_eq_lem_16340, aux_eq_lem_16340, aux_eq_lem_16340, aux_eq_lem_2881])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem aux_mem_lem_590 (Q : AuxStruct4 K dep) : ∃ N : ℝ, Q ∈ aux_sym_8139 p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (aux_sym_377 p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : aux_sym_377 p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
