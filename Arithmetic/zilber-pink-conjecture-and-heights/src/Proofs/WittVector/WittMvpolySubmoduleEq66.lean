module
public import Proofs.WittVector.WittMvpolySubmodule126
public import Proofs.MvPolynomial.MvpolyPolySubmodule18

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem aux_eq_lem_10514 [Infinite K] {P Q : AuxStruct4 K dep} (h : ∀ y : aux_sym_3628 p ι K, ev K dep y P = ev K dep y Q) :
    P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : aux_sym_3628 p ι K := fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0
  have hx : (fun v : aux_sym_384 dep => (y v.1.1).coeff v.1.2) = x := funext fun v => by
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have hy := h y
  rw [ev, hx] at hy
  exact hy

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : aux_sym_87 dep →₀ E}

def aux_sym_5331 (t : aux_sym_87 dep →₀ E) (φ : Module.Dual K E) : AuxStruct4 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeff_lem_57 (φ : Module.Dual K E) (I : aux_sym_87 dep) : (aux_sym_5331 t φ).coeff I = φ (t I) := by
  classical
  rw [aux_sym_5331, coeff_sum, Finset.sum_eq_single I (fun J _ aux_sym_5952 => by rw [coeff_monomial, if_neg aux_sym_5952])
    fun hI => by rw [coeff_monomial, if_pos rfl, Finsupp.notMem_support_iff.mp hI, map_zero],
    coeff_monomial, if_pos rfl]

theorem aux_subset_lem_15 (φ : Module.Dual K E) : (aux_sym_5331 t φ).support ⊆ t.support := fun I hI => by
  by_contra h
  rw [mem_support_iff, coeff_lem_57, Finsupp.notMem_support_iff.mp h, map_zero] at hI
  exact hI rfl

omit [Fact p.Prime] in
theorem aux_eq_lem_884 (φ : Module.Dual K E) (y : aux_sym_3628 p ι K) : ev K dep y (aux_sym_5331 t φ) = φ (val t y) := by
  rw [aux_sym_5331, map_sum, val, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : monomial I (φ (t I)) = φ (t I) • monomial I (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem alg_hom_eq_lem_342 (y : aux_sym_3628 p ι K) : aux_sym_3628.map (algebraMap K K) y = y := by
  funext l
  simp only [aux_sym_3628.map, Algebra.algebraMap_self, WittVector.map_id, RingHom.id_apply]

theorem aux_lem_477 {A : Type} [CommRing A] (t : aux_sym_87 dep →₀ E) (f : A →+* E)
    (hf : Function.Injective f) (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : AuxStruct4 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  refine ⟨∑ L ∈ t.support, monomial L (a L), support_sum.trans (Finset.biUnion_subset.mpr
    fun L hL => support_monomial_subset.trans (Finset.singleton_subset_iff.mpr hL)), fun I => ?_⟩
  rw [coeff_sum, Finset.sum_eq_single I (fun J _ aux_sym_5952 => by rw [coeff_monomial, if_neg aux_sym_5952])
    fun hI => by rw [coeff_monomial, if_pos rfl]; exact hf (by
      rw [ha, map_zero, Finsupp.notMem_support_iff.mp hI]), coeff_monomial, if_pos rfl, ha]

variable [Infinite K]

theorem linear_map_eq_lem_40 (h : AuxNs5071 p K t) (φ : Module.Dual K E) (y : aux_sym_3628 p ι K) :
    aux_sym_79 dep K y (aux_sym_5331 t φ) = aux_sym_5331 t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  aux_eq_lem_10514 (p := p) fun x => by
    simp only [alg_hom_eq_lem_264, alg_hom_eq_lem_342, aux_eq_lem_884, h.add, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]

theorem linear_map_eq_lem_51 (h : AuxNs5071 p K t) (φ : Module.Dual K E) (J : aux_sym_87 dep) :
    D p K J (aux_sym_5331 t φ) = aux_sym_5331 t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  aux_eq_lem_10514 (p := p) fun y => by
    simp only [← coeff_lem_5, linear_map_eq_lem_40 h, coeff_lem_57, aux_eq_lem_884, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem aux_sym_684 (h : AuxNs5071 p K t) (I J : aux_sym_87 dep) :
    t I * t J = ∑ L ∈ t.support, aux_sym_43 p I J L • t L := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_)
  have hc := coeff_sum_eq_of_finset_lem (p := p) I J (aux_sym_5331 t φ) (aux_subset_lem_15 φ)
  simp only [linear_map_eq_lem_51 h, coeff_lem_57, LinearMap.comp_apply, LinearMap.mulRight_apply] at hc
  rw [map_sub, hc, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun L _ => (map_zsmul φ _ _).symm

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem aux_mem_lem_333 {γ : ℝ} {Q : AuxStruct4 K dep} (I : aux_sym_87 dep) (h : Q ∈ submoduleDef_41 p dep K 1 γ) :
    D p K I Q ∈ submoduleDef_41 p dep K 1 (γ - aux_sym_377 p 1 I) := aux_iff_lem_1151.mpr fun a ha => by
  obtain ⟨b, hb, hw⟩ := aux_eq_lem_3130 ha
  have hd : aux_sym_377 p 1 b = aux_sym_377 p 1 a + aux_sym_377 p 1 I := by
    rw [sum_eq_lem_677, sum_eq_lem_677, sum_eq_lem_677, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hw, Pi.add_apply, Nat.cast_add]
    ring
  linarith [aux_iff_lem_1151.mp h b hb]

theorem aux_mem_lem_2474 {N : ℝ} (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) (h : Q ∈ aux_sym_8139 p dep K N) :
    D p K I Q ∈ aux_sym_8139 p dep K N := aux_iff_lem_1151.mpr fun a ha =>
  (aux_iff_lem_1151.mp (aux_mem_lem_333 I h) a ha).trans_le (sub_le_self _ (aux_le_lem_931 (fun _ => zero_le_one) I))

theorem aux_eq_zero_lem_1921 {N : ℝ} {I : aux_sym_87 dep} (hI : N < aux_sym_377 p 1 I) {Q : AuxStruct4 K dep}
    (h : Q ∈ aux_sym_8139 p dep K N) : D p K I Q = 0 := by
  by_contra aux_sym_8036
  obtain ⟨a, ha⟩ := ne_zero_iff.mp aux_sym_8036
  have h1 := aux_iff_lem_1151.mp (aux_mem_lem_333 I h) a (mem_support_iff.mpr ha)
  linarith [aux_le_lem_931 (p := p) (ω := 1) (fun _ => zero_le_one) a]

variable (p dep K) in
def aux_decl_305 (N : ℝ) : aux_sym_87 dep →₀ Module.End K (aux_sym_8139 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (aux_mem_lem_2474 I)) <|
    (aux_le_lem_6122 (p := p) N).subset fun I hI => not_lt.mp fun hlt =>
      hI (LinearMap.ext fun Q => Subtype.ext (aux_eq_zero_lem_1921 hlt Q.2))

theorem aux_eq_lem_8086 {N : ℝ} (I : aux_sym_87 dep) (Q : aux_sym_8139 p dep K N) :
    (aux_decl_305 p dep K N I Q : AuxStruct4 K dep) = D p K I Q := rfl

theorem aux_eq_lem_10623 {N : ℝ} (I : aux_sym_87 dep) (k : ℕ) (Q : aux_sym_8139 p dep K N) :
    ((aux_decl_305 p dep K N I ^ k) Q : AuxStruct4 K dep) = (D p K I ^ k) Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, aux_eq_lem_8086]

theorem aux_eq_lem_16340 {N : ℝ} (y : aux_sym_3628 p ι K) (Q : aux_sym_8139 p dep K N) :
    (val (aux_decl_305 p dep K N) y Q : AuxStruct4 K dep) = aux_sym_79 dep K y Q := by
  have hs : (aux_sym_1175 p dep K (Q : AuxStruct4 K dep)).support ⊆ (aux_decl_305 p dep K N).support := fun I hI =>
    Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (by
      rw [← aux_eq_lem_4613, ← aux_eq_lem_8086, h0]
      rfl)
  rw [aux_sym_79, add_comm, aux_decl_174 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, aux_eq_lem_8086, Algebra.smul_def, aux_eq_lem_5603,
    ← algebraMap_eq, alg_hom_lem_190, mul_comm]

theorem aux_lem_6991 (N : ℝ) : AuxNs5071 p K (aux_decl_305 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext ((aux_eq_lem_8086 0 Q).trans (by rw [aux_lem_13119]; rfl))
  add y y' := LinearMap.ext fun Q => Subtype.ext (by
    simp only [Module.End.mul_apply, aux_eq_lem_16340, aux_eq_lem_2881])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem aux_mem_lem_590 (Q : AuxStruct4 K dep) : ∃ N : ℝ, Q ∈ aux_sym_8139 p dep K N := by
  exact ⟨∑ a ∈ Q.support, |aux_sym_377 p 1 a| + 1, fun a ha => show aux_sym_377 p 1 a < _ by
    linarith [Finset.single_le_sum (s := Q.support) (f := (|aux_sym_377 p 1 ·|))
      (fun b _ => abs_nonneg _) ha, le_abs_self (aux_sym_377 p 1 a)]⟩

end regular

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
