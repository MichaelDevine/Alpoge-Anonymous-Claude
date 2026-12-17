module
public import Proofs.WittVector.WittMvpolyFinrankLt

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def aux_sym_43 (I J L : aux_sym_87 dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_eq_lem_102 (I J L : aux_sym_87 dep) : (D p A J (monomial L 1)).coeff I = (aux_sym_43 p I J L : A) := by
  have h := aux_lem_10795 (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem aux_eq_lem_6829 [DecidableEq ι] {I J L : aux_sym_87 dep} (h : aux_sym_43 p I J L ≠ 0) : aux_sym_8248 p L = aux_sym_8248 p I + aux_sym_8248 p J := by
  obtain ⟨b, hb, hw⟩ := aux_eq_lem_3130 (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem aux_eq_lem_12426 (I J L : aux_sym_87 dep) : aux_sym_43 p I J L = aux_sym_43 p J I L := by
  unfold aux_sym_43
  rw [← coeff_eq_lem_158 (p := p) I, ← coeff_eq_lem_158 (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (aux_lem_14616 I J).eq]

theorem coeff_sum_eq_of_finset_lem (I J : aux_sym_87 dep) (Q : AuxStruct4 A dep) {s : Finset (aux_sym_87 dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, aux_sym_43 p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_eq_lem_102, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem coeff_sum_eq_lem_11 (z : aux_sym_3628 p ι S) (Q : AuxStruct4 A dep) {s : Finset (aux_sym_87 dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem alg_hom_lem_190 {B : Type} [CommRing B] [Algebra B S] (y : aux_sym_3628 p ι A) (I : aux_sym_87 dep) :
    ev B dep (aux_sym_3628.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, aux_sym_3628.map, map_finsuppProd]

theorem alg_hom_eq_lem_161 (Q : AuxStruct4 A dep) : ev A dep (0 : aux_sym_3628 p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := aux_eq_lem_16167 (Algebra.ofId A S) (0 : aux_sym_3628 p ι A) Q
  have h0 : aux_sym_3628.map (Algebra.ofId A S : A →+* S) (0 : aux_sym_3628 p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, aux_lem_19101] at h
  exact h.symm

theorem coeff_eq_lem_193 {T : AuxStruct4 A dep}
    (h : ∀ x y : aux_sym_3628 p ι (AuxStruct4 (AuxStruct4 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (I : aux_sym_87 dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (aux_sym_3628.map (C : AuxStruct4 A dep →+* AuxStruct4 (AuxStruct4 A dep) dep) (aux_sym_3790 p dep A)) T = C T := by
    have := aux_eq_lem_16167 (IsScalarTower.toAlgHom A (AuxStruct4 A dep) (AuxStruct4 (AuxStruct4 A dep) dep)) (aux_sym_3790 p dep A) T
    rw [aux_eq_lem_5603] at this
    exact this.symm
  have h2 : ev A dep (aux_sym_3790 p dep (AuxStruct4 A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (aux_sym_3790 p dep (AuxStruct4 A dep)) = mapAlgHom (Algebra.ofId A (AuxStruct4 A dep)) := by
      refine algHom_ext fun v => ?_
      rw [aux_lem_23598]
      simp [aux_sym_3790, v.2]
      rfl
    rw [this]
    rfl
  rw [aux_eq_lem_4613, aux_sym_1175, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem eq_of_coeff_lem_16 {T : AuxStruct4 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : aux_sym_3628 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [aux_decl_174 x y T (s := (aux_sym_1175 p dep A T).support ∪ T.support) Finset.subset_union_left,
    coeff_sum_eq_lem_11 y T (s := (aux_sym_1175 p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem aux_mem_lem_1253 {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem sum_mem_of_submodule_finset_lem_3 [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : aux_sym_87 dep) (s : Finset (aux_sym_87 dep)) {t : aux_sym_87 dep → E} (h : ∀ L, aux_sym_8248 p L = aux_sym_8248 p I + aux_sym_8248 p J → t L ∈ M) :
    ∑ L ∈ s, aux_sym_43 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : aux_sym_43 p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (aux_eq_lem_6829 h0)) _

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
