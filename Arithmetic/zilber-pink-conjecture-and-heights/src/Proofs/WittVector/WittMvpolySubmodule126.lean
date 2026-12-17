module
public import Proofs.WittVector.WittMvpolyFinrankLt2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def aux_sym_43 (I J L : aux_sym_87 dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_eq_lem_102 (I J L : aux_sym_87 dep) :
    (D p A J (monomial L 1)).coeff I = (aux_sym_43 p I J L : A) := by
  rw [← map_one (Int.castRingHom A), ← map_monomial, aux_lem_10795, coeff_map, aux_sym_43, eq_intCast]

theorem aux_eq_lem_6829 [DecidableEq ι] {I J L : aux_sym_87 dep} (h : aux_sym_43 p I J L ≠ 0) :
    aux_sym_8248 p L = aux_sym_8248 p I + aux_sym_8248 p J := by
  have hI : I ∈ (D p ℤ J (monomial L (1 : ℤ))).support := mem_support_iff.mpr h
  obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 (p := p) hI
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)] at e

theorem aux_eq_lem_12426 (I J L : aux_sym_87 dep) : aux_sym_43 p I J L = aux_sym_43 p J I L := by
  have e := congrArg (fun E => constantCoeff (E (monomial L (1 : ℤ))))
    (aux_lem_14616 (p := p) (K := ℤ) I J).eq
  simp only [Module.End.mul_apply, coeff_eq_lem_158] at e
  exact e

private theorem coeff_sum_eq_of_finset_lem_5 (Q : AuxStruct4 A dep) {s : Finset (aux_sym_87 dep)} (hs : Q.support ⊆ s) :
    ∑ L ∈ s, Q.coeff L • monomial L (1 : A) = Q := calc
  _ = ∑ L ∈ s, monomial L (Q.coeff L) :=
    Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  _ = ∑ L ∈ Q.support, monomial L (Q.coeff L) :=
    (Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, monomial_zero]).symm
  _ = Q := Q.as_sum.symm

theorem coeff_sum_eq_of_finset_lem (I J : aux_sym_87 dep) (Q : AuxStruct4 A dep) {s : Finset (aux_sym_87 dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, aux_sym_43 p I J L • Q.coeff L := by
  conv_lhs => rw [← coeff_sum_eq_of_finset_lem_5 Q hs]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_eq_lem_102, zsmul_eq_mul, smul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem coeff_sum_eq_lem_11 (z : aux_sym_3628 p ι S) (Q : AuxStruct4 A dep) {s : Finset (aux_sym_87 dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [← coeff_sum_eq_of_finset_lem_5 Q hs]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun I _ => map_smul _ _ _)

theorem alg_hom_lem_190 {B : Type} [CommRing B] [Algebra B S] (y : aux_sym_3628 p ι A) (I : aux_sym_87 dep) :
    ev B dep (aux_sym_3628.map (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (ev A dep y (monomial I 1)) := by
  simp only [ev, aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, aux_sym_3628.map,
    WittVector.map_coeff]

theorem alg_hom_eq_lem_161 (Q : AuxStruct4 A dep) :
    ev A dep (0 : aux_sym_3628 p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have e : ev A dep (0 : aux_sym_3628 p ι S) = (Algebra.ofId A S).comp (ev A dep (0 : aux_sym_3628 p ι A)) :=
    algHom_ext fun v => by simp [aux_lem_23598]
  rw [e, AlgHom.comp_apply, aux_lem_19101, Algebra.ofId_apply]

theorem coeff_eq_lem_193 {T : AuxStruct4 A dep}
    (h : ∀ x y : aux_sym_3628 p ι (AuxStruct4 (AuxStruct4 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (I : aux_sym_87 dep) : D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (aux_sym_3628.map (C : AuxStruct4 A dep →+* AuxStruct4 (AuxStruct4 A dep) dep) (aux_sym_3790 p dep A)) T = C T := by
    let φ := IsScalarTower.toAlgHom A (AuxStruct4 A dep) (AuxStruct4 (AuxStruct4 A dep) dep)
    exact (aux_eq_lem_16167 φ (aux_sym_3790 p dep A) T).symm.trans (congrArg φ (aux_eq_lem_5603 T))
  have h2 : ev A dep (aux_sym_3790 p dep (AuxStruct4 A dep)) T = MvPolynomial.map C T := by
    have e := aux_eq_lem_5603 (p := p) (MvPolynomial.map (algebraMap A (AuxStruct4 A dep)) T)
    rw [ev, aeval_map_algebraMap] at e
    exact e
  rw [aux_eq_lem_4613, aux_sym_1175, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem eq_of_coeff_lem_16 {T : AuxStruct4 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : aux_sym_3628 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  have h₁ : (aux_sym_1175 p dep A T).support ⊆ (aux_sym_1175 p dep A T).support ∪ T.support :=
    Finset.subset_union_left
  have h₂ : T.support ⊆ (aux_sym_1175 p dep A T).support ∪ T.support := Finset.subset_union_right
  rw [aux_decl_174 x y T h₁, coeff_sum_eq_lem_11 y T h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, map_mul, algHom_C, Algebra.smul_def]
  ring

end points

theorem aux_mem_lem_1253 {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E}
    {M : Submodule K E} (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') : x * y ∈ M := by
  have hM : Submodule.span K s * Submodule.span K s' ≤ M := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb
  exact hM (Submodule.mul_mem_mul hx hy)

theorem sum_mem_of_submodule_finset_lem_3 [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E]
    {M : Submodule K E} (I J : aux_sym_87 dep) (s : Finset (aux_sym_87 dep)) {t : aux_sym_87 dep → E}
    (h : ∀ L, aux_sym_8248 p L = aux_sym_8248 p I + aux_sym_8248 p J → t L ∈ M) : ∑ L ∈ s, aux_sym_43 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  rcases eq_or_ne (aux_sym_43 p I J L) 0 with h0 | h0
  · simp [h0]
  · exact zsmul_mem (h L (aux_eq_lem_6829 h0)) _

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
