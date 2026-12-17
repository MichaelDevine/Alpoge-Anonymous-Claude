module
public import Proofs.WittVector.WittMvpolyFinrankLt2
public import Proofs.MvPolynomial.MvpolyPolySubmodule18
import Proofs.WittVector.WittMvpolyPoly91
import Proofs.WittVector.WittMvpolySubmoduleEq66

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure AuxNs1793 {A : Type} [CommRing A] (T : AuxStruct4 A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : aux_sym_3628 p ι S),
    ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def submoduleCoeffDef (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : AuxStruct4 A dep) (w : ι → ℕ) :
    Submodule K A :=
  Submodule.span K {x | ∃ I, aux_sym_8248 p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : AuxStruct4 A dep}

theorem AuxNs1793.aux_sym_5234 (h : AuxNs1793 p T) (I : aux_sym_87 dep) : D p A I T = C (T.coeff I) * T :=
  AuxStruct275.coeff_eq_lem_193 (h.add _) I

theorem AuxNs1793.aux_mem_lem_20 (K : Type) [CommRing K] [Algebra K A] (h : AuxNs1793 p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ submoduleCoeffDef p K T w) (hy : y ∈ submoduleCoeffDef p K T w') : x * y ∈ submoduleCoeffDef p K T (w + w') := by
  refine AuxStruct275.aux_mem_lem_1253 ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  rw [mul_comm, ← coeff_C_mul, ← h.aux_sym_5234, AuxStruct275.coeff_sum_eq_of_finset_lem I J T subset_rfl]
  exact AuxStruct275.sum_mem_of_submodule_finset_lem_3 I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem AuxNs1793.coeff_lem_3 (hp : (p : A) = 0) (h : AuxNs1793 p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p =
      T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← AuxStruct275.poly_coeff_lem_8 h.zero (h.add _) ⟨(l, i), by dsimp only; omega⟩ s]
  exact (congrArg (Polynomial.coeff · (s * p)) (AuxStruct275.poly_lem_11 (p := p) ⟨(l, i + 1), hi⟩ p T)).trans
    ((Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos _ s).trans (AuxStruct275.coeff_finsupp_eq_lem_12 _ T s))

theorem AuxNs1793.coeff_finsupp_eq_zero_lem_3 (hp : (p : A) = 0) (h : AuxNs1793 p T) (v : aux_sym_384 dep)
    (aux_sym_6589 : v.1.2 + 1 = dep v.1.1) {s : ℕ} (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← AuxStruct275.poly_coeff_lem_8 h.zero (h.add _), aux_sym_6589, AuxStruct275.alg_hom_eq_lem_230]
  simp [Polynomial.algebraMap_apply, Polynomial.coeff_C, hs, (Fact.out : p.Prime).ne_zero]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : aux_sym_87 dep →₀ E}

theorem AuxNs5071.aux_sym_306 (h : AuxNs5071 p K t) (I J : aux_sym_87 dep) : Commute (t I) (t J) := by
  simp only [Commute, SemiconjBy, AuxStruct275.aux_sym_684 h, AuxStruct275.aux_eq_lem_12426 I J]

theorem AuxNs5071.aux_mem_lem_20 (h : AuxNs5071 p K t) {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ aux_sym_2433 p K t S) (hy : y ∈ aux_sym_2433 p K t S') : x * y ∈ aux_sym_2433 p K t S'' := by
  refine AuxStruct275.aux_mem_lem_1253 ?_ hx hy
  rintro _ ⟨I, a, rfl⟩ _ ⟨J, b, rfl⟩
  rw [AuxStruct275.aux_sym_684 h]
  exact AuxStruct275.sum_mem_of_submodule_finset_lem_3 I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ a b, rfl⟩

theorem AuxNs5071.aux_eq_lem_93 (h : AuxNs5071 p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (f : A →ₐ[K] E) (T : AuxStruct4 A dep), Function.Injective f ∧ AuxNs1793 p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : aux_sym_3628 p ι K, f (ev A dep (aux_sym_3628.map (algebraMap K A) y) T) = val t y := by
  have hc : IsMulCommutative (Algebra.adjoin K (Set.range t)) :=
    Algebra.isMulCommutative_adjoin K (by rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ -; exact h.aux_sym_306 I J)
  letI : CommRing (Algebra.adjoin K (Set.range t)) :=
    { (inferInstance : Ring (Algebra.adjoin K (Set.range t))) with mul_comm := hc.is_comm.comm }
  let f := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := AuxStruct275.aux_lem_477 t f.toRingHom hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  have hT' : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨_, inferInstance, inferInstance, f, T, hf,
    ⟨hf ((hT' 0).trans (h.zero.trans (map_one f).symm)),
      fun S _ _ => AuxStruct275.eq_of_coeff_lem_16 fun J => ?_⟩,
    hT', fun y => ?_⟩
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    simp only [AuxStruct275.coeff_sum_eq_of_finset_lem I J T hs, coeff_C_mul, map_sum, map_mul, map_zsmul, hT',
      AuxStruct275.aux_sym_684 h, AuxStruct275.aux_eq_lem_12426 I J]
  · simp only [AuxStruct275.coeff_sum_eq_lem_11 _ T hs, map_sum, val, Finsupp.sum, AuxStruct275.alg_hom_lem_190,
      smul_eq_mul, map_mul, hT', AlgHom.commutes, Algebra.smul_def (A := E), Algebra.commutes]

theorem aux_lem_5800 (N : ℝ) : ∃ t : aux_sym_87 dep →₀ Module.End K (aux_sym_8139 p dep K N), AuxNs5071 p K t ∧
    (∀ I Q, (t I Q : AuxStruct4 K dep) = D p K I Q) ∧
      ∀ (y : aux_sym_3628 p ι K) Q, (val t y Q : AuxStruct4 K dep) = aux_sym_79 dep K y Q :=
  ⟨_, AuxStruct275.aux_lem_6991 N, AuxStruct275.aux_eq_lem_8086, AuxStruct275.aux_eq_lem_16340⟩

theorem finsupp_lem_36 [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : aux_sym_384 dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : aux_sym_384 dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := AuxStruct275.aux_mem_lem_590 (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ :=
    (AuxStruct275.aux_lem_6991 (p := p) (dep := dep) (K := K) N).aux_eq_lem_93
  have key := congrArg f (hT.coeff_lem_3 (by simp [← map_natCast (algebraMap K A)]) l i s hi)
  rw [map_pow, hf, hf] at key
  exact (AuxStruct275.aux_eq_lem_10623 _ p ⟨Q, hN⟩).symm.trans (by rw [key, AuxStruct275.aux_eq_lem_8086])

theorem submodule_lem_12 (I : aux_sym_87 dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : aux_sym_87 dep, aux_sym_8248 p J = k • aux_sym_8248 p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by ext; simp [aux_sym_8248], by rw [pow_zero, aux_lem_13119]⟩
  | succ k ih =>
    rw [pow_succ']
    refine AuxStruct275.aux_mem_lem_1253 (s := {D p K I}) ?_ (Submodule.subset_span rfl) ih
    rintro _ rfl _ ⟨J, aux_sym_5952, rfl⟩
    rw [coeff_sum_mem_lem_7]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨L, by rw [succ_nsmul', ← aux_sym_5952]; simpa using hL, rfl⟩)

end aux_sym_4249.AuxNs4096.aux_sym_9450
