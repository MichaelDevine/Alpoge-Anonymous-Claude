module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4078
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem witt_coeff_eq_lem_2 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  nontriviality S
  haveI := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  exact WittVector.coeff_frobenius_charP p x k

theorem witt_coeff_eq_lem_30 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih, witt_coeff_eq_lem_2 hp, ← pow_mul, pow_succ']

theorem coeff_eq_lem_150 (hp : (p : S) = 0) (i : ι → ℕ) (z : aux_sym_3628 p ι S) (l : ι) (k : ℕ) :
    (aux_sym_3628.aux_decl_111 i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  witt_coeff_eq_lem_30 hp (i l) (z l) k

theorem aux_eq_lem_6676 (i : ι → ℕ) (x y : aux_sym_3628 p ι S) : aux_sym_3628.aux_decl_111 i (x + y) = aux_sym_3628.aux_decl_111 i x + aux_sym_3628.aux_decl_111 i y := by
  funext l
  simp only [aux_sym_3628.aux_decl_111, Pi.add_apply, iterate_map_add]

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_16 {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S]
    [Algebra A S] : (p : S) = 0 := by
  simpa using congrArg (algebraMap A S) hp

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem coeff_lem_44 (v : aux_sym_384 dep) : (aux_sym_3790 p dep A v.1.1).coeff v.1.2 = X v := by
  exact (congrFun (WittVector.coeff_mk p _) _).trans (dif_pos v.2)

theorem aux_eq_lem_6201 (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : aux_sym_3628 p ι S)
    (Q : AuxStruct4 A dep) : ev A dep (aux_sym_3628.aux_decl_111 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  show _ = ((ev A dep z).comp (expand p)) Q
  congr 1
  refine algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, expand_X, map_pow, aux_lem_23598, aux_lem_23598, coeff_eq_lem_150 (aux_eq_zero_lem_16 hp S), pow_one]

variable (p dep A) in
def mvpolyRingHomAlgHomDef_17 (b : Bool) : aux_sym_3628 p ι (MvPolynomial (Bool × aux_sym_384 dep) A) :=
  aux_sym_3628.map ((rename (Prod.mk b) : AuxStruct4 A dep →ₐ[A] _) : AuxStruct4 A dep →+* MvPolynomial (Bool × aux_sym_384 dep) A)
    (aux_sym_3790 p dep A)

theorem ring_hom_lem (hp : (p : A) = 0) (b : Bool) :
    aux_sym_3628.map ((expand p (σ := Bool × aux_sym_384 dep) (R := A) :) : _ →+* _) (mvpolyRingHomAlgHomDef_17 p dep A b) =
      aux_sym_3628.aux_decl_111 (fun _ => 1) (mvpolyRingHomAlgHomDef_17 p dep A b) := by
  funext l
  ext1 k
  rw [coeff_eq_lem_150 (aux_eq_zero_lem_16 hp _), pow_one]
  simp only [aux_sym_3628.map, mvpolyRingHomAlgHomDef_17, WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, RingHom.coe_coe]
  split_ifs
  · exact (congrArg (expand p) (rename_X _ _)).trans
      ((expand_X p _).trans (congrArg (· ^ p) (rename_X _ _).symm))
  · rw [map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

theorem aux_eq_lem_4705 {T : AuxStruct4 A dep}
    (h : ev A dep (mvpolyRingHomAlgHomDef_17 p dep A false + mvpolyRingHomAlgHomDef_17 p dep A true) T =
      ev A dep (mvpolyRingHomAlgHomDef_17 p dep A false) T * ev A dep (mvpolyRingHomAlgHomDef_17 p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : aux_sym_3628 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × aux_sym_384 dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have ht : ∀ b l, WittVector.truncate (dep l) (aux_sym_3628.map (ψ : _ →+* S) (mvpolyRingHomAlgHomDef_17 p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, aux_sym_3628.map, WittVector.map_coeff]
    change ψ (rename (Prod.mk b) ((aux_sym_3790 p dep A l).coeff k)) = _
    rw [coeff_lem_44 (⟨(l, k), k.2⟩ : aux_sym_384 dep)]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have h' := congrArg ψ h
  rwa [map_mul, aux_eq_lem_16167, aux_eq_lem_16167, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, aux_eq_lem_8218 (K := A) (ht false),
    aux_eq_lem_8218 (K := A) (ht true), aux_eq_lem_8218 (K := A) (z' := x + y) fun l => by
      simp only [Pi.add_apply, map_add, ht, cond_false, cond_true]] at h'

theorem eq_of_mvpoly_lem_93 {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A}
    (h : ∀ v, pderiv v T = 0) : ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := by
    intro a ha v
    by_contra aux_sym_6589
    have h1 : 1 ≤ a v := Nat.one_le_iff_ne_zero.2 fun h0 => aux_sym_6589 (h0 ▸ dvd_zero p)
    have e := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel h1] at e
    have hc := Nat.Coprime.cast (R := A) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 aux_sym_6589)
    rw [hp, isCoprime_zero_left] at hc
    exact mem_support_iff.1 ha (hc.mul_left_eq_zero.1 e.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  conv_rhs => rw [T.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem aux_lem_24804 (hp : (p : A) = 0) {T : AuxStruct4 A dep} (h : AuxNs1793 p (expand p T)) : AuxNs1793 p T where
  zero := by
    simpa only [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] using h.zero
  add := by
    refine aux_eq_lem_4705 (expand_injective (Fact.out : p.Prime).pos ?_)
    rw [map_mul, aux_eq_lem_16167, aux_eq_lem_16167, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, ring_hom_lem hp, ring_hom_lem hp,
      ← aux_eq_lem_6676, aux_eq_lem_6201 hp, aux_eq_lem_6201 hp, aux_eq_lem_6201 hp]
    exact h.add _ _ _

theorem aux_eq_lem_12038 [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : AuxStruct4 A dep}
    (h : AuxNs1793 p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : AuxStruct4 A dep, AuxNs1793 p T' ∧ expand p T' = T := by
  obtain ⟨T', rfl⟩ := eq_of_mvpoly_lem_93 hp fun v =>
    mvpoly_eq_zero_of_finsupp_lem (p := p) (fun u _ => by rw [h.aux_sym_5234, h1, C_0, zero_mul]) v rfl
  exact ⟨T', aux_lem_24804 hp h, rfl⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4078
