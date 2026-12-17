module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4078
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem witt_coeff_eq_lem_2 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k

theorem witt_coeff_eq_lem_30 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', witt_coeff_eq_lem_2 hp, ih, ← pow_mul, ← pow_succ]

theorem coeff_eq_lem_150 (hp : (p : S) = 0) (i : ι → ℕ) (z : aux_sym_3628 p ι S) (l : ι) (k : ℕ) :
    (aux_sym_3628.aux_decl_111 i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  witt_coeff_eq_lem_30 hp _ _ _

theorem aux_eq_lem_6676 (i : ι → ℕ) (x y : aux_sym_3628 p ι S) : aux_sym_3628.aux_decl_111 i (x + y) = aux_sym_3628.aux_decl_111 i x + aux_sym_3628.aux_decl_111 i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_16 {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S] [Algebra A S] :
    (p : S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem coeff_lem_44 (v : aux_sym_384 dep) : (aux_sym_3790 p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dite_eq_left v.2]
  rfl

theorem aux_eq_lem_6201 (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : aux_sym_3628 p ι S) (Q : AuxStruct4 A dep) :
    ev A dep (aux_sym_3628.aux_decl_111 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have : ev A dep (aux_sym_3628.aux_decl_111 (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aux_lem_23598, coeff_eq_lem_150 (aux_eq_zero_lem_16 hp S), AlgHom.comp_apply, expand_X, map_pow, aux_lem_23598, pow_one]
  rw [this, AlgHom.comp_apply]

variable (p dep A) in
def mvpolyRingHomAlgHomDef_17 (b : Bool) : aux_sym_3628 p ι (MvPolynomial (Bool × aux_sym_384 dep) A) :=
  aux_sym_3628.map ((rename (Prod.mk b) : AuxStruct4 A dep →ₐ[A] _) : AuxStruct4 A dep →+* MvPolynomial (Bool × aux_sym_384 dep) A) (aux_sym_3790 p dep A)

theorem ring_hom_lem (hp : (p : A) = 0) (b : Bool) :
    aux_sym_3628.map ((expand p (σ := Bool × aux_sym_384 dep) (R := A) :) : _ →+* _) (mvpolyRingHomAlgHomDef_17 p dep A b) =
      aux_sym_3628.aux_decl_111 (fun _ => 1) (mvpolyRingHomAlgHomDef_17 p dep A b) := by
  funext l
  ext1 k
  rw [coeff_eq_lem_150 (aux_eq_zero_lem_16 hp _)]
  simp only [aux_sym_3628.map, mvpolyRingHomAlgHomDef_17, WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · have e : rename (Prod.mk b) (X ⟨(l, k), h⟩ : AuxStruct4 A dep) = X (b, (⟨(l, k), h⟩ : aux_sym_384 dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out : p.Prime).ne_zero]

theorem aux_eq_lem_4705 {T : AuxStruct4 A dep}
    (h : ev A dep (mvpolyRingHomAlgHomDef_17 p dep A false + mvpolyRingHomAlgHomDef_17 p dep A true) T =
      ev A dep (mvpolyRingHomAlgHomDef_17 p dep A false) T * ev A dep (mvpolyRingHomAlgHomDef_17 p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : aux_sym_3628 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × aux_sym_384 dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ : ∀ b l, WittVector.truncate (dep l) (aux_sym_3628.map (ψ : _ →+* S) (mvpolyRingHomAlgHomDef_17 p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk : (aux_sym_3790 p dep A l).coeff k = X ⟨(l, k), k.2⟩ := coeff_lem_44 ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, aux_sym_3628.map, mvpolyRingHomAlgHomDef_17, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := aux_eq_lem_8218 (K := A) (hψ false)
  have hy := aux_eq_lem_8218 (K := A) (hψ true)
  have hxy : ev A dep (aux_sym_3628.map (ψ : _ →+* S) (mvpolyRingHomAlgHomDef_17 p dep A false) +
      aux_sym_3628.map (ψ : _ →+* S) (mvpolyRingHomAlgHomDef_17 p dep A true)) = ev A dep (x + y) :=
    aux_eq_lem_8218 fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, aux_eq_lem_16167, aux_eq_lem_16167, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, hx, hy, hxy] at this
  exact this

theorem eq_of_mvpoly_lem_93 {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A} (h : ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra aux_sym_6589
    have aux_sym_10642 : a v ≠ 0 := fun h0 => aux_sym_6589 (h0 ▸ dvd_zero p)
    have e : a - Finsupp.single v 1 + Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 aux_sym_10642))
    have e' : (((a - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : A) + 1 = (a v : A) := by
      have := congrArg (fun f : σ →₀ ℕ => ((f v : ℕ) : A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu : IsUnit (a v : A) := by
      have : IsCoprime (p : A) (a v : A) := (((Fact.out : p.Prime).coprime_iff_not_dvd).2 aux_sym_6589).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem aux_lem_24804 (hp : (p : A) = 0) {T : AuxStruct4 A dep} (h : AuxNs1793 p (expand p T)) : AuxNs1793 p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] at this
  add := aux_eq_lem_4705 <| expand_injective (Fact.out : p.Prime).pos <| by
    rw [map_mul, aux_eq_lem_16167, aux_eq_lem_16167, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, ring_hom_lem hp, ring_hom_lem hp, ← aux_eq_lem_6676,
      aux_eq_lem_6201 hp, aux_eq_lem_6201 hp, aux_eq_lem_6201 hp, h.add]

theorem aux_eq_lem_12038 [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : AuxStruct4 A dep}
    (h : AuxNs1793 p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : AuxStruct4 A dep, AuxNs1793 p T' ∧ expand p T' = T := by
  have hd : ∀ v : aux_sym_384 dep, pderiv v T = 0 := fun v =>
    mvpoly_eq_zero_of_finsupp_lem (p := p) (fun u _ => by rw [h.aux_sym_5234, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := eq_of_mvpoly_lem_93 hp hd
  exact ⟨T', aux_lem_24804 hp h, rfl⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4078
