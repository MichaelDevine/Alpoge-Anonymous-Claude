module
public import Proofs.WittVector.WittMvpolySubmodule123
public import Proofs.WittVector.WittMvpolyPolyEq45
public import Proofs.MvPolynomial.MvpolySubmoduleFinsetDefs2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def aux_sym_379 (l : ι) (k : ℕ) (h : k < dep l) : aux_sym_384 dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_lem_44 (l : ι) {k : ℕ} (h : k < dep l) : (aux_sym_3790 p dep A l).coeff k = X (aux_sym_379 l k h) := by
  simp [aux_sym_3790, aux_sym_379, h]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_mem_of_finset_lem_11 {α : Type} (s : Finset α) {T : α → AuxStruct4 A dep} (h : ∀ i ∈ s, AuxNs1793 p (T i)) :
    AuxNs1793 p (∏ i ∈ s, T i) := by
  refine ⟨by rw [map_prod]; exact Finset.prod_eq_one fun i hi => (h i hi).zero, fun S _ _ x y => ?_⟩
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem eq_of_coeff_lem_11 {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    wittFinsetCoeffDef_4 c n ξ ν = wittFinsetCoeffDef_4 c n η ν := by
  unfold wittFinsetCoeffDef_4; exact Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_zero_lem_231 (hp : (p : A) = 0) : (p : AuxStruct4 A dep) = 0 := by
  simpa only [map_natCast, map_zero] using congrArg (C : A →+* AuxStruct4 A dep) hp

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_eq_lem_35 (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l).coeff k = X (aux_sym_379 l k hk) ^ p ^ i := by
  simp only [aux_sym_3628.aux_decl_111]; rw [witt_coeff_eq_lem_25 (aux_eq_zero_lem_231 hp), coeff_lem_44 l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem witt_ring_hom_eq_lem_2 {S : Type} [CommRing S] [Algebra A S] (φ : AuxStruct4 A dep →ₐ[A] S) (l : ι) (i : ℕ)
    (ν : A) : φ (aux_sym_111 p dep c l i ν) = wittFinsetCoeffDef_4 c (dep l)
      (WittVector.map (φ : AuxStruct4 A dep →+* S) (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l))
      (algebraMap A S ν) := by
  unfold aux_sym_111; rw [← algHom_C φ ν]; exact witt_eq_of_ring_hom_lem_11 c (dep l) (φ : AuxStruct4 A dep →+* S) _ (C ν)

omit [Fintype ι] [DecidableEq ι] in
theorem witt_eq_lem_11 (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (wittDef_21 p A z) (aux_sym_111 p dep c l i ν) = wittFinsetCoeffDef_4 c (dep l) (z l : WittVector p A) ν := by
  rw [witt_ring_hom_eq_lem_2, Algebra.algebraMap_self, RingHom.id_apply]
  refine eq_of_coeff_lem_11 (fun k hk => ?_) ν
  have hz := congrArg (·.coeff k) (witt_eq_lem_25 (p := p) (S := A) (z l) i)
  simp only [witt_coeff_eq_lem_25 hp] at hz
  rwa [WittVector.map_coeff, coeff_eq_lem_35 hp l i hk, RingHom.coe_coe, map_pow, aux_lem_23598]

theorem poly_coeff_eq_of_mvpoly_lem_17 {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∀ u, u ≠ v → a u = 0
    · obtain ⟨n, rfl⟩ : ∃ n, a = Finsupp.single v n := ⟨a v, Finsupp.ext fun u => if hu : u = v
        then by rw [hu, Finsupp.single_eq_same] else by rw [ha u hu, Finsupp.single_eq_of_ne hu]⟩
      rw [Finsupp.prod_single_index (by simp), if_pos rfl, Polynomial.coeff_X_pow]
      simp only [(Finsupp.single_injective v).eq_iff, eq_comm (a := e)]; split_ifs <;> simp
    push_neg at ha; obtain ⟨u, hu, hau⟩ := ha
    have h0 : (a.prod fun w k => (if w = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau)
        (by beta_reduce; rw [if_neg hu, zero_pow hau])
    rw [h0, Polynomial.coeff_zero, mul_zero,
      if_neg fun h => hau (by rw [h, Finsupp.single_eq_of_ne hu])]

omit [Fintype ι] in
theorem coeff_finsupp_eq_lem_10 (hc : WittStruct2 p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ)
    (ν : A) : (aux_sym_111 p dep c l i ν).coeff (Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) = ν := by
  rw [← poly_coeff_eq_of_mvpoly_lem_17, witt_ring_hom_eq_lem_2, finset_coeff_eq_of_witt_lem_2 hc.zero hl]
  · rw [WittVector.map_coeff, coeff_eq_lem_35 hp l i hl, RingHom.coe_coe, map_pow (aeval _),
      aeval_X, if_pos rfl, pow_zero, pow_one, Polynomial.algebraMap_eq, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 1]
    · rw [hc.one, Nat.cast_one, one_mul, pow_one, mul_comm, Polynomial.coeff_C_mul_X_pow,
        if_pos rfl]
    · refine fun s _ hs => ?_
      rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ (p ^ i * s)),
        Polynomial.coeff_natCast_mul, Polynomial.coeff_C_mul_X_pow, if_neg fun h => hs ?_, mul_zero]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (aux_ne_zero_lem_663 i))
        (h.symm.trans (mul_one _).symm)
    · simp [Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt]
  intro k hk; rw [WittVector.map_coeff]
  rcases lt_or_ge k (dep l) with hk' | hk'
  · rw [coeff_eq_lem_35 hp l i hk', RingHom.coe_coe, map_pow (aeval _), aeval_X,
      if_neg fun e => hk (congrArg (fun v : aux_sym_384 dep => v.1.2) e), zero_pow (aux_ne_zero_lem_663 i)]
  have h0 : (aux_sym_3790 p dep A l).coeff k = 0 := by simp [aux_sym_3790, not_lt.2 hk']
  simp only [aux_sym_3628.aux_decl_111]
  rw [witt_coeff_eq_lem_25 (aux_eq_zero_lem_231 hp), h0, zero_pow (aux_ne_zero_lem_663 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_lem_7971 (I J : aux_sym_87 dep) : aux_sym_8248 p (I + J) = aux_sym_8248 p I + aux_sym_8248 p J := funext fun l => by simp [aux_sym_8248]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_9788 : aux_sym_8248 p (0 : aux_sym_87 dep) = 0 := funext fun l => by simp [aux_sym_8248]

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_eq_lem_24 (v : aux_sym_384 dep) (e : ℕ) :
    aux_sym_8248 p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  ext l; rw [aux_sym_8248, Finsupp.weight_single, smul_eq_mul]
  by_cases h : v.1.1 = l
  · subst h; rw [if_pos rfl, Pi.single_eq_same, mul_comm]
  · rw [if_neg h, mul_zero, Pi.single_eq_of_ne' h]

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_eq_lem_124 {l : ι} (hl : 0 < dep l) (e : ℕ) :
    aux_sym_8248 p (Finsupp.single (aux_sym_379 l 0 hl) e) = Pi.single l e := by
  rw [finsupp_eq_lem_24]; exact congrArg (Pi.single l) (by simp [aux_sym_379])

omit [Fintype ι] in
theorem aux_ne_zero_lem_603 {I : aux_sym_87 dep} (hI : I ≠ 0) : aux_sym_8248 p I ≠ 0 := by
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.support_nonempty_iff.2 hI; intro h
  have key := congrFun (aux_eq_lem_7971 (p := p) (Finsupp.single v (I v)) (I.erase v)) v.1.1
  rw [Finsupp.single_add_erase, h, finsupp_eq_lem_24, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at key
  exact Finsupp.mem_support_iff.1 aux_sym_6589
    ((mul_eq_zero.1 (add_eq_zero.1 key.symm).1).resolve_left (aux_ne_zero_lem_663 _))

omit [Fintype ι] in
private theorem aux_ne_zero_lem_1186 {l : ι} {n : ℕ} (hn : n ≠ 0) : (Pi.single l n : ι → ℕ) ≠ 0 :=
  fun e => hn (by simpa using congrFun e l)

section aux_sym_6678
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : AuxStruct302 K A W}
  {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_1111 (hR : AuxStruct45 R) : AuxStruct45 fun I : aux_sym_87 dep => R (aux_sym_8248 p I) :=
  ⟨by simpa only [aux_lem_9788] using hR.zero,
    fun a b w w' h h' => by simpa only [aux_eq_lem_7971] using hR.add _ _ _ _ h h'⟩

theorem aux_lem_24785 (hp : (p : A) = 0) (hR : AuxStruct45 R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) :
    F.AuxNs427 (fun I => R (aux_sym_8248 p I)) (aux_sym_111 p dep c l i ν) := by
  intro I
  by_cases h0 : (aux_sym_111 p dep c l i ν).coeff I = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_182 c hp l i ν I h0; show _ ∈ F.G (R (aux_sym_8248 p I))
  rw [hz, hs, mul_comm (p ^ i), ← smul_eq_mul s, Pi.single_smul]
  exact F.aux_mem_lem_1420 (F.aux_lem_26 hR hν s) z

theorem coeff_finsupp_eq_lem_17 (hc : WittStruct2 p c) (hp : (p : A) = 0) (hR : AuxStruct45 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {l l' : ι} (hl : 0 < dep l) (i : ℕ) {i' : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (aux_sym_111 p dep c l' i' ν).coeff (Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) -
      (if l' = l ∧ i' = i then ν else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rw [coeff_finsupp_eq_lem_10 hc hp, sub_self]; exact zero_mem _
  rw [sub_zero]
  by_cases h0 : (aux_sym_111 p dep c l' i' ν).coeff (Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_182 c hp l' i' ν _ h0; rw [finsupp_eq_lem_124] at hs
  have hll : l' = l := by
    by_contra aux_sym_8036; have h1 := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' aux_sym_8036] at h1; exact aux_ne_zero_lem_663 i h1
  subst hll
  have hi : p ^ i = p ^ i' * s := by
    have h1 := congrFun hs l'; rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
  rw [hz]; rcases s with _ | _ | t
  · exact absurd (hi.trans (mul_zero _)) (aux_ne_zero_lem_663 i)
  · exact (h ⟨rfl, (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (hi.trans (mul_one _))).symm⟩).elim
  have aux_sym_5406 : ν ^ (t + 1) ∈ F.G (R (Pi.single l' (p ^ i' * (t + 1)))) := by
    have h1 := F.aux_lem_26 hR hν (t + 1); rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at h1
  rw [hi, mul_add, mul_one, Pi.single_add, pow_succ]
  exact F.aux_mem_lem_1420 (F.mul (fun w w' => hR' _ _ w w' (aux_ne_zero_lem_1186 (mul_ne_zero
    (aux_ne_zero_lem_663 _) t.succ_ne_zero)) (aux_ne_zero_lem_1186 (aux_ne_zero_lem_663 _))) aux_sym_5406 hν) z

theorem coeff_finsupp_eq_of_finset_lem_3 (hc : WittStruct2 p c) (hp : (p : A) = 0) (hR : AuxStruct45 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {α : Type} (s : Finset α) {L : α → ι} {e : α → ℕ} {ν : α → A}
    (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, aux_sym_111 p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have aux_sym_8385 := Submodule.sum_mem _ fun a (ha : a ∈ s) => coeff_finsupp_eq_lem_17 hc hp hR hR' hl i (hν a ha)
  rw [Finset.sum_sub_distrib] at aux_sym_8385
  have aux_sym_8200 := AuxStruct302.AuxNs427.coeff_sum_mem_of_mvpoly_lem_6 (P' := fun I => R' (aux_sym_8248 p I)) (aux_lem_1111 hR)
    (fun _ _ _ _ hI aux_sym_5952 => by rw [aux_eq_lem_7971]; exact hR' _ _ _ _ (aux_ne_zero_lem_603 hI) (aux_ne_zero_lem_603 aux_sym_5952))
    s (fun a ha => aux_lem_24785 (c := c) hp hR (hν a ha))
    (fun a ha => (aux_lem_4025 hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) (Finsupp.single_ne_zero.2 (aux_ne_zero_lem_663 i))
  rw [finsupp_eq_lem_124] at aux_sym_8200
  convert add_mem aux_sym_8200 aux_sym_8385 using 1; ring
end aux_sym_6678

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
