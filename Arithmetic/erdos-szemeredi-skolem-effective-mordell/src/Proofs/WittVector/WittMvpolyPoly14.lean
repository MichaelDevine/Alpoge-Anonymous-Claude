module
public import Proofs.WittVector.WittMvpolySubmodule12
public import Proofs.WittVector.WittMvpolyPolyEq10
public import Proofs.MvPolynomial.MvpolySubmoduleFinsetDefs

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def aux_sym_379 (l : ι) (k : ℕ) (h : k < dep l) : aux_sym_384 dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_lem_44 (l : ι) {k : ℕ} (h : k < dep l) : (aux_sym_3790 p dep A l).coeff k = X (aux_sym_379 l k h) := dite_eq_left h

omit [Fintype ι] [DecidableEq ι] in
theorem prod_mem_of_finset_lem_11 {α : Type} (s : Finset α) {T : α → AuxStruct4 A dep} (h : ∀ i ∈ s, AuxNs1793 p (T i)) :
    AuxNs1793 p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem eq_of_coeff_lem_11 {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    wittFinsetCoeffDef_4 c n ξ ν = wittFinsetCoeffDef_4 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_eq_lem_35 (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l).coeff k = X (aux_sym_379 l k hk) ^ p ^ i := by
  have hp' : (p : AuxStruct4 A dep) = 0 := by rw [← map_natCast (C : A →+* AuxStruct4 A dep), hp, map_zero]
  rw [aux_sym_3628.aux_decl_111, witt_coeff_eq_lem_25 hp', coeff_lem_44 l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem witt_ring_hom_eq_lem_2 {S : Type} [CommRing S] [Algebra A S] (φ : AuxStruct4 A dep →ₐ[A] S) (l : ι) (i : ℕ) (ν : A) :
    φ (aux_sym_111 p dep c l i ν) = wittFinsetCoeffDef_4 c (dep l)
      (WittVector.map (φ : AuxStruct4 A dep →+* S) (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l)) (algebraMap A S ν) := by
  have := witt_eq_of_ring_hom_lem_11 c (dep l) (φ : AuxStruct4 A dep →+* S) (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem witt_eq_lem_11 (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (wittDef_21 p A z) (aux_sym_111 p dep c l i ν) = wittFinsetCoeffDef_4 c (dep l) (z l : WittVector p A) ν := by
  rw [witt_ring_hom_eq_lem_2]
  refine eq_of_coeff_lem_11 (fun k hk => ?_) ν
  rw [WittVector.map_coeff, coeff_eq_lem_35 hp l i hk, RingHom.coe_coe, map_pow, aux_lem_23598,
    ← witt_coeff_eq_lem_25 hp]
  exact congrArg (·.coeff k) (witt_eq_lem_25 (p := p) (S := A) (z l) i)

theorem poly_coeff_eq_of_mvpoly_lem_17 {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz : (a.prod fun i k => (if i = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs : a = Finsupp.single v (a v) := by
        ext u
        by_cases hu : u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]

omit [Fintype ι] in
theorem coeff_finsupp_eq_lem_10 (hc : WittStruct2 p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) (ν : A) :
    (aux_sym_111 p dep c l i ν).coeff (Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) = ν := by
  rw [← poly_coeff_eq_of_mvpoly_lem_17, witt_ring_hom_eq_lem_2, finset_coeff_eq_of_witt_lem_2 hc.zero hl]
  · rw [WittVector.map_coeff, coeff_eq_lem_35 hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have : p ^ i ≠ p ^ i * s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (aux_ne_zero_lem_663 (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk' : k < dep l
    · have : aux_sym_379 l k hk' ≠ aux_sym_379 l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [coeff_eq_lem_35 hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (aux_ne_zero_lem_663 i)]
    · have hp' : (p : AuxStruct4 A dep) = 0 := by rw [← map_natCast (C : A →+* AuxStruct4 A dep), hp, map_zero]
      have h0 : (aux_sym_3790 p dep A l).coeff k =   0 := dite_eq_right hk'
      rw [aux_sym_3628.aux_decl_111, witt_coeff_eq_lem_25              hp', h0, zero_pow (aux_ne_zero_lem_663 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_lem_7971 (I J : aux_sym_87 dep) : aux_sym_8248 p (I + J) = aux_sym_8248 p I + aux_sym_8248 p J := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_9788 : aux_sym_8248 p (0 : aux_sym_87 dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_eq_lem_24 (v : aux_sym_384 dep) (e : ℕ) : aux_sym_8248 p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  funext l
  simp only [aux_sym_8248, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_eq_lem_124 {l : ι} (hl : 0 < dep l) (e : ℕ) : aux_sym_8248 p (Finsupp.single (aux_sym_379 l 0 hl) e) = Pi.single l e := by
  simpa [aux_sym_379] using finsupp_eq_lem_24 (p := p) (aux_sym_379 l 0 hl) e

omit [Fintype ι] in
theorem aux_ne_zero_lem_603 {I : aux_sym_87 dep} (hI : I ≠ 0) : aux_sym_8248 p I ≠ 0 := by
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, aux_eq_lem_7971, finsupp_eq_lem_24] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (aux_ne_zero_lem_663 _) aux_sym_6589

section aux_sym_6678
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : AuxStruct302 K A W} {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_1111 (hR : AuxStruct45 R) : AuxStruct45 fun I : aux_sym_87 dep => R (aux_sym_8248 p I) :=
  ⟨by rw [aux_lem_9788]; exact hR.zero, fun a b w w' h h' => by rw [aux_eq_lem_7971]; exact hR.add _ _ _ _ h h'⟩

theorem aux_lem_24785 (hp : (p : A) = 0) (hR : AuxStruct45 R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) : F.AuxNs427 (fun I => R (aux_sym_8248 p I)) (aux_sym_111 p dep c l i ν) := by
  intro I
  by_cases hI : (aux_sym_111 p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_182 c hp l i ν I hI
  have := F.aux_mem_lem_1420 (F.aux_lem_26 hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this

theorem coeff_finsupp_eq_lem_17 (hc : WittStruct2 p c) (hp : (p : A) = 0) (hR : AuxStruct45 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {l l' : ι} (hl : 0 < dep l)
    (i : ℕ) {i' : ℕ} {ν : A} (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (aux_sym_111 p dep c l' i' ν).coeff (Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) - (if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [coeff_finsupp_eq_lem_10 hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI : (aux_sym_111 p dep c l' i' ν).coeff (Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_182 c hp l' i' ν _ hI
  rw [finsupp_eq_lem_124] at hs
  have hll : l' = l := by
    by_contra aux_sym_8036
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' aux_sym_8036] at this
    exact aux_ne_zero_lem_663 i this
  subst hll
  have hi : p ^ i = p ^ i' * s := by simpa using congrFun hs l'
  have aux_sym_8036 : ∀ n : ℕ, n ≠ 0 → (Pi.single l' n : ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (aux_ne_zero_lem_663 i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.aux_mem_lem_1420 (F.mul (fun w w' => hR' _ _ w w' (aux_sym_8036 _ ?_) (aux_sym_8036 _ (aux_ne_zero_lem_663 _))) ?_ hν) z
    · exact mul_ne_zero (aux_ne_zero_lem_663 _) s.succ_ne_zero
    · have := F.aux_lem_26 hR hν (s + 1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this

theorem coeff_finsupp_eq_of_finset_lem_3 (hc : WittStruct2 p c) (hp : (p : A) = 0) (hR : AuxStruct45 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {α : Type} (s : Finset α)
    {L : α → ι} {e : α → ℕ} {ν : α → A} (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, aux_sym_111 p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h1 := AuxStruct302.AuxNs427.coeff_sum_mem_of_mvpoly_lem_6 (P' := fun I => R' (aux_sym_8248 p I)) (aux_lem_1111 hR)
    (fun I J w w' hI aux_sym_5952 h h' => by rw [aux_eq_lem_7971]; exact hR' _ _ _ _ (aux_ne_zero_lem_603 hI) (aux_ne_zero_lem_603 aux_sym_5952) h h') s
    (fun a ha => aux_lem_24785 (c := c) hp hR (hν a ha)) (fun a ha => (aux_lem_4025 hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (aux_sym_379 l 0 hl) (p ^ i)) (by simpa using aux_ne_zero_lem_663 (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha : a ∈ s) => coeff_finsupp_eq_lem_17 hc hp hR hR' hl i (hν a ha)
  rw [finsupp_eq_lem_124] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end aux_sym_6678

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
