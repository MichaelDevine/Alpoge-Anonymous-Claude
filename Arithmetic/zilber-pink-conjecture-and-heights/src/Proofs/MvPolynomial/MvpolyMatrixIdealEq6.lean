import Proofs.MvPolynomial.MvpolyPolyMatrix172

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A AuxStruct54
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct9)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {M L L' : ℕ} {α : aux_sym_5046 D.n ℚ} {κ : aux_sym_5046 D.n (aux_sym_1633 p)}
  {y : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n}

theorem aux_eq_lem_1647 {a : aux_sym_9729 e L} {ξ E i f} (c : AuxStruct9 a i f) (u : a.aux_sym_7508 ξ y E) : ξ (f i) = 1 :=
  Subtype.ext (((c _ _ _ u).2 i).trans (div_self (c _ _ _ u).1.2.1))
theorem aux_eq_lem_15897 {a : aux_sym_9729 e L} {b : aux_sym_9729 e L'} {ξ aux_sym_444 E E' i f i' f'} (g : γ ∈ D.aux_sym_5807 3) (c : AuxStruct9 a i f) (c' : AuxStruct9 b i' f')
    (u : a.aux_sym_7508 ξ y E) (u' : b.aux_sym_7508 aux_sym_444 (aux_sym_47 γ y) E') (l l') : ξ (f l) * aux_sym_444 (f' l') = ξ (f l') * aux_sym_444 (f' l) := by
  obtain ⟨s, -, h⟩ := ((𝒞.base 3 three_pos dvd_rfl).1.sep y (aux_mem_lem_249 (aux_lem_8419 u)) _ (aux_mem_lem_249 (aux_lem_8419 u'))).2 ⟨γ, g, rfl⟩
  refine Subtype.ext (show (ξ (f l) : ℂ) * aux_sym_444 (f' l') = ξ (f l') * aux_sym_444 (f' l) from ?_)
  rw [(c _ _ _ u).2, (c _ _ _ u).2, (c' _ _ _ u').2, (c' _ _ _ u').2]
  ring_nf
  rw [congrFun h l, congrFun h l', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
theorem aux_sym_9983 (h3 : 3 < p) (l : 3 ∣ L) {a b : aux_sym_9729 e L} {ξ aux_sym_444 Γ} (k : κ ∈ aux_sym_8795 D p 3) (t : AuxNs2322 e 0 a b κ α y ξ aux_sym_444 Γ) :
    ∃ γ ∈ D.aux_sym_5807 3, α = aux_sym_5088 γ :=
  aux_lem_24660 t.1 (Nat.coprime_one_left p) three_pos (aux_sym_10146 h3) (aux_mem_lem_856 t.1 (aux_lem_19064 three_pos (aux_lem_30736 (aux_lem_7756 l t.2.1) (by
    rw [aux_eq_lem_7028]; exact k.2.1))))
theorem aux_sym_3679 (h3 : 3 < p) (c : M.Coprime p) {a : aux_sym_9729 e (3 * M)} {ξ aux_sym_444 E E'} (g : γ ∈ D.aux_sym_5807 3) (u : a.aux_sym_7508 ξ y E)
    (u' : a.aux_sym_7508 aux_sym_444 (aux_sym_47 γ y) E') (n : aux_sym_2934 ξ aux_sym_444) : γ ∈ D.aux_sym_5807 (3 * M) ∧ ξ = aux_sym_444 ∧ E' * aux_decl_38 (aux_sym_5088 γ) = E := by
  have g' := (((e.aux_sym_9828.aux_sym_8097 M 0 c).1 y y (aux_lem_31002 (aux_lem_8419 u))).2 γ g (aux_lem_32588 (aux_lem_23106 u u' n))).1
  have v := aux_lem_19496 g' u'
  obtain rfl := ((a.aux_sym_8326 ξ y E u y).1 (aux_lem_31002 (aux_lem_8419 u))).unique ⟨⟨E, u⟩, aux_sym_2934.aux_sym_169⟩ ⟨⟨_, v⟩, n⟩
  exact ⟨g', rfl, aux_sym_9219 h3 (dvd_mul_right _ _) v u⟩
theorem of_ring_hom_lem_35 {R : Type} [CommRing R] {ξ aux_sym_444 : R →+* e.w.V} (h : ∀ s, (p : e.w.V) ∣ ξ s - aux_sym_444 s) : aux_sym_2934 ξ aux_sym_444 := fun s => by
  obtain ⟨w, h⟩ := h s
  rw [show (ξ s - aux_sym_444 s : ℂ) = p * w from congrArg Subtype.val h, map_mul]
  exact (mul_le_of_le_one_right' (e.w.V.valuation_le_one w)).trans_lt e.w.lt
theorem ring_hom_sum_exists_lem (aux_sym_2 : ringHomSumDef) {a : aux_sym_9729 e L} (m : a ∈ e.𝒜 L) {i f} (c : AuxStruct9 a i f) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ (T : Type) [CommRing T] (x x' : a.R →+* T), (∀ j, (p : T) ∣ x (f j) - x' (f j)) →
      ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s) := by
  obtain ⟨h, hm, aux_sym_4369⟩ := e.fld_1150.eta L a m i f c
  obtain ⟨n, b, b', s1, k⟩ := aux_sym_2 _ _ _ aux_sym_4369
  choose u hu using fun l => Ideal.Quotient.mk_surjective (b l)
  choose u' hu' using fun l => Ideal.Quotient.mk_surjective (b' l)
  refine ⟨n, u, u', mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simp only [map_sum, map_mul, hu, hu', s1, map_one])),
    fun T _ x x' o s => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  let q := fun x : a.R →+* T => Ideal.quotientMap (aux_sym_6695 p T) x (aux_sym_6671.aux_sym_6522.aux_le_lem x)
  have r : (Set.range fun j => Ideal.Quotient.mk (aux_sym_6695 p a.R) (f j)) ⊆ ↑((q x).eqLocus (q x')) := by
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq.2 (mem_span_singleton.2 (o j))
  have r' : q x h⁻¹.1 = q x' h⁻¹.1 := left_inv_eq_right_inv (a := q x h.1) (by rw [← map_mul, h.inv_mul, map_one]) (by
    rw [show q x h.1 = q x' h.1 from Subring.closure_le.2 r hm, ← map_mul, h.mul_inv, map_one])
  have := k _ (q x) (q x') (RingHom.ext fun z => Subring.closure_le.2 (Set.insert_subset r' r) z.2) (Ideal.Quotient.mk _ s)
  simp only [← hu, ← hu', q, Ideal.quotientMap_mk] at this
  simp only [map_mul, map_sum, map_sub, this]
theorem sum_of_local_ring_ring_hom_lem {R T : Type} [CommRing R] [CommRing T] [IsLocalRing T] {n : ℕ} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1)
    {x x' : R →+* T} (k : ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s)) :
    (p : T) ∣ ∑ l, x (u l) * x' (u' l) ∨ ∀ s, (p : T) ∣ x s - x' s := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (∑ l, x (u l) * x' (u' l))).symm.imp (fun v => v.dvd_mul_right.1 ?_)
    fun v s => v.dvd_mul_left.1 (k s)
  convert dvd_sub (Finset.dvd_sum (s := Finset.univ) fun l _ => (k (u' l)).mul_left (x (u l)))
    ((of_ring_hom_lem_150 x h).mul_left (∑ l, x (u l) * x' (u' l))) using 1
  generalize hε : ∑ l, x (u l) * x' (u' l) = ε
  simp only [mul_left_comm _ ε, ← Finset.mul_sum, mul_sub (x _), Finset.sum_sub_distrib, hε, map_sub, map_sum, map_mul, map_one]
  ring
theorem aux_lem_26149 (aux_sym_2 : ringHomSumDef) (h3 : 3 < p) (c : M.Coprime p) {a : aux_sym_9729 e (3 * M)} (m : a ∈ e.𝒜 _) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ γ ∈ D.aux_sym_5807 3, ∀ ξ aux_sym_444 y E E', a.aux_sym_7508 ξ y E → a.aux_sym_7508 aux_sym_444 (aux_sym_47 γ y) E' →
      (p : e.w.V) ∣ ∑ l, ξ (u l) * aux_sym_444 (u' l) ∨ γ ∈ D.aux_sym_5807 (3 * M) ∧ ξ = aux_sym_444 ∧ E' * aux_decl_38 (aux_sym_5088 γ) = E := by
  obtain ⟨i, f, o, -⟩ := e.fld_1150.fn _ a m
  obtain ⟨n, u, u', h, k⟩ := ring_hom_sum_exists_lem aux_sym_2 m o
  refine ⟨n, u, u', h, fun γ g ξ aux_sym_444 y E E' v v' => (sum_of_local_ring_ring_hom_lem h (k _ ξ aux_sym_444 fun j => ?_)).imp_right fun w => aux_sym_3679 h3 c g v v' (of_ring_hom_lem_35 w)⟩
  have := aux_eq_lem_15897 g o o v v' j i
  rw [aux_eq_lem_1647 o v, aux_eq_lem_1647 o v', mul_one, one_mul] at this
  rw [this, sub_self]
  exact dvd_zero _

theorem aux_decl_321 (aux_sym_2 : ringHomSumDef) : auxDef_13919 := aux_decl_580 fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (aux_lem_465 pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ aux_sym_444 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := aux_sym_9983 h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, aux_eq_lem_15897 g o o' u (aux_eq_lem_2869 γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := aux_lem_26149 aux_sym_2 h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, normDef_41 (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => aux_lem_465 pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ aux_sym_444 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := aux_sym_9983 h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ aux_sym_444 y E E' o (aux_eq_lem_2869 γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (eq_of_complex_lem_511 o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (aux_lem_30736 (aux_lem_4726 t) (of_prime_lem_170 g' aux_decl_168)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim

end aux_sym_6671.aux_sym_6390
