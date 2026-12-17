module
public import Proofs.MvPolynomial.MvpolyMatrixDet7
public import Proofs.MvPolynomial.MvpolyMatrixFinset6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2236.MvpolyMatrixNs51

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype aux_sym_5167.AuxNs2876.AuxNs310 Matrix

variable {N m : ℕ}

def equations {κ : Type} (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N) :
    κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)
  | .inl j => map C (f j)
  | .inr i => X (b i) - C (X i)

def aux_sym_2690 {ν : Type} (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ) :
    Matrix (finsetFinsuppDef (Fin N) E) ((ν × finsetFinsuppDef (Fin N) D) ⊕ Unit) (MvPolynomial (Fin m) ℤ) :=
  fun e q => match q with
    | .inl q => (monomial (q.2 : Fin N →₀ ℕ) 1 * F q.1).coeff e
    | .inr _ => if (e : Fin N →₀ ℕ) = 0 then -1 else 0

theorem coeff_eq_of_mvpoly_ring_hom_lem {R : Type} [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R) (s e : Fin N →₀ ℕ)
    (a : R) (F : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) :
    (monomial s a * map φ F).coeff e = a * φ ((monomial s 1 * F).coeff e) := by
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> simp [coeff_map]

theorem coeff_sum_eq_zero_of_mvpoly_lem {ν R : Type} [Fintype ν] [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R)
    (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ)
    (v : (ν × finsetFinsuppDef (Fin N) D) ⊕ Unit → R) (e : finsetFinsuppDef (Fin N) E) :
    ((aux_sym_2690 F D E).map φ *ᵥ v) e = (∑ j, aux_sym_131 D (fun q => v (.inl q)) j * map φ (F j)).coeff e -
      if (e : Fin N →₀ ℕ) = 0 then v (.inr ()) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, aux_sym_2690, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, aux_sym_131, Finset.sum_mul, coeff_sum, coeff_eq_of_mvpoly_ring_hom_lem]
  split_ifs <;> simp [mul_comm, sub_eq_add_neg]

theorem coeff_eq_zero_lem_61 {R : Type} [CommRing R] {p q : MvPolynomial (Fin N) R} {D g : ℕ}
    (hp : ∀ s ∈ p.support, s ∈ finsetFinsuppDef (Fin N) D) (hq : q.totalDegree ≤ g) {e : Fin N →₀ ℕ}
    (he : e ∉ finsetFinsuppDef (Fin N) (D + g)) : (p * q).coeff e = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_contra h
  apply he
  have h1 := hp _ (mem_support_iff.2 (left_ne_zero_of_mul h))
  have h2 := mem_of_mvpoly_lem_73 hq (mem_support_iff.2 (right_ne_zero_of_mul h))
  rw [aux_iff_lem_180] at h1 h2 ⊢
  intro i
  have hx' : x.1 + x.2 = e := by simpa using hx
  rw [← hx', Finsupp.add_apply]
  exact Nat.add_le_add (h1 i) (h2 i)

theorem aux_mem_lem_111 {R ν : Type} [CommRing R] {D : ℕ} (c : ν × finsetFinsuppDef (Fin N) D → R) (j : ν) :
    ∀ s ∈ (aux_sym_131 D c j).support, s ∈ finsetFinsuppDef (Fin N) D := by
  intro s hs
  by_contra h
  apply mem_support_iff.1 hs
  simp only [aux_sym_131, coeff_sum, coeff_monomial]
  exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.2 fun ht => absurd (ht ▸ t.2) h

theorem mvpoly_le_lem_341 {R S σ : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

def aux_sym_137 : MvPolynomial (Fin m) ℤ →+* FractionRing (MvPolynomial (Fin m) ℚ) :=
  (algebraMap (MvPolynomial (Fin m) ℚ) _).comp (map (Int.castRingHom ℚ))

theorem aux_mem_lem_2571 {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N}
    {r : MvPolynomial (Fin m) ℚ} (hr0 : r ≠ 0) (hr : rename b r ∈ AuxNs2876.mvpolyIdealDef_4 ℚ f) :
    (1 : MvPolynomial (Fin N) (FractionRing (MvPolynomial (Fin m) ℚ))) ∈ Ideal.span (Set.range fun j =>
      map (aux_sym_137 (m := m)) (equations f b j)) := by
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set τ : Fin m → k := fun i => algebraMap (MvPolynomial (Fin m) ℚ) k (X i) with hτ
  set J := Ideal.span (Set.range fun j => map (aux_sym_137 (m := m)) (equations f b j))
  have hinr : ∀ i, X (b i) - C (τ i) ∈ J := fun i =>
    Ideal.subset_span ⟨.inr i, by simp [equations, aux_sym_137, τ] <;> rfl⟩
  have hind : ∀ p : MvPolynomial (Fin m) k, rename b p - C (aeval τ p) ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact J.add_mem hp hq
    | mul_X p i hp =>
      have : rename b (p * X i) - C (aeval τ (p * X i)) =
          (rename b p - C (aeval τ p)) * X (b i) + C (aeval τ p) * (X (b i) - C (τ i)) := by
        simp only [map_mul, rename_X, aeval_X]; ring
      rw [this]
      exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (hinr i))
  have h_step_23171 : map (algebraMap ℚ k) (rename b r) ∈ J := by
    have h1 := Ideal.mem_map_of_mem (map (algebraMap ℚ k) : MvPolynomial (Fin N) ℚ →+* _) hr
    rw [AuxNs2876.mvpolyIdealDef_4, Ideal.map_span] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨.inl j, ?_⟩
    show map aux_sym_137 (map C (f j)) = map (algebraMap ℚ k) (map (Int.castRingHom ℚ) (f j))
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    rw [RingHom.ext_int (aux_sym_137.comp C) ((algebraMap ℚ k).comp (Int.castRingHom ℚ))]
  have h_step_39992 : aeval τ r = algebraMap (MvPolynomial (Fin m) ℚ) k r := by
    have : (aeval τ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] k).toRingHom = algebraMap (MvPolynomial (Fin m) ℚ) k := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [eq_ratCast (algebraMap ℚ k), ← RingHom.comp_apply, eq_ratCast ((algebraMap _ k).comp C)]
      · simp [τ]
    exact DFunLike.congr_fun this r
  have aux_sym_8036 : aeval τ r ≠ 0 := by
    rw [h_step_39992]; exact fun h => hr0 (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k (by rw [h, map_zero]))
  have hC : C (aeval τ r) ∈ J := by
    have h2 := hind (map (algebraMap ℚ k) r)
    rw [aeval_map_algebraMap, ← map_rename] at h2
    have := J.sub_mem h_step_23171 h2
    rwa [sub_sub_cancel] at this
  have : (1 : MvPolynomial (Fin N) k) = C (aeval τ r)⁻¹ * C (aeval τ r) := by
    rw [← map_mul, inv_mul_cancel₀ aux_sym_8036, map_one]
  rw [this]
  exact J.mul_mem_left _ hC

theorem of_mvpoly_lem_66 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

theorem mvpoly_le_lem_23 {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g : ℕ}
    (hg : m ≤ g) (hf : ∀ j, aux_sym_388 g (f j)) (j : κ ⊕ Fin m) : (equations f b j).totalDegree ≤ g := by
  rcases j with j | i
  · exact (mvpoly_le_lem_341 _ _).trans (hf j).1
  · have h1 : (X (b i) - C (X i) : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have : 1 ≤ g := by have := i.2; omega
    exact h1.trans this

theorem aux_lem_1313 {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g D E : ℕ}
    (hf : ∀ j, aux_sym_388 g (f j)) (e : finsetFinsuppDef (Fin N) E) (q : ((κ ⊕ Fin m) × finsetFinsuppDef (Fin N) D) ⊕ Unit) :
    aux_sym_388 (g + 2) (aux_sym_2690 (equations f b) D E e q) := by
  have L := aux_lem_31905 (Fin m) (Fin m)
  have hC : ∀ (a : ℤ), a.natAbs ≤ 2 ^ g → aux_sym_388 (g + 2) (C a : MvPolynomial (Fin m) ℤ) := fun a ha =>
    of_mvpoly_lem_66 (by omega) ((L g g 0 0).2.2.2.1 a ha)
  have h0 : aux_sym_388 (g + 2) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 2) 0 0 0).2.1
  rcases q with ⟨j | i, s⟩ | _
  · simp only [aux_sym_2690, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_map]
      exact hC _ (coeff_le_of_mvpoly_lem_32 (hf j) _)
    · exact h0
  · simp only [aux_sym_2690, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_sub, coeff_X', coeff_C]
      have hX : aux_sym_388 (g + 1) (X i : MvPolynomial (Fin m) ℤ) := of_mvpoly_lem_66 (by omega) ((L 1 1 0 0).2.2.1 i)
      have h1 : aux_sym_388 (g + 1) (1 : MvPolynomial (Fin m) ℤ) := by
        have := (L (g + 1) (g + 1) 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using this
      have h_step_51736 : aux_sym_388 (g + 1) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 1) 0 0 0).2.1
      have hA : aux_sym_388 (g + 1) (if Finsupp.single (b i) 1 = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (1 : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      have hB : aux_sym_388 (g + 1) (if (0 : Fin N →₀ ℕ) = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (X i : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      rw [sub_eq_add_neg]
      exact (L (g + 1) (g + 1) _ _).2.2.2.2.2.1 hA ((L (g + 1) (g + 1) _ 0).2.2.2.2.1 hB)
    · exact h0
  · simp only [aux_sym_2690]
    split_ifs
    · simpa using hC (-1) (by simp [Nat.one_le_two_pow])
    · exact h0

theorem aux_sym_2227 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g N m c : ℕ} (h : N + m + c ≤ g) :
    m + (G g + g + 1) ^ N + ((c + m) * (G g + 1) ^ N + 1) ≤ G^[7] g := by
  have h1 : G g ≤ G^[1] g := le_rfl
  have hg1 : g ≤ G^[1] g := hG.aux_sym_582 1 g
  have h2 : G g + g ≤ G^[2] g := hG.aux_sym_266 h1 hg1
  have h3 : G g + g + 1 ≤ G^[3] g := (hG.aux_sym_117 _).trans_le (hG.aux_le_lem_6 h2)
  have hN : N ≤ G^[3] g := (by omega : N ≤ g).trans (hG.aux_sym_582 3 g)
  have h4 : (G g + g + 1) ^ N ≤ G^[4] g := hG.aux_sym_32 h3 hN
  have h_step_6129 : (G g + 1) ^ N ≤ G^[4] g := (Nat.pow_le_pow_left (by omega) N).trans h4
  have hc : c + m ≤ G^[4] g := (by omega : c + m ≤ g).trans (hG.aux_sym_582 4 g)
  have h5 : (c + m) * (G g + 1) ^ N ≤ G^[5] g := hG.aux_sym_351 hc h_step_6129
  have aux_sym_10106 : (c + m) * (G g + 1) ^ N + 1 ≤ G^[6] g := (hG.aux_sym_117 _).trans_le (hG.aux_le_lem_6 h5)
  have h_step_5302 : m + (G g + g + 1) ^ N ≤ G^[6] g :=
    hG.up (hG.aux_sym_266 ((by omega : m ≤ g).trans (hG.aux_sym_582 4 g)) h4) (by norm_num)
  exact hG.up (hG.aux_sym_266 h_step_5302 aux_sym_10106) (by norm_num)

public theorem aux_lem_28503 : mvpolyIdealCardDef_2 := by
  intro G hG lin g N m κ _ f b hcard hf ⟨r, hr0, hr⟩
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set F := equations f b with h_step_29193
  set aux_sym_3939 : κ ⊕ Fin m → MvPolynomial (Fin N) k := fun j => map (aux_sym_137 (m := m)) (F j) with h_step_40333
  have h_step_51916 : ∀ j, (F j).totalDegree ≤ g := mvpoly_le_lem_23 (by omega) hf
  have h_step_39180 : ∀ j, (aux_sym_3939 j).totalDegree ≤ g := fun j => (mvpoly_le_lem_341 _ _).trans (h_step_51916 j)
  obtain ⟨a, -, c, hc, h_step_41959⟩ := lin.2.2.2.2.1 g k (Fin N) (κ ⊕ Fin m) aux_sym_3939 1 1
    (by simp only [Fintype.card_fin, Fintype.card_sum]; omega) h_step_39180 (by simp)
    ⟨0, by simpa using aux_mem_lem_2571 hr0 hr⟩
  simp only [one_pow, mul_one, totalDegree_one, zero_add] at hc h_step_41959
  set D := G g with hD
  obtain ⟨⟨Q, hQ⟩, h_step_8600⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) (Finset.univ.biUnion fun j => (c j).support.image fun e => (c j).coeff e)
  have hint : ∀ j e, IsLocalization.IsInteger (MvPolynomial (Fin m) ℚ) (Q • (c j).coeff e) := by
    intro j e
    by_cases he : e ∈ (c j).support
    · exact h_step_8600 _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩)
    · rw [notMem_support_iff.1 he, smul_zero]; exact ⟨0, map_zero _⟩
  choose y hy using hint
  set c' : κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℚ) :=
    fun j => ∑ e ∈ (c j).support, monomial e (y j e) with hc'
  have h_step_23709 : ∀ j, (c' j).totalDegree ≤ D := by
    intro j
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    exact (le_totalDegree he).trans (h_step_41959 j)
  have h_step_26432 : ∀ j, map (algebraMap _ k) (c' j) = C (algebraMap _ k Q) * c j := by
    intro j
    conv_rhs => rw [← support_sum_monomial_coeff (c j)]
    simp only [hc', map_sum, map_monomial, Finset.mul_sum, C_mul_monomial, hy, Algebra.smul_def]
  have h_step_34492 : ∀ j, map (algebraMap _ k) (map (AuxNs2876.aux_sym_1546 ℚ) (F j)) = aux_sym_3939 j := by
    intro j
    simp only [h_step_40333, MvPolynomial.map_map]
    rfl
  have hident : ∑ j, c' j * map (AuxNs2876.aux_sym_1546 ℚ) (F j) = C Q := by
    apply map_injective _ (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k)
    simp only [map_sum, map_mul, h_step_26432, h_step_34492, map_C, mul_assoc, ← Finset.mul_sum, ← hc, mul_one]
  set v : ((κ ⊕ Fin m) × finsetFinsuppDef (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℚ :=
    fun q => match q with
      | .inl q => coeffDef_3 D c' q
      | .inr _ => Q with aux_sym_6589
  have h_step_756 : aux_sym_131 D (fun q => v (.inl q)) = c' := eq_of_mvpoly_lem_51 h_step_23709
  have aux_sym_5181 : (aux_sym_2690 F D (D + g)).map (AuxNs2876.aux_sym_1546 ℚ) *ᵥ v = 0 := by
    funext e
    rw [coeff_sum_eq_zero_of_mvpoly_lem, Pi.zero_apply, h_step_756, hident, coeff_C]
    split_ifs with h1 h2 h2
    · simp [aux_sym_6589]
    · exact absurd h1.symm h2
    · exact absurd h2 (Ne.symm h1)
    · simp
  have h_step_41736 : AuxNs2876.aux_sym_270 (G^[7] g) (aux_sym_2690 F D (D + g)) := by
    refine ⟨?_, fun e q => of_mvpoly_lem_66 ?_ (aux_lem_1313 hf e q)⟩
    · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, card_eq_lem_48,
        Fintype.card_unit]
      exact aux_sym_2227 hG hcard
    · exact (hG.aux_le_lem_2123 g).trans (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)
  obtain ⟨M', B, hB, hAB, h_step_55710⟩ := lin.1 (G^[7] g) (Fin m) _ _ (aux_sym_2690 F D (D + g)) h_step_41736
  obtain ⟨z, hz⟩ := h_step_55710 ℚ trivial (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit v aux_sym_5181
  have h_step_17208 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  obtain ⟨l, hl⟩ : ∃ l, B (.inr ()) l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h := congrFun hz (.inr ())
    simp [Matrix.mulVec, dotProduct, hcon, aux_sym_6589] at h
    exact h_step_17208 h.symm
  refine ⟨B (.inr ()) l, hl, of_mvpoly_lem_66 ?_ (hB.2 _ _), ?_⟩
  · rw [← Function.iterate_succ_apply' G 7 g]
    exact hG.aux_sym_3857 (by norm_num) le_rfl
  set w : ((κ ⊕ Fin m) × finsetFinsuppDef (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℤ := fun q => B q l with hw
  have h_step_4910 : ∀ e, (aux_sym_2690 F D (D + g) *ᵥ w) e = 0 := fun e => by
    have := congrFun (congrFun hAB e) l
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hw] using this
  set P := ∑ j, aux_sym_131 D (fun q => w (.inl q)) j * F j with h_step_45036
  have hP : P = C (w (.inr ())) := by
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_C]
    by_cases he : e ∈ finsetFinsuppDef (Fin N) (D + g)
    · have h1 := coeff_sum_eq_zero_of_mvpoly_lem (RingHom.id _) F D (D + g) w ⟨e, he⟩
      simp only [RingHom.coe_id, Matrix.map_id, MvPolynomial.map_id] at h1
      rw [h_step_4910] at h1
      have h2 := sub_eq_zero.1 h1.symm
      rw [← h_step_45036] at h2
      rw [h2]
      by_cases h0 : e = 0 <;> simp [h0, eq_comm]
    · have h0 : e ≠ 0 := fun h => he (h ▸ aux_iff_lem_180.2 fun i => Nat.zero_le _)
      rw [ite_eq_right_iff.2 fun h => absurd h.symm h0, h_step_45036, coeff_sum]
      exact Finset.sum_eq_zero fun j _ => coeff_eq_zero_lem_61 (aux_mem_lem_111 _ j) (h_step_51916 j) he
  let ψ : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ) →+* MvPolynomial (Fin N) ℤ :=
    eval₂Hom (rename b).toRingHom X
  have h_step_12616 : ∀ a, ψ (C a) = rename b a := fun a => eval₂Hom_C _ _ _
  have h_step_47212 : ∀ j, ψ (F (.inl j)) = f j := by
    intro j
    show eval₂ (rename b).toRingHom X (map C (f j)) = f j
    rw [eval₂_map, RingHom.ext_int ((rename b).toRingHom.comp C) C, eval₂_eta]
  have h_step_10311 : ∀ i, ψ (F (.inr i)) = 0 := by
    intro i
    show eval₂ (rename b).toRingHom X (X (b i) - C (X i)) = 0
    simp
  rw [← h_step_12616, ← hP, h_step_45036, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [map_mul]
  rcases j with j | i
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, (h_step_47212 j).symm⟩)
  · rw [h_step_10311 i, mul_zero]; exact zero_mem _

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2236.MvpolyMatrixNs51
