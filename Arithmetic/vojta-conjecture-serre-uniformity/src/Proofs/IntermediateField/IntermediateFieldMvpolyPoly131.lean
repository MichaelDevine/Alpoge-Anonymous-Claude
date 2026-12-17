module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial

namespace AuxNs847

section h_step_23099

variable {σ : Type}

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem aux_sym_413 : aux_sym_388 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) ≤ 2 ^ 0
  rw [aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.mvpoly_eq_lem_190]; rfl

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_lem_10125]; norm_num

theorem aux_lem_16499 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact hP.1, ?_⟩
  change aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (-P) ≤ 2 ^ g
  rw [aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.eq_of_mvpoly_lem_133]; exact hP.2

theorem aux_lem_8754 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.le_of_mvpoly_lem_131 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem prod_of_mvpoly_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {a : ℕ} (hf : ∀ i ∈ s, aux_sym_388 a (f i)) :
    aux_sym_388 (s.card * a) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_413
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact aux_lem_8754 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem aux_lem_9332 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (k : ℕ) : aux_sym_388 (k * a) (P ^ k) := by
  simpa using prod_of_mvpoly_lem_2 (Finset.range k) (fun _ => P) fun _ _ => hP

theorem coeff_sum_lem_4 {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) (j : ℕ) :
    (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)).coeff j = if h : j < d then b ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩
      (fun k _ hk => ite_eq_right_iff.2 fun e => (hk (Fin.ext e.symm)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun e => (h (by rw [e]; exact k.2)).elim

theorem poly_sum_of_mvpoly_lem {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, aux_sym_388 g (b k)) :
    AuxNs4315 g (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (k.2.le.trans hd)), fun j => ?_⟩
  rw [coeff_sum_lem_4]
  split_ifs
  · exact hb _
  · exact mvpoly_lem_83 g

theorem poly_sum_of_mvpoly_lem_3 {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, aux_sym_388 g (b k)) :
    AuxNs4315 g (Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using hd) (poly_sum_of_mvpoly_lem b hd hb).1),
    fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_sum_lem_4]
  split_ifs with h₁ h₂
  · omega
  · simpa using aux_sym_6714 (Nat.zero_le g) aux_sym_413
  · simpa using aux_lem_16499 (hb _)
  · simpa using mvpoly_lem_83 g

end h_step_23099

section h_step_47625

variable {G : ℕ → ℕ}

theorem aux_le_lem_22 (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem aux_sym_3857 (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact aux_le_lem_22 hG _)

theorem aux_lem_192 (hG : aux_sym_8606 G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem aux_le_lem_8443 (hG : aux_sym_8606 G) (n : ℕ) : n + n * n + n * n * n ≤ G n := by
  refine le_trans ?_ (hG.2 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n + n * n + n * n * n ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_9331 (hG : aux_sym_8606 G) {n i : ℕ} (b : ℕ) (hn : n ≤ G^[i] b) :
    n + n * n + n * n * n ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by gcongr) (aux_le_lem_8443 hG _)

end h_step_47625

section Algebra

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

theorem aux_lem_24792 {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]
    (B : IntermediateField ℚ K) (h : ∀ a : A, algebraMap A K a ∈ B) (hinj : Function.Injective (algebraMap A K))
    {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : A →+* B := (algebraMap A K).codRestrict B h
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem aux_lem_23924 (X : AuxStruct16) {γ : Type} (c : γ → X.K) (hc : X.κ = gen c) (x : X.K) :
    IsAlgebraic (gen (Sum.elim c X.T)) x := by
  have hκ : X.κ ≤ gen (Sum.elim c X.T) := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  have := X.basis.isAlgebraic_field
  have hx : IsAlgebraic (IntermediateField.adjoin X.κ (Set.range X.T)) x := Algebra.IsAlgebraic.isAlgebraic x
  have hle : IntermediateField.adjoin X.κ (Set.range X.T) ≤ IntermediateField.extendScalars hκ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.mem_extendScalars hκ).2 (IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩)
  exact aux_lem_24792 _ (fun a => (IntermediateField.mem_extendScalars hκ).1 (hle a.2))
    (algebraMap (IntermediateField.adjoin X.κ (Set.range X.T)) X.K).injective hx

theorem submodule_mem_of_intermediate_field_lem {L K : Type*} [Field L] [Field K] [Algebra L K] {t x : K} (ht : IsAlgebraic L t) {n : ℕ}
    (hn : (minpoly L t).natDegree ≤ n) (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ Submodule.span L (Set.range fun k : Fin n => t ^ (k : ℕ)) := by
  have hx' : x ∈ Algebra.adjoin L {t} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have hint := ht.isIntegral
  have hlt : (p %ₘ minpoly L t).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint)
      (fun h => by simpa [h] using minpoly.natDegree_pos hint)).trans_le hn
  change Polynomial.aeval t p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L t),
    Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simpa using hi

theorem intermediate_field_alg_hom_eq_lem_2 {L K : Type*} [Field L] [Field K] [Algebra L K] (δ : L) (hδ : δ ≠ 0) (t : K) :
    IntermediateField.adjoin L {algebraMap L K δ * t} = IntermediateField.adjoin L {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ δ) (IntermediateField.mem_adjoin_simple_self L t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin L {algebraMap L K δ * t}) δ⁻¹)
      (IntermediateField.mem_adjoin_simple_self L (algebraMap L K δ * t))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul] at h

end Algebra

section Evaluation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def intermediateFieldMvpolyRingHomDef : MvPolynomial (γ ⊕ ι) ℤ →+* gen (Sum.elim c x) :=
  eval₂Hom (Int.castRingHom _) fun i => ⟨Sum.elim c x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem alg_hom_eq_of_mvpoly_lem_12 (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (gen (Sum.elim c x)) K (intermediateFieldMvpolyRingHomDef c x P) = aux_sym_636 c x P := by
  change algebraMap _ K (MvPolynomial.eval₂ _ _ P) = _
  have h : (algebraMap (gen (Sum.elim c x)) K).comp (Int.castRingHom (gen (Sum.elim c x))) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [eval₂_comp_left, h]
  rfl

omit [CharZero K] in
theorem aeval_eq_of_mvpoly_lem_60 (P : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_636 c x P = aeval (Sum.elim c x) P := by
  rw [aux_sym_636, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aux_sym_9346 (t : K) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_14 c x t a = Polynomial.aeval t (a.map (intermediateFieldMvpolyRingHomDef c x)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (gen (Sum.elim c x)) K).comp (intermediateFieldMvpolyRingHomDef c x) = aux_sym_636 c x from
      RingHom.ext (alg_hom_eq_of_mvpoly_lem_12 c x)]
  rfl

end Evaluation

section AuxNs6858

variable {G : ℕ → ℕ}

theorem aux_lem_31385 (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {N : ℕ} {t : E.K} (ht : aux_sym_9536 N E.y t) {k : ℕ}
    (hk : k ≤ N) : aux_sym_9536 (G N) E.y (t ^ k) :=
  (hR E N Unit).1 (fun _ => t) (t ^ k) (fun _ => ht)
    ⟨X () ^ k, 1, aux_sym_6714 (by simpa using hk) (aux_lem_9332 (mvpoly_lem_226 ()) k),
      aux_sym_6714 (Nat.zero_le N) aux_sym_413, by simp, by simp⟩

theorem aeval_of_mvpoly_lem_77 (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {N : ℕ} {ι : Type} (v : ι → E.K)
    (aux_sym_6589 : ∀ i, aux_sym_9536 N E.y (v i)) {P : MvPolynomial ι ℤ} (hP : aux_sym_388 N P) :
    aux_sym_9536 (G N) E.y (aeval v P) :=
  (hR E N ι).1 v _ aux_sym_6589 ⟨P, 1, hP, aux_sym_6714 (Nat.zero_le N) aux_sym_413, by simp, by simp⟩

theorem mvpoly_aeval_ne_zero_of_submodule_lem_2 (hG : aux_sym_8606 G) (hSp : AuxNs32.Span G) (hQ : AuxNs32.Quot G) (E : AuxNs1828) {N : ℕ} {γ : Type}
    [Fintype γ] (v : γ → E.K) {n : ℕ} (z : Fin n → E.K) (x : E.K) (aux_sym_6589 : E.AuxStruct302 N v) (hz : E.AuxStruct302 N z)
    (hx : aux_sym_9536 N E.y x) (hmem : x ∈ Submodule.span (gen v) (Set.range z)) :
    ∃ (a : Fin n → E.K) (p q : Fin n → MvPolynomial γ ℤ), x = ∑ k, a k * z k ∧ ∀ k, aux_sym_388 (G (G N)) (p k) ∧
      aux_sym_388 (G (G N)) (q k) ∧ aeval v (q k) ≠ 0 ∧ aeval v (q k) * a k = aeval v (p k) := by
  obtain ⟨a, ha, rfl⟩ := hSp E N γ (Fin n) v z x aux_sym_6589 hz hx hmem
  have h := aux_le_lem_22 hG N
  have hv' : E.AuxStruct302 (G N) v := ⟨aux_sym_6589.1.trans h, aux_sym_6589.2.1.trans h, fun l => aux_sym_10705 h (aux_sym_6589.2.2 l)⟩
  have hq : ∀ k, AuxNs6360 (G (G N)) v (a k) := fun k => hQ E (G N) γ v (a k) hv' (ha k).2 (ha k).1
  choose p q hpq using hq
  exact ⟨a, p, q, rfl, hpq⟩

end AuxNs6858

theorem finset_aeval_eq_of_mvpoly_lem_2 {K : Type} [CommRing K] {γ : Type} {n : ℕ} (v : γ → K) (a : Fin n → K)
    (p q : Fin n → MvPolynomial γ ℤ) (h : ∀ k, aeval v (q k) * a k = aeval v (p k)) (k : Fin n) :
    aeval v (p k * ∏ i ∈ Finset.univ.erase k, q i) = aeval v (∏ i, q i) * a k := by
  rw [map_mul, ← h k, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  ring

theorem aux_lem_5768 {γ : Type} {n m : ℕ} (p q : Fin n → MvPolynomial γ ℤ) (hp : ∀ k, aux_sym_388 m (p k))
    (hq : ∀ k, aux_sym_388 m (q k)) (k : Fin n) : aux_sym_388 (m + n * m) (p k * ∏ i ∈ Finset.univ.erase k, q i) :=
  aux_sym_6714 (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simp))) _)
    (aux_lem_8754 (hp k) (prod_of_mvpoly_lem_2 _ _ fun i _ => hq i))

theorem aux_lem_10308 {γ : Type} {n m : ℕ} (q : Fin n → MvPolynomial γ ℤ) (hq : ∀ k, aux_sym_388 m (q k)) :
    aux_sym_388 (n * m) (∏ k, q k) := by
  simpa using prod_of_mvpoly_lem_2 Finset.univ q fun k _ => hq k

end AuxNs847

open AuxNs847 in
theorem aux_lem_23329 : AuxNs847 := by
  intro G G' hL h_step_4500 g X τ γ ι _ _ _ y c w hS
  obtain ⟨hG, hG'⟩ := hL
  obtain ⟨h_step_32240, hR, -, -, hQ, hSp, -, -, -, -, -, h_step_50477⟩ := h_step_4500
  classical
  let E : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hcard := hS.card_le
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => aux_sym_3857 hG h g
  have h0 : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have h_step_14040 : ∀ i, aux_sym_9536 g y (Sum.elim c X.T i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have h_step_53281 : ∀ N, g ≤ N → E.AuxStruct302 N (Sum.elim c X.T) := fun N h =>
    ⟨by show Fintype.card τ ≤ N; omega, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => aux_sym_10705 h (h_step_14040 i)⟩
  obtain ⟨h_step_41793, -, h_step_46397, h_step_11667, hd, h_step_5237⟩ := h_step_50477 E g (γ ⊕ Fin X.s) ι (Sum.elim c X.T) w (h_step_53281 g le_rfl)
    ⟨by show Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩ fun l => aux_lem_23924 X c hS.base (w l)
  obtain ⟨d, h_step_42880⟩ : ∃ d, (minpoly (gen (Sum.elim c X.T)) h_step_41793).natDegree = d := ⟨_, rfl⟩
  rw [h_step_42880] at hd
  have aux_sym_1538 : d ≤ G^[1] g := hd
  have h_step_2597 : aux_sym_9536 (G^[1] g) y h_step_41793 := h_step_46397
  have h_step_13362 : ∀ k ≤ d, aux_sym_9536 (G^[2] g) y (h_step_41793 ^ k) := fun k hk =>
    aux_lem_31385 hR E h_step_2597 (hk.trans aux_sym_1538)
  have h_step_27533 : h_step_41793 ^ d ∈ Submodule.span (gen (Sum.elim c X.T)) (Set.range fun k : Fin d => h_step_41793 ^ (k : ℕ)) :=
    submodule_mem_of_intermediate_field_lem h_step_11667 h_step_42880.le (pow_mem (IntermediateField.mem_adjoin_simple_self _ h_step_41793) d)
  have h12 : G^[1] g ≤ G^[2] g := it (by norm_num)
  obtain ⟨a, p, q, hsum, hpq⟩ := mvpoly_aeval_ne_zero_of_submodule_lem_2 hG hSp hQ E (N := G^[2] g) (Sum.elim c X.T)
    (fun k : Fin d => h_step_41793 ^ (k : ℕ)) (h_step_41793 ^ d) (h_step_53281 _ (h0 2))
    ⟨by show Fintype.card τ ≤ _; have := h0 2; omega, by simp only [Fintype.card_fin]; omega,
      fun k => h_step_13362 k k.2.le⟩ (h_step_13362 d le_rfl) h_step_27533
  have hp : ∀ k, aux_sym_388 (G^[4] g) (p k) := fun k => (hpq k).1
  have hq : ∀ k, aux_sym_388 (G^[4] g) (q k) := fun k => (hpq k).2.1
  have hdm : d ≤ G^[4] g := aux_sym_1538.trans (it (by norm_num))
  have h_step_32201 : G^[4] g + G^[4] g * G^[4] g + G^[4] g * G^[4] g * G^[4] g ≤ G^[5] g :=
    aux_le_lem_9331 hG g le_rfl
  have h1 : d * G^[4] g ≤ G^[4] g * G^[4] g := Nat.mul_le_mul_right _ hdm
  obtain ⟨b, hb⟩ : ∃ b : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      ∀ k, b k = p k * (∏ i ∈ Finset.univ.erase k, q i) * (∏ i, q i) ^ (d - 1 - (k : ℕ)) := ⟨_, fun _ => rfl⟩
  have h_step_51704 : ∀ k, aux_sym_388 (G^[5] g) (b k) := by
    intro k
    rw [hb k]
    refine aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_5768 p q hp hq k) (aux_lem_9332 (aux_lem_10308 q hq) (d - 1 - k)))
    have h2 : (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * G^[4] g * G^[4] g := by
      calc (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * (G^[4] g * G^[4] g) := Nat.mul_le_mul (by omega) h1
        _ = _ := by ring
    omega
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have h_step_39649 : AuxNs4315 (G^[5] g) W := hW ▸ poly_sum_of_mvpoly_lem_3 b (aux_sym_1538.trans (it (by norm_num))) h_step_51704
  have h_step_16 : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt b
  have h_step_35340 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b)
  have h_step_17208 : aux_sym_636 c X.T (∏ i, q i) ≠ 0 := by
    rw [aeval_eq_of_mvpoly_lem_60, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hpq k).2.2.1
  obtain ⟨ϑ, aux_sym_4395⟩ : ∃ ϑ, ϑ = aux_sym_636 c X.T (∏ i, q i) * h_step_41793 := ⟨_, rfl⟩
  have hδ : aux_sym_9536 (G^[6] g) y (aux_sym_636 c X.T (∏ i, q i)) := by
    rw [aeval_eq_of_mvpoly_lem_60]
    exact aeval_of_mvpoly_lem_77 hR E (N := G^[5] g) _ (fun i => aux_sym_10705 (h0 5) (h_step_14040 i))
      (aux_sym_6714 (by omega) (aux_lem_10308 q hq))
  have h_step_7856 : aux_sym_9536 (G^[7] g) y ϑ := by
    rw [aux_sym_4395]
    exact (h_step_32240 E (G^[6] g) _ _ hδ (aux_sym_10705 (it (by norm_num)) h_step_2597)).2.1
  have aux_sym_5406 : ∀ k ≤ d, aux_sym_9536 (G^[8] g) y (ϑ ^ k) := fun k hk =>
    aux_lem_31385 hR E h_step_7856 (hk.trans (aux_sym_1538.trans (it (by norm_num))))
  have h_step_28397 : IsIntegral (gen (Sum.elim c X.T)) h_step_41793 := h_step_11667.isIntegral
  have h_step_10019 : IsAlgebraic (gen (Sum.elim c X.T)) ϑ := aux_lem_23924 X c hS.base ϑ
  have h_step_33611 := h_step_10019.isIntegral
  have h_step_10737 : intermediateFieldMvpolyRingHomDef c X.T (∏ i, q i) ≠ 0 := fun h => h_step_17208 (by rw [← alg_hom_eq_of_mvpoly_lem_12, h, map_zero])
  have hadj : IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} =
      IntermediateField.adjoin (gen (Sum.elim c X.T)) {h_step_41793} := by
    rw [aux_sym_4395, ← alg_hom_eq_of_mvpoly_lem_12]
    exact intermediate_field_alg_hom_eq_lem_2 _ h_step_10737 h_step_41793
  have aux_sym_8921 : (minpoly (gen (Sum.elim c X.T)) ϑ).natDegree = d := by
    rw [← h_step_42880, ← IntermediateField.adjoin.finrank h_step_33611, ← IntermediateField.adjoin.finrank h_step_28397, hadj]
  have htop : ∀ x : X.K, x ∈ IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} := by
    intro x
    rw [hadj]
    have hle : gen (Sum.elim c w) ≤
        (IntermediateField.adjoin (gen (Sum.elim c X.T)) {h_step_41793}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | l, rfl⟩
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.algebraMap_mem _
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨.inl j, rfl⟩⟩ : gen (Sum.elim c X.T)))
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (h_step_5237 l)
    have hx : x ∈ gen (Sum.elim c w) := by
      rw [hS.top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have h_step_30850 : mvpolyPolyEvalDef_14 c X.T ϑ W = 0 := by
    have h_step_12338 : ∀ k : Fin d, aux_sym_636 c X.T (b k) * ϑ ^ (k : ℕ) =
        aux_sym_636 c X.T (∏ i, q i) ^ d * (a k * h_step_41793 ^ (k : ℕ)) := by
      intro k
      have hk := k.2
      have hnum : aux_sym_636 c X.T (p k * ∏ i ∈ Finset.univ.erase k, q i) = aux_sym_636 c X.T (∏ i, q i) * a k := by
        rw [aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_60]
        exact finset_aeval_eq_of_mvpoly_lem_2 _ a p q (fun k => (hpq k).2.2.2) k
      rw [hb k, map_mul (aux_sym_636 c X.T) (p k * ∏ i ∈ Finset.univ.erase k, q i), hnum, map_pow, aux_sym_4395, mul_pow]
      calc _ = aux_sym_636 c X.T (∏ i, q i) ^ (1 + (d - 1 - (k : ℕ)) + k) * (a k * h_step_41793 ^ (k : ℕ)) := by ring
        _ = _ := by rw [show 1 + (d - 1 - (k : ℕ)) + k = d by omega]
    rw [hW]
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [Finset.sum_congr rfl fun k _ => h_step_12338 k, ← Finset.mul_sum, ← hsum, aux_sym_4395, mul_pow, sub_self]
  have h_step_13175 : (W.map (intermediateFieldMvpolyRingHomDef c X.T)).natDegree = d := by
    rw [h_step_35340.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some h_step_16]
  have h_step_22514 : W.map (intermediateFieldMvpolyRingHomDef c X.T) = minpoly (gen (Sum.elim c X.T)) ϑ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_step_33611) (h_step_35340.map _)
      (minpoly.dvd _ _ (by rw [← aux_sym_9346]; exact h_step_30850)) (by rw [h_step_13175, aux_sym_8921])
  have h5 : G^[5] g ≤ G' g := (it (by norm_num)).trans (hG' g)
  refine ⟨ϑ, W, aux_sym_10705 ((it (by norm_num)).trans (hG' g)) h_step_7856,
    ⟨h_step_39649.1.trans h5, fun k => aux_sym_6714 h5 (h_step_39649.2 k)⟩, h_step_35340, h_step_30850, ?_, ?_, ?_⟩
  · rw [aux_sym_9346, ← Polynomial.derivative_map, h_step_22514]
    exact (minpoly.irreducible h_step_33611).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro a' ha' ha0 k
    by_contra aux_sym_8036
    have aux_sym_5060 : a'.map (intermediateFieldMvpolyRingHomDef c X.T) ≠ 0 := fun h => aux_sym_8036 (by
      rw [← alg_hom_eq_of_mvpoly_lem_12, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero])
    have hle := minpoly.degree_le_of_ne_zero _ ϑ aux_sym_5060 (by rw [← aux_sym_9346]; exact ha0)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero h_step_33611), aux_sym_8921] at hle
    exact lt_irrefl _ ((hle.trans Polynomial.degree_map_le).trans_lt (ha'.trans_eq h_step_16))
  · intro g' hg' x hx
    have it' : ∀ {i j : ℕ}, i ≤ j → G^[i] g' ≤ G^[j] g' := fun h => aux_sym_3857 hG h g'
    have h_step_51736 : ∀ i, g' ≤ G^[i] g' := fun i => it' (Nat.zero_le i)
    have hgg : ∀ i, G^[i] g ≤ G^[i] g' := fun i => aux_lem_192 hG i hg'
    have h_step_44779 : d ≤ G^[8] g' := aux_sym_1538.trans ((it (by norm_num)).trans (hgg 8))
    obtain ⟨a₂, p₂, q₂, h_step_11829, h_step_17127⟩ := mvpoly_aeval_ne_zero_of_submodule_lem_2 hG hSp hQ E (N := G^[8] g') (Sum.elim c X.T)
      (fun k : Fin d => ϑ ^ (k : ℕ)) x (h_step_53281 _ (hg'.trans (h_step_51736 8)))
      ⟨by show Fintype.card τ ≤ _; have := h_step_51736 8; omega, by simp only [Fintype.card_fin]; omega,
        fun k => aux_sym_10705 (hgg 8) (aux_sym_5406 k k.2.le)⟩ (aux_sym_10705 (h_step_51736 8) hx)
      (submodule_mem_of_intermediate_field_lem h_step_10019 aux_sym_8921.le (htop x))
    have hp₂ : ∀ k, aux_sym_388 (G^[10] g') (p₂ k) := fun k => (h_step_17127 k).1
    have hq₂ : ∀ k, aux_sym_388 (G^[10] g') (q₂ k) := fun k => (h_step_17127 k).2.1
    have h_step_8357 : d ≤ G^[10] g' := h_step_44779.trans (it' (by norm_num))
    have h_step_18557 : G^[10] g' + G^[10] g' * G^[10] g' + G^[10] g' * G^[10] g' * G^[10] g' ≤ G^[11] g' :=
      aux_le_lem_9331 hG g' le_rfl
    have h_step_48525 : d * G^[10] g' ≤ G^[10] g' * G^[10] g' := Nat.mul_le_mul_right _ h_step_8357
    have h_step_11541 : G^[11] g' ≤ G' g' := (it' (by norm_num)).trans (hG' g')
    refine ⟨∏ k, q₂ k, ∑ k : Fin d, Polynomial.C (p₂ k * ∏ i ∈ Finset.univ.erase k, q₂ i) * Polynomial.X ^ (k : ℕ),
      aux_sym_6714 (by omega) (aux_lem_10308 q₂ hq₂),
      poly_sum_of_mvpoly_lem _ (by omega) fun k => aux_sym_6714 (by omega) (aux_lem_5768 p₂ q₂ hp₂ hq₂ k), ?_, ?_⟩
    · rw [aeval_eq_of_mvpoly_lem_60, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (h_step_17127 k).2.2.1
    · rw [h_step_11829, Finset.mul_sum]
      simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_60, finset_aeval_eq_of_mvpoly_lem_2 _ a₂ p₂ q₂ (fun k => (h_step_17127 k).2.2.2) k]
      ring

end aux_sym_5167.V.aux_sym_7037.Field
