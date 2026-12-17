module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebra
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_lem_27857 : AuxNs6355 0 (1 : aux_sym_765 g) := by
  simpa using alg_hom_complex_lem_23 (g := g) 1

private theorem aux_lem_25027 (d : ℕ) : AuxNs4854 d (0 : aux_sym_10545 g) :=
  ⟨0, 0, 1, one_ne_zero, aux_lem_19906 _, aux_lem_27857, by rw [zero_mul, map_zero]⟩

private theorem sum_mem_of_finset_lem_8 {ι : Type*} (t : Finset ι) {d : ℕ} {x : ι → aux_sym_10545 g}
    (hx : ∀ i ∈ t, AuxNs4854 d (x i)) : AuxNs4854 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact aux_lem_25027 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private def polySubringFinsetDef (g : ℕ) : Subring (Polynomial (aux_sym_10545 g)) where
  carrier := {P | ∀ n, AuxNs4854 n (P.coeff n)}
  mul_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_mul]
    refine sum_mem_of_finset_lem_8 _ fun p hp => ?_
    have h := (hP p.1).mul (hQ p.2)
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at h
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 := alg_hom_lem_9 (g := g) aux_lem_27857
      rwa [map_one] at h1
    · exact aux_lem_25027 n
  add_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_add]
    exact (hP n).add (hQ n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact aux_lem_25027 n
  neg_mem' {P} hP n := by
    rw [Polynomial.coeff_neg]
    have h := (hP n).aux_lem_101 (-1)
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at h

private theorem coeff_iff_of_poly_lem_6 {P : Polynomial (aux_sym_10545 g)} :
    P ∈ polySubringFinsetDef g ↔ ∀ n, AuxNs4854 n (P.coeff n) :=
  ⟨fun h => h, fun h => h⟩

private theorem poly_mem_lem_5 {k : ℕ} {c : aux_sym_10545 g} (hc : AuxNs4854 k c) :
    Polynomial.C c * Polynomial.X ^ k ∈ polySubringFinsetDef g := coeff_iff_of_poly_lem_6.mpr fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact hc
  · exact aux_lem_25027 n

private theorem aeval_mem_of_mvpoly_poly_lem {σ : Type*} {f : σ → Polynomial (aux_sym_10545 g)}
    (hf : ∀ i, f i ∈ polySubringFinsetDef g) (p : MvPolynomial σ ℤ) : aeval f p ∈ polySubringFinsetDef g := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (hf i)

private theorem eq_zero_of_poly_eval_lem_2 {P : Polynomial (aux_sym_10545 g)}
    (hP : P ∈ polySubringFinsetDef g) (h : P.eval 1 = 0) : P = 0 := by
  rw [Polynomial.eval_eq_sum_range] at h
  simp only [one_pow, mul_one] at h
  have hz := AuxNs4854.aux_eq_zero_lem_11 (fun d _ => coeff_iff_of_poly_lem_6.mp hP d) h
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < P.natDegree + 1
  · exact hz n (Finset.mem_range.mpr hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem aeval_eq_of_mvpoly_ring_hom_lem_33 {σ K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (p : MvPolynomial σ ℤ) : aeval (fun i => f (v i)) p = f (aeval v p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

private theorem aeval_eq_of_mvpoly_lem_106 {σ K : Type*} [CommRing K] (c : σ → ℤ) (v : σ → K) (p : MvPolynomial σ ℤ) :
    aeval v (aeval (fun i => C (c i) * X i) p) = aeval (fun i => (c i : K) * v i) p := by
  rw [show aeval (fun i => C (c i) * X i) p = bind₁ (fun i => C (c i) * X i) p from rfl, aeval_bind₁]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  simp

private theorem mvpoly_poly_le_lem_12 {σ R : Type*} [CommRing R] {f : σ → Polynomial R} {K : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ K) (p : MvPolynomial σ ℤ) : (aeval f p).natDegree ≤ p.totalDegree * K := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast, Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i * K :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * K := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * K := Nat.mul_le_mul_right _ (le_totalDegree hm)

private theorem of_option_lem_7
    (o : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) :
    AuxNs4854 (aux_sym_8912 g M o) (algHomComplexOptionDef g M o) := by
  rcases o with _ | a | f | E
  · exact alg_hom_lem_9 (alg_hom_complex_lem_23 _)
  · exact alg_hom_lem_9 (aux_lem_8698 M a)
  · exact alg_hom_lem_9 (aux_lem_22358 M f)
  · exact alg_hom_lem_9 (aux_lem_27246 M E)

private theorem of_mvpoly_lem_394 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : aux_sym_388 a P) :
    aux_sym_388 b P :=
  (aux_lem_31905 σ σ a b P 0).1 h hP

private theorem mvpoly_lem_58 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

private theorem mvpoly_lem_163 {σ : Type} {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : aux_sym_388 a (C m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ a a 0 0).2.2.2.1 m h

private theorem of_mvpoly_lem_260 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  (aux_lem_31905 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem aeval_of_mvpoly_lem_75 {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, aux_sym_388 b (f i)) : aux_sym_388 (a + a * b) (aeval f P) :=
  (aux_lem_31905 σ τ a b P 0).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem card_sum_mem_of_mvpoly_lem_8 {σ ι : Type} {a : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, aux_sym_388 a (f i)) : aux_sym_388 (a + t.card) (∑ i ∈ t, f i) :=
  ((aux_lem_31905 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {z : K} {a b : ℕ} (h : aux_sym_9536 a y z)
    (hab : a ≤ b) : aux_sym_9536 b y z := by
  obtain ⟨H, hH, h_step_53716, h_step_21811⟩ := h
  exact ⟨H, hH, of_mvpoly_lem_394 hab h_step_53716, h_step_21811⟩

private theorem aux_le_lem_858 (L : ℕ) (hL : 7 ≤ L) :
    L + L * ((L * L + 1 + L * L) * L + 1) ≤ (L + 2) ^ (L + 2) ∧
      (L * L + 1) * (L * L + 1) + (L * L + 1 + L * L) * (L * L + 1) * (L * L + 1) + 1 + (L * L + 1) ≤
        (L + 2) ^ (L + 2) := by
  have h7 : (L + 2) ^ 7 ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 7 := ⟨L - 7, by omega⟩
  constructor <;> refine le_trans ?_ h7 <;> ring_nf <;> nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
    Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7)]

theorem eq_zero_of_ring_hom_finset_lem {G : ℕ → ℕ} (hS : AuxNs6858 G) (hG : aux_sym_8606 G) (E : AuxNs1828) (ψ : aux_sym_10545 g →+* E.K) {s : ℕ}
    (hs : g + M ≤ s) (hw : E.AuxStruct302 s fun o => ψ (algHomComplexOptionDef g M o)) {x : aux_sym_10545 g}
    (hx : x ∈ subfieldDef_14 g M) (hxs : aux_sym_9536 s E.y (ψ x)) {D : ℕ} {xs : ℕ → aux_sym_10545 g}
    (hxd : ∀ d, AuxNs4854 d (xs d) ∧ xs d ∈ subfieldDef_14 g M) (hsum : x = ∑ d ∈ Finset.range D, xs d) :
    (∀ d < D, G^[4] s ≤ d → xs d = 0) ∧ ∀ d < D, aux_sym_9536 (G^[4] s) E.y (ψ (xs d)) := by
  classical
  obtain ⟨⟨-, h_step_50180, -, -, h_step_20468, -⟩, -⟩ := hS
  have hs1 : 1 ≤ s := by
    have h := hw.2.1
    rw [Fintype.card_option] at h
    omega
  set L := G s with hL
  have h_step_3799 : (s + 2) ^ (s + 2) ≤ L := hG.2 s
  have h_step_19903 : 27 ≤ L := by
    have h3 : 27 ≤ (s + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact h3.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h_step_3799)
  have aux_sym_7803 : (L + 2) ^ (L + 2) ≤ G^[2] s := hG.2 L
  have h_step_30173 : G^[2] s < G^[3] s := aux_sym_8606.aux_sym_117 hG (G^[2] s)
  have h_step_18710 : G^[3] s < G^[4] s := aux_sym_8606.aux_sym_117 hG (G^[3] s)
  have h_step_14446 : L * L ≤ (L + 2) ^ (L + 2) := by
    calc L * L ≤ (L + 2) ^ 2 := by nlinarith
      _ ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsL : s ≤ G^[2] s := (aux_sym_8606.aux_sym_117 hG s).le.trans ((Nat.le_mul_self L).trans (h_step_14446.trans aux_sym_7803))
  set m0 := L * L with hm0
  have hK : auxDef_4242 g + g + 2 ≤ L := by
    have hgs : g ≤ s := by omega
    have h1 : g * (g + 1) / 2 ≤ s * (s + 1) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hgs (by omega))
    have h2 : s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ (s + 2) := by
      calc s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ 3 := by ring_nf; nlinarith
        _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold auxDef_4242
    generalize g * (g + 1) / 2 = q at h1 ⊢
    generalize s * (s + 1) = r at h1 h2
    generalize (s + 2) ^ (s + 2) = e at h2 h_step_3799
    omega
  have hwt : ∀ o, aux_sym_8912 g M o ≤ L := by
    rintro (_ | _ | _ | _) <;> simp only [aux_sym_8912, Option.elim, Sum.elim] <;> omega
  set w := algHomComplexOptionDef g M with h_step_1823
  set W : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M)) → E.K := fun o => ψ (w o)
    with h_step_19561
  have h_step_229 : ψ x ∈ gen W := by
    have hle : subfieldDef_14 g M ≤ (gen W).toSubfield.comap ψ :=
      Subfield.closure_le.mpr (by
        rintro _ ⟨o, rfl⟩
        exact Subfield.mem_comap.mpr (IntermediateField.subset_adjoin ℚ (Set.range W) ⟨o, rfl⟩))
    exact hle hx
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := h_step_20468 E s _ W (ψ x) hw hxs h_step_229
  have hW : ∀ p : MvPolynomial _ ℤ, aeval W p = ψ (aeval w p) := fun p => aeval_eq_of_mvpoly_ring_hom_lem_33 ψ w p
  have h_step_1158 : aeval w b ≠ 0 := fun h => aux_sym_989 (by rw [hW, h, map_zero])
  have hab' : aeval w b * x = aeval w a := ψ.injective (by rw [map_mul, ← hW, ← hW, hab])
  set lift : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M)) → Polynomial (aux_sym_10545 g) :=
    fun o => Polynomial.C (w o) * Polynomial.X ^ aux_sym_8912 g M o with h_step_42813
  have hlift : ∀ o, lift o ∈ polySubringFinsetDef g := fun o =>
    poly_mem_lem_5 (of_option_lem_7 o)
  have h_step_15444 : ∀ (t : aux_sym_10545 g) (p : MvPolynomial _ ℤ),
      (aeval lift p).eval t = aeval (fun o => w o * t ^ aux_sym_8912 g M o) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom]
    refine (aeval_eq_of_mvpoly_ring_hom_lem_33 (Polynomial.evalRingHom t) lift p).symm.trans ?_
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [h_step_42813]
  have h_step_25837 : ∀ p : MvPolynomial _ ℤ, (aeval lift p).eval 1 = aeval w p := fun p => by
    rw [h_step_15444]
    simp only [one_pow, mul_one]
  set aux_sym_2118 : Polynomial (aux_sym_10545 g) := ∑ d ∈ Finset.range D, Polynomial.C (xs d) * Polynomial.X ^ d with h_step_22701
  have h_step_55233 : aux_sym_2118 ∈ polySubringFinsetDef g := sum_mem fun d _ => poly_mem_lem_5 (hxd d).1
  have h_step_39344 : aux_sym_2118.eval 1 = x := by simp [aux_sym_2118, hsum, Polynomial.eval_finsetSum]
  have aux_sym_8200 : aux_sym_2118 * aeval lift b = aeval lift a := by
    have h0 := eq_zero_of_poly_eval_lem_2
      (sub_mem (mul_mem h_step_55233 (aeval_mem_of_mvpoly_poly_lem hlift b)) (aeval_mem_of_mvpoly_poly_lem hlift a))
      (by rw [Polynomial.eval_sub, Polynomial.eval_mul, h_step_39344, h_step_25837, h_step_25837, mul_comm, hab', sub_self])
    exact sub_eq_zero.mp h0
  have h_step_2967 : ∀ o, (lift o).natDegree ≤ L := fun o => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hwt o)
  have h_step_29732 : (aeval lift a).natDegree ≤ m0 := (mvpoly_poly_le_lem_12 h_step_2967 a).trans (Nat.mul_le_mul_right _ ha.1)
  have h_step_18310 : (aeval lift b).natDegree ≤ m0 := (mvpoly_poly_le_lem_12 h_step_2967 b).trans (Nat.mul_le_mul_right _ hb.1)
  have hB0 : aeval lift b ≠ 0 := fun h => h_step_1158 (by rw [← h_step_25837, h, Polynomial.eval_zero])
  have h_step_53860 : aux_sym_2118.natDegree ≤ m0 := by
    by_cases hX : aux_sym_2118 = 0
    · rw [hX, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have h := Polynomial.natDegree_mul hX hB0
      rw [aux_sym_8200] at h
      omega
  have hcoeff : ∀ d < D, aux_sym_2118.coeff d = xs d := by
    intro d hd
    simp [aux_sym_2118, Polynomial.finsetSum_coeff, hd]
  have h_step_30432 : ∀ d, m0 < d → aux_sym_2118.coeff d = 0 := fun d hd =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun d hd h_step_44035 => by rw [← hcoeff d hd]; exact h_step_30432 d (by omega), fun d hd => ?_⟩
  by_cases hdn : m0 < d
  · rw [← hcoeff d hd, h_step_30432 d hdn, map_zero]
    refine ⟨X none, X_ne_zero _, of_mvpoly_lem_394 (by omega) (mvpoly_lem_58 none), by simp⟩
  push Not at hdn
  have : CharZero (aux_sym_10545 g) := RingHom.charZero ψ
  set n := m0 + 1 with hn
  set T := m0 + 1 + m0 with hT
  set B := aeval lift b with hB
  set S := (Finset.range T).filter (fun t : ℕ => B.eval (t : aux_sym_10545 g) ≠ 0) with h_step_25761
  have h_step_15706 : n ≤ S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun t : ℕ => B.eval (t : aux_sym_10545 g) ≠ 0)
    have h2 : ((Finset.range T).filter (fun t : ℕ => ¬ B.eval (t : aux_sym_10545 g) ≠ 0)).card ≤ m0 := by
      calc _ ≤ B.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun t : ℕ => (t : aux_sym_10545 g))
              (fun t ht => by
                rw [Finset.mem_coe, Finset.mem_filter, not_not] at ht
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB0, Polynomial.IsRoot.def]
                exact ht.2)
              (fun t _ t' _ h => Nat.cast_injective h)
        _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
        _ ≤ B.natDegree := Polynomial.card_roots' _
        _ ≤ m0 := h_step_18310
    rw [Finset.card_range, ← h_step_25761] at h1
    omega
  obtain ⟨S', h_step_2981, h_step_13181⟩ := Finset.exists_subset_card_eq h_step_15706
  set aux_sym_7758 : Fin n → ℕ := fun i => S'.orderEmbOfFin h_step_13181 i with aux_sym_1270
  have h_step_25610 : Function.Injective aux_sym_7758 := (S'.orderEmbOfFin h_step_13181).injective
  have h_step_29024 : ∀ i, aux_sym_7758 i ∈ S := fun i => h_step_2981 (Finset.orderEmbOfFin_mem S' h_step_13181 i)
  have h_step_54473 : ∀ i, aux_sym_7758 i < T := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (h_step_29024 i)).1
  have h_step_43514 : ∀ i, B.eval (aux_sym_7758 i : aux_sym_10545 g) ≠ 0 := fun i => (Finset.mem_filter.mp (h_step_29024 i)).2
  have h_step_39936 : ∀ (t : ℕ) (p : MvPolynomial _ ℤ),
      aeval W (aeval (fun o => C ((t : ℤ) ^ aux_sym_8912 g M o) * X o) p) = ψ ((aeval lift p).eval (t : aux_sym_10545 g)) := by
    intro t p
    rw [aeval_eq_of_mvpoly_lem_106, h_step_15444, ← aeval_eq_of_mvpoly_ring_hom_lem_33]
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [h_step_19561, mul_comm]
  have h_step_30259 : ∀ t < T, ∀ o, ((t : ℤ) ^ aux_sym_8912 g M o).natAbs ≤ 2 ^ (T * L) := by
    intro t ht o
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc t ^ aux_sym_8912 g M o ≤ T ^ L :=
          (Nat.pow_le_pow_left ht.le _).trans (Nat.pow_le_pow_right (by omega) (hwt o))
      _ ≤ (2 ^ T) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (T * L) := (pow_mul _ _ _).symm
  have h_step_44177 : ∀ t < T, ∀ p : MvPolynomial _ ℤ, aux_sym_388 L p →
      aux_sym_388 (G^[2] s) (aeval (fun o => C ((t : ℤ) ^ aux_sym_8912 g M o) * X o) p) := by
    intro t ht p hp
    have h1 := aeval_of_mvpoly_lem_75 hp _ fun o => of_mvpoly_lem_260 (mvpoly_lem_163 (h_step_30259 t ht o)) (mvpoly_lem_58 o)
    exact of_mvpoly_lem_394 ((aux_le_lem_858 L (by omega)).1.trans aux_sym_7803) h1
  have hxt : ∀ i, aux_sym_9536 (G^[3] s) E.y (ψ (aux_sym_2118.eval (aux_sym_7758 i : aux_sym_10545 g))) := by
    intro i
    have hq : AuxNs6360 (G^[2] s) W (ψ (aux_sym_2118.eval (aux_sym_7758 i : aux_sym_10545 g))) := by
      refine ⟨_, _, h_step_44177 _ (h_step_54473 i) a ha, h_step_44177 _ (h_step_54473 i) b hb, ?_, ?_⟩
      · rw [h_step_39936]
        exact (map_ne_zero ψ).mpr (h_step_43514 i)
      · rw [h_step_39936, h_step_39936, ← map_mul, ← Polynomial.eval_mul, mul_comm, aux_sym_8200]
    exact (h_step_50180 E (G^[2] s) _).1 W _ (fun l => aux_sym_10705 (hw.2.2 l) hsL) hq
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i => (aux_sym_7758 i : ℤ) with hV
  have h_step_6092 : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => h_step_25610 (by exact_mod_cast h)
  have h_step_1308 : ∀ i k, |V i k| ≤ 2 ^ (T * n) := by
    intro i k
    rw [hV, Matrix.vandermonde_apply]
    have h : aux_sym_7758 i ^ (k : ℕ) ≤ 2 ^ (T * n) :=
      calc aux_sym_7758 i ^ (k : ℕ) ≤ T ^ n := (Nat.pow_le_pow_left (h_step_54473 i).le _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
        _ ≤ (2 ^ T) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (T * n) := (pow_mul _ _ _).symm
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  have h_step_14064 : ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i k, |A i k| ≤ 2 ^ (T * n)) →
      A.det.natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro A hA
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hA
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at h
    have h' : A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := by exact_mod_cast h
    calc A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := h'
      _ ≤ (2 ^ n) ^ n * (2 ^ (T * n)) ^ n :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (n * n + T * n * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have h_step_41091 : ∀ j i, (V.adjugate j i).natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro j i
    rw [Matrix.adjugate_apply]
    refine h_step_14064 _ fun i' k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · exact h_step_1308 _ _
  set h_step_23022 : Matrix (Fin n) (Fin n) E.K := (Int.castRingHom E.K).mapMatrix V with hVK
  set aux_sym_3836 : Fin n → E.K := fun k => ψ (aux_sym_2118.coeff k) with h_step_8070
  set aux_sym_6249 : Fin n → E.K := fun i => ψ (aux_sym_2118.eval (aux_sym_7758 i : aux_sym_10545 g)) with h_step_8742
  have h_step_44802 : aux_sym_6249 = h_step_23022.mulVec aux_sym_3836 := by
    funext i
    simp only [h_step_8742, Matrix.mulVec, dotProduct, hVK, RingHom.mapMatrix_apply, Matrix.map_apply, hV,
      Matrix.vandermonde_apply, h_step_8070]
    rw [Polynomial.eval_eq_sum_range' (n := n) (by omega), map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have h_step_2030 : h_step_23022.adjugate.mulVec aux_sym_6249 = h_step_23022.det • aux_sym_3836 := by
    rw [h_step_44802, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h_step_39097 : h_step_23022.adjugate = (Int.castRingHom E.K).mapMatrix V.adjugate := (RingHom.map_adjugate _ _).symm
  have h_step_22608 : h_step_23022.det = (V.det : E.K) := (RingHom.map_det _ _).symm
  set j : Fin n := ⟨d, by omega⟩ with hj
  have hq : AuxNs6360 (G^[3] s) aux_sym_6249 (ψ (xs d)) := by
    refine ⟨∑ i : Fin n, C (V.adjugate j i) * X i, C V.det, ?_, ?_, ?_, ?_⟩
    · have h := card_sum_mem_of_mvpoly_lem_8 (a := n * n + T * n * n + 1) Finset.univ
        (fun i : Fin n => (C (V.adjugate j i) * X i : MvPolynomial (Fin n) ℤ))
        fun i _ => of_mvpoly_lem_260 (mvpoly_lem_163 (h_step_41091 j i)) (mvpoly_lem_58 i)
      refine of_mvpoly_lem_394 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact (aux_le_lem_858 L (by omega)).2.trans (aux_sym_7803.trans h_step_30173.le)
    · refine of_mvpoly_lem_394 ?_ (mvpoly_lem_163 (h_step_14064 V h_step_1308))
      have := (aux_le_lem_858 L (by omega)).2
      exact ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ n)).trans (this.trans (aux_sym_7803.trans h_step_30173.le))
    · rw [aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr h_step_6092
    · have h := congrFun h_step_2030 j
      rw [h_step_39097, h_step_22608] at h
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, h_step_8070, eq_intCast] at h
      rw [aeval_C, map_sum, eq_intCast, ← hcoeff d hd]
      simp only [map_mul, aeval_X, eq_intCast, map_intCast]
      have h_step_4516 : (j : ℕ) = d := rfl
      rw [h_step_4516] at h
      exact h.symm
  exact (h_step_50180 E (G^[3] s) (Fin n)).1 aux_sym_6249 _ hxt hq

end aux_sym_5167.aux_sym_6953.AuxNs5683
