module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRings1114
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem combinatorics_graph_eq_lem_5276 : WittSubspaceNs1122 0 (1 : combinatoricsGraphDef_64 g) := by
  simpa using matrix_linear_eq_lem_11614 (g := g) 1

private theorem sum_mem_lem_1606 (d : ℕ) : WittSubspaceNs854 d (0 : WittSubspaceStruct322 g) :=
  ⟨0, 0, 1, one_ne_zero, matrix_linear_eq_lem_8462 _, combinatorics_graph_eq_lem_5276, by rw [zero_mul, map_zero]⟩

private theorem sum_mem_lem_166 {ι : Type*} (t : Finset ι) {d : ℕ} {x : ι → WittSubspaceStruct322 g}
    (hx : ∀ i ∈ t, WittSubspaceNs854 d (x i)) : WittSubspaceNs854 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact sum_mem_lem_1606 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private def polyDef_100 (g : ℕ) : Subring (Polynomial (WittSubspaceStruct322 g)) where
  carrier := {P | ∀ n, WittSubspaceNs854 n (P.coeff n)}
  mul_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_mul]
    refine sum_mem_lem_166 _ fun p hp => ?_
    have h := (hP p.1).mul (hQ p.2)
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at h
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 := witt_subspace_prop_lem_36 (g := g) combinatorics_graph_eq_lem_5276
      rwa [map_one] at h1
    · exact sum_mem_lem_1606 n
  add_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_add]
    exact (hP n).add (hQ n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact sum_mem_lem_1606 n
  neg_mem' {P} hP n := by
    rw [Polynomial.coeff_neg]
    have h := (hP n).witt_subspace_prop_lem (-1)
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at h

private theorem coeff_iff_of_poly_lem_2 {P : Polynomial (WittSubspaceStruct322 g)} :
    P ∈ polyDef_100 g ↔ ∀ n, WittSubspaceNs854 n (P.coeff n) :=
  ⟨fun h => h, fun h => h⟩

private theorem poly_mem_lem_10 {k : ℕ} {c : WittSubspaceStruct322 g} (hc : WittSubspaceNs854 k c) :
    Polynomial.C c * Polynomial.X ^ k ∈ polyDef_100 g := coeff_iff_of_poly_lem_2.mpr fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact hc
  · exact sum_mem_lem_1606 n

private theorem combinatorics_graph_mem_of_mvpoly_poly_lem_2 {σ : Type*} {f : σ → Polynomial (WittSubspaceStruct322 g)}
    (hf : ∀ i, f i ∈ polyDef_100 g) (p : MvPolynomial σ ℤ) : aeval f p ∈ polyDef_100 g := by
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

private theorem combinatorics_graph_eq_zero_of_poly_lem_2 {P : Polynomial (WittSubspaceStruct322 g)}
    (hP : P ∈ polyDef_100 g) (h : P.eval 1 = 0) : P = 0 := by
  rw [Polynomial.eval_eq_sum_range] at h
  simp only [one_pow, mul_one] at h
  have hz := WittSubspaceNs854.witt_subspace_eq_zero_of_sum_lem (fun d _ => coeff_iff_of_poly_lem_2.mp hP d) h
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < P.natDegree + 1
  · exact hz n (Finset.mem_range.mpr hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_88 {σ K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (p : MvPolynomial σ ℤ) : aeval (fun i => f (v i)) p = f (aeval v p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_30 {σ K : Type*} [CommRing K] (c : σ → ℤ) (v : σ → K) (p : MvPolynomial σ ℤ) :
    aeval v (aeval (fun i => C (c i) * X i) p) = aeval (fun i => (c i : K) * v i) p := by
  rw [show aeval (fun i => C (c i) * X i) p = bind₁ (fun i => C (c i) * X i) p from rfl, aeval_bind₁]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  simp

private theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_8 {σ R : Type*} [CommRing R] {f : σ → Polynomial R} {K : ℕ}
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

private theorem combinatorics_graph_prop_lem_250
    (o : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) :
    WittSubspaceNs854 (polynomialRingsDef_1018 g M o) (polynomialRingsDef_1114 g M o) := by
  rcases o with _ | a | f | E
  · exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_11614 _)
  · exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_3666 M a)
  · exact witt_subspace_prop_lem_36 (witt_subspace_eq_lem_2404 M f)
  · exact witt_subspace_prop_lem_36 (matrix_linear_prop_lem_2076 M E)

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_148 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded2 a P) :
    Bounded2 b P :=
  (combinatorics_graph_eq_lem_6106 σ σ a b P 0).1 h hP

private theorem mvpoly_poly_le_lem_58 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

private theorem mvpoly_poly_eq_lem_1406 {σ : Type} {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : Bounded2 a (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ a a 0 0).2.2.2.1 m h

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_110 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_132 {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 b (f i)) : Bounded2 (a + a * b) (aeval f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ a b P 0).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem card_sum_mem_of_mvpoly_poly_lem_26 {σ ι : Type} {a : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, Bounded2 a (f i)) : Bounded2 (a + t.card) (∑ i ∈ t, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {z : K} {a b : ℕ} (h : AlgOfSize a y z)
    (hab : a ≤ b) : AlgOfSize b y z := by
  obtain ⟨H, hH, h_step_hyp_60686, h_step_hyp_24646⟩ := h
  exact ⟨H, hH, combinatorics_graph_prop_of_mvpoly_poly_lem_148 hab h_step_hyp_60686, h_step_hyp_24646⟩

private theorem combinatorics_graph_le_lem_258 (L : ℕ) (hL : 7 ≤ L) :
    L + L * ((L * L + 1 + L * L) * L + 1) ≤ (L + 2) ^ (L + 2) ∧
      (L * L + 1) * (L * L + 1) + (L * L + 1 + L * L) * (L * L + 1) * (L * L + 1) + 1 + (L * L + 1) ≤
        (L + 2) ^ (L + 2) := by
  have h7 : (L + 2) ^ 7 ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 7 := ⟨L - 7, by omega⟩
  constructor <;> refine le_trans ?_ h7 <;> ring_nf <;> nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
    Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7)]

theorem combinatorics_graph_eq_zero_of_sum_lem_18 {G : ℕ → ℕ} (hS : ConvexMeasureNs2232 G) (hG : CoreArithmeticNs3170 G) (E : ArtinGaloisNs758) (ψ : WittSubspaceStruct322 g →+* E.K) {s : ℕ}
    (hs : g + M ≤ s) (hw : E.ConvexMeasureNs1988 s fun o => ψ (polynomialRingsDef_1114 g M o)) {x : WittSubspaceStruct322 g}
    (hx : x ∈ polynomialRingsDef_1098 g M) (hxs : AlgOfSize s E.y (ψ x)) {D : ℕ} {xs : ℕ → WittSubspaceStruct322 g}
    (hxd : ∀ d, WittSubspaceNs854 d (xs d) ∧ xs d ∈ polynomialRingsDef_1098 g M) (hsum : x = ∑ d ∈ Finset.range D, xs d) :
    (∀ d < D, G^[4] s ≤ d → xs d = 0) ∧ ∀ d < D, AlgOfSize (G^[4] s) E.y (ψ (xs d)) := by
  classical
  obtain ⟨⟨-, h_step_hyp_56674, -, -, h_step_hyp_23118, -⟩, -⟩ := hS
  have hs1 : 1 ≤ s := by
    have h := hw.2.1
    rw [Fintype.card_option] at h
    omega
  set L := G s with hL
  have h_le_hyp_1048 : (s + 2) ^ (s + 2) ≤ L := hG.2 s
  have h_eq_hyp_3496 : 27 ≤ L := by
    have h3 : 27 ≤ (s + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact h3.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h_le_hyp_1048)
  have val_fld_4718 : (L + 2) ^ (L + 2) ≤ G^[2] s := hG.2 L
  have h_step_hyp_34226 : G^[2] s < G^[3] s := CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG (G^[2] s)
  have h_step_hyp_21148 : G^[3] s < G^[4] s := CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG (G^[3] s)
  have h_finrank_le_hyp_46 : L * L ≤ (L + 2) ^ (L + 2) := by
    calc L * L ≤ (L + 2) ^ 2 := by nlinarith
      _ ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsL : s ≤ G^[2] s := (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG s).le.trans ((Nat.le_mul_self L).trans (h_finrank_le_hyp_46.trans val_fld_4718))
  set m0 := L * L with hm0
  have hK : abelianHeightsDef_282 g + g + 2 ≤ L := by
    have hgs : g ≤ s := by omega
    have h1 : g * (g + 1) / 2 ≤ s * (s + 1) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hgs (by omega))
    have h2 : s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ (s + 2) := by
      calc s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ 3 := by ring_nf; nlinarith
        _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold abelianHeightsDef_282
    generalize g * (g + 1) / 2 = q at h1 ⊢
    generalize s * (s + 1) = r at h1 h2
    generalize (s + 2) ^ (s + 2) = e at h2 h_le_hyp_1048
    omega
  have hwt : ∀ o, polynomialRingsDef_1018 g M o ≤ L := by
    rintro (_ | _ | _ | _) <;> simp only [polynomialRingsDef_1018, Option.elim, Sum.elim] <;> omega
  set w := polynomialRingsDef_1114 g M with h_step_hyp_2108
  set W : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) → E.K := fun o => ψ (w o)
    with h_step_hyp_22118
  have h_mem_hyp_14 : ψ x ∈ gen W := by
    have hle : polynomialRingsDef_1098 g M ≤ (gen W).toSubfield.comap ψ :=
      Subfield.closure_le.mpr (by
        rintro _ ⟨o, rfl⟩
        exact Subfield.mem_comap.mpr (IntermediateField.subset_adjoin ℚ (Set.range W) ⟨o, rfl⟩))
    exact hle hx
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := h_step_hyp_23118 E s _ W (ψ x) hw hxs h_mem_hyp_14
  have hW : ∀ p : MvPolynomial _ ℤ, aeval W p = ψ (aeval w p) := fun p => combinatorics_graph_eq_of_mvpoly_poly_lem_88 ψ w p
  have h_ne_zero_hyp_44 : aeval w b ≠ 0 := fun h => polynomial_rings_eq_lem_496 (by rw [hW, h, map_zero])
  have hab' : aeval w b * x = aeval w a := ψ.injective (by rw [map_mul, ← hW, ← hW, hab])
  set lift : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) → Polynomial (WittSubspaceStruct322 g) :=
    fun o => Polynomial.C (w o) * Polynomial.X ^ polynomialRingsDef_1018 g M o with h_step_hyp_48390
  have hlift : ∀ o, lift o ∈ polyDef_100 g := fun o =>
    poly_mem_lem_10 (combinatorics_graph_prop_lem_250 o)
  have h_step_hyp_17504 : ∀ (t : WittSubspaceStruct322 g) (p : MvPolynomial _ ℤ),
      (aeval lift p).eval t = aeval (fun o => w o * t ^ polynomialRingsDef_1018 g M o) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom]
    refine (combinatorics_graph_eq_of_mvpoly_poly_lem_88 (Polynomial.evalRingHom t) lift p).symm.trans ?_
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [h_step_hyp_48390]
  have h_step_hyp_29248 : ∀ p : MvPolynomial _ ℤ, (aeval lift p).eval 1 = aeval w p := fun p => by
    rw [h_step_hyp_17504]
    simp only [one_pow, mul_one]
  set MatrixLinearNs612 : Polynomial (WittSubspaceStruct322 g) := ∑ d ∈ Finset.range D, Polynomial.C (xs d) * Polynomial.X ^ d with h_step_hyp_25690
  have h_le_hyp_15196 : MatrixLinearNs612 ∈ polyDef_100 g := sum_mem fun d _ => poly_mem_lem_10 (hxd d).1
  have h_step_hyp_44550 : MatrixLinearNs612.eval 1 = x := by simp [MatrixLinearNs612, hsum, Polynomial.eval_finsetSum]
  have mvpoly_poly_tot_deg_le_lem_206 : MatrixLinearNs612 * aeval lift b = aeval lift a := by
    have h0 := combinatorics_graph_eq_zero_of_poly_lem_2
      (sub_mem (mul_mem h_le_hyp_15196 (combinatorics_graph_mem_of_mvpoly_poly_lem_2 hlift b)) (combinatorics_graph_mem_of_mvpoly_poly_lem_2 hlift a))
      (by rw [Polynomial.eval_sub, Polynomial.eval_mul, h_step_hyp_44550, h_step_hyp_29248, h_step_hyp_29248, mul_comm, hab', sub_self])
    exact sub_eq_zero.mp h0
  have h_step_hyp_3398 : ∀ o, (lift o).natDegree ≤ L := fun o => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hwt o)
  have h_mem_hyp_2284 : (aeval lift a).natDegree ≤ m0 := (nat_deg_tot_deg_le_of_mvpoly_poly_lem_8 h_step_hyp_3398 a).trans (Nat.mul_le_mul_right _ ha.1)
  have h_step_hyp_20692 : (aeval lift b).natDegree ≤ m0 := (nat_deg_tot_deg_le_of_mvpoly_poly_lem_8 h_step_hyp_3398 b).trans (Nat.mul_le_mul_right _ hb.1)
  have hB0 : aeval lift b ≠ 0 := fun h => h_ne_zero_hyp_44 (by rw [← h_step_hyp_29248, h, Polynomial.eval_zero])
  have h_nat_deg_le_hyp_116 : MatrixLinearNs612.natDegree ≤ m0 := by
    by_cases hX : MatrixLinearNs612 = 0
    · rw [hX, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have h := Polynomial.natDegree_mul hX hB0
      rw [mvpoly_poly_tot_deg_le_lem_206] at h
      omega
  have hcoeff : ∀ d < D, MatrixLinearNs612.coeff d = xs d := by
    intro d hd
    simp [MatrixLinearNs612, Polynomial.finsetSum_coeff, hd]
  have h_step_hyp_34514 : ∀ d, m0 < d → MatrixLinearNs612.coeff d = 0 := fun d hd =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun d hd h_eq_hyp_7690 => by rw [← hcoeff d hd]; exact h_step_hyp_34514 d (by omega), fun d hd => ?_⟩
  by_cases hdn : m0 < d
  · rw [← hcoeff d hd, h_step_hyp_34514 d hdn, map_zero]
    refine ⟨X none, X_ne_zero _, combinatorics_graph_prop_of_mvpoly_poly_lem_148 (by omega) (mvpoly_poly_le_lem_58 none), by simp⟩
  push Not at hdn
  have : CharZero (WittSubspaceStruct322 g) := RingHom.charZero ψ
  set n := m0 + 1 with hn
  set T := m0 + 1 + m0 with hT
  set B := aeval lift b with hB
  set S := (Finset.range T).filter (fun t : ℕ => B.eval (t : WittSubspaceStruct322 g) ≠ 0) with h_step_hyp_29150
  have h_card_le_hyp_104 : n ≤ S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun t : ℕ => B.eval (t : WittSubspaceStruct322 g) ≠ 0)
    have h2 : ((Finset.range T).filter (fun t : ℕ => ¬ B.eval (t : WittSubspaceStruct322 g) ≠ 0)).card ≤ m0 := by
      calc _ ≤ B.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun t : ℕ => (t : WittSubspaceStruct322 g))
              (fun t ht => by
                rw [Finset.mem_coe, Finset.mem_filter, not_not] at ht
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB0, Polynomial.IsRoot.def]
                exact ht.2)
              (fun t _ t' _ h => Nat.cast_injective h)
        _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
        _ ≤ B.natDegree := Polynomial.card_roots' _
        _ ≤ m0 := h_step_hyp_20692
    rw [Finset.card_range, ← h_step_hyp_29150] at h1
    omega
  obtain ⟨S', h_subset_hyp_10, h_card_lt_hyp_2⟩ := Finset.exists_subset_card_eq h_card_le_hyp_104
  set core_arithmetic_eq_lem_17954 : Fin n → ℕ := fun i => S'.orderEmbOfFin h_card_lt_hyp_2 i with primeSpectrumIdealPrimeDef
  have h_inj_hyp_152 : Function.Injective core_arithmetic_eq_lem_17954 := (S'.orderEmbOfFin h_card_lt_hyp_2).injective
  have h_mem_hyp_2232 : ∀ i, core_arithmetic_eq_lem_17954 i ∈ S := fun i => h_subset_hyp_10 (Finset.orderEmbOfFin_mem S' h_card_lt_hyp_2 i)
  have h_lt_hyp_2232 : ∀ i, core_arithmetic_eq_lem_17954 i < T := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (h_mem_hyp_2232 i)).1
  have h_step_hyp_49190 : ∀ i, B.eval (core_arithmetic_eq_lem_17954 i : WittSubspaceStruct322 g) ≠ 0 := fun i => (Finset.mem_filter.mp (h_mem_hyp_2232 i)).2
  have h_step_hyp_45226 : ∀ (t : ℕ) (p : MvPolynomial _ ℤ),
      aeval W (aeval (fun o => C ((t : ℤ) ^ polynomialRingsDef_1018 g M o) * X o) p) = ψ ((aeval lift p).eval (t : WittSubspaceStruct322 g)) := by
    intro t p
    rw [combinatorics_graph_eq_of_mvpoly_poly_lem_30, h_step_hyp_17504, ← combinatorics_graph_eq_of_mvpoly_poly_lem_88]
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [h_step_hyp_22118, mul_comm]
  have h_eq_hyp_5226 : ∀ t < T, ∀ o, ((t : ℤ) ^ polynomialRingsDef_1018 g M o).natAbs ≤ 2 ^ (T * L) := by
    intro t ht o
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc t ^ polynomialRingsDef_1018 g M o ≤ T ^ L :=
          (Nat.pow_le_pow_left ht.le _).trans (Nat.pow_le_pow_right (by omega) (hwt o))
      _ ≤ (2 ^ T) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (T * L) := (pow_mul _ _ _).symm
  have h_lt_hyp_1832 : ∀ t < T, ∀ p : MvPolynomial _ ℤ, Bounded2 L p →
      Bounded2 (G^[2] s) (aeval (fun o => C ((t : ℤ) ^ polynomialRingsDef_1018 g M o) * X o) p) := by
    intro t ht p hp
    have h1 := combinatorics_graph_prop_of_mvpoly_poly_lem_132 hp _ fun o => combinatorics_graph_prop_of_mvpoly_poly_lem_110 (mvpoly_poly_eq_lem_1406 (h_eq_hyp_5226 t ht o)) (mvpoly_poly_le_lem_58 o)
    exact combinatorics_graph_prop_of_mvpoly_poly_lem_148 ((combinatorics_graph_le_lem_258 L (by omega)).1.trans val_fld_4718) h1
  have hxt : ∀ i, AlgOfSize (G^[3] s) E.y (ψ (MatrixLinearNs612.eval (core_arithmetic_eq_lem_17954 i : WittSubspaceStruct322 g))) := by
    intro i
    have hq : QuotOfSize (G^[2] s) W (ψ (MatrixLinearNs612.eval (core_arithmetic_eq_lem_17954 i : WittSubspaceStruct322 g))) := by
      refine ⟨_, _, h_lt_hyp_1832 _ (h_lt_hyp_2232 i) a ha, h_lt_hyp_1832 _ (h_lt_hyp_2232 i) b hb, ?_, ?_⟩
      · rw [h_step_hyp_45226]
        exact (map_ne_zero ψ).mpr (h_step_hyp_49190 i)
      · rw [h_step_hyp_45226, h_step_hyp_45226, ← map_mul, ← Polynomial.eval_mul, mul_comm, mvpoly_poly_tot_deg_le_lem_206]
    exact (h_step_hyp_56674 E (G^[2] s) _).1 W _ (fun l => artin_galois_prop_lem_3028 (hw.2.2 l) hsL) hq
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i => (core_arithmetic_eq_lem_17954 i : ℤ) with hV
  have h_det_ne_zero_hyp_8 : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => h_inj_hyp_152 (by exact_mod_cast h)
  have h_step_hyp_1538 : ∀ i k, |V i k| ≤ 2 ^ (T * n) := by
    intro i k
    rw [hV, Matrix.vandermonde_apply]
    have h : core_arithmetic_eq_lem_17954 i ^ (k : ℕ) ≤ 2 ^ (T * n) :=
      calc core_arithmetic_eq_lem_17954 i ^ (k : ℕ) ≤ T ^ n := (Nat.pow_le_pow_left (h_lt_hyp_2232 i).le _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
        _ ≤ (2 ^ T) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (T * n) := (pow_mul _ _ _).symm
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  have h_step_hyp_15946 : ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i k, |A i k| ≤ 2 ^ (T * n)) →
      A.det.natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro A hA
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hA
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at h
    have h' : A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := by exact_mod_cast h
    calc A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := h'
      _ ≤ (2 ^ n) ^ n * (2 ^ (T * n)) ^ n :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (n * n + T * n * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have h_step_hyp_46524 : ∀ j i, (V.adjugate j i).natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro j i
    rw [Matrix.adjugate_apply]
    refine h_step_hyp_15946 _ fun i' k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · exact h_step_hyp_1538 _ _
  set h_matrix_hyp_20 : Matrix (Fin n) (Fin n) E.K := (Int.castRingHom E.K).mapMatrix V with hVK
  set IsNormLePred22 : Fin n → E.K := fun k => ψ (MatrixLinearNs612.coeff k) with h_exp_le_hyp_16
  set coreArithmeticDef_1672 : Fin n → E.K := fun i => ψ (MatrixLinearNs612.eval (core_arithmetic_eq_lem_17954 i : WittSubspaceStruct322 g)) with h_step_hyp_9930
  have h_step_hyp_50602 : coreArithmeticDef_1672 = h_matrix_hyp_20.mulVec IsNormLePred22 := by
    funext i
    simp only [h_step_hyp_9930, Matrix.mulVec, dotProduct, hVK, RingHom.mapMatrix_apply, Matrix.map_apply, hV,
      Matrix.vandermonde_apply, h_exp_le_hyp_16]
    rw [Polynomial.eval_eq_sum_range' (n := n) (by omega), map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have h_eq_hyp_322 : h_matrix_hyp_20.adjugate.mulVec coreArithmeticDef_1672 = h_matrix_hyp_20.det • IsNormLePred22 := by
    rw [h_step_hyp_50602, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h_step_hyp_44256 : h_matrix_hyp_20.adjugate = (Int.castRingHom E.K).mapMatrix V.adjugate := (RingHom.map_adjugate _ _).symm
  have h_matrix_det_ne_zero_hyp_2 : h_matrix_hyp_20.det = (V.det : E.K) := (RingHom.map_det _ _).symm
  set j : Fin n := ⟨d, by omega⟩ with hj
  have hq : QuotOfSize (G^[3] s) coreArithmeticDef_1672 (ψ (xs d)) := by
    refine ⟨∑ i : Fin n, C (V.adjugate j i) * X i, C V.det, ?_, ?_, ?_, ?_⟩
    · have h := card_sum_mem_of_mvpoly_poly_lem_26 (a := n * n + T * n * n + 1) Finset.univ
        (fun i : Fin n => (C (V.adjugate j i) * X i : MvPolynomial (Fin n) ℤ))
        fun i _ => combinatorics_graph_prop_of_mvpoly_poly_lem_110 (mvpoly_poly_eq_lem_1406 (h_step_hyp_46524 j i)) (mvpoly_poly_le_lem_58 i)
      refine combinatorics_graph_prop_of_mvpoly_poly_lem_148 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact (combinatorics_graph_le_lem_258 L (by omega)).2.trans (val_fld_4718.trans h_step_hyp_34226.le)
    · refine combinatorics_graph_prop_of_mvpoly_poly_lem_148 ?_ (mvpoly_poly_eq_lem_1406 (h_step_hyp_15946 V h_step_hyp_1538))
      have := (combinatorics_graph_le_lem_258 L (by omega)).2
      exact ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ n)).trans (this.trans (val_fld_4718.trans h_step_hyp_34226.le))
    · rw [aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr h_det_ne_zero_hyp_8
    · have h := congrFun h_eq_hyp_322 j
      rw [h_step_hyp_44256, h_matrix_det_ne_zero_hyp_2] at h
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, h_exp_le_hyp_16, eq_intCast] at h
      rw [aeval_C, map_sum, eq_intCast, ← hcoeff d hd]
      simp only [map_mul, aeval_X, eq_intCast, map_intCast]
      have h_lt_hyp_170 : (j : ℕ) = d := rfl
      rw [h_lt_hyp_170] at h
      exact h.symm
  exact (h_step_hyp_56674 E (G^[3] s) (Fin n)).1 coreArithmeticDef_1672 _ hxt hq

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
