module
public import Proofs.Derivation.DerivationMvpolyMatrix
import Proofs.Finset.LogFinsetOptionLt
import Proofs.Derivation.DerivationMvpolyMatrix63
import Proofs.NumberField.NumberFieldMvpolyMatrixEq25
import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs1934.aux_sym_66 aux_sym_5167.AuxNs105.AuxNs2938
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179 aux_decl_754)
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (AuxNs1230 aux_sym_195)
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133 aux_decl_196)
open aux_sym_5167.V.aux_sym_6479.AuxNs5464.Order (finsetProdDef_23 finsetProdDef_13)

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P)
    (hab : a ≤ b) : aux_sym_388 b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (hx : aux_sym_9536 a y x) (hab : a ≤ b) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 hb hab, hz⟩

private theorem aux_sym_7553 (X : AuxStruct121) {a b : ℕ} (hX : X.AuxNs32 a) (hab : a ≤ b) : X.AuxNs32 b := by
  have h : AuxNs302 a X.toAuxStruct16 X.y X.c X.w := hX
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hab, fun j => aux_sym_10705 (h.size.1 j) hab,
    fun l => aux_sym_10705 (h.size.2.1 l) hab, fun i => aux_sym_10705 (h.size.2.2 i) hab⟩

private theorem aux_sym_6339 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_lem_20275 (X : AuxStruct121) {g g' e e' : ℕ} {J : ℝ} (hX : X.AuxNs1374 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.AuxNs1374 g' e' J := by
  obtain ⟨hs, ⟨ht₁, ht₂⟩, ⟨aux_sym_5952, hc⟩, hgen⟩ := hX
  have h_step_35628 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg e) aux_sym_5952
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have aux_sym_7719 : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨aux_sym_7553 X hs hg, ⟨fun l => (ht₁ l).trans (mul_le_mul_of_nonneg_right hg' h_step_35628),
    fun i => (ht₂ i).trans (mul_le_mul_of_nonneg_right hg' h_step_35628)⟩, ⟨aux_sym_7719.trans aux_sym_5952,
    fun k => le_trans (mul_le_mul_of_nonneg_right aux_sym_7719 (aux_sym_6339 _)) (hc k)⟩,
    fun f hf => hgen f (aux_sym_10705 hf he)⟩

private theorem aux_sym_1765 (X : AuxStruct121) {a b : ℕ} {Φ : Finset X.K} (hΦ : X.AuxNs2493 a Φ)
    (hab : a ≤ b) : X.AuxNs2493 b Φ :=
  ⟨⟨hΦ.1.1.trans hab, fun x hx => aux_sym_10705 (hΦ.1.2 x hx) hab⟩, hΦ.2⟩

private theorem aux_sym_6036 (X : AuxStruct121) {a b : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (aux_sym_6589 : X.AuxNs670 a v) (hab : a ≤ b) : X.AuxNs670 b v :=
  ⟨aux_sym_6589.1, aux_sym_6589.2.1, fun c i => aux_sym_10705 (aux_sym_6589.2.2 c i) hab⟩

private def auxDef_5365 (X : AuxStruct121) (hind : AlgebraicIndependent ℚ X.y) : AuxNs1828 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hind

private theorem aux_lem_28207 {G : ℕ → ℕ} (hs : AuxNs32.AuxNs263 G) (X : AuxStruct121)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : aux_sym_9536 d X.y a)
    (hb : aux_sym_9536 d X.y b) :
    aux_sym_9536 (G d) X.y (a * b) ∧ aux_sym_9536 (G d) X.y a⁻¹ ∧
      aux_sym_9536 (G d) X.y 0 ∧ aux_sym_9536 (G d) X.y 1 := by
  obtain ⟨-, hmul, -, hinv, -, hint⟩ := hs.1 (auxDef_5365 X hind) d a b ha hb
  have h0 := hint 0 (by simp)
  have h1 := hint 1 (by simpa using Nat.one_le_two_pow)
  simp only [Int.cast_zero, Int.cast_one] at h0 h1
  exact ⟨hmul, hinv, h0, h1⟩

private theorem aux_lem_17213 {G : ℕ → ℕ} (hs : AuxNs32.AuxNs263 G) (h_step_48755 : aux_sym_8606 G) (X : AuxStruct121)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : aux_sym_9536 d X.y a)
    (hb : aux_sym_9536 d X.y b) : aux_sym_9536 (G (G d)) X.y (a / b) := by
  have hi := (aux_lem_28207 hs X hind hb hb).2.1
  rw [div_eq_mul_inv]
  exact (aux_lem_28207 hs X hind (aux_sym_10705 ha (h_step_48755.aux_sym_117 d).le) hi).1

private theorem det_of_matrix_lem_2 {G : ℕ → ℕ} (hs : AuxNs32.AuxNs263 G) (X : AuxStruct121)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, aux_sym_9536 d X.y (M a b)) : aux_sym_9536 (G d) X.y M.det :=
  (hs.2.1 (auxDef_5365 X hind) d (Fin r)).2 M (by simpa using hr) hM

private theorem of_matrix_lem_50 {G : ℕ → ℕ} (hs : AuxNs32.AuxNs263 G) (h_step_48755 : aux_sym_8606 G) (X : AuxStruct121)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, aux_sym_9536 d X.y (M a b)) (a b : Fin r) : aux_sym_9536 (G^[4] d) X.y (M⁻¹ a b) := by
  have hd : d ≤ G d := (h_step_48755.aux_sym_117 d).le
  obtain ⟨-, -, h0, h1⟩ := aux_lem_28207 hs X hind (hM a a) (hM a a)
  have hM' : ∀ p q, aux_sym_9536 (G d) X.y (M p q) := fun p q => aux_sym_10705 (hM p q) hd
  have aux_sym_10077 : ∀ p q, aux_sym_9536 (G d) X.y (M.updateRow b (Pi.single a 1) p q) := by
    intro p q
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne q a with rfl | hq
      · simpa using h1
      · simpa [Pi.single_apply, hq] using h0
    · exact hM' p q
  have hadj := det_of_matrix_lem_2 hs X hind (hr.trans hd) _ aux_sym_10077
  have aux_sym_6395 := det_of_matrix_lem_2 hs X hind (hr.trans hd) M hM'
  have hinv := (aux_lem_28207 hs X hind aux_sym_6395 aux_sym_6395).2.1
  have := (aux_lem_28207 hs X hind hinv (aux_sym_10705 hadj (h_step_48755.aux_sym_117 _).le)).1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  exact this

private theorem mvpoly_prod_mem_of_finset_lem {σ ι : Type} (s : Finset ι) (l : ι → σ) (p : ι → ℕ) {d : ℕ}
    (hd : ∑ j ∈ s, p j ≤ d) :
    aux_sym_388 d (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) := by
  classical
  have e : (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (l j) (p j)) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.X_pow_eq_monomial
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ j ∈ s, ((MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ s, p j := Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      _ ≤ d := hd
  · rw [e, MvPolynomial.support_monomial]
    simpa [MvPolynomial.coeff_monomial] using Nat.one_le_two_pow

private theorem prod_of_sum_lem {G : ℕ → ℕ} (hs : AuxNs32.AuxNs263 G) (E : AuxNs1828) {n d : ℕ}
    (t : Fin n → E.K) (aux_sym_9449 : ∀ j, t j ≠ 0) (htd : ∀ j, aux_sym_9536 d E.y (t j)) (p q : Fin n → ℕ)
    (hp : ∑ j, p j ≤ d) (hq : ∑ j, q j ≤ d) :
    aux_sym_9536 (G d) E.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := by
  have aux_sym_8036 : (∏ j, t j ^ q j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (aux_sym_9449 j)
  refine (hs.2.1 E d (Fin n)).1 t _ htd
    ⟨_, _, mvpoly_prod_mem_of_finset_lem Finset.univ id p hp, mvpoly_prod_mem_of_finset_lem Finset.univ id q hq, ?_, ?_⟩
  · simpa only [map_prod, map_pow, MvPolynomial.aeval_X, id] using aux_sym_8036
  · simp only [map_prod, map_pow, MvPolynomial.aeval_X, id]
    field_simp

private theorem aux_lem_21610 {G : ℕ → ℕ} (h_step_33896 : derivationDef_59 G) (X : AuxStruct121) {L e r m : ℕ}
    (aux_sym_2965 : X.AuxNs32 L) (h_step_49257 : m ≤ L) (h_step_52494 : G L ≤ e) (hgen : auxDef_12161 e X.y X.z)
    (v : Fin r → Derivation ℚ X.K X.K) (aux_sym_6589 : X.AuxNs670 L v) {x : X.K} (hx : aux_sym_9536 L X.y x) :
    ∀ n ≤ m, ∀ a : Fin n → Fin r, aux_sym_133 (v ∘ a) x ∈ X.z.A := fun n hn a =>
  hgen _ (aux_sym_10705 (h_step_33896 X L n (v ∘ a) x aux_sym_2965 (hn.trans h_step_49257)
    (fun b => ⟨aux_sym_6589.1 (a b), fun i => aux_sym_6589.2.2 (a b) i⟩) hx) h_step_52494)

private theorem prod_eq_of_finset_lem_5 {K : Type} [Field K] (z : AuxStruct13 K ℚ) {n : ℕ} (t : Fin n → K)
    (ht : ∀ j, t j ∈ z.A) (k : ℕ) (T : Finset (Fin n)) :
    finsetProdDef_23 t k T ∈ z.A ∧
      z.val (finsetProdDef_23 t k T) = ∏ j, if j ∈ T then z.val (t j) ^ k else 1 := by
  unfold finsetProdDef_23
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if j ∈ T then t j ^ k else 1) ∈ z.A :=
    fun j _ => by
      split_ifs
      · exact z.A.pow_mem (ht j) k
      · exact z.A.one_mem
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [AuxNs2937.aux_lem_14696 z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact AuxNs2937.aux_lem_531 z (ht j) k
  · exact AuxNs2937.aux_lem_319 z

private theorem prod_mem_of_finset_lem_6 {K : Type} [Field K] (z : AuxStruct13 K ℚ) (hz : AuxNs245 z)
    {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ∈ z.A) (h0 : ∀ j, z.val (t j) ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) (b : Fin n → Fin k) :
    finsetProdDef_13 t k T b ∈ z.A ∧ z.val (finsetProdDef_13 t k T b) =
      ∏ j, if j ∈ T then (z.val (t j))⁻¹ ^ (k - (b j : ℕ)) else z.val (t j) ^ (b j : ℕ) := by
  unfold finsetProdDef_13
  have hinv := fun j => AuxNs2937.aux_sym_63 z hz (ht j) (h0 j)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j ∈ T then (t j)⁻¹ ^ (k - (b j : ℕ)) else t j ^ (b j : ℕ)) ∈ z.A := fun j _ => by
    split_ifs
    · exact z.A.pow_mem (hinv j).1 _
    · exact z.A.pow_mem (ht j) _
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [AuxNs2937.aux_lem_14696 z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [AuxNs2937.aux_lem_531 z (hinv j).1, (hinv j).2]
  · exact AuxNs2937.aux_lem_531 z (ht j) _

private theorem eq_of_matrix_lem_308 {K : Type} [Field K] (z : AuxStruct13 K ℚ) {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) K) (hA : ∀ i j, A i j ∈ z.A) (hB : ∀ i j, B i j ∈ z.A) :
    (A * B).map z.val = A.map z.val * B.map z.val := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [AuxNs2937.sum_lem_4 z _ _ fun l _ => z.A.mul_mem (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ => AuxNs2937.aux_lem_585 z (hA i l) (hB l j)

private theorem lt_of_option_lem_4 (μ : ℝ) (w : Option Nat.Primes) : 0 < AuxNs1934.bound μ w := by
  cases w <;> simp [AuxNs1934.bound, Real.exp_pos]

private theorem eq_of_option_lem_63 (Λ μ : ℝ) (m : ℕ) (w : Option Nat.Primes) :
    AuxNs1934.bound (-Λ) w ^ m * AuxNs1934.bound μ w = AuxNs1934.bound (μ - m * Λ) w ^ 1 := by
  cases w with
  | none =>
    simp only [AuxNs1934.bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [AuxNs1934.bound]

private theorem log_sum_le_lem_34 (aux_sym_7738 : AuxNs1230) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (aux_sym_5179 w x))).Finite ∧
      ∑ᶠ w, Real.log (max 1 (aux_sym_5179 w x)) ≤ ht x := by
  obtain ⟨aux_sym_1515, -, aux_sym_8200⟩ := aux_sym_7738
  obtain ⟨hfin, hsum, hle⟩ := aux_sym_8200 x hx
  have hpos : ∀ w, 0 < aux_sym_5179 w x := fun w => by rw [← aux_sym_1515]; exact (aux_sym_195 w).pos hx
  have key : ∀ w, Real.log (max 1 (aux_sym_5179 w x)) =
      (Real.log (aux_sym_5179 w x) + |Real.log (aux_sym_5179 w x)|) / 2 := by
    intro w
    rcases le_total (aux_sym_5179 w x) 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one, abs_of_nonpos (Real.log_nonpos (hpos w).le h1)]
      ring
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
  have h1 : (Function.support fun w => Real.log (max 1 (aux_sym_5179 w x))) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset] at hw ⊢
    intro h0
    apply hw
    rw [key, h0]
    simp
  have h2 : (Function.support fun w => |Real.log (aux_sym_5179 w x)|) ⊆ hfin.toFinset := by
    intro w hw
    simpa [Function.mem_support] using hw
  have h3 : (Function.support fun w => Real.log (aux_sym_5179 w x)) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hfin.toFinset.finite_toSet.subset h1, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h1]
  rw [finsum_eq_sum_of_support_subset _ h3] at hsum
  rw [finsum_eq_sum_of_support_subset _ h2] at hle
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
  linarith

theorem aux_lem_13438 : auxDef_5304 := by
  intro aux_sym_7738 leading G G' hG hs aux_sym_1515 aux_sym_2511 hvol h_step_33896 h_step_52772 X E Φ r n k m g v i y Λ η J h_step_14730 hΦ
    h_step_31574 h_step_21514 h_step_26365 h_step_54498 hy aux_sym_8976 aux_sym_8036
  classical
  have h_step_48755 : aux_sym_8606 G := hG.1
  have h_step_21305 : ∀ j ≤ 99, G^[j] g ≤ G' g := fun j hj => hG.le le_rfl hj
  have hmono : ∀ {j j' : ℕ}, j ≤ j' → G^[j] g ≤ G^[j'] g := fun h => h_step_48755.aux_sym_3857 h le_rfl
  have aux_sym_2965 : X.AuxNs32 g := h_step_14730.1
  have hind : AlgebraicIndependent ℚ X.y := (aux_sym_2965 : AuxNs302 g X.toAuxStruct16 X.y X.c X.w).indep
  have hsg : X.s ≤ g := by have := (aux_sym_2965 : AuxNs302 g X.toAuxStruct16 X.y X.c X.w).card_le; omega
  have hgen : auxDef_12161 (G' g) X.y X.z := h_step_14730.2.2.2
  have h_step_46141 : ∀ j ≤ 98, X.AuxNs1374 (G^[j] g) (G (G^[j] g)) J := fun j hj =>
    aux_lem_20275 X h_step_14730 (h_step_48755.aux_sym_582 j g)
      (by rw [← Function.iterate_succ_apply' G j g]; exact h_step_21305 _ (by omega))
  have h_step_12510 : X.AuxNs1374 g (G g) J := h_step_46141 0 (by omega)
  have h_step_10985 := aux_sym_2511 X g (Fin r) v aux_sym_2965 h_step_31574
  have hrs : r ≤ X.s := by simpa using h_step_10985.1
  set t : Fin n → X.K := X.T ∘ i with h_step_40009
  have h_step_14449 : ∀ j, t j ∈ Φ := fun j => (hΦ.2.2 (i j)).1
  have aux_sym_9449 : ∀ j, t j ≠ 0 := fun j => hΦ.2.1 _ (h_step_14449 j)
  have aux_sym_1552 : ∀ j, aux_sym_9536 g X.y (t j) := fun j => hΦ.1.2 _ (h_step_14449 j)
  have htA : ∀ j, t j ∈ X.z.A := fun j => X.mem.2.2 (i j)
  have h_step_29964 : ∀ j, X.z.val (t j) ≠ 0 := fun j => ((aux_sym_1515 X g J).2 h_step_12510 (t j) (aux_sym_1552 j)).1 (aux_sym_9449 j)
  have hnk : n * k ≤ G^[1] g := h_step_48755.aux_sym_351 (i := 0) (by simp; omega) (by simp; omega)
  have hsum : ∀ p : Fin n → ℕ, (∀ j, p j ≤ k) → ∑ j, p j ≤ G^[1] g := fun p hp =>
    le_trans (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hp j) hnk
  have h_step_30950 : ∀ j, aux_sym_9536 (G^[1] g) X.y (t j) := fun j =>
    aux_sym_10705 (aux_sym_1552 j) (h_step_48755.aux_sym_582 1 g)
  have h_step_30744 : ∀ p q : Fin n → ℕ, (∀ j, p j ≤ k) → (∀ j, q j ≤ k) →
      aux_sym_9536 (G^[7] g) X.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := fun p q hp hq =>
    aux_sym_10705 (prod_of_sum_lem hs (auxDef_5365 X hind) t aux_sym_9449 h_step_30950 p q (hsum p hp) (hsum q hq))
      (by rw [← Function.iterate_succ_apply' G 1 g]; exact hmono (by norm_num))
  have h_step_11668 : ∀ b : Fin n → Fin k, aux_sym_9536 (G^[7] g) X.y (aux_decl_196 t b) := fun b => by
    have := h_step_30744 (fun j => b j) (fun _ => 0) (fun j => (b j).isLt.le) (fun _ => Nat.zero_le _)
    simpa [aux_decl_196] using this
  have h_step_37411 : ∀ T : Finset (Fin n), aux_sym_9536 (G^[7] g) X.y (finsetProdDef_23 t k T)⁻¹ := fun T => by
    have := h_step_30744 (fun _ => 0) (fun j => if j ∈ T then k else 0) (fun _ => Nat.zero_le _)
      (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then k else 0)) = finsetProdDef_23 t k T := by
      unfold finsetProdDef_23
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at this
    simpa using this
  have h_step_40737 : ∀ (T : Finset (Fin n)) (b : Fin n → Fin k),
      aux_sym_9536 (G^[7] g) X.y (finsetProdDef_13 t k T b) := fun T b => by
    have := h_step_30744 (fun j => if j ∈ T then 0 else b j) (fun j => if j ∈ T then k - b j else 0)
      (fun j => by have := (b j).isLt; split_ifs <;> omega) (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then 0 else (b j : ℕ))) /
        (∏ j, t j ^ (if j ∈ T then k - (b j : ℕ) else 0)) = finsetProdDef_13 t k T b := by
      unfold finsetProdDef_13
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [inv_pow]
    rwa [e] at this
  have hMf : ∀ f : X.K, f ∈ Φ → ∀ a, aux_sym_9536 (G^[3] g) X.y (v a f / f) := fun f hf a =>
    aux_lem_17213 hs h_step_48755 X hind (h_step_10985.2.1 a f (hΦ.1.2 f hf))
      (aux_sym_10705 (hΦ.1.2 f hf) (h_step_48755.aux_sym_117 g).le)
  have aux_sym_6505 : G^[7] g ≤ G' g := h_step_21305 7 (by norm_num)
  have h_step_54951 : g ≤ G^[7] g := h_step_48755.aux_sym_582 7 g
  have h_step_30498 : ∀ x, aux_sym_9536 (G^[7] g) X.y x → x ∈ X.z.A := fun x hx =>
    hgen x (aux_sym_10705 hx aux_sym_6505)
  have h_step_31750 : X.AuxNs32 (G^[7] g) := aux_sym_7553 X aux_sym_2965 h_step_54951
  have h_step_47570 : X.AuxNs670 (G^[7] g) v := aux_sym_6036 X h_step_31574 h_step_54951
  have aux_sym_1374 : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have h_step_17359 : ∀ {x : X.K}, aux_sym_9536 (G^[7] g) X.y x → ∀ n' ≤ m, ∀ a : Fin n' → Fin r,
      aux_sym_133 (v ∘ a) x ∈ X.z.A := fun hx =>
    aux_lem_21610 h_step_33896 X h_step_31750 (by omega) (by rw [aux_sym_1374]; exact h_step_21305 8 (by norm_num)) hgen v h_step_47570 hx
  obtain ⟨e, he, h_step_45126⟩ := h_step_54498
  obtain ⟨I, hI⟩ := aux_sym_5167.V.aux_sym_6479.AuxNs5464.Order.sum_ne_zero_lem_8 e he
    (fun a : Fin m → Fin r => ∑ b, y b * X.z.val (aux_sym_133 (v ∘ a) (aux_decl_196 t b))) aux_sym_8036
  set θ : ℚ :=
    ∑ a : Fin m → Fin r, (∏ j, e (I j) (a j)) * ∑ b, y b * X.z.val (aux_sym_133 (v ∘ a) (aux_decl_196 t b))
    with hθ
  have h_step_54337 : θ ≠ 0 := hI
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => finsetProdDef_13 t k p.1 p.2
  have h_step_31628 : S.card ≤ G^[7] g := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    exact (h_step_48755.aux_sym_351 (i := 1) (h_step_48755.aux_sym_1341 (i := 0) (by simp; omega))
      (h_step_48755.aux_sym_32 (i := 0) (by simp; omega) (by simp; omega))).trans (hmono (by norm_num))
  obtain ⟨Φ', h_step_43071, hsub, h_step_38512⟩ := h_step_52772 X E Φ S r m (G^[7] g) v J (h_step_46141 7 (by norm_num))
    (aux_sym_1765 X hΦ h_step_54951) h_step_47570 ⟨h_step_31628, fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact h_step_40737 p.1 p.2⟩ (by omega)
  obtain ⟨hv₁, h_step_31306, -, -⟩ := hvol X E Φ g (Fin r) v J h_step_12510 hΦ h_step_31574
  obtain ⟨hv', h_step_30417, -, -⟩ := hvol X E Φ' (G (G^[7] g)) (Fin r) v J
    (by rw [aux_sym_1374]; exact h_step_46141 8 (by norm_num)) h_step_43071
    (aux_sym_6036 X h_step_31574 (by rw [aux_sym_1374]; exact h_step_48755.aux_sym_582 8 g))
  refine ⟨Φ', aux_sym_1765 X h_step_43071 (by rw [aux_sym_1374]; exact h_step_21305 8 (by norm_num)), hsub, ?_⟩
  have h_step_12597 : ∀ w x, aux_sym_195 w x = aux_sym_5179 w x := aux_sym_7738.1
  have aux_sym_547 : ∀ w x, 0 ≤ aux_sym_5179 w x := fun w x => by rw [← h_step_12597]; exact (aux_sym_195 w).nonneg _
  let aux_sym_7481 : Option Nat.Primes → ℝ := fun w => X.finsetOptionDef_6 E Φ v w ^ 2 ^ m
  let h_step_16936 : Option Nat.Primes → ℝ := fun w =>
    X.finsetOptionDef_6 E Φ' v w ^ 2 ^ m * ∏ j, max 1 (aux_sym_5179 w (X.z.val (t j))) ^ k
  have hM : ∀ w, 0 < ∏ j, max 1 (aux_sym_5179 w (X.z.val (t j))) ^ k :=
    fun w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hloc : ∀ w, 0 < aux_sym_7481 w ∧ 0 < h_step_16936 w ∧ aux_sym_5179 w θ * aux_sym_7481 w ≤
      aux_decl_754 (aux_sym_195 w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        AuxNs1934.bound (k * J - m * Λ) w ^ 1 * h_step_16936 w := by
    intro w
    have hV₁ := (hv₁ w).1
    have hV' := (hv' w).1
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM w), ?_⟩
    obtain ⟨f, C, hf, h_step_35176, hW⟩ := h_step_38512 w
    set Mf : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a q => v a (f q) / f q with h_step_38725
    have h_step_54642 : ∀ p q, aux_sym_9536 (G^[3] g) X.y (Mf p q) := fun p q => hMf (f q) (hf q).1 p
    have h_step_18806 : Mf⁻¹ = C := Matrix.inv_eq_left_inv h_step_35176
    have h_step_395 : ∀ p q, aux_sym_9536 (G^[7] g) X.y (C p q) := fun p q => by
      rw [← h_step_18806]
      have := of_matrix_lem_50 hs h_step_48755 X hind (d := G^[3] g)
        ((hrs.trans hsg).trans (h_step_48755.aux_sym_582 3 g)) Mf h_step_54642 p q
      rwa [← Function.iterate_add_apply] at this
    have h_step_5088 : ∀ p q, Mf p q ∈ X.z.A := fun p q =>
      h_step_30498 _ (aux_sym_10705 (h_step_54642 p q) (hmono (by norm_num)))
    have hCA : ∀ p q, C p q ∈ X.z.A := fun p q => h_step_30498 _ (h_step_395 p q)
    set s : Matrix (Fin r) (Fin r) ℚ := e * Mf.map X.z.val with h_step_18713
    have hsq : ∀ I' q, s I' q = Matrix.mulVec e (X.row v (f q)) I' := by
      intro I' q
      simp [h_step_18713, h_step_38725, Matrix.mul_apply, Matrix.mulVec, dotProduct, AuxStruct121.row]
    have aux_sym_2136 : e = s * C.map X.z.val := by
      rw [h_step_18713, Matrix.mul_assoc, ← eq_of_matrix_lem_308 X.z Mf C h_step_5088 hCA, mul_eq_one_comm.1 h_step_35176,
        Matrix.map_one _ (AuxNs2937.aux_sym_290 X.z) (AuxNs2937.aux_lem_319 X.z), Matrix.mul_one]
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < aux_sym_5179 w (X.z.val (t j))
    have h_step_1243 : ∀ j, j ∈ T ↔ 1 < aux_sym_5179 w (X.z.val (t j)) := fun j => by simp [T]
    have h_step_16138 := prod_eq_of_finset_lem_5 X.z t htA k T
    have h_step_8275 : X.z.val (finsetProdDef_23 t k T) ≠ 0 := by
      rw [h_step_16138.2]
      exact Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · exact pow_ne_zero _ (h_step_29964 j)
        · exact one_ne_zero
    have h_step_53822 := AuxNs2937.aux_sym_63 X.z X.isLocal h_step_16138.1 h_step_8275
    have aux_sym_446 : ∀ b, (finsetProdDef_23 t k T)⁻¹ * aux_decl_196 t b = finsetProdDef_13 t k T b := fun b => by
      rw [aux_sym_5167.V.aux_sym_6479.AuxNs5464.Order.eq_of_finset_lem_305 t aux_sym_9449 T b,
        inv_mul_cancel_left₀ (aux_sym_5167.V.aux_sym_6479.AuxNs5464.Order.ne_zero_of_finset_lem_24 t aux_sym_9449 k T)]
    have h_step_2030 : ∀ κ : Fin m → Fin r, ∑ α : Fin m → Fin r, (∏ j, C.map X.z.val (κ j) (α j)) *
        ∑ b, y b * X.z.val (aux_sym_133 (v ∘ α) (aux_decl_196 t b)) = X.z.val (finsetProdDef_23 t k T) *
          ∑ b, y b * X.z.val (aux_sym_133 (fun j => ∑ q, C (κ j) q • v q) (finsetProdDef_13 t k T b)) := by
      intro κ
      have hmem : ∀ n' ≤ m, ∀ α : Fin n' → Fin r, aux_sym_133 (v ∘ α) (finsetProdDef_23 t k T)⁻¹ ∈ X.z.A ∧
          (∀ j q, aux_sym_133 (v ∘ α) (C (κ j) q) ∈ X.z.A) ∧ ∀ b, aux_sym_133 (v ∘ α) (aux_decl_196 t b) ∈ X.z.A :=
        fun n' hn' α => ⟨h_step_17359 (h_step_37411 T) n' hn' α, fun j q => h_step_17359 (h_step_395 _ _) n' hn' α,
          fun b => h_step_17359 (h_step_11668 b) n' hn' α⟩
      have hlead := leading X.K (Fin n → Fin k) X.z r m v (fun j q => C (κ j) q)
        (finsetProdDef_23 t k T)⁻¹ (fun b => aux_decl_196 t b) y hmem aux_sym_8976
      simp only [aux_sym_446, h_step_53822.2] at hlead
      simp only [Matrix.map_apply]
      rw [hlead, mul_inv_cancel_left₀ h_step_8275]
    have aux_sym_4200 : θ = ∑ κ : Fin m → Fin r, (∏ j, s (I j) (κ j)) * (X.z.val (finsetProdDef_23 t k T) *
        ∑ b, y b * X.z.val (aux_sym_133 (fun j => ∑ q, C (κ j) q • v q) (finsetProdDef_13 t k T b))) := by
      rw [hθ, aux_sym_2136]
      refine (aux_sym_5167.V.aux_sym_6479.AuxNs5464.Order.sum_prod_of_matrix_lem_2 s (C.map X.z.val)
        (fun α => ∑ b, y b * X.z.val (aux_sym_133 (v ∘ α) (aux_decl_196 t b))) I).trans ?_
      exact Finset.sum_congr rfl fun κ _ => congrArg ((∏ j, s (I j) (κ j)) * ·) (h_step_2030 κ)
    have h_step_55359 : ∀ b, aux_sym_5179 w (X.z.val (finsetProdDef_13 t k T b)) ≤ 1 := by
      intro b
      rw [(prod_mem_of_finset_lem_6 X.z X.isLocal t htA h_step_29964 k T b).2, ← h_step_12597, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (aux_sym_195 w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, map_inv₀, h_step_12597]
        exact pow_le_one₀ (inv_nonneg.2 (aux_sym_547 _ _)) (inv_le_one_of_one_le₀ ((h_step_1243 j).1 hj).le)
      · rw [map_pow, h_step_12597]
        exact pow_le_one₀ (aux_sym_547 _ _) (not_lt.1 fun h1 => hj ((h_step_1243 j).2 h1))
    have hG : aux_sym_195 w (X.z.val (finsetProdDef_23 t k T)) =
        ∏ j, max 1 (aux_sym_5179 w (X.z.val (t j))) ^ k := by
      rw [h_step_16138.2, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, h_step_12597, max_eq_right ((h_step_1243 j).1 hj).le]
      · rw [map_one, max_eq_left (not_lt.1 fun h1 => hj ((h_step_1243 j).2 h1)), one_pow]
    have h_step_32225 : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        aux_sym_195 w (X.z.val (aux_sym_133 (fun j => ∑ q, C (κ j) q • v q) (finsetProdDef_13 t k T b))) ≤
          X.finsetOptionDef_6 E Φ' v w ^ 2 ^ m / X.finsetOptionDef_6 E Φ v w ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), h_step_12597]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (h_step_55359 b) κ
    have hP : ∀ (κ : Fin m → Fin r) j, aux_sym_195 w (s (I j) (κ j)) ≤ AuxNs1934.bound (-Λ) w :=
      fun κ j => by
        rw [hsq, h_step_12597]
        exact h_step_45126 w (f (κ j)) (hf _).1 (hf _).2 (I j)
    have hY : ∀ b, aux_sym_195 w (y b) ≤ AuxNs1934.bound (k * J) w := fun b => by
      rw [h_step_12597]
      exact hy w b
    have hb := aux_sym_5167.V.aux_sym_6479.AuxNs5464.Order.card_sum_le_lem_8 (aux_sym_195 w) (fun κ j => s (I j) (κ j))
      (X.z.val (finsetProdDef_23 t k T)) y
      (fun κ b => X.z.val (aux_sym_133 (fun j => ∑ q, C (κ j) q • v q) (finsetProdDef_13 t k T b)))
      _ _ _ (lt_of_option_lem_4 _ w).le (lt_of_option_lem_4 _ w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY h_step_32225
    rw [hG] at hb
    have hV0 : X.finsetOptionDef_6 E Φ v w ^ 2 ^ m ≠ 0 := (pow_pos hV₁ _).ne'
    show aux_sym_5179 w θ * X.finsetOptionDef_6 E Φ v w ^ 2 ^ m ≤
      aux_decl_754 (aux_sym_195 w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        AuxNs1934.bound (k * J - m * Λ) w ^ 1 *
          (X.finsetOptionDef_6 E Φ' v w ^ 2 ^ m * ∏ j, max 1 (aux_sym_5179 w (X.z.val (t j))) ^ k)
    rw [← h_step_12597, aux_sym_4200, ← eq_of_option_lem_63]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = _ := by
        field_simp
  have h_step_30808 : (Function.support fun w => Real.log (aux_sym_7481 w)).Finite := h_step_31306.subset fun w hw => by
    simp only [Function.mem_support, aux_sym_7481, Real.log_pow] at hw ⊢
    exact fun h0 => hw (by rw [h0, mul_zero])
  have h_step_12701 := fun j => log_sum_le_lem_34 aux_sym_7738 (h_step_29964 j)
  have h_step_55675 : (fun w => Real.log (h_step_16936 w)) = fun w =>
      ((2 ^ m : ℕ) : ℝ) * Real.log (X.finsetOptionDef_6 E Φ' v w) +
        (k : ℝ) * ∑ j, Real.log (max 1 (aux_sym_5179 w (X.z.val (t j)))) := by
    funext w
    simp only [h_step_16936]
    rw [Real.log_mul (pow_ne_zero _ (hv' w).1.ne') (hM w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  obtain ⟨h_step_4776, h_step_23339⟩ := aux_sym_5167.V.aux_sym_6479.AuxNs5464.Order.sum_eq_lem_674 _ _ (((2 ^ m : ℕ) : ℝ))
    (k : ℝ) h_step_30417 fun j => (h_step_12701 j).1
  rw [← h_step_55675] at h_step_4776 h_step_23339
  have h_step_54013 : ∑ᶠ w, Real.log (aux_sym_7481 w) = ((2 ^ m : ℕ) : ℝ) * X.aux_sym_10069 E Φ v := by
    simp only [aux_sym_7481, Real.log_pow]
    rw [AuxStruct121.aux_sym_10069, mul_finsum]
  have key := aux_lem_16288 aux_sym_7738 aux_sym_7481 h_step_16936 _ _ 1 θ h_step_54337 h_step_30808 h_step_4776 hloc
  rw [h_step_54013, h_step_23339] at key
  have h_step_9875 : ∑ j, ∑ᶠ w, Real.log (max 1 (aux_sym_5179 w (X.z.val (t j)))) ≤ n * (η * J) := by
    calc _ ≤ ∑ _j : Fin n, η * J := Finset.sum_le_sum fun j _ => (h_step_12701 j).2.trans (h_step_26365 (i j))
      _ = n * (η * J) := by simp
  have hN : ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) ≤ G' g := by
    have h1 : r ^ m * k ^ n ≤ G' g :=
      (h_step_48755.aux_sym_351 (i := 1) (h_step_48755.aux_sym_32 (i := 0) (by simp; omega) (by simp; omega))
        (h_step_48755.aux_sym_32 (i := 0) (by simp; omega) (by simp; omega))).trans (h_step_21305 2 (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * (1 + n * η) * J = k * J + k * (n * (η * J)) := by ring
  have h_step_17524 : ∑ᶠ w, Real.log (X.finsetOptionDef_6 E Φ' v w) = X.aux_sym_10069 E Φ' v := rfl
  rw [h_step_17524] at key
  rw [e1, mul_sub]
  push_cast at key
  linarith [mul_le_mul_of_nonneg_left h_step_9875 hk]

end aux_sym_5167.V.AuxNs1934.AuxNs5464
