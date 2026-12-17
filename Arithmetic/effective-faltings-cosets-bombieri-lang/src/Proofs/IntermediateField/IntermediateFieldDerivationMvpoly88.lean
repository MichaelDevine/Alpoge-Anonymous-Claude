module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq36

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133 aux_decl_196)
open Fintype (card)

private def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_mvpoly_lem_5 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : mvpolyCoeffSumDef_22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl

private theorem le_of_mvpoly_lem_175 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 support_add, coeff_sum_eq_of_mvpoly_lem_5 (P := P) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_5 (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    have hc : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [hc]; exact Int.natAbs_add_le _ _

private theorem sum_le_of_mvpoly_finset_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_175 _ _).trans (by omega)

private theorem aux_le_lem_10512 {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    mvpolyCoeffSumDef_22 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 support_monomial_subset, Finset.sum_singleton]; simp

private theorem le_of_mvpoly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  calc mvpolyCoeffSumDef_22 (P * Q)
      = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          mvpolyCoeffSumDef_22 (monomial a (P.coeff a) * monomial b (Q.coeff b)) :=
        (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun a _ => sum_le_of_mvpoly_finset_lem_10 _ _)
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [monomial_mul_monomial, ← Int.natAbs_mul]; exact aux_le_lem_10512 _ _
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by rw [mvpolyCoeffSumDef_22, mvpolyCoeffSumDef_22, Finset.sum_mul_sum]

private theorem prod_le_of_mvpoly_finset_lem_11 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [C_1] using aux_le_lem_10512 (σ := σ) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem mvpoly_le_lem_271 {σ : Type} (i : σ) (e : ℕ) :
    mvpolyCoeffSumDef_22 (X i ^ e : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]; exact aux_le_lem_10512 _ _

private theorem mvpoly_le_lem_101 {σ : Type} (i : σ) : mvpolyCoeffSumDef_22 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using mvpoly_le_lem_271 i 1

private theorem le_of_mvpoly_lem_74 {σ : Type} (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (-P) ≤ mvpolyCoeffSumDef_22 P := by
  have h : -P = monomial 0 (-1) * P := by rw [← C_apply, C_neg, C_1, neg_one_mul]
  rw [h]
  exact (le_of_mvpoly_lem_62 _ _).trans
    (by simpa using Nat.mul_le_mul_right _ (aux_le_lem_10512 (σ := σ) 0 (-1)))

private theorem le_of_mvpoly_lem_68 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (rename f P) ≤ mvpolyCoeffSumDef_22 P := by
  calc mvpolyCoeffSumDef_22 (rename f P) = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, rename f (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_22 (rename f (monomial a (P.coeff a))) := sum_le_of_mvpoly_finset_lem_10 _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [rename_monomial]; exact aux_le_lem_10512 _ _
    _ = mvpolyCoeffSumDef_22 P := rfl

private theorem mvpoly_le_lem_153 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (pderiv i P) ≤ P.totalDegree * mvpolyCoeffSumDef_22 P := by
  calc mvpolyCoeffSumDef_22 (pderiv i P) = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, pderiv i (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_22 (pderiv i (monomial a (P.coeff a))) := sum_le_of_mvpoly_finset_lem_10 _ _
    _ ≤ ∑ a ∈ P.support, P.totalDegree * (P.coeff a).natAbs := Finset.sum_le_sum fun a ha => by
        rw [pderiv_monomial]
        refine (aux_le_lem_10512 _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul_right _
          ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree _ _))
    _ = P.totalDegree * mvpolyCoeffSumDef_22 P := by rw [mvpolyCoeffSumDef_22, Finset.mul_sum]

private theorem aux_sym_6705 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  have := Finsupp.degree_mono (tsub_le_self : a - Finsupp.single i 1 ≤ a)
  simpa [Finsupp.degree_apply, Finsupp.sum] using this

private theorem aeval_eq_of_derivation_lem_3 {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (u : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval u P) = ∑ i, aeval u (pderiv i P) * D (u i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : aeval u (C c : MvPolynomial σ ℤ) = algebraMap ℚ K (c : ℚ) := by simp
    rw [h, D.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : ∀ i, aeval u (pderiv i (p * X j)) * D (u i) =
        aeval u (pderiv i p) * D (u i) * u j + if i = j then aeval u p * D (u j) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      ← Finset.sum_mul]
    ring

private theorem mvpoly_card_le_of_derivation_lem_2 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (u : σ → K) {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (Q : Fin r → σ → MvPolynomial σ ℤ)
    (hQ : ∀ a l, aeval u (Q a l) = v a (u l)) (q R : ℕ) (hq : ∀ a l, (Q a l).totalDegree ≤ q)
    (hR : ∀ a l, mvpolyCoeffSumDef_22 (Q a l) ≤ R) (P : MvPolynomial σ ℤ) :
    ∀ (m : ℕ) (a : Fin m → Fin r), ∃ P' : MvPolynomial σ ℤ, P'.totalDegree ≤ P.totalDegree + m * q ∧
      mvpolyCoeffSumDef_22 P' ≤ mvpolyCoeffSumDef_22 P * (card σ * (P.totalDegree + m * q) * R) ^ m ∧
      aeval u P' = aux_sym_133 (v ∘ a) (aeval u P) := by
  intro m
  induction m with
  | zero => intro a; exact ⟨P, by simp, by simp, by simp [aux_sym_133]⟩
  | succ m ih =>
    intro a
    obtain ⟨P', aux_sym_8921, hnorm, heq⟩ := ih (a ∘ Fin.succ)
    refine ⟨∑ i, pderiv i P' * Q (a 0) i, ?_, ?_, ?_⟩
    · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      have := aux_sym_6705 i P'
      have := hq (a 0) i
      rw [add_mul, one_mul]
      omega
    · have hW : card σ * (P.totalDegree + m * q) * R ≤
          card σ * (P.totalDegree + (m + 1) * q) * R := by
        gcongr; omega
      have h_step_13311 : P'.totalDegree ≤ P.totalDegree + (m + 1) * q := by rw [add_mul]; omega
      calc mvpolyCoeffSumDef_22 (∑ i, pderiv i P' * Q (a 0) i)
          ≤ ∑ i : σ, P'.totalDegree * mvpolyCoeffSumDef_22 P' * R :=
            (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun i _ => (le_of_mvpoly_lem_62 _ _).trans
              (Nat.mul_le_mul (mvpoly_le_lem_153 i P') (hR (a 0) i)))
        _ = card σ * (P'.totalDegree * mvpolyCoeffSumDef_22 P' * R) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ card σ * ((P.totalDegree + (m + 1) * q) *
              (mvpolyCoeffSumDef_22 P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ m) * R) := by
            gcongr
            exact hnorm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW m))
        _ = mvpolyCoeffSumDef_22 P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ (m + 1) := by ring
    · rw [map_sum]
      simp only [map_mul, hQ]
      rw [← aeval_eq_of_derivation_lem_3, heq, aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs273.eq_of_derivation_lem_135]
      rfl

private theorem mvpoly_le_lem_133 {σ : Type} : mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1, C_apply]; exact aux_le_lem_10512 _ _

private theorem prod_le_of_mvpoly_finset_lem_6 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, mvpolyCoeffSumDef_22 (f i) ≤ 1) : mvpolyCoeffSumDef_22 (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_le_lem_133 (σ := σ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (le_of_mvpoly_lem_62 _ _).trans ?_
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    calc mvpolyCoeffSumDef_22 (f i) * mvpolyCoeffSumDef_22 (∏ l ∈ s, f l) ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_sym_4179 (G : ℕ → ℕ) (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G)
    (hD : derivationDef_119 G) (AuxStruct76 : AuxStruct121) (r g : ℕ) (v : Fin r → Derivation ℚ AuxStruct76.K AuxStruct76.K)
    (hX : AuxStruct76.AuxNs32 g) (aux_sym_6589 : AuxStruct76.AuxNs670 g v) :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → AuxStruct76.K) (j : Fin AuxStruct76.s → σ)
      (Q : Fin r → σ → MvPolynomial σ ℤ),
      card σ ≤ g + g * g ∧ (∀ l, aux_sym_9536 (G (G (G g))) AuxStruct76.y (u l)) ∧ (∀ i, u (j i) = AuxStruct76.T i) ∧
      (∀ a l, aeval u (Q a l) = v a (u l)) ∧ (∀ a l, (Q a l).totalDegree ≤ 2 * G (G g) + 3) ∧
      ∀ a l, mvpolyCoeffSumDef_22 (Q a l) ≤ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) := by
  classical
  have hX' : AuxNs302 g AuxStruct76.toAuxStruct16 AuxStruct76.y AuxStruct76.c AuxStruct76.w := hX
  obtain ⟨hind, -, htop, hcard, hc, hw, hT⟩ := hX'
  let ξ := AuxStruct76.γ ⊕ AuxStruct76.ι ⊕ Fin AuxStruct76.s
  let x : ξ → AuxStruct76.K := Sum.elim AuxStruct76.c (Sum.elim AuxStruct76.w AuxStruct76.T)
  have h_step_44737 : card ξ ≤ g := by
    simp only [ξ, Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hx : ∀ l, aux_sym_9536 g AuxStruct76.y (x l) := by
    rintro (k | l | i)
    · exact hc k
    · exact hw l
    · exact hT i
  have hgen : ∀ f : AuxStruct76.K, f ∈ gen x := by
    intro f
    have hle : gen (Sum.elim AuxStruct76.c AuxStruct76.w) ≤ gen x := by
      refine IntermediateField.adjoin.mono ℚ _ _ ?_
      rintro _ ⟨k | l, rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr (Sum.inl l), rfl⟩
    exact hle (htop ▸ IntermediateField.mem_top)
  let E : AuxNs1828 := { K := AuxStruct76.K, τ := Fin AuxStruct76.m ⊕ Fin AuxStruct76.s, y := AuxStruct76.y, indep := hind }
  obtain ⟨hr, hvf, -, -⟩ := hD AuxStruct76 g (Fin r) v hX aux_sym_6589
  rw [Fintype.card_fin] at hr
  have h_step_47354 : g ≤ G g := (hG.aux_sym_117 g).le
  have hgd : g ≤ G (G g) := h_step_47354.trans (hG.aux_sym_117 _).le
  have aux_sym_9871 : E.AuxStruct302 (G g) x := by
    refine ⟨?_, h_step_44737.trans h_step_47354, fun l => aux_sym_10705 h_step_47354 (hx l)⟩
    show card (Fin AuxStruct76.m ⊕ Fin AuxStruct76.s) ≤ G g
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hquot : ∀ a l, AuxNs6360 (G (G g)) x (v a (x l)) := fun a l =>
    hS.2.2.2.2.1 E (G g) ξ x (v a (x l)) aux_sym_9871 (hvf a _ (hx l)) (hgen _)
  choose A B hA hB hB0 hAB using hquot
  obtain ⟨d, hd⟩ : ∃ d, d = G (G g) := ⟨_, rfl⟩
  rw [← hd] at hA hB hgd ⊢
  let σ := ξ ⊕ (Fin r × ξ)
  obtain ⟨u, hul, aux_sym_9599⟩ : ∃ u : σ → AuxStruct76.K, (∀ l, u (Sum.inl l) = x l) ∧
      ∀ p : Fin r × ξ, u (Sum.inr p) = (aeval x (B p.1 p.2))⁻¹ :=
    ⟨Sum.elim x _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨QL, h_step_52295⟩ : ∃ QL : Fin r → ξ → MvPolynomial σ ℤ,
      ∀ a l, QL a l = rename Sum.inl (A a l) * X (Sum.inr (a, l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨aux_sym_447, hQR⟩ : ∃ aux_sym_447 : Fin r → Fin r × ξ → MvPolynomial σ ℤ, ∀ a p, aux_sym_447 a p =
      -(X (Sum.inr p) ^ 2 * ∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxu : ∀ P : MvPolynomial ξ ℤ, aeval u (rename Sum.inl P) = aeval x P := fun P => by
    rw [aeval_rename, show u ∘ Sum.inl = x from funext hul]
  have hvx : ∀ a l, aeval u (QL a l) = v a (x l) := fun a l => by
    rw [h_step_52295, map_mul, hxu, aeval_X, aux_sym_9599, ← hAB, mul_right_comm, mul_inv_cancel₀ (hB0 a l), one_mul]
  have h_step_714 : ∀ a p, aeval u (aux_sym_447 a p) = v a (u (Sum.inr p)) := fun a p => by
    rw [hQR, aux_sym_9599, Derivation.leibniz_inv, aeval_eq_of_derivation_lem_3]
    simp only [map_neg, map_mul, map_pow, map_sum, hxu, aeval_X, aux_sym_9599, hvx, smul_eq_mul, neg_mul]
  have h_step_21788 : ∀ p : Fin r × ξ, ∀ l,
      (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ).totalDegree ≤ d ∧
      mvpolyCoeffSumDef_22 (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ) ≤ d * 2 ^ d := fun p l =>
    ⟨(totalDegree_rename_le _ _).trans ((aux_sym_6705 _ _).trans (hB p.1 p.2).1),
      (le_of_mvpoly_lem_68 _ _).trans ((mvpoly_le_lem_153 _ _).trans
        (Nat.mul_le_mul (hB p.1 p.2).1 (hB p.1 p.2).2))⟩
  have h_step_47151 : ∀ a l, (QL a l).totalDegree ≤ d + 1 ∧ mvpolyCoeffSumDef_22 (QL a l) ≤ 2 ^ d := fun a l => by
    rw [h_step_52295]
    refine ⟨(totalDegree_mul _ _).trans ?_, (le_of_mvpoly_lem_62 _ _).trans ?_⟩
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).1
      omega
    · have := (le_of_mvpoly_lem_68 (Sum.inl : ξ → σ) (A a l)).trans (hA a l).2
      have := mvpoly_le_lem_101 (Sum.inr (a, l) : σ)
      calc _ ≤ 2 ^ d * 1 := Nat.mul_le_mul ‹_› ‹_›
        _ = 2 ^ d := mul_one _
  have h4 : (2 : ℕ) ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
  have hRb : ∀ a p, (aux_sym_447 a p).totalDegree ≤ 2 * d + 3 ∧
      mvpolyCoeffSumDef_22 (aux_sym_447 a p) ≤ g * (d * 4 ^ d) := fun a p => by
    rw [hQR]
    refine ⟨?_, (le_of_mvpoly_lem_74 _).trans ((le_of_mvpoly_lem_62 _ _).trans ?_)⟩
    · rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      have : (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l).totalDegree ≤ 2 * d + 1 :=
        totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (by
          have := (h_step_21788 p l).1; have := (h_step_47151 a l).1; omega)
      omega
    · calc mvpolyCoeffSumDef_22 (X (Sum.inr p) ^ 2 : MvPolynomial σ ℤ) *
            mvpolyCoeffSumDef_22 (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l)
          ≤ 1 * ∑ l : ξ, d * 2 ^ d * 2 ^ d :=
            Nat.mul_le_mul (mvpoly_le_lem_271 _ _) ((sum_le_of_mvpoly_finset_lem_10 _ _).trans
              (Finset.sum_le_sum fun l _ => (le_of_mvpoly_lem_62 _ _).trans
                (Nat.mul_le_mul (h_step_21788 p l).2 (h_step_47151 a l).2)))
        _ = card ξ * (d * 4 ^ d) := by
            rw [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, h4]
        _ ≤ g * (d * 4 ^ d) := Nat.mul_le_mul_right _ h_step_44737
  refine ⟨σ, inferInstance, u, fun i => Sum.inl (Sum.inr (Sum.inr i)),
    fun a => Sum.elim (QL a) (aux_sym_447 a), ?_, ?_, fun i => hul _, ?_, ?_, ?_⟩
  · simp only [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add h_step_44737 (Nat.mul_le_mul (hr.trans
      (by simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)) h_step_44737)
  · rintro (l | p)
    · rw [hul]; exact aux_sym_10705 (hgd.trans (hG.aux_sym_117 _).le) (hx l)
    · rw [aux_sym_9599]
      have hxd : ∀ l, aux_sym_9536 d E.y (x l) := fun l => aux_sym_10705 hgd (hx l)
      have := (hS.2.1 E d ξ).1 x _ hxd ⟨1, B p.1 p.2,
        ⟨by simp, mvpoly_le_lem_133.trans Nat.one_le_two_pow⟩,
        hB p.1 p.2, hB0 p.1 p.2, by rw [map_one, mul_inv_cancel₀ (hB0 p.1 p.2)]⟩
      exact this
  · rintro a (l | p)
    · rw [hul]; exact hvx a l
    · exact h_step_714 a p
  · rintro a (l | p)
    · exact (h_step_47151 a l).1.trans (by omega)
    · exact (hRb a p).1
  · have hR : 2 ^ d ≤ (g + 1) * (d + 1) * 4 ^ d := by
      calc 2 ^ d ≤ 1 * 1 * 4 ^ d := by
            rw [one_mul, one_mul, ← h4]; exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := by gcongr <;> omega
    rintro a (l | p)
    · exact (h_step_47151 a l).2.trans hR
    · refine (hRb a p).2.trans ?_
      calc g * (d * 4 ^ d) ≤ (g + 1) * ((d + 1) * 4 ^ d) := by gcongr <;> omega
        _ = _ := by ring

private theorem aux_le_lem_8594 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g b : ℕ} (hgb : g ≤ b) :
    2 * G (G g) + 3 ≤ G^[4] b ∧ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) ≤ G^[5] b ∧
      g + g * g ≤ G^[2] b := by
  have hd : G (G g) ≤ G^[2] b := hG.aux_sym_3857 (i := 2) le_rfl hgb
  have h_step_47979 : 1000 ≤ G^[2] b := hG.aux_le_lem_4309 b
  have hg0 : g ≤ G^[0] b := hgb
  have hg2 : g ≤ G^[2] b := hG.up hg0 (by norm_num)
  have h2 : 2 ≤ G^[2] b := le_trans (by norm_num) h_step_47979
  have h1 : 1 ≤ G^[2] b := le_trans (by norm_num) h_step_47979
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) h_step_47979
  refine ⟨hG.aux_sym_266 (hG.aux_sym_351 h2 hd) (hG.up (le_trans (by norm_num) h_step_47979) (by norm_num)), ?_,
    hG.aux_sym_266 (hG.up hg0 (by norm_num)) (hG.aux_sym_351 hg0 hg0)⟩
  exact hG.aux_sym_351 (hG.aux_sym_351 (hG.aux_sym_266 hg2 h1) (hG.aux_sym_266 hd h1))
    (hG.up (hG.aux_sym_32 h4 hd) (by norm_num))

theorem aux_lem_2829 : auxDef_1772 := by
  intro G G' hL hS hD AuxStruct76 r g v hX aux_sym_6589
  classical
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨σ, _, u, j, Q, hN, hsize, hj, hQ, hq, hR⟩ := aux_sym_4179 G hG hS hD AuxStruct76 r g v hX aux_sym_6589
  obtain ⟨h_step_21268, -, h_step_43032⟩ := aux_le_lem_8594 hG (le_refl g)
  let e := Fintype.equivFin σ
  refine ⟨card σ, u ∘ e.symm, hL.le (hN.trans h_step_43032) (by norm_num),
    fun l => aux_sym_10705 ?_ (hsize _), fun n k m i a b => ?_⟩
  · exact hL.le (i := 3) (b := g) le_rfl (by norm_num)
  let P₀ : MvPolynomial σ ℤ := ∏ l, X (j (i l)) ^ (b l : ℕ)
  have hP₀ : aeval u P₀ = aux_decl_196 (AuxStruct76.T ∘ i) b := by
    simp only [P₀, aux_decl_196, map_prod, map_pow, aeval_X, hj, Function.comp_apply]
  have h_step_3290 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j (i l)) ^ (b l : ℕ) : MvPolynomial σ ℤ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  have h_step_53464 : mvpolyCoeffSumDef_22 P₀ ≤ 1 := prod_le_of_mvpoly_finset_lem_6 _ _ fun l _ => mvpoly_le_lem_271 _ _
  obtain ⟨P', aux_sym_8921, hnorm, heq⟩ := mvpoly_card_le_of_derivation_lem_2 u v Q hQ _ _ hq hR P₀ m a
  set q := 2 * G (G g) + 3
  set R := (g + 1) * (G (G g) + 1) * 4 ^ G (G g)
  set aux_sym_1749 := g + n + k + m
  obtain ⟨hqb, hRb, h_step_16038⟩ := aux_le_lem_8594 hG (show g ≤ aux_sym_1749 by omega)
  have hn : n ≤ G^[0] aux_sym_1749 := show n ≤ aux_sym_1749 by omega
  have hk : k ≤ G^[0] aux_sym_1749 := show k ≤ aux_sym_1749 by omega
  have hm : m ≤ G^[0] aux_sym_1749 := show m ≤ aux_sym_1749 by omega
  have hnk : n * k ≤ G^[1] aux_sym_1749 := hG.aux_sym_351 hn hk
  have aux_sym_1714 : m * q ≤ G^[5] aux_sym_1749 := hG.aux_sym_351 (hG.up hm (by norm_num)) hqb
  have h_step_35426 : n * k + m * q ≤ G^[6] aux_sym_1749 := hG.aux_sym_266 (hG.up hnk (by norm_num)) aux_sym_1714
  have hW : card σ * (n * k + m * q) * R ≤ G^[8] aux_sym_1749 :=
    hG.aux_sym_351 (hG.aux_sym_351 (hG.up (hN.trans h_step_16038) (by norm_num)) h_step_35426) (hG.up hRb (by norm_num))
  have h_step_52881 : (card σ * (n * k + m * q) * R) ^ m ≤ G^[9] aux_sym_1749 := hG.aux_sym_32 hW (hG.up hm (by norm_num))
  refine ⟨rename e P', ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_rename_le _ _).trans (aux_sym_8921.trans ?_)
    have := hL.le h_step_21268 (by norm_num)
    have : m * q ≤ G' g * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ this
    omega
  · refine (totalDegree_rename_le _ _).trans (aux_sym_8921.trans ?_)
    exact (Nat.add_le_add_right h_step_3290 _).trans (hL.le h_step_35426 (by norm_num))
  · show mvpolyCoeffSumDef_22 (rename e P') ≤ 2 ^ G' aux_sym_1749
    refine (le_of_mvpoly_lem_68 _ _).trans (hnorm.trans ?_)
    calc mvpolyCoeffSumDef_22 P₀ * (card σ * (P₀.totalDegree + m * q) * R) ^ m
        ≤ 1 * (card σ * (n * k + m * q) * R) ^ m := by gcongr
      _ ≤ G' aux_sym_1749 := by rw [one_mul]; exact hL.le h_step_52881 (by norm_num)
      _ ≤ 2 ^ G' aux_sym_1749 := (Nat.lt_two_pow_self).le
  · rw [aeval_rename, show (u ∘ e.symm) ∘ e = u from funext fun l => by simp [e], heq, hP₀]

end aux_sym_5167.V.AuxNs1934.AuxNs5464
