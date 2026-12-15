import Proofs.WittSubspace.AbelianHeightsNs338Lead

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2 MvPolynomial Arithmetic2.V PolynomialRingsNs1930.WittSubspaceNs138 Arithmetic2.V.EffectiveForm

namespace AbelianHeightsAlgebraNs

section Algebra
variable {γ ι S : Type} [CommRing S]

lemma abelian_heights_eq_of_mvpoly_poly_lem_24 (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_56 c x P = eval x (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) := by
  simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_56]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases n <;> simp [mvpolyPolyDef_56]

lemma deriv_eq_of_mvpoly_poly_lem_154 (c : γ → S) (x : ι → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_56 c x (pderiv (Sum.inr l) P) = eval x (pderiv l (MatrixLinearNs1236.PolynomialRingsNs14.subst c
        P)) := by
  simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_56]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    have e1 := abelian_heights_eq_of_mvpoly_poly_lem_24 c x p
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst] at e1
    rw [pderiv_mul, map_mul, pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, hp, e1]
    cases n with
    | inl k => simp [mvpolyPolyDef_56]
    | inr j =>
      by_cases h : j = l
      · subst h; simp [mvpolyPolyDef_56]
      · simp [mvpolyPolyDef_56, h]

lemma card_supp_le_of_mvpoly_poly_lem_30 {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases core_arithmetic_eq_lem_15176 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) core_arithmetic_eq_lem_15176
      · simp [Finsupp.notMem_support_iff.mp core_arithmetic_eq_lem_15176]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

lemma card_supp_coeff_le_lem_2 {α τ : Type} (t : Finset α) (e : α → τ →₀ ℕ) :
    ∑ a ∈ (∑ j ∈ t, monomial (e j) (1 : ℤ)).support,
        ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs
      ≤ t.card := by
  classical
  have hc : ∀ a, (∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a = ((t.filter (e · = a)).card : ℤ) := by
    intro a
    simp [coeff_monomial, Finset.sum_boole]
  have hsub : (∑ j ∈ t, monomial (e j) (1 : ℤ)).support ⊆ t.image e := by
    intro a ha
    rw [mem_support_iff, hc] at ha
    have coeff_ne_zero_of_val_lem : (t.filter (e · = a)).Nonempty := Finset.card_ne_zero.mp (by exact_mod_cast ha)
    obtain ⟨j, hj⟩ := coeff_ne_zero_of_val_lem
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, hj.2⟩
  calc _ ≤ ∑ a ∈ t.image e, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ a ∈ t.image e, (t.filter (e · = a)).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc]; simp
    _ = t.card := (Finset.card_eq_sum_card_image e t).symm

end Algebra

section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

abbrev mvpolyPolyDef_50 := Σ i : Fin r, (ρ i).support

def generic (i : Fin r) : MvPolynomial (mvpolyPolyDef_50 ρ ⊕ Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ (ρ i).support.attach, X (Sum.inl ⟨i, m⟩) * rename Sum.inr
      (monomial (m : Fin s ⊕ Fin r →₀ ℕ) 1)

def coeffDef_2 (k : mvpolyPolyDef_50 ρ) : ℚ := (ρ k.1).coeff k.2

def abelianHeightsDef_224 : PolynomialRingsNs116 (Fin s) r where
  γ := mvpolyPolyDef_50 ρ
  c := coeffDef_2 ρ
  s := s
  e := Function.Embedding.refl _
  R _ := 0
  ρ := generic ρ

lemma abelian_heights_eq_lem_2790 (i : Fin r) :
    MatrixLinearNs1236.PolynomialRingsNs14.subst (coeffDef_2 ρ) (generic ρ i) = map (Int.castRingHom ℚ) (ρ i) := by
  conv_rhs => rw [as_sum (ρ i), map_sum, ← Finset.sum_attach (ρ i).support]
  rw [generic, MatrixLinearNs1236.PolynomialRingsNs14.subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : Fin s ⊕ Fin r →₀ ℕ))]
  simp [coeffDef_2, Finsupp.prod]

lemma abelian_heights_eq_lem_2722 (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) :
    mvpolyPolyDef_56 (abelianHeightsDef_224 ρ).c x ((abelianHeightsDef_224 ρ).ρ i) = aeval x (ρ i) := by
  show mvpolyPolyDef_56 (coeffDef_2 ρ) x (generic ρ i) = _
  rw [abelian_heights_eq_of_mvpoly_poly_lem_24, abelian_heights_eq_lem_2790, eval_map, aeval_def, algebraMap_int_eq]

lemma deriv_eq_lem_532 (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) (l : Fin s ⊕ Fin r) :
    mvpolyPolyDef_56 (abelianHeightsDef_224 ρ).c x (pderiv (Sum.inr l) ((abelianHeightsDef_224 ρ).ρ i)) = aeval x (pderiv l (ρ i)) :=
        by
  show mvpolyPolyDef_56 (coeffDef_2 ρ) x (pderiv (Sum.inr l) (generic ρ i)) = _
  rw [deriv_eq_of_mvpoly_poly_lem_154, abelian_heights_eq_lem_2790, pderiv_map, eval_map, aeval_def, algebraMap_int_eq]

lemma abelian_heights_eq_lem_2962 (x : Fin s ⊕ Fin r → ℚ) :
    aeval x (matrixDetDerivDef
        fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (abelianHeightsDef_224 ρ).c ((abelianHeightsDef_224 ρ).ρ i)) =
            aeval x (matrixDetDerivDef ρ) := by
  show aeval x (matrixDetDerivDef fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (coeffDef_2 ρ) (generic ρ i)) = _
  simp_rw [abelian_heights_eq_lem_2790]
  have h : matrixDetDerivDef (fun i => map (Int.castRingHom ℚ) (ρ i)) =
      map (Int.castRingHom ℚ) (matrixDetDerivDef ρ) := by
    unfold matrixDetDerivDef
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pderiv_map]
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]

lemma matrix_linear_eq_lem_7446 (k : mvpolyPolyDef_50 ρ) (m : Fin s ⊕ Fin r →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (mvpolyPolyDef_50 ρ ⊕ Fin s ⊕ Fin r) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

lemma card_supp_le_of_tot_deg_lem (i : Fin r) {D : ℕ} (hD : (ρ i).totalDegree ≤ D) :
    (generic ρ i).totalDegree ≤ D + 1 ∧
      ∑ a ∈ (generic ρ i).support, ((generic ρ i).coeff a).natAbs ≤ (ρ i).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : generic ρ i = ∑ m ∈ (ρ i).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨i, m⟩) 1 + (m : Fin s ⊕ Fin r →₀ ℕ).mapDomain Sum.inr)
            (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => matrix_linear_eq_lem_7446 ρ _ _
    rw [h]
    exact (card_supp_coeff_le_lem_2 _ _).trans (Finset.card_attach).le

end Locus

section Growth

lemma core_arithmetic_le_lem_5170 (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

lemma core_arithmetic_le_lem_5722 {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

lemma mono_abs_le_lem_16 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

lemma mono_abs_eq_lem_14 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [mono_abs_le_lem_16]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

lemma abelian_heights_le_lem_24 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [mono_abs_le_lem_16]
  exact Nat.mul_le_mul hx hy

lemma abelian_heights_le_lem_76 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

lemma abelian_heights_le_lem_1134 (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := mono_abs_eq_lem_14 le_rfl (one L)
  have h_ne_zero_hyp_1494 : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := abelian_heights_le_lem_76 hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (core_arithmetic_le_lem_5170 K).trans (core_arithmetic_le_lem_5722 (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := abelian_heights_le_lem_24 hK h_ne_zero_hyp_1494
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (core_arithmetic_le_lem_5722 (by omega))
  have hg := (mono_abs_eq_lem_14 h1 h2).trans (core_arithmetic_le_lem_5722 (p := L + 1 + K + 1 + 1) (q := L + K + l + 3)
      (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (core_arithmetic_le_lem_5722 (by omega))
  have h_le_hyp_8424 := mono_abs_eq_lem_14 ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (core_arithmetic_le_lem_5170 2).trans (core_arithmetic_le_lem_5722 (by omega))
  exact mono_abs_eq_lem_14 h_le_hyp_8424 htwo

lemma core_arithmetic_le_lem_2330 (h_le_hyp_5482 : IsCoreArithmeticLePred296) (l g Z : ℕ) (IsConvexMeasureExistsPred82 : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (coreArithmeticDef_1626 (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((h_le_hyp_5482 _).2.1 _ g).trans (abelian_heights_le_lem_76 IsConvexMeasureExistsPred82 ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by
    rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega

lemma core_arithmetic_le_lem_6780 (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ wittSubspaceDef_372 K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : wittSubspaceDef_372 K k L = 10 ^ 12 * P := by rw [wittSubspaceDef_372, hP]; ring
  rw [hN]
  norm_num
  omega

lemma abelian_heights_le_of_log_lem_6 (m E s K g D B : ℕ) (hE : 1 ≤ E) (h_le_hyp_1368 : g ≤ E) (hD : D ≤ g) (hs : s ≤ K)
    (hB : (K + 3) * E ^ 2 ≤ B) : (m * (E + 1) ^ s + 2) ^ E * (2 + g * D) ≤ (m + 2) ^ B := by
  have hu : 2 ≤ m + 2 := by omega
  have h1 : 1 ≤ (E + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have val_fld_1674 : E + 1 ≤ (m + 2) ^ E :=
    Nat.succ_le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hu E))
  have hbase : m * (E + 1) ^ s + 2 ≤ (m + 2) ^ (1 + E * s) := by
    calc m * (E + 1) ^ s + 2 ≤ (m + 2) * (E + 1) ^ s := by nlinarith
      _ ≤ (m + 2) * ((m + 2) ^ E) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left val_fld_1674 s)
      _ = (m + 2) ^ (1 + E * s) := by rw [← pow_mul, pow_add, pow_one]
  have h_mem_hyp_16 : 2 + g * D ≤ (m + 2) ^ (E * E + 1) := by
    have : g * D ≤ E * E := Nat.mul_le_mul h_le_hyp_1368 (hD.trans h_le_hyp_1368)
    have h2 : E * E + 1 < 2 ^ (E * E + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (E * E + 1) ≤ (m + 2) ^ (E * E + 1) := Nat.pow_le_pow_left hu _
    omega
  have matrix_linear_eq_lem_5150 : (1 + E * s) * E + (E * E + 1) ≤ B := by
    have : E ≤ E * E := Nat.le_mul_self E
    have : E * s * E ≤ K * (E * E) := by nlinarith
    nlinarith
  calc (m * (E + 1) ^ s + 2) ^ E * (2 + g * D)
      ≤ ((m + 2) ^ (1 + E * s)) ^ E * (m + 2) ^ (E * E + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase E) h_mem_hyp_16
    _ = (m + 2) ^ ((1 + E * s) * E + (E * E + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ (m + 2) ^ B := Nat.pow_le_pow_right (by omega) matrix_linear_eq_lem_5150

lemma abelian_heights_le_lem_518 (K k L : ℕ) (h_lt_hyp_880 : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 *
      (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have core_arithmetic_eq_lem_1694 : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤
      100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h_lt_hyp_880) core_arithmetic_eq_lem_1694) hy
  have h_step_hyp_47216 : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith

end Growth

section WittSubspaceWeightNs6
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

lemma tot_deg_le_of_mvpoly_poly_lem_326 {σ : Type} (f : ℤ →+* ℚ) (P : MvPolynomial σ ℤ) :
    (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

lemma log_height_finrank_le_of_abs_lem_2 (n : ℤ) {B : ℕ} (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : AbcStatement.ht (n : ℚ) ≤
    Real.log B := by
  rw [AbcStatement.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    Rat.num_intCast, Rat.den_intCast]
  have h0 : (0 : ℝ) < (max n.natAbs 1 : ℕ) := by exact_mod_cast lt_max_of_lt_right one_pos
  exact Real.log_le_log h0 (by exact_mod_cast max_le hn hB)

lemma polynomial_rings_le_of_mvpoly_poly_lem_168 {D K : ℕ} (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    Fintype.card (mvpolyPolyDef_50 ρ) ≤ K * (D + 1) ^ K := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc ∑ i, (ρ i).support.card ≤ ∑ _i : Fin r, (D + 1) ^ K := Finset.sum_le_sum fun i _ =>
        (card_supp_le_of_mvpoly_poly_lem_30 _ (hD i)).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    _ = r * (D + 1) ^ K := by simp
    _ ≤ K * (D + 1) ^ K := Nat.mul_le_mul_right _ (by omega)

lemma polynomial_rings_le_lem {X D : ℕ} (hX : 2 ≤ X) (hρ : ∀ i, WittSubspaceNs940.ConvexMeasurePermNs X D (ρ i)) :
    (abelianHeightsDef_224 ρ).height_2 ≤ 1 + Fintype.card (mvpolyPolyDef_50 ρ) * (D * Real.log X) := by
  show 1 + ∑ k : mvpolyPolyDef_50 ρ, AbcStatement.ht (coeffDef_2 ρ k) ≤ _
  have h : ∀ k : mvpolyPolyDef_50 ρ, AbcStatement.ht (coeffDef_2 ρ k) ≤ D * Real.log X := by
    intro k
    have hn : ((ρ k.1).coeff k.2).natAbs ≤ X ^ D :=
      (Finset.single_le_sum (f := fun a => ((ρ k.1).coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) k.2.2).trans
        (hρ k.1).2
    have h1 := log_height_finrank_le_of_abs_lem_2 ((ρ k.1).coeff k.2) (Nat.one_le_pow _ _ (by omega)) hn
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

lemma abelian_heights_prop_of_tot_deg_lem {D K : ℕ} (hr : 0 < r) (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    (abelianHeightsDef_224 ρ).PolynomialRingsNs10 (K * (D + 1) ^ K + (D + 1)) := by
  refine ⟨(polynomial_rings_le_of_mvpoly_poly_lem_168 ρ hD hK).trans (Nat.le_add_right _ _), fun _ => ?_, fun i => ?_⟩
  · show Bounded2 _ (0 : MvPolynomial (mvpolyPolyDef_50 ρ ⊕ Fin s) ℤ)
    exact ⟨by simp, by simp⟩
  · show Bounded2 _ (generic ρ i)
    obtain ⟨h1, h2⟩ := card_supp_le_of_tot_deg_lem ρ i (hD i)
    refine ⟨h1.trans (Nat.le_add_left _ _), h2.trans ?_⟩
    have hc : (ρ i).support.card ≤ (D + 1) ^ K := (card_supp_le_of_mvpoly_poly_lem_30 _ (hD i)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    have hK1 : (D + 1) ^ K ≤ K * (D + 1) ^ K := Nat.le_mul_of_pos_left _ (by omega)
    exact hc.trans (hK1.trans ((Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le))

lemma abelian_heights_prop_of_matrix_lem (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (hx : ∀ l, x l ≠ 0)
    (witt_subspace_eq_zero_lem_174 : ∀ i, aeval x (ρ i) = 0) (h_step_hyp_5298 : aeval x (matrixDetDerivDef ρ) ≠ 0) (htan : ConvexMeasureConeNs6 ρ x V) :
    (abelianHeightsDef_224 ρ).ArtinGaloisNs1958 x V V where
  ne_zero := hx
  zero i := by rw [abelian_heights_eq_lem_2722]; exact witt_subspace_eq_zero_lem_174 i
  prop_fld_1786 := by rw [abelian_heights_eq_lem_2962]; exact h_step_hyp_5298
  etale := ⟨fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun v core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)⟩
  dual := htan.1
  tangent a := by
    unfold PolynomialRingsNs116.IsMatrixDerivSumEqZeroPred
    intro i
    simp only [deriv_eq_lem_532]
    exact htan.2 a i
  submodule_exists_of_sum_prod_lem a j := htan.1 a j
  prop_fld_1704 a := by
    refine ⟨?_, fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim⟩
    unfold PolynomialRingsNs116.IsMatrixDerivSumEqZeroPred
    intro i
    simp only [deriv_eq_lem_532]
    exact htan.2 a i

lemma abelian_heights_prop_of_matrix_lem_16 (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (htan : ConvexMeasureConeNs6 ρ x V)
    (g : ℕ) : (abelianHeightsDef_224 ρ).MatrixMatrixStruct2 x V g 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, 0, 0, by simp, fun k => k.elim, Nat.zero_le _, fun b =>
      b.elim0, ?_⟩
  refine ⟨fun b => b.elim0, fun z => ⟨z, 0, fun i => ?_⟩, 1, 1, one_pos, one_pos, by simp, fun _ =>
      ⟨Sum.inl, ?_,
    fun b => b.elim0⟩⟩
  · have hd := htan.1
    simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    show z i = ∑ a : Fin s, z a * V a (Sum.inl i)
    simp [hd]
  · have h : V.submatrix id Sum.inl = 1 := by
      ext a b
      simp [htan.1, Matrix.one_apply]
    show (V.submatrix id Sum.inl).det ≠ 0
    rw [h, Matrix.det_one]
    exact one_ne_zero

end WittSubspaceWeightNs6

end AbelianHeightsAlgebraNs

open AbelianHeightsAlgebraNs in
theorem tot_deg_le_lem_8 : AbelianHeightsAlgebraNs := by
  intro h_le_hyp_5482 hint hgate K k L m hk h_lt_hyp_880 s r X ρ x V J hs hr hK hX hρ h_step_hyp_5298 hx htan matrix_eq_zero_lem_168 hsum h_eq_hyp_1620
  have hD : ∀ i, (ρ i).totalDegree ≤ 2 ^ 2 ^ L := fun i => (hρ i).1.1
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = (coreArithmeticDef_1626 (2 ^ (l + 1)))^[9 ^ 8] := ⟨_, rfl⟩
  have hgate' : TotDegSumStruct (2 ^ (l + 1)) G := hG ▸ hgate _
  obtain ⟨W, hW⟩ : ∃ W, W = L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) := ⟨_, rfl⟩
  have h_le_hyp_1368 : g ≤ G g := by
    have coreArithmeticDef_2274 : id ≤ coreArithmeticDef_1626 (2 ^ (l + 1)) := fun b => by
      show b ≤ coreArithmeticDef_1626 _ b
      unfold coreArithmeticDef_1626
      exact le_trans ((Nat.le_add_left b (2 ^ (l + 1))).trans (Nat.le_add_right _ 2))
          (Nat.le_self_pow (by positivity) _)
    rw [hG]
    exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 _ g
  have h_le_hyp_8260 : G g ≤ 2 ^ 2 ^ W := by
    rw [hG, hW]
    exact core_arithmetic_le_lem_2330 h_le_hyp_5482 l g _ (hg ▸ abelian_heights_le_lem_1134 L K l)
  have h_le_hyp_8788 : W + 2 ≤ wittSubspaceDef_372 K k L := by
    subst hl hW
    exact core_arithmetic_le_lem_6780 K k L hk
  have hKW : K + 3 ≤ W + 1 := by rw [hW]; omega
  clear hG hgate hW
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at h_le_hyp_1368 h_le_hyp_8260
  have h_eq_hyp_986 : 2 ^ 2 ^ L ≤ g := by rw [hg]; exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
  have val_fld_2826 : 1 ≤ E := Nat.one_le_two_pow.trans (h_eq_hyp_986.trans h_le_hyp_1368)
  have hB : (K + 3) * E ^ 2 ≤ 2 ^ 2 ^ wittSubspaceDef_372 K k L := by
    have val_fld_1674 : E ^ 2 ≤ 2 ^ 2 ^ (W + 1) := by
      rw [sq]
      exact abelian_heights_le_lem_24 h_le_hyp_8260 h_le_hyp_8260
    have h_mvpoly_poly_eq_hyp_2 : K + 3 ≤ 2 ^ 2 ^ (W + 1) := (core_arithmetic_le_lem_5170 _).trans (core_arithmetic_le_lem_5722 hKW)
    exact (abelian_heights_le_lem_24 h_mvpoly_poly_eq_hyp_2 val_fld_1674).trans (core_arithmetic_le_lem_5722 (by omega))
  have log_height_abs_le_lem := abelian_heights_le_of_log_lem_6 m E s K g (2 ^ 2 ^ L) _ val_fld_2826 h_le_hyp_1368 h_eq_hyp_986 (by omega) hB
  have h_log_eq_hyp_6 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log X := by linarith
  have val_fld_2864 : (0 : ℝ) ≤ ((m + 2) ^ 2 ^ 2 ^ wittSubspaceDef_372 K k L : ℕ) * Real.log X :=
    mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_998
  have h_lt_hyp_1466 : 0 ≤ J := val_fld_2864.trans matrix_eq_zero_lem_168
  have h_le_hyp_3772 : (abelianHeightsDef_224 ρ).height_2 + 0 ≤ ((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := by
    have hh := polynomial_rings_le_lem ρ hX fun i => hρ i |>.1
    have hcard : (Fintype.card (mvpolyPolyDef_50 ρ) : ℝ) ≤ g := by
      exact_mod_cast (polynomial_rings_le_of_mvpoly_poly_lem_168 ρ hD hK).trans (by rw [hg]; exact Nat.le_add_right _ _)
    have hDX : (0 : ℝ) ≤ ((2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_998
    have := mul_le_mul_of_nonneg_right hcard hDX
    push_cast at hh this ⊢
    nlinarith
  have h_mem_hyp_1720 : ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((abelianHeightsDef_224 ρ).height_2 + 0)) ≤ J := by
    calc ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((abelianHeightsDef_224 ρ).height_2 + 0))
        ≤ ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E *
            (((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X)) := by
          gcongr
      _ = (((m * (E + 1) ^ s + 2) ^ E * (2 + g * 2 ^ 2 ^ L) : ℕ) : ℝ) * Real.log X := by
        push_cast; ring
      _ ≤ (((m + 2) ^ 2 ^ 2 ^ wittSubspaceDef_372 K k L : ℕ) : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr log_height_abs_le_lem) h_log_le_hyp_998
      _ ≤ J := matrix_eq_zero_lem_168
  have hrel : IsMvpolyPolyInfPlaceExistsPred10 E (J / (((m * (E + 1) ^ s : ℕ) : ℝ) + 1)) fun i => x (.inl i) := by
    have h := hgate'  (Fin s) r (abelianHeightsDef_224 ρ) K k (2 ^ L) l (2 * L + 4 * K + 40) g
        (m * (E + 1) ^ s) x V V
      J 0 hr hs hk (by rw [Fintype.card_fin]; exact hK)
      (fun i => by
        show (MatrixLinearNs1236.PolynomialRingsNs14.subst (AbelianHeightsAlgebraNs.coeffDef_2 ρ) (generic ρ i)).totalDegree ≤ _
        rw [abelian_heights_eq_lem_2790]
        exact (tot_deg_le_of_mvpoly_poly_lem_326 _ _).trans (hD i))
      (by rw [hl]; exact abelian_heights_le_lem_518 K k L h_lt_hyp_880) hl.symm.le le_rfl (hg ▸ abelian_heights_prop_of_tot_deg_lem ρ hr hD hK)
      (abelian_heights_prop_of_matrix_lem ρ x V hx (fun i => (hρ i).2) h_step_hyp_5298 htan) (abelian_heights_prop_of_matrix_lem_16 ρ x V htan g)
      (by rw [← hE]; exact h_mem_hyp_1720) hsum h_eq_hyp_1620
    rw [← hE] at h
    exact h
  obtain ⟨H, h_ne_zero_hyp_280, ⟨IsPolyCoeffNatDegLePred6, h_step_hyp_40776⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hint s E m J (fun i => x (.inl i)) h_lt_hyp_1466 hrel
  have hκ : E ≤ 2 ^ 2 ^ wittSubspaceDef_372 K k L := by
    have : E ≤ (K + 3) * E ^ 2 := by nlinarith
    omega
  exact ⟨H, h_ne_zero_hyp_280, ⟨IsPolyCoeffNatDegLePred6.trans hκ, h_step_hyp_40776⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
