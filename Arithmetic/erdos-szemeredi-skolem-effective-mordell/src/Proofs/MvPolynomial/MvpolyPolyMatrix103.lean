module
public import Proofs.MvPolynomial.MvpolyPolyPowerSeriesDefs
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq3
public import Proofs.MvPolynomial.MvpolyPolyMatrix99
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq48
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq29
public import Proofs.MvPolynomial.MvpolyPolySubmoduleLe5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255

namespace AuxNs3925

open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs6156

private theorem poly_lem_165 {L J : Type} [Field L] [DecidableEq J] (j₀ : J) (γ : J →₀ ℕ)
    (a : L) :
    auxDef_2243 j₀ (monomial γ a) =
      Polynomial.C (monomial (γ.erase j₀) a) * (Polynomial.X + Polynomial.C (X j₀)) ^ γ j₀ := by
  have hγ : γ = γ.erase j₀ + Finsupp.single j₀ (γ j₀) := by
    ext j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Finsupp.erase_ne]
  have h_step_12352 : auxDef_2243 j₀ (monomial (γ.erase j₀) a) = Polynomial.C (monomial (γ.erase j₀) a) := by
    rw [auxDef_2243, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≠ j₀ := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hj Finsupp.erase_same
    rw [ite_eq_right hj', add_zero, map_pow]
  have hsplit : monomial γ a = monomial (γ.erase j₀) a * X j₀ ^ γ j₀ := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hγ]
  have hX : auxDef_2243 j₀ (X j₀ : MvPolynomial J L) = Polynomial.X + Polynomial.C (X j₀) := by
    rw [auxDef_2243, aeval_X, ite_eq_left rfl, add_comm]
  rw [hsplit, map_mul, map_pow, h_step_12352, hX]

private theorem coeff_finsupp_eq_of_mvpoly_lem_26 {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L)
    (i : ℕ) (β : J →₀ ℕ) :
    ((auxDef_2243 j₀ F).coeff i).coeff β = ((β j₀ + i).choose i : L) * F.coeff
        (β + Finsupp.single j₀ i) := by
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  conv_rhs => rw [F.as_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [poly_lem_165, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, X_pow_eq_monomial,
    ← map_natCast (C : L →+* MvPolynomial J L), mul_comm
        (monomial _ (1 : L)), C_mul_monomial, mul_one,
    monomial_mul_monomial, coeff_monomial, coeff_monomial]
  by_cases hik : i ≤ γ j₀
  · have key : γ.erase j₀ + Finsupp.single j₀ (γ j₀ - i) = β ↔ γ = β + Finsupp.single j₀ i := by
      constructor
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp only [hj, Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same]
          omega
        · simp [hj, Finsupp.erase_ne]
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp [hj]
        · simp [hj, Finsupp.erase_ne]
    by_cases h : γ = β + Finsupp.single j₀ i
    · rw [ite_eq_left (key.mpr h), ite_eq_left h]
      have hβ : β j₀ + i = γ j₀ := by rw [h]; simp
      rw [hβ, mul_comm]
    · rw [ite_eq_right (mt key.mp h), ite_eq_right h, mul_zero]
  · have hch : (γ j₀).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h : γ ≠ β + Finsupp.single j₀ i := by
      intro h
      have := congrArg (fun f : J →₀ ℕ => f j₀) h
      simp at this
      omega
    rw [hch, ite_eq_right h]
    simp

private theorem aux_le_lem_8643 {L J : Type} [Field L] [Fintype J] {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) : F.support.card ≤ (n + 1) ^ Fintype.card J := by
  classical
  have hle : ∀ β ∈ F.support, ∀ j, β j ≤ n := by
    intro β hβ j
    have aux_sym_8921 : Finsupp.degree β = n := by
      by_contra h
      exact (mem_support_iff.mp hβ) (hF.coeff_eq_zero h)
    exact aux_sym_8921 ▸ Finsupp.le_degree j β
  calc F.support.card ≤ (Finset.univ : Finset (J → Fin (n + 1))).card := by
        refine Finset.card_le_card_of_injOn
            (fun β j => (⟨min (β j) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1))) (by
          intro β _
          exact Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro β hβ γ hγ h
        ext j
        have := congrFun h j
        simp only [Fin.mk.injEq] at this
        rwa [min_eq_left (hle β hβ j), min_eq_left (hle γ hγ j)] at this
    _ = (n + 1) ^ Fintype.card J := by simp

private theorem card_coeff_le_of_mvpoly_lem {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L) (i : ℕ) : ((auxDef_2243 j₀ F).coeff i).support.card ≤ F.support.card := by
  refine Finset.card_le_card_of_injOn (fun β => β + Finsupp.single j₀ i) ?_ ?_
  · intro β hβ
    simp only [Finset.mem_coe, mem_support_iff] at hβ ⊢
    rw [coeff_finsupp_eq_of_mvpoly_lem_26] at hβ
    exact right_ne_zero_of_mul hβ
  · intro β _ γ _ h
    exact add_right_cancel h

private theorem coeff_sum_mem_of_mvpoly_lem_12 (hsum : matrixDetFinsetDef_3) {L M J : Type} [Field L] [CharZero L]
    [DecidableEq J]
    {K : ℕ} (S : AuxStruct2 L M K) (wt : J → M → ℤ) (j₀ : J) {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hFc : ∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ l) (i : ℕ) (β : J →₀ ℕ) :
    ((auxDef_2243 j₀ F).coeff i).coeff β ∈ S.V (α + i • wt j₀ + β.sum fun j k => k • wt j) ρ
    (l + n) := by
  rw [coeff_finsupp_eq_of_mvpoly_lem_26]
  by_cases h0 : F.coeff (β + Finsupp.single j₀ i) = 0
  · rw [h0, mul_zero]
    exact S.zero_mem _ _ _
  have aux_sym_8921 : Finsupp.degree (β + Finsupp.single j₀ i) = n := by
    by_contra h
    exact h0 (hF.coeff_eq_zero h)
  have hle : β j₀ + i ≤ n := by
    have := Finsupp.le_degree j₀ (β + Finsupp.single j₀ i)
    simpa [aux_sym_8921] using this
  have hch : (((β j₀ + i).choose i : ℤ) : L) ∈ S.V 0 0 n :=
    (hsum L M K S).2.1 _ n (by
      simpa using (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hle))
  have hmul := S.mul_mem _ _ _ _ _ _ _ _ hch (hFc (β + Finsupp.single j₀ i))
  have hw : (0 : M → ℤ) + (α + (β + Finsupp.single j₀ i).sum fun j k => k • wt j) =
      α + i • wt j₀ + β.sum fun j k => k • wt j := by
    rw [Finsupp.sum_add_index' (h := fun j k => k • wt j) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _), Finsupp.sum_single_index (h := fun j k => k • wt j)
          (zero_smul ℕ _)]
    abel
  rw [Int.cast_natCast, hw, zero_add, add_comm n l] at hmul
  exact hmul

private theorem coeff_sum_mem_of_mvpoly_lem_11 (hsum : matrixDetFinsetDef_3) {L M J : Type} [Field L] [CharZero L] {K : ℕ}
    (S : AuxStruct2 L M K) (wt : J → M → ℤ) {l : ℕ} (P : Fin l → MvPolynomial J L) (c : Fin l → ℕ)
    (α : M → ℤ)
    (ρ : ℝ) (lam aux_sym_5653 aux_sym_1211 : ℕ) (hc : ∀ i, c i ≤ 2 ^ aux_sym_5653) (hl : l ≤ 2 ^ aux_sym_1211)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (∑ i, (c i : L) • P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + aux_sym_5653 + aux_sym_1211) := by
  obtain ⟨hs, hz, -⟩ := hsum L M K S
  rw [coeff_sum]
  refine hs (Fin l) Finset.univ (fun i => ((c i : L) • P i).coeff β) _ ρ (lam + aux_sym_5653) aux_sym_1211
      (by simpa using hl)
    fun i _ => ?_
  have h1 : ((c i : ℤ) : L) ∈ S.V 0 0 aux_sym_5653 := hz (c i) aux_sym_5653 (by simpa using hc i)
  have h2 := S.mul_mem _ _ _ _ _ _ _ _ h1 (hP i β)
  rw [Int.cast_natCast, zero_add, zero_add, add_comm aux_sym_5653 lam] at h2
  simpa [coeff_smul, smul_eq_mul] using h2

private theorem poly_mem_lem_2 (hsum : matrixDetFinsetDef_3) {R M : Type} [CommRing R] [Algebra ℚ R] {K : ℕ}
    (S' : AuxStruct2 R M K) (w : M → ℤ) {f g : Polynomial R} (n : ℕ) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hf : ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ l)
        (hg : ∀ i : ℕ, g.coeff i ∈ S'.V (α + i • w) ρ l) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ)
        ((n + n) * (l + (n + n))) := by
  have h := (hsum R M K S').2.2 (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ))
      (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) l ?_
  · rw [Fintype.card_fin] at h
    rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, AuxNs6156.sum_eq_lem_667,
        Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact S'.zero_mem _ _ _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact S'.zero_mem _ _ _

private theorem poly_card_mem_of_mvpoly_lem (hsum : matrixDetFinsetDef_3) (h_step_36023 : mvpolyCardCoeffDef_3) {L M J : Type}
    [Field L]
    [CharZero L] [Fintype J] [DecidableEq J] {K : ℕ} (S : AuxStruct2 L M K) (wt : J → M → ℤ) (j₀ : J)
    (n : ℕ)
    {l' : ℕ} (P₁ : MvPolynomial J L) (P : Fin l' → MvPolynomial J L) (c : Fin l' → ℕ) (α : M → ℤ)
    (ρ : ℝ)
    (lam : ℕ) (hc : ∀ i, c i ≤ (n * l') ^ l') (h_step_18524 : P₁.IsHomogeneous n)
        (h_step_35345 : ∀ i, (P i).IsHomogeneous n)
    (hP₁ : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (Polynomial.resultant (auxDef_2243 j₀ P₁) (auxDef_2243 j₀ (∑ i, (c i : L) • P i)) n n).coeff β ∈
      S.V ((2 * n) • α + n ^ 2 • wt j₀ + β.sum fun j k => k • wt j) (2 * n * ρ)
        ((n + n) * (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J + (n + n))) := by
  have hQ := coeff_sum_mem_of_mvpoly_lem_11 hsum S wt P c α ρ lam ((n * l') ^ l') l'
    (fun i => (hc i).trans ((n * l') ^ l').lt_two_pow_self.le) l'.lt_two_pow_self.le hP
  have h_step_27018 : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ
      (lam + (n * l') ^ l' + l') :=
    fun β => S.mono _ _ _ _ _ le_rfl (by omega) (hP₁ β)
  have h_step_14648 : (∑ i, (c i : L) • P i).IsHomogeneous n :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      exact (h_step_35345 i).C_mul _
  obtain ⟨S', -, -, aux_sym_7472, hout⟩ := h_step_36023 L M K S ((n + 1) ^ Fintype.card J) J wt
  have entry : ∀ F : MvPolynomial J L, F.IsHomogeneous n →
      (∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + (n * l') ^ l' + l')) →
        ∀ i : ℕ, (auxDef_2243 j₀ F).coeff i ∈ S'.V (α + i • wt j₀) ρ
          (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J) := by
    intro F hF hFc i
    refine aux_sym_7472 _ _ _ _ (coeff_sum_mem_of_mvpoly_lem_12 hsum S wt j₀ hF hFc i) ?_
    exact (card_coeff_le_of_mvpoly_lem j₀ F i).trans ((aux_le_lem_8643 hF).trans
      ((n + 1) ^ Fintype.card J).lt_two_pow_self.le)
  exact hout _ _ _ _ (poly_mem_lem_2 hsum S' (wt j₀) n (entry P₁ h_step_18524 h_step_27018) (entry _ h_step_14648 hQ)) β

private theorem mvpoly_submodule_le_lem (L : Type) [Field L] [CharZero L] (g : ℕ) (W : Submodule L (Fin g → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L) (hs : AuxNs3886 W n ℋ)
    (aux_sym_6589 : v ∉ W) :
    ∃ (i₁ : Fin ℋ.card) (h_step_13755 : Finset (MvPolynomial (Fin g) L)),
      AuxNs3886 (W ⊔ Submodule.span L {v}) (n ^ 2) h_step_13755 ∧ h_step_13755.card ≤ n * ℋ.card ∧
        ∀ H' ∈ h_step_13755, ∃ κ : Fin (n * ℋ.card), H' = aux_sym_5167.aux_sym_9420.mvpolySumDef_22 n v
          (ℋ.equivFin.symm i₁ : MvPolynomial (Fin g) L)
              (fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)) κ := by
  classical
  let aux_sym_9083 : Fin ℋ.card → MvPolynomial (Fin g) L := fun i =>
      (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have h_step_13707 : ∀ i, aux_sym_9083 i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, aux_sym_9083 i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [aux_sym_9083]⟩
  have aux_sym_6647 : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (aux_sym_9083 i) = 0) ↔ y ∈ aux_sym_5167.aux_sym_9420.submoduleAlgHomDef_8
          (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact aeval_eq_zero_of_mvpoly_lem_10 hn W (aux_sym_9083 i) (hs.homogeneous _ (h_step_13707 i))
        (hs.invariant _ (h_step_13707 i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (aux_sym_9083 i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine aux_sym_6589 (mem_of_submodule_alg_hom_lem_3 (Ω := AlgebraicClosure L) W v ((aux_sym_6647 _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L,
        MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P =
          algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • aux_sym_9083 j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (h_step_13707 j)).C_mul _
  have aux_sym_4336 : ∀ κ, aux_sym_5167.aux_sym_9420.mvpolySumDef_22 n v (aux_sym_9083 i₁) aux_sym_9083 κ =
      aux_sym_5167.aux_sym_9420.mvpolyPolyDef_3 n v (aux_sym_9083 i₁) (H₂ κ) := fun κ => rfl
  refine ⟨i₁, Finset.univ.image (aux_sym_5167.aux_sym_9420.mvpolySumDef_22 n v (aux_sym_9083 i₁) aux_sym_9083), ⟨?_, ?_, ?_⟩,
    Finset.card_image_le.trans (by simp), fun H' h_step_47210 => ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [aux_sym_4336, sq]
    exact aux_sym_5167.aux_sym_9420.aux_lem_1377 L g n v _ _ (hs.homogeneous _ (h_step_13707 i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := aux_sym_5167.aux_sym_9420.aux_lem_13076 L g n v _ _ (hs.homogeneous _ (h_step_13707 i₁)) (hH₂ κ)
    have ti₂ : aux_sym_5167.aux_sym_9420.mvpolyAevalDef_5 (H₂ κ) w₀ := by
      unfold aux_sym_5167.aux_sym_9420.mvpolyAevalDef_5
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (h_step_13707 j) w₀ hw₀]
    rw [aux_sym_4336]
    exact of_mvpoly_lem_146 (hinv.2 w₀ (hs.invariant _ (h_step_13707 i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (aux_sym_5167.aux_sym_9420.aux_lem_18216 L (AlgebraicClosure L) g n ℋ.card aux_sym_9083 W v i₁
      (fun j => hs.homogeneous _ (h_step_13707 j)) aux_sym_6647 hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp h_step_47210
    exact ⟨κ, rfl⟩

private theorem sum_eq_of_mvpoly_lem_2 {L A J : Type} [Field L] [Fintype J] {l : ℕ} (u : J → A → L)
    (a : Fin l → L)
    (F : Fin l → MvPolynomial A L) : aux_sym_6637 u (∑ i, a i • F i) = ∑ i, a i • aux_sym_6637 u (F i) := by
  simp only [aux_sym_6637, map_sum, map_smul]

private theorem aux_sym_302 (L A : Type) [Field L] [CharZero L] [Finite A] (W : Submodule L (A → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial A L)) (v : A → L) (hs : AuxNs3886 W n ℋ) (aux_sym_6589 : v ∉ W) :
    ∃ h_step_13755 : Finset (MvPolynomial A L), AuxNs3886 (W ⊔ Submodule.span L {v}) (n ^ 2) h_step_13755 ∧
      ∃ l ≤ ℋ.card, h_step_13755.card ≤ n * l ∧ ∀ H' ∈ h_step_13755, ∃ (H₁ : MvPolynomial A L)
          (aux_sym_9083 : Fin l → MvPolynomial A L)
        (c : Fin l → ℕ), H₁ ∈ ℋ ∧ (∀ i, aux_sym_9083 i ∈ ℋ) ∧ (∀ i, c i ≤ (n * l) ^ l) ∧
        ∀ (J : Type) [Fintype J] [DecidableEq J] (u : J → A → L) (j₀ : J), u j₀ = v →
          aux_sym_6637 u H' = Polynomial.resultant (auxDef_2243 j₀ (aux_sym_6637 u H₁))
            (auxDef_2243 j₀ (∑ i, (c i : L) • aux_sym_6637 u (aux_sym_9083 i))) n n := by
  classical
  have := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have h_step_5731 : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have h_step_33943 : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact aux_sym_6589 (h_step_33943 ▸ hw)
  obtain ⟨i₁, h_step_15742, hsF, h_step_17849, h_step_24891⟩ := mvpoly_submodule_le_lem L _ (W.map φ) n hn
    (ℋ.image (MvPolynomial.rename e)) (φ v) (mvpoly_linear_map_of_submodule_lem e hs) h_step_5731
  have hpre : ∀ i : Fin (ℋ.image (MvPolynomial.rename e)).card, ∃ H ∈ ℋ,
      MvPolynomial.rename e H =
          ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i : MvPolynomial _ L) :=
    fun i => Finset.mem_image.mp ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i).2
  choose aux_sym_9083 h_step_13707 h_step_34725 using hpre
  refine ⟨h_step_15742.image (MvPolynomial.rename e.symm), ?_, _, Finset.card_image_le,
    Finset.card_image_le.trans h_step_17849, fun H' h_step_47210 => ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact mvpoly_linear_map_of_submodule_lem e.symm hsF
  obtain ⟨aux_sym_3197, h_step_52251, rfl⟩ := Finset.mem_image.mp h_step_47210
  obtain ⟨κ, rfl⟩ := h_step_24891 aux_sym_3197 h_step_52251
  have hκ : (κ : ℕ) + 1 ≤ n * (ℋ.image (MvPolynomial.rename e)).card := κ.isLt
  refine ⟨aux_sym_9083 i₁, aux_sym_9083, fun i => ((κ : ℕ) + 1) ^ ((i : ℕ) + 1), h_step_13707 i₁, h_step_13707, fun i => ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hκ _).trans (Nat.pow_le_pow_right (by omega) i.isLt)
  · intro J _ _ u j₀ hu
    have h_step_14939 : ∀ H : MvPolynomial A L,
        aux_sym_6637 (fun j => u j ∘ e.symm) (MvPolynomial.rename e H) = aux_sym_6637 u H := by
      intro H
      rw [aux_sym_10567]
      congr 1
      funext j a
      simp
    rw [aux_sym_10567, aux_sym_5167.aux_sym_9420.mvpolySumDef_22,
      poly_of_mvpoly_lem_8 (fun j => u j ∘ e.symm) (φ v) j₀ (by rw [hu]; rfl), sum_eq_of_mvpoly_lem_2]
    congr 2
    · rw [← h_step_34725 i₁, h_step_14939]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h_step_34725 i, h_step_14939, Nat.cast_pow]

private theorem aux_le_lem_9509 (hB : auxDef_9374) {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ}
    (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  obtain ⟨-, -, -, -, h, -⟩ := hB G hG
  obtain ⟨h1, h2, h3, -⟩ := h i b x y hx hy
  exact ⟨h1, h2, h3⟩

private theorem aux_lem_7618 (hB : auxDef_9374) {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b x : ℕ}
    (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b := by
  obtain ⟨-, -, -, h, -⟩ := hB G hG
  exact hx.trans (h i j b b hij le_rfl)

private theorem aux_le_lem_7134 (hB : auxDef_9374) {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x N l lam c : ℕ} (hN : N ≤ x)
    (hl : l ≤ x) (aux_sym_6910 : lam ≤ x) (hc : c ≤ x) :
    N ^ 2 ≤ G^[99] x ∧ N * l ≤ G^[99] x ∧
      (N + N) * (lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N)) ≤ G^[99] x := by
  have z : ∀ y, y ≤ x → y ≤ G^[0] x := fun y hy => by simpa using hy
  have up : ∀ {i j y}, y ≤ G^[i] x → i ≤ j → y ≤ G^[j] x := fun hy hij => aux_lem_7618 hB hG hy hij
  have one : 1 ≤ G^[1] x := by
    obtain ⟨h, -⟩ := hB G hG
    have := h x
    simp only [Function.iterate_one]
    omega
  have hN1 : N ≤ G^[1] x := up (z N hN) (by norm_num)
  have aux_sym_2961 : l ≤ G^[1] x := up (z l hl) (by norm_num)
  have h_step_13391 : N * l ≤ G^[1] x := (aux_le_lem_9509 hB hG (z N hN) (z l hl)).2.1
  have hNN : N + N ≤ G^[1] x := (aux_le_lem_9509 hB hG (z N hN) (z N hN)).1
  have aux_sym_5406 : (N * l) ^ l ≤ G^[2] x := (aux_le_lem_9509 hB hG h_step_13391 aux_sym_2961).2.2
  have h_step_3412 : N + 1 ≤ G^[2] x := (aux_le_lem_9509 hB hG hN1 one).1
  have hpc : (N + 1) ^ c ≤ G^[3] x := (aux_le_lem_9509 hB hG h_step_3412 (up (z c hc) (by norm_num))).2.2
  have s1 : lam + (N * l) ^ l ≤ G^[3] x := (aux_le_lem_9509 hB hG (up (z lam aux_sym_6910) (by norm_num)) aux_sym_5406).1
  have s2 : lam + (N * l) ^ l + l ≤ G^[4] x := (aux_le_lem_9509 hB hG s1 (up (z l hl) (by norm_num))).1
  have aux_sym_7098 : lam + (N * l) ^ l + l + N ≤ G^[5] x :=
      (aux_le_lem_9509 hB hG s2 (up (z N hN) (by norm_num))).1
  have aux_sym_9858 : lam + (N * l) ^ l + l + N + (N + 1) ^ c ≤ G^[6] x :=
    (aux_le_lem_9509 hB hG aux_sym_7098 (up hpc (by norm_num))).1
  have aux_sym_4813 : lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N) ≤ G^[7] x :=
    (aux_le_lem_9509 hB hG (up aux_sym_9858 (by norm_num)) (up hNN (by norm_num))).1
  have aux_sym_2697 := (aux_le_lem_9509 hB hG (up hNN (by norm_num)) aux_sym_4813).2.1
  refine ⟨up ?_ (by norm_num : 1 ≤ 99), up h_step_13391 (by norm_num), up aux_sym_2697 (by norm_num)⟩
  rw [sq]
  exact (aux_le_lem_9509 hB hG (z N hN) (z N hN)).2.1

private theorem aux_lem_6967 (hB : auxDef_9374) (hsum : matrixDetFinsetDef_3) (h_step_36023 : mvpolyCardCoeffDef_3)
    {G : ℕ → ℕ}
    (hG : aux_sym_8606 G) {L A : Type} [Field L] [CharZero L] [Fintype A] (n g : ℕ) (hn : 0 < n)
    (ℋ : Finset (MvPolynomial A L)) (v : Module.Basis A L (A → L)) (h₀ : AuxNs3886 ⊥ n ℋ)
    (hng : n ≤ g)
    (h_step_42610 : ℋ.card ≤ g) (s : Finset A) :
    ∃ (N : ℕ) (h_step_13755 : Finset (MvPolynomial A L)) (e : A → ℕ), 0 < N ∧
      AuxNs3886 (Submodule.span L (v '' ↑s)) N h_step_13755 ∧ (∀ b, e b + N ≤ 2 ^ s.card * N) ∧
      N ≤ G^[99 * s.card] g ∧ h_step_13755.card ≤ G^[99 * s.card] g ∧
      ∀ (M J : Type) [Fintype J] (K : ℕ) (S : AuxStruct2 L M K) (wt : J → M → ℤ) (u : J → A → L)
          (j : A → J)
        (η : ℝ), Fintype.card J ≤ g → (∀ b, u (j b) = v b) →
        (∀ H ∈ ℋ, ∀ β : J →₀ ℕ, (aux_sym_6637 u H).coeff β ∈ S.V (β.sum fun i k => k • wt i) (η * n) g) →
          ∀ H ∈ h_step_13755, ∀ β : J →₀ ℕ, (aux_sym_6637 u H).coeff β ∈
            S.V (∑ b, e b • wt (j b) + β.sum fun i k => k • wt i) (2 ^ s.card * η * N)
                (G^[99 * s.card] g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n, ℋ, 0, hn, by simpa using h₀, fun b => by simp, by simpa using hng,
        by simpa using h_step_42610, ?_⟩
    intro M J _ K S wt u j η _ _ h_step_39959 H hH β
    simpa using h_step_39959 H hH β
  | insert b s hb ih =>
    obtain ⟨N, h_step_13755, e, hN, h_step_17762, he, h_step_16038, hcb, hsize⟩ := ih
    obtain ⟨h_step_9401, h_step_34879, l, hl, h_step_92, aux_sym_4336⟩ := aux_sym_302 L A _ N hN h_step_13755 (v b) h_step_17762
      (v.linearIndependent.notMem_span_image (by simpa using hb))
    have hgx : g ≤ G^[99 * s.card] g := aux_lem_7618 hB hG (i := 0) (by simp) (Nat.zero_le _)
    have h_step_25556 : G^[99 * (insert b s).card] g = G^[99] (G^[99 * s.card] g) := by
      rw [Finset.card_insert_of_notMem hb, ← Function.iterate_add_apply]
      congr 1
      ring
    have aux_sym_5024 := fun c (hc : c ≤ G^[99 * s.card] g) =>
      aux_le_lem_7134 hB hG (lam := G^[99 * s.card] g) h_step_16038 (hl.trans hcb) le_rfl hc
    refine ⟨N ^ 2, h_step_9401, fun c => 2 * N * e c + if c = b then N ^ 2 else 0, by positivity, ?_, ?_,
        ?_, ?_, ?_⟩
    · have h_step_26873 : Submodule.span L (v '' ↑(insert b s)) =
          Submodule.span L (v '' ↑s) ⊔ Submodule.span L {v b} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      rw [h_step_26873]
      exact h_step_34879
    · intro c
      rw [Finset.card_insert_of_notMem hb, pow_succ 2 s.card]
      dsimp only
      have h2 := Nat.mul_le_mul_left (2 * N) (he c)
      split_ifs <;> nlinarith
    · rw [h_step_25556]
      exact (aux_sym_5024 0 (Nat.zero_le _)).1
    · rw [h_step_25556]
      exact h_step_92.trans (aux_sym_5024 0 (Nat.zero_le _)).2.1
    · intro M J _ K S wt u j η aux_sym_5952 hu h_step_39959 H hH β
      obtain ⟨H₁, aux_sym_9083, c, hH₁, h_step_13707, hc, hrel⟩ := aux_sym_4336 H hH
      rw [hrel J u (j b) (hu b)]
      have h := poly_card_mem_of_mvpoly_lem hsum h_step_36023 S wt (j b) N (aux_sym_6637 u H₁) (fun i => aux_sym_6637 u (aux_sym_9083 i)) c
        (∑ c, e c • wt (j c)) (2 ^ s.card * η * N) (G^[99 * s.card] g) hc
        (AuxNs5325.of_mvpoly_lem_161 u (h_step_17762.homogeneous _ hH₁))
        (fun i => AuxNs5325.of_mvpoly_lem_161 u (h_step_17762.homogeneous _ (h_step_13707 i)))
        (hsize M J K S wt u j η aux_sym_5952 hu h_step_39959 _ hH₁)
            (fun i => hsize M J K S wt u j η aux_sym_5952 hu h_step_39959 _ (h_step_13707 i)) β
      have hα : (2 * N) • ∑ c, e c • wt (j c) + N ^ 2 • wt (j b) =
          ∑ c, (2 * N * e c + if c = b then N ^ 2 else 0) • wt (j c) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hρ : 2 * (N : ℝ) * (2 ^ s.card * η * N) = 2 ^ (insert b s).card * η *
          ((N ^ 2 : ℕ) : ℝ) := by
        rw [Finset.card_insert_of_notMem hb]
        push_cast
        ring
      rw [hα, hρ] at h
      refine S.mono _ _ _ _ _ le_rfl ?_ h
      rw [h_step_25556]
      exact (aux_sym_5024 _ (aux_sym_5952.trans hgx)).2.2

end AuxNs3925

open AuxNs3925 MvPolynomial in
theorem aux_lem_7112 : AuxNs3925 := by
  classical
  intro hB hsum h_step_36023 G G' h_step_18745 F A _ _ _ _ n g ℋ v a hn h₀ hg
  have hG := h_step_18745.1
  obtain ⟨m, h_step_13755, e, hm, h_step_17762, he, -, -, hsize⟩ := aux_lem_6967 hB hsum h_step_36023 hG n g hn ℋ v h₀
      (by omega)
    (by omega) (Finset.univ.erase a)
  obtain ⟨R, hR, h_step_30107⟩ := AuxNs5325.eval_ne_zero_lem_2 v a h_step_17762
  have hcard : (Finset.univ.erase a).card ≤ Fintype.card A := Finset.card_erase_le
  refine ⟨eval (v a) R, m, e, h_step_30107, hm, fun b => ?_, ?_⟩
  · calc e b ≤ 2 ^ (Finset.univ.erase a).card * m := by have := he b; omega
      _ ≤ 2 ^ Fintype.card A * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcard)
  · intro M J _ K S wt u j η hη h_step_34109 hu h_step_39959 i
    have h := hsize M J K S wt u j η h_step_34109 hu h_step_39959 R hR (Finsupp.single i m)
    rw [Finsupp.sum_single_index (zero_smul ℕ (wt i)),
      AuxNs5325.coeff_finsupp_eq_of_mvpoly_lem_21 (AuxNs5325.of_mvpoly_lem_161 u (h_step_17762.homogeneous R hR)),
      AuxNs5325.eval_eq_of_mvpoly_lem_20,
      AuxNs5325.eval_eq_of_mvpoly_submodule_lem v a (h_step_17762.homogeneous R hR) (h_step_17762.invariant R hR)] at h
    refine S.mono _ _ _ _ _ ?_ ?_ h
    · have h2 : (2 : ℝ) ^ (Finset.univ.erase a).card ≤ 2 ^ Fintype.card A :=
        pow_le_pow_right₀ (by norm_num) hcard
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη hm0)
      nlinarith
    · obtain ⟨-, -, -, hmono, -, -, h_step_40805, -⟩ := hB G hG
      have h_step_46096 : Fintype.card A ≤ g := by omega
      have hk : (Finset.univ.erase a).card ≤ G^[97] g :=
        (hcard.trans h_step_46096).trans (hmono 0 97 g g (by norm_num) le_rfl)
      have hx := h_step_40805 g (Finset.univ.erase a).card (fun k => G^[99 * k] g) hk
        (hmono 0 99 g g (by norm_num) le_rfl) (fun k _ => by
          rw [← Function.iterate_add_apply]
          exact le_of_eq (by congr 1; ring))
      have hJ2 := h_step_18745.2 g
      rw [Function.iterate_one] at hJ2
      exact (hmono 0 99 _ _ (by norm_num) le_rfl).trans (hx.trans hJ2)

end AuxNs3019.AuxNs6255
