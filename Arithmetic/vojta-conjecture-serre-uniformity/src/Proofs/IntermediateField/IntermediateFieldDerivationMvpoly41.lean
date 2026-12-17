module
public import Proofs.Derivation.DerivationMvpolyPoly27
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)

namespace AuxNs5993

variable {K : Type} [Field K]

section Simple

variable {R : Type} [CommRing R] [Algebra R K]

def aux_sym_131 {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) : Polynomial K :=
  (optionEquivLeft R β P).map (aeval y : MvPolynomial β R →ₐ[R] K).toRingHom

theorem aeval_eval_eq_of_mvpoly_lem_24 {β : Type} (y : β → K) (x : K) (P : MvPolynomial (Option β) R) :
    (aux_sym_131 y P).eval x = aeval (fun o : Option β => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_131]
  | add p q hp hq => simp_all [aux_sym_131]
  | mul_X p n hp => cases n <;> simp_all [aux_sym_131]

theorem mvpoly_eq_lem_208 {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) :
    aux_sym_131 y (pderiv none P) = (aux_sym_131 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_131]
  | add p q hp hq => simp_all [aux_sym_131]
  | mul_X p n hp => cases n <;> simp_all [aux_sym_131, Derivation.leibniz] <;> ring

theorem aux_sym_1058 [CharZero K] {β : Type} (y : β → K) (hinj : Function.Injective (aeval y : MvPolynomial β R →ₐ[R] K))
    {x : K} {P : MvPolynomial (Option β) R} (hP : P ≠ 0) (hPx : aeval (fun o : Option β => o.elim x y) P = 0) :
    ∃ m, 0 < m ∧ m ≤ P.totalDegree ∧ aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m - 1] P) = 0 ∧
      aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m] P) ≠ 0 := by
  set q := aux_sym_131 y P with hq
  have aux_sym_2439 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP)
  have aux_sym_5102 : q.IsRoot x := by rw [Polynomial.IsRoot, hq, aeval_eval_eq_of_mvpoly_lem_24]; exact hPx
  set m := q.rootMultiplicity x with h_step_20199
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos aux_sym_2439).mpr aux_sym_5102
  have aux_sym_8036 : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [h_step_20199, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x aux_sym_2439)
  have aux_sym_6613 : m ≤ P.totalDegree := by
    have aux_sym_8921 : m ≤ q.natDegree := by
      by_contra h
      exact aux_sym_8036 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine aux_sym_8921.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree P none
  have h_step_25556 : ∀ k, aux_sym_131 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mvpoly_eq_lem_208, ih]
  refine ⟨m, hm, aux_sym_6613, ?_, ?_⟩
  · rw [← aeval_eval_eq_of_mvpoly_lem_24, h_step_25556]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← aeval_eval_eq_of_mvpoly_lem_24, h_step_25556]
    exact aux_sym_8036

theorem aux_sym_10227 {F : Type} [Field F] (z : AuxStruct13 K F) {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A)
    (p : MvPolynomial ι ℤ) : z.val (aeval w p) = aeval (fun i => z.val (w i)) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = (aeval w' p : z.A) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, w']
  have aux_sym_1515 : ∀ u : z.A, z.val u = z.φ u := fun u => by simp [AuxStruct13.val, u.2]
  have h3 : z.φ (aeval w' p) = aeval (fun i => z.φ (w' i)) p := by
    simpa using AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) w' z.φ.toIntAlgHom) p
  rw [h1, aux_sym_1515, h3]
  exact congrArg (fun v => aeval v p) (funext fun i => (aux_sym_1515 (w' i)).symm)

end Simple

variable [CharZero K]

theorem intermediate_field_lem_63 {ι : Type} {v : ι → K} (aux_sym_6589 : IsTranscendenceBasis ℚ v) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp aux_sym_6589

theorem aux_lem_11435 (h_step_13557 : auxDef_12438) {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {ι : Type} [DecidableEq ι]
    {y : ι → K} (hy : AlgebraicIndependent ℚ y) (b : ι) :
    ∃ d : Derivation ℚ K K, ∀ c, d (y c) = if c = b then 1 else 0 := by
  classical
  obtain ⟨t, aux_sym_5826, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range y) hy.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq hT)
  obtain ⟨D, -, h_step_24382⟩ := h_step_13557 K ⊥ s _ (intermediate_field_lem_63 (ht.comp_equiv e.symm))
  refine ⟨D (e ⟨y b, aux_sym_5826 ⟨b, rfl⟩⟩), fun c => ?_⟩
  have h := h_step_24382 (e ⟨y b, aux_sym_5826 ⟨b, rfl⟩⟩) (e ⟨y c, aux_sym_5826 ⟨c, rfl⟩⟩)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  rw [h]
  by_cases hcb : c = b
  · subst hcb; simp
  · have hbc : e ⟨y b, aux_sym_5826 ⟨b, rfl⟩⟩ ≠ e ⟨y c, aux_sym_5826 ⟨c, rfl⟩⟩ := fun hbc =>
      hcb (hy.injective (congrArg Subtype.val (e.injective hbc))).symm
    simp [hbc, hcb]

theorem aux_lem_451 {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {β : Type} [Fintype β]
    {y : β → K} (hy : AlgebraicIndependent ℚ y) : Fintype.card β ≤ s := by
  have h := hy.cardinalMk_le_trdeg
  rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h
  exact_mod_cast h

theorem aeval_eq_of_derivation_lem_3 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (x : ι → K)
    (p : MvPolynomial ι ℚ) : D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]


theorem finset_exists_lem {ι : Type} [Fintype ι] (z : ι → K) (hz : ¬ AlgebraicIndependent ℚ z) :
    ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧ IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra aux_sym_6778
  have h_step_35346 : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, aux_sym_6778⟩
  have := hmax _ h_step_35346
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem aux_sym_7553 {n n' : ℕ} (h : n ≤ n') : size n ≤ size n' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem aux_eq_lem_4364 (n : ℕ) : size (n + 2) = size n ^ 4 := by
  simp only [size, pow_add, ← pow_mul]
  norm_num

theorem aux_lem_30828 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b') (hP : aux_sym_270 X b P) :
    aux_sym_270 X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem mvpoly_lem_287 {X n k : ℕ} {σ : Type} (i : σ) {P : MvPolynomial σ ℤ} (hX : 2 ≤ X)
    (hP : aux_sym_270 X (size n) P) (hk : k ≤ size n) : aux_sym_270 X (size (n + 2)) ((pderiv i)^[k] P) := by
  rw [aux_eq_lem_4364]
  set b := size n
  have h_step_25556 : ∀ j, ((pderiv i)^[j] P).totalDegree ≤ b ∧ mvpolyCoeffSumDef_18 ((pderiv i)^[j] P) ≤ b ^ j * X ^ b := by
    intro j
    induction j with
    | zero => exact ⟨hP.1, by simpa using hP.2⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_sym_6705 _ i).trans ih.1,
        (aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.mvpoly_le_lem_128 _ i).trans ?_⟩
      calc _ ≤ b * (b ^ j * X ^ b) := Nat.mul_le_mul ih.1 ih.2
        _ = b ^ (j + 1) * X ^ b := by ring
  have hb2 : 2 ≤ b := Nat.one_lt_two_pow (by positivity)
  have h_step_46079 : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have h_step_51704 : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
  have h_step_34045 : b * b + b ≤ b ^ 4 := by
    have h4 : b ^ 4 = (b * b) * (b * b) := by ring
    have h_step_11716 : 2 * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨(h_step_25556 k).1.trans (by omega), (h_step_25556 k).2.trans ?_⟩
  calc b ^ k * X ^ b ≤ (X ^ b) ^ b * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h_step_46079 k).trans (Nat.pow_le_pow_right (by positivity) hk))
    _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
    _ ≤ X ^ (b ^ 4) := Nat.pow_le_pow_right (by omega) h_step_34045

end AuxNs5993

open AuxNs5993 in
theorem aux_sym_6049 : AuxNs5993 := by
  intro h_step_13557 h_step_22883 h_step_3579 F _ _ 𝒢 β _ y
  classical
  have hrep := (h_step_3579 F 𝒢 0 0 0).2.2.1
  refine ⟨⟨fun hy => ?_, fun aux_sym_8385 => ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (y c) = 0 := fun i => by simpa using congrFun hg i
    obtain ⟨d, hd⟩ := aux_lem_11435 h_step_13557 𝒢.basis hy b
    have hdy : ∀ c, d (y c) = ∑ i, d (𝒢.T i) * 𝒢.D i (y c) := fun c => by
      conv_lhs => rw [hrep d]
      simp
    calc g b = ∑ c, g c * d (y c) := by simp [hd]
      _ = ∑ c, ∑ i, g c * (d (𝒢.T i) * 𝒢.D i (y c)) := by simp_rw [hdy, Finset.mul_sum]
      _ = ∑ i, d (𝒢.T i) * ∑ c, g c * 𝒢.D i (y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by simp [hgi]
  · by_contra h_step_32633
    obtain ⟨S, i₀, hi₀, hS, halg⟩ := finset_exists_lem y h_step_32633
    set aux_sym_7479 : S → 𝒢.K := fun s => y s
    set w : Option S → 𝒢.K := fun o => o.elim (y i₀) aux_sym_7479
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      change ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (y i₀) aux_sym_7479)
      rw [AlgebraicIndependent.option_iff_transcendental (x := aux_sym_7479) hS (y i₀), Transcendental, not_not]
      have hr : Set.range aux_sym_7479 = y '' S := (Set.image_eq_range _ _).symm
      rw [hr]
      exact halg
    simp only [algebraicIndependent_iff, not_forall] at hnot
    obtain ⟨P, hPz, hP0⟩ := hnot
    obtain ⟨m, hm0, -, hQ, hQ'⟩ := aux_sym_1058 aux_sym_7479 (algebraicIndependent_iff_injective_aeval.mp hS) hP0 hPz
    set Q := (pderiv none)^[m - 1] P
    have h_step_16455 : aeval w (pderiv none Q) ≠ 0 := by
      rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
      exact hQ'
    set f : Option S → β := fun o => o.elim i₀ Subtype.val
    have hf : Function.Injective f := by
      rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
      · rfl
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs') hi₀
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs) hi₀
      · simp only [f, Option.elim_some] at h
        subst h
        rfl
    have hyf : ∀ o, y (f o) = w o := by rintro (_ | _) <;> rfl
    have hcomp := Fintype.linearIndependent_iff.mp (aux_sym_8385.comp f hf) (fun o => aeval w (pderiv o Q)) (by
      funext i
      have h := aeval_eq_of_derivation_lem_3 (𝒢.D i) w Q
      rw [hQ, map_zero] at h
      simpa [hyf, mul_comm] using h.symm) none
    exact h_step_16455 hcomp
  · intro a X L f h_step_41950 hy hyR hfR h_step_12634
    obtain ⟨hsa, h_step_4123, hX, hH⟩ := h_step_41950
    have hcard : Fintype.card β ≤ 𝒢.s := aux_lem_451 𝒢.basis hy
    have h_step_5765 : Fintype.card β ≤ 2 ^ a := (hcard.trans hsa).trans a.lt_two_pow_self.le
    have h_step_54586 : Fintype.card (Option β) ≤ 2 ^ a := by
      rw [Fintype.card_option]
      have := Nat.lt_two_pow_self (n := a)
      have h2 : a + 1 ≤ 2 ^ a := this
      omega
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f := by
      by_contra aux_sym_6778
      have hind : AlgebraicIndependent ℚ (fun o : Option β => o.elim f y) :=
        (hy.option_iff_transcendental f).mpr aux_sym_6778
      obtain ⟨d, hd⟩ := aux_lem_11435 h_step_13557 𝒢.basis hind none
      have h1 := hd none
      have h0 := h_step_12634 d fun b => by simpa using hd (some b)
      simp only [Option.elim_none, ite_true] at h1
      exact zero_ne_one (h0.symm.trans h1)
    obtain ⟨P, hP0, hPs, hPz⟩ := (h_step_22883 a X L 𝒢.s 𝒢.K β 𝒢.T y 𝒢.basis hsa h_step_4123 hX h_step_5765
      fun l => (hyR l).2).2 f hfR.2 hy halg
    have hinj : Function.Injective (aeval y : MvPolynomial β ℤ →ₐ[ℤ] 𝒢.K) :=
      algebraicIndependent_iff_injective_aeval.mp (hy.restrictScalars (K := ℚ) Int.cast_injective)
    obtain ⟨m, hm0, h_step_23904, hQ, hQ'⟩ := aux_sym_1058 y hinj hP0 hPz
    have hb : m ≤ size (L + aux_sym_4185 a 1) := h_step_23904.trans hPs.1
    have h_step_45552 := mvpoly_lem_287 none hX hPs (k := m - 1) (by omega)
    have aux_sym_4595 := mvpoly_lem_287 none hX hPs hb
    have hc : 2 * aux_sym_4185 a 1 + 3 ≤ aux_sym_4185 a 2 := by
      have h1 : 1000 ≤ aux_sym_4185 a 1 := by
        show 1000 ≤ (1000 * (a + 1)) ^ 1
        rw [pow_one]
        omega
      have h2 : aux_sym_4185 a 2 = aux_sym_4185 a 1 * aux_sym_4185 a 1 := by
        show (1000 * (a + 1)) ^ 2 = (1000 * (a + 1)) ^ 1 * (1000 * (a + 1)) ^ 1
        ring
      have h3 : 1000 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 1 * aux_sym_4185 a 1 := Nat.mul_le_mul_right _ h1
      omega
    have hc0 : aux_sym_4185 a 0 = 1 := pow_zero _
    refine ⟨(pderiv none)^[m - 1] P, aux_lem_30828 (by omega) (aux_sym_7553 (by omega)) h_step_45552, hQ, ?_⟩
    set w : Option β → 𝒢.K := fun o => o.elim f y
    set L₂ := L + aux_sym_4185 a 1 + 2
    have hw : ∀ o, 𝒢.aux_sym_8954 X L₂ (w o) := by
      rintro (_ | b)
      · exact (h_step_3579 F 𝒢 a X L).1 X L₂ f (by omega) le_rfl (by omega) hfR
      · exact (h_step_3579 F 𝒢 a X L).1 X L₂ (y b) (by omega) le_rfl (by omega) (hyR b)
    have h_step_4125 : 𝒢.aux_sym_8954 X (L₂ + aux_sym_4185 a 1) (aeval w ((pderiv none)^[m] P)) :=
      (h_step_3579 F 𝒢 a X L₂).2.2.2.1 (Option β) w _ hsa (by omega) hX h_step_54586 hw aux_sym_4595
    have h_step_29834 : 𝒢.AuxNs1374 a X (L₂ + aux_sym_4185 a 1) 0 :=
      ⟨hsa, by omega, hX, fun H h_step_8519 hHs => hH H h_step_8519 (aux_lem_30828 (by omega) (aux_sym_7553 (by omega)) hHs)⟩
    have aux_sym_6589 := ((h_step_3579 F 𝒢 a X (L₂ + aux_sym_4185 a 1)).2.2.2.2.1 _ h_step_29834 h_step_4125).1 hQ'
    rw [aux_sym_10227 𝒢.z w fun o => (hw o).1] at aux_sym_6589
    rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
    exact aux_sym_6589

end aux_sym_5167.V.AuxNs1303
