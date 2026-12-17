import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.NumberField.NumberFieldMvpolyMatrixEq25
import Proofs.MvPolynomial.MvpolyRingHomFinsetEq3

noncomputable section

namespace aux_sym_5167.AuxNs436

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934
open aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937 (aux_sym_290 aux_lem_585 sum_lem_4)
open aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57.MvpolyRingHomNs (aeval_eq_lem_158 aux_eq_lem_9463)

namespace AuxNs2150

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_lem_7501 {σ R : Type} [CommRing R] {e e' : ℕ} (h : e ≤ e') {t : σ → R}
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, h0, hb, he⟩ := ht
  exact ⟨H, h0, aux_sym_6714 h hb, he⟩

theorem aux_sym_10705 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : aux_sym_9536 e y x) : aux_sym_9536 e' y x :=
  aux_lem_7501 h hx

theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y 0 :=
  ⟨X none, X_ne_zero _, (aux_lem_31905 (Option τ) Empty 0 0 0 0).2.2.1 none, by simp⟩

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem aux_sym_63 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {f : K} (hf : f ∈ z.A) (hi : f⁻¹ ∈ z.A)
    (h0 : f ≠ 0) : z.val f⁻¹ = (z.val f)⁻¹ ∧ z.val f ≠ 0 := by
  have h1 : z.val f * z.val f⁻¹ = 1 := by
    rw [← aux_lem_585 z hf hi, mul_inv_cancel₀ h0, aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_319]
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

theorem aeval_eq_of_derivation_lem_3 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem sum_eq_lem_245 {K τ : Type} [Field K] [CharZero K] [Fintype τ] (c : τ → K)
    (D : τ → Derivation ℚ K K) (u : K) : (∑ a, c a • D a) u = ∑ a, c a * D a u := by
  simp

theorem aux_lem_11435 (dual : AuxNs5957.intermediateFieldDerivationDef_9) {K : Type} [Field K] [CharZero K] {n : ℕ} {v : Fin n → K}
    (aux_sym_6589 : AlgebraicIndependent ℚ v) :
    ∃ δ : Fin n → Derivation ℚ K K, ∀ t s, δ t (v s) = if t = s then 1 else 0 := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range v) aux_sym_6589.to_subtype_range
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hD⟩ := dual K ⊥ t ((↑) : t → K) hbot
  refine ⟨fun i => D ⟨v i, hst ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [hD ⟨v i, hst ⟨i, rfl⟩⟩ ⟨v j, hst ⟨j, rfl⟩⟩]
  simp [Subtype.ext_iff, aux_sym_6589.injective.eq_iff]

theorem sum_lem_86 (ext : AuxNs5957.intermediateFieldDerivationDef_13) (E : AuxNs1828) [DecidableEq E.τ] (D : E.τ → Derivation ℚ E.K E.K)
    (hy : IsTranscendenceBasis ℚ E.y) (hD : ∀ i j, D i (E.y j) = if i = j then 1 else 0)
    (d : Derivation ℚ E.K E.K) : d = ∑ a, d (E.y a) • D a := by
  classical
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ E.K)).1 hy
  refine sub_eq_zero.1 (ext E.K ⊥ E.K E.τ E.y hbot _ (fun q hq => ?_) fun j => ?_)
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hq
    rw [Derivation.sub_apply, sum_eq_lem_245]
    simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
  · rw [Derivation.sub_apply, sum_eq_lem_245]
    simp [hD]

theorem aux_lem_23 {G G' : ℕ → ℕ} (hL : Lift G G') {g k x : ℕ} (hk : k ≤ 98) (hx : x ≤ G^[k] g) : G x ≤ G' g :=
  hL.le (hL.1.aux_le_lem_6 hx) (by omega)

end AuxNs2150

open AuxNs2150 in
theorem aux_lem_15420 : auxDef_9474 := by
  intro dual ext G G' hL aux_sym_8186 cramer E _ g ι F _ _ x D z hy hD hF hgen
  obtain ⟨aux_sym_5779, aux_sym_1762, dependent, -, -, -, -, deriv, -⟩ := aux_sym_8186
  obtain ⟨hτ, -, hx⟩ := hF
  have hG := hL.1
  have aux_sym_9163 : ∀ {f : E.K} {e : ℕ}, aux_sym_9536 e E.y f → e ≤ G' g → f ∈ z.A :=
    fun hf he => hgen _ (aux_sym_10705 he hf)
  have h_step_18726 := aux_lem_19447 E.y
  have h12 : G 1 ≤ G^[2] g := hG.aux_le_lem_6 (i := 1) (Nat.one_le_of_lt (hG.aux_sym_117 g))
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ 1 → aux_sym_9536 (G^[2] g) E.y (m : E.K) :=
    fun m hm => aux_sym_10705 h12 ((aux_sym_5779 E 1 0 0 h_step_18726 h_step_18726).2.2.2.2.2 m hm)
  have h1 : aux_sym_9536 (G^[2] g) E.y (1 : E.K) := by simpa using hint 1 (by norm_num)
  have h0 : aux_sym_9536 (G^[2] g) E.y (0 : E.K) := by simpa using hint 0 (by norm_num)
  have hg2 : g ≤ G^[2] g := hG.aux_sym_582 2 g
  have h_step_12033 : ∀ a, E.AuxStruct302 (G^[2] g) fun i => D a (E.y i) := fun a =>
    ⟨hτ.trans hg2, hτ.trans hg2, fun i => by simp only [hD]; split_ifs; exacts [h1, h0]⟩
  have h_step_14152 : ∀ a l, aux_sym_9536 (G (G^[2] g)) E.y (D a (x l)) :=
    fun a l => deriv E (G^[2] g) (D a) (x l) (h_step_12033 a) (aux_sym_10705 hg2 (hx l))
  have h_step_28679 : ∀ a l, D a (x l) ∈ z.A := fun a l => aux_sym_9163 (h_step_14152 a l) (aux_lem_23 hL (k := 2) (by norm_num) le_rfl)
  have h_step_22949 : ∀ l, x l ∈ z.A := fun l => aux_sym_9163 (hx l) (hL.le (x := g) (i := 0) le_rfl (by norm_num))
  have h_step_31657 : ∀ l, (x l)⁻¹ ∈ z.A := fun l =>
    aux_sym_9163 (aux_sym_5779 E g _ _ (hx l) (hx l)).2.2.2.1 (aux_lem_23 hL (k := 0) (by norm_num) le_rfl)
  have hxA : ∀ l, x l ∈ z.A ∧ z.val (x l) = (z.val ∘ x) l := fun l => ⟨h_step_22949 l, rfl⟩
  refine ⟨fun a l => ?_, fun a => ?_, ?_⟩
  ·
    by_cases hl : x l = 0
    · simp [hl, aux_sym_290]
    · rw [div_eq_mul_inv, aux_lem_585 z (h_step_28679 a l) (h_step_31657 l), (aux_sym_63 z (h_step_22949 l) (h_step_31657 l) hl).1, div_eq_mul_inv]
  ·
    intro p hp hp0
    have hpx : aeval x p = 0 := by
      by_contra aux_sym_8036
      have hm := aeval_eq_lem_158 z x (z.val ∘ x) hxA p
      have aux_sym_2965 : aux_sym_9536 (G g) E.y (aeval x p) :=
        (aux_sym_1762 E g ι).1 x _ hx ⟨p, 1, hp, aux_sym_413 g, by simp, by simp⟩
      have hi : (aeval x p)⁻¹ ∈ z.A :=
        aux_sym_9163 (aux_sym_5779 E (G g) _ _ aux_sym_2965 aux_sym_2965).2.2.2.1 (aux_lem_23 hL (k := 1) (by norm_num) le_rfl)
      exact (aux_sym_63 z hm.1 hi aux_sym_8036).2 (hm.2.trans hp0)
    have hc := aeval_eq_of_derivation_lem_3 (D a) x p
    rw [hpx, map_zero] at hc
    have aux_sym_6589 := congrArg z.val hc
    rw [aux_sym_290 z, sum_lem_4 z Finset.univ (fun l => aeval x (pderiv l p) * D a (x l))
      fun l _ => z.A.mul_mem (aeval_eq_lem_158 z x _ hxA (pderiv l p)).1 (h_step_28679 a l)] at aux_sym_6589
    refine Eq.trans ?_ aux_sym_6589.symm
    simp only [aux_decl_308]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aux_lem_585 z (aeval_eq_lem_158 z x _ hxA (pderiv l p)).1 (h_step_28679 a l), (aeval_eq_lem_158 z x _ hxA (pderiv l p)).2,
      mul_comm]
  ·
    intro n hn T
    by_cases hind : AlgebraicIndependent ℚ (x ∘ T)
    · right
      obtain ⟨δ, hδ⟩ := aux_lem_11435 dual hind
      have aux_sym_5513 : ∀ t s, δ t (x (T s)) = if t = s then 1 else 0 := hδ
      have hg3 : g ≤ G (G^[2] g) := hg2.trans (hG.aux_sym_117 _).le
      have h_step_2799 : ∀ t, ∃ c : E.τ → E.K, ∀ s,
          ∑ a, z.val (D a (x (T s))) * z.val (c a) = if t = s then 1 else 0 := by
        intro t
        obtain ⟨c, hc, hcs⟩ := cramer E (G (G^[2] g)) ⊤ (Fin n) E.τ (fun s a => D a (x (T s)))
          (fun s => if t = s then 1 else 0) (hτ.trans hg3)
          (fun s => ⟨⟨IntermediateField.mem_top, by
            split_ifs
            exacts [aux_sym_10705 (hG.aux_sym_117 _).le h1, aux_sym_10705 (hG.aux_sym_117 _).le h0]⟩,
            fun a => ⟨IntermediateField.mem_top, h_step_14152 a (T s)⟩⟩)
          ⟨fun a => δ t (E.y a), fun s => by
            show ∑ a, D a (x (T s)) * δ t (E.y a) = if t = s then 1 else 0
            have h := DFunLike.congr_fun (sum_lem_86 ext E D hy hD (δ t)) (x (T s))
            rw [aux_sym_5513 t s, sum_eq_lem_245] at h
            rw [h]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _⟩
        have h_step_26534 : ∀ a, c a ∈ z.A := fun a =>
          aux_sym_9163 (hc a).2 (aux_lem_23 hL (k := 3) (by norm_num) (hG.aux_le_lem_6 le_rfl))
        refine ⟨c, fun s => ?_⟩
        have h2 : z.val (∑ a, D a (x (T s)) * c a) = z.val (if t = s then (1 : E.K) else 0) := congrArg z.val (hcs s)
        rw [aux_eq_lem_9463, sum_lem_4 z Finset.univ (fun a => D a (x (T s)) * c a)
          fun a _ => z.A.mul_mem (h_step_28679 a (T s)) (h_step_26534 a)] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun a _ => (aux_lem_585 z (h_step_28679 a (T s)) (h_step_26534 a)).symm
      choose c hc using h_step_2799
      rw [Fintype.linearIndependent_iff]
      intro μ hμ t
      have h_step_51736 : ∀ a, ∑ s, μ s * z.val (D a (x (T s))) = 0 := fun a => by
        simpa [Finset.sum_apply] using congrFun hμ a
      calc μ t = ∑ s, μ s * (if t = s then 1 else 0) := by simp
        _ = ∑ s, μ s * ∑ a, z.val (D a (x (T s))) * z.val (c t a) :=
          Finset.sum_congr rfl fun s _ => by rw [hc t s]
        _ = ∑ a, (∑ s, μ s * z.val (D a (x (T s)))) * z.val (c t a) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [h_step_51736]
    · left
      obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := dependent E g (Fin n) (x ∘ T) ⟨hτ, by simpa using hn, fun s => hx (T s)⟩ hind
      refine ⟨H, h_step_8519, aux_sym_6714 (hL.le (x := G g) (i := 1) le_rfl (by norm_num)) h_step_53716, ?_⟩
      have hm := aeval_eq_lem_158 z (x ∘ T) (z.val ∘ x ∘ T) (fun s => hxA (T s)) H
      exact hm.2.symm.trans (by rw [h_step_29811, aux_sym_290])

end aux_sym_5167.AuxNs436
