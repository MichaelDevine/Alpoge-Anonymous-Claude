module

public import Proofs.Topology.FilterExpFinset

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs787

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : AuxNs5159} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem AuxNs3436.aux_lem_24561 (hT : Integral T) (h : AuxNs451 S T) : AuxNs3436 O S T := by
  obtain ⟨H, h⟩ := h.aux_exists_lem_72
  have hH := zero_le_one.trans h.aux_sym_95
  refine AuxNs3436.of_exp_lem_14 hT (H + aux_decl_269 S) fun η hη => (O.aux_le_lem_8955 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + aux_decl_269 S) * n) :=
    (exp_le_lem_70 hH n).trans (by gcongr; linarith [aux_le_lem_2975 S])
  have h2 : aux_decl_269 (aux_sym_9569 n S) ≤ Real.exp ((H + aux_decl_269 S) * n) := (exp_le_lem_354 n S).trans (by gcongr; linarith)
  exact (((h.aux_sym_9569 n).mono h1).aux_lem_14262 (fun x => (aux_le_lem_10656 _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem AuxNs3436.trans (hU : Integral U) (h : AuxNs3436 O S T) (h' : AuxNs3436 O T U) : AuxNs3436 O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have aux_sym_989 : 0 ≤ b := Nat.cast_nonneg _
  refine AuxNs3436.of_exp_lem_14 hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (AuxNs5159.AuxNs5983.aux_sym_3286 (AuxNs5159.AuxNs5983.aux_decl_400 (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨h_step_9951, h, h'⟩ θ
  obtain ⟨J, aux_sym_5952, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [card_eq_lem_14, Nat.cast_pow]
    exact exp_le_lem_70 aux_sym_989 n
  have key := AuxNs1291.aux_decl_5 (S' := fun j => aux_decl_897 (A j) (aux_sym_9569 n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).aux_decl_897 (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans h_step_9951
  have h_step_47007 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have aux_sym_600 : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have h_step_25833 : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right aux_sym_5952 (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact exp_le_lem_150 (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right aux_sym_5952 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem AuxNs3436.aux_lem_238 (h : AuxNs3436 O S T) (c : ℚ) : AuxNs3436 O (c • S) T := by
  refine fun η hη => AuxNs5159.AuxNs5983.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, aux_sym_5952, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, aux_sym_5952, A, e, W, fun x => ?_⟩
  have : aux_sym_9569 n (c • S) x = c ^ n * aux_sym_9569 n S x := by simp [aux_sym_9569, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem AuxNs3436.aux_lem_15440 (hU : Integral U) (h : AuxNs451 S T) (h' : AuxNs3436 O T U) : AuxNs3436 O S U := by
  obtain ⟨q, hq, hT⟩ := aux_lem_3193 T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := AuxNs451.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (AuxNs3436.aux_lem_24561 hT (h.trans h1)).trans hU (h'.aux_lem_238 q)

theorem AuxNs3436.aux_lem_18878 (hU : Integral U) (h : AuxNs3436 O S T) (h' : AuxNs451 T U) : AuxNs3436 O S U :=
  h.trans hU (AuxNs3436.aux_lem_24561 hU h')

protected theorem AuxNs3436.aux_sym_6806 (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : AuxNs3436 O S T) :
    AuxNs3436 O (aux_sym_6806 S U) (aux_sym_6806 T U) := by
  have hu := aux_le_lem_2975 U
  refine fun η hη => (AuxNs5159.AuxNs5983.aux_sym_3286 (h η hη) (K := 1 + aux_decl_269 U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, aux_sym_5952, hA⟩ := hn θ
  have h1 := hA.aux_sym_6806 (hU.aux_sym_9569 n) fun z => (aux_le_lem_10656 _ z).trans (exp_le_lem_354 n U)
  refine ⟨J, aux_sym_5952, (h1.rename _ _ (aux_lem_1775 n S U) (aux_lem_1775 n T U)).mono ?_⟩
  have : aux_decl_269 U * n ≤ aux_decl_269 U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem AuxNs3436.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : AuxNs3436 O S T) :
    AuxNs3436 O (push f S) (push f T) := by
  refine fun η hη => AuxNs5159.AuxNs5983.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, aux_sym_5952, hA⟩ := hn θ
  exact ⟨J, aux_sym_5952, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem AuxNs3436.aux_sym_9569 (h : AuxNs3436 O S T) (k : ℕ) : AuxNs3436 O (aux_sym_9569 k S) (aux_sym_9569 k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact AuxNs3436.aux_lem_24561 (fun _ => ⟨1, by simp [aux_sym_9569]⟩) (AuxNs451.sub' (fun _ _ => Fin.elim0) fun _ => by simp [aux_sym_9569])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (AuxNs5159.AuxNs5983.aux_sym_226 (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, aux_sym_5952, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, aux_sym_5952.trans_eq ?_, (hA.rename _ _ (aux_eq_lem_13426 n k S) (aux_eq_lem_13426 n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem card_lem_91 {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, AuxNs1291 θ acc J H (aux_sym_9569 l (aux_sym_9569 m S)) T) (θ : ℝ) :
    AuxNs1291 θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (aux_sym_9569 (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := aux_lem_32818 l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := AuxNs1291.aux_decl_5 (θ := θ) (acc := 0) (S := aux_sym_9569 (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * aux_sym_9569 l (aux_sym_9569 m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * aux_sym_9569 r S x₀) (fun x => ?_) fun x₀ => (h _).aux_sym_60 (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, card_eq_lem_14, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, aux_sym_6589])]
      simp

theorem AuxNs3436.of_exp_lem_13 (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      AuxNs3436 O (aux_sym_9569 m S) (aux_sym_6806 (finset_aux (A := Fin J) univ) (aux_sym_9569 m T))) : AuxNs3436 O S T := by
  have ht := aux_le_lem_2975 T
  refine AuxNs3436.of_exp_lem_14 hT (aux_decl_269 T) fun η hη => ?_
  have aux_sym_600 : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, aux_sym_5952, h⟩ := h _ aux_sym_600
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have aux_sym_6804 : 0 ≤ N := by positivity
  refine ((AuxNs5159.AuxNs5983.aux_sym_226 (h _ aux_sym_600) (K := 4 * m) (by linarith)).aux_decl_400
    ((O.aux_le_lem_8955 N).aux_decl_400 (O.aux_le_lem_8955 (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨h_step_9951, h⟩, h_step_45970, h_step_30653⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h_step_34844 : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have h_step_36781 : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have h_step_8435 : ∀ θ, AuxNs1291 θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (aux_decl_269 T * n)) (aux_sym_9569 l (aux_sym_9569 m S)) (aux_sym_9569 n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : AuxNs1756 θ _ J' (aux_sym_9569 l (aux_sym_9569 m S)) (aux_sym_6806 (finset_aux (A := Fin l → Fin J) univ) (aux_sym_9569 l (aux_sym_9569 m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [aux_lem_1775, Equiv.apply_symm_apply, finset_eq_lem_104]
    have h2 : aux_decl_269 (aux_sym_9569 l (aux_sym_9569 m T)) ≤ Real.exp (aux_decl_269 T * (l * m : ℕ)) := by
      rw [aux_eq_lem_4828, aux_eq_lem_4828, ← pow_mul']
      exact exp_le_lem_70 ht _
    have h3 : AuxNs3608 (aux_decl_269 T ^ r) (aux_sym_9569 l (aux_sym_9569 m T)) (aux_sym_9569 n T) := by
      simpa [hn] using (aux_sym_611 T l m).2.aux_lem_7599 (AuxNs3608.aux_lem_14589 hT h0 (aux_le_lem_10656 T) (Nat.le_add_right _ r))
    refine ((h1.card_of_sum_lem (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) aux_sym_600.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg aux_sym_5952 l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (exp_le_lem_70 ht r) (Real.exp_pos _).le
  refine (card_lem_91 h_step_8435 θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (h_step_36781.trans (h_step_45970.trans (exp_le_lem_216 _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' aux_sym_600] at h_step_30653
    refine (mul_le_mul_of_nonneg_right (h_step_36781.trans (h_step_30653.trans (exp_le_lem_216 _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem AuxStruct18.AuxNs462.le {P : Type} {F : AuxStruct18 P} (hF : F.AuxNs462 O) (hT : Integral T) (h0 : T ≠ 0) (h : AuxNs3436 O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (aux_sym_2072 S y) ≤ F.val (aux_sym_2072 T y) := hF S T y hS hT hS0 h0 h

end aux_sym_4249
