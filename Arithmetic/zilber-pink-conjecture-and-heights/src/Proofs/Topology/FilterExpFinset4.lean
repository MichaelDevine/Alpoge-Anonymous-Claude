module

public import Proofs.Topology.FilterExpFinset3

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs787

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

variable {O : AuxNs5159} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem AuxNs3436.aux_lem_24561 (hT : Integral T) (h : AuxNs451 S T) : AuxNs3436 O S T := by
  obtain ⟨H, hH⟩ := h.aux_exists_lem_72
  have := hH.aux_sym_95
  refine AuxNs3436.of_exp_lem_14 hT (H + aux_decl_269 S) fun η hη =>
    (AuxNs5159.aux_le_lem_8955 O 0).mono fun C _ n hn θ => ?_
  have := aux_le_lem_2975 S
  refine (((hH.aux_sym_9569 n).mono ((exp_le_lem_70 (by linarith) n).trans
    (Real.exp_le_exp.2 (by nlinarith)))).aux_lem_14262 (fun x => ?_) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg hη.le hn)) le_rfl
  exact (aux_le_lem_10656 _ x).trans ((exp_le_lem_354 n S).trans (Real.exp_le_exp.2 (by nlinarith)))

protected theorem AuxNs3436.trans (hU : Integral U) (h : AuxNs3436 O S T) (h' : AuxNs3436 O T U) : AuxNs3436 O S U := by
  obtain ⟨r, -, h'⟩ := h'.approx
  set b := (Fintype.card (∀ v, Y v) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine AuxNs3436.of_exp_lem_14 hU (b + r) fun η hη => ?_
  set K := 2 + η + b with h_step_13652
  have hK : (1 : ℝ) ≤ K := by linarith
  refine ((AuxNs5159.AuxNs5983.aux_sym_3286 (h _ (half_pos hη)) hK).aux_decl_400
    (AuxNs5159.AuxNs5983.aux_sym_3286 (h' _ (half_pos hη)) hK)).mono fun C hC n ⟨⟨h_step_21385, hA⟩, _, hB⟩ θ => ?_
  obtain ⟨J, aux_sym_5952, A, e, W, hW⟩ := hA θ
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have key := AuxNs1291.aux_decl_5 (θ := θ) (S := aux_sym_9569 n S) (c := fun j => ((2 : ℝ) ^ e j)⁻¹)
    (S' := fun j => aux_decl_897 (A j) (aux_sym_9569 n T)) (W := W)
    (fun x => by simpa only [div_eq_inv_mul] using hW x) fun j =>
    (hB (2 ^ e j)⁻¹).aux_decl_897 (A j) (Real.one_le_exp (mul_nonneg hb n.cast_nonneg))
      (by rw [card_eq_lem_14, Nat.cast_pow]; exact exp_le_lem_70 hb n) (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  refine key.mono ?_ ((mul_le_mul_of_nonneg_right aux_sym_5952 (Real.exp_pos _).le).trans_eq ?_)
    (by rw [← Real.exp_add, add_mul])
  · have aux_sym_838 : (η + b) * n ≤ (η + b) * (C * n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hC) (by linarith)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right aux_sym_5952 (by positivity))).trans ?_
    simp only [← Real.exp_add, neg_mul]
    convert exp_le_lem_150 (a := K * C * n) (a' := K * C * n - η / 2 * n - b * n) (b := C * n)
      (by nlinarith) (by nlinarith) using 3
    ring
  · rw [← Real.exp_add]; congr 1; ring

theorem AuxNs3436.aux_lem_238 (h : AuxNs3436 O S T) (c : ℚ) : AuxNs3436 O (c • S) T := by
  intro η hη
  obtain ⟨n₀, hn₀, h⟩ := h η hη
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨J, aux_sym_5952, A, e, W, hW⟩ := h C hC n hn (θ * c ^ n)
  refine ⟨J, aux_sym_5952, A, e, W, fun x => ?_⟩
  have hx : (aux_sym_9569 n (c • S) x : ℝ) = (c : ℝ) ^ n * aux_sym_9569 n S x := by
    simp [aux_sym_9569, Finset.prod_mul_distrib]
  rw [hx, ← mul_assoc]
  exact hW x

theorem AuxNs3436.aux_lem_15440 (hU : Integral U) (h : AuxNs451 S T) (h' : AuxNs3436 O T U) : AuxNs3436 O S U := by
  obtain ⟨q, hq, h_step_38262⟩ := aux_lem_3193 T
  have hT := AuxNs451.smul ((q : ℚ)⁻¹) ((q : ℚ) • T)
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')] at hT
  exact (AuxNs3436.aux_lem_24561 h_step_38262 (h.trans hT)).trans hU (h'.aux_lem_238 q)

theorem AuxNs3436.aux_lem_18878 (hU : Integral U) (h : AuxNs3436 O S T) (h' : AuxNs451 T U) : AuxNs3436 O S U := by
  exact h.trans hU (AuxNs3436.aux_lem_24561 hU h')

protected theorem AuxNs3436.aux_sym_6806 (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : AuxNs3436 O S T) :
    AuxNs3436 O (aux_sym_6806 S U) (aux_sym_6806 T U) := by
  intro η hη
  refine (AuxNs5159.AuxNs5983.aux_sym_3286 (h η hη) (le_add_of_nonneg_right (aux_le_lem_2975 U))).mono
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, aux_sym_5952, hA⟩ := hA θ
  refine ⟨J, aux_sym_5952, ((hA.aux_sym_6806 (hU.aux_sym_9569 n) fun z => (aux_le_lem_10656 _ z).trans (exp_le_lem_354 n U)).rename
    (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    (aux_lem_1775 n S U) (aux_lem_1775 n T U)).mono ?_⟩
  rw [← Real.exp_add]
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (aux_le_lem_2975 U)
  exact Real.exp_le_exp.2 (by nlinarith)

protected theorem AuxNs3436.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : AuxNs3436 O S T) :
    AuxNs3436 O (push f S) (push f T) := by
  intro η hη
  refine AuxNs5159.AuxNs5983.mono (h η hη) fun C _ n hA θ => ?_
  obtain ⟨J, aux_sym_5952, hA⟩ := hA θ
  exact ⟨J, aux_sym_5952, (hA.push f).rename (fun _ => Equiv.piComm fun (_ : Fin n) v => X v)
    (fun _ => Equiv.piComm fun (_ : Fin n) v => Y v) (fun _ => rfl) fun _ => rfl⟩

protected theorem AuxNs3436.aux_sym_9569 (h : AuxNs3436 O S T) (k : ℕ) : AuxNs3436 O (aux_sym_9569 k S) (aux_sym_9569 k T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact AuxNs3436.aux_lem_24561 (fun x => ⟨1, by simp [aux_sym_9569]⟩) ⟨fun _ _ _ => 1, fun x => by simp [aux_decl_727, aux_sym_9569]⟩
  intro η hη
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine AuxNs5159.AuxNs5983.mono (AuxNs5159.AuxNs5983.aux_sym_226 (h (η / k) (div_pos hη (by linarith))) le_rfl)
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, aux_sym_5952, hA⟩ := hA (n * k) (by push_cast; nlinarith) θ
  refine ⟨J, aux_sym_5952.trans_eq (by rw [Nat.cast_mul]; congr 1; field_simp), (hA.rename
    (fun _ => aux_sym_97 n k _) (fun _ => aux_sym_97 n k _) (aux_eq_lem_13426 n k S)
    (aux_eq_lem_13426 n k T)).mono ?_⟩
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_6640 (mul_nonneg (zero_le_one.trans hC) n.cast_nonneg)]

private theorem card_lem_91 {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, AuxNs1291 θ acc J H (aux_sym_9569 l (aux_sym_9569 m S)) T) (θ : ℝ) :
    AuxNs1291 θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (aux_sym_9569 (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := aux_lem_32818 l m r S
  refine (AuxNs1291.aux_decl_5 (W := 0) (acc := 0)
    (c := fun k : ∀ v, Fin r → X v => θ * aux_sym_9569 r S k)
    (S' := fun k x => (∏ v, ((if k v = g₀ v (x v) then 1 else 0 : SignType) : ℚ)) *
      aux_sym_9569 l (aux_sym_9569 m S) fun v => g₁ v (x v))
    (fun x => by
      rw [hg x, Fintype.sum_eq_single (fun v => g₀ v (x v))]
      · simp [mul_assoc]
      · intro k hk
        have : ¬ ∀ v, k v = g₀ v (x v) := fun h => hk (funext h)
        simp [apply_ite (fun s : SignType => (s : ℚ)), Fintype.prod_boole, this])
    fun k => (h (θ * aux_sym_9569 r S k)).aux_sym_60 (fun v y => if k v = g₀ v y then 1 else 0) g₁ fun _ => rfl).mono
    (by rw [card_eq_lem_14, Nat.cast_pow, zero_add]) (by rw [card_eq_lem_14, Nat.cast_pow]) le_rfl

theorem AuxNs3436.of_exp_lem_13 (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      AuxNs3436 O (aux_sym_9569 m S) (aux_sym_6806 (finset_aux (A := Fin J) univ) (aux_sym_9569 m T))) : AuxNs3436 O S T := by
  have aux_sym_2961 : 1 ≤ aux_decl_269 T := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := hT y
    refine (aux_le_lem_10656 T y).trans' ?_
    rw [hk] at hy ⊢
    exact_mod_cast Int.one_le_abs (by rintro rfl; simp at hy)
  refine AuxNs3436.of_exp_lem_14 hT (aux_decl_269 T) fun η hη => ?_
  have h_step_20807 : 0 < η / 3 := by linarith
  obtain ⟨m, J₀, hm, hJ₀, hle⟩ := h _ h_step_20807
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (Fintype.card (∀ v, X v) : ℝ)
  refine (((AuxNs5159.AuxNs5983.aux_sym_226 (hle _ h_step_20807) (by linarith : (1 : ℝ) ≤ 4 * m)).aux_decl_400
    (AuxNs5159.aux_le_lem_8955 O ((c + 1) ^ m))).aux_decl_400 (AuxNs5159.aux_le_lem_8955 O ((c + 1) ^ m / (η / 3)))).mono
    fun C hC n ⟨⟨⟨h_step_21385, hA⟩, hN1⟩, hN2⟩ θ => ?_
  obtain ⟨l, r, hn, hr⟩ : ∃ l r, l * m + r = n ∧ r < m :=
    ⟨_, _, Nat.div_add_mod' n m, Nat.mod_lt n hm⟩
  have hnn : (n : ℝ) = l * m + r := by rw [← hn]; push_cast; ring
  rw [hnn] at h_step_21385 hN1 hN2
  have hrR : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
  have hl : (1 : ℝ) ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at h_step_21385; nlinarith
    · exact_mod_cast hl
  have hlm : (l : ℝ) * m + r ≤ 2 * l * m := by nlinarith
  have h_step_24082 : (0 : ℝ) ≤ l * m := by positivity
  have aux_sym_7739 : ∀ θ, AuxNs1291 θ (Real.exp (-(4 * m * C) * l))
      (Real.exp (η / 3 * n) * Real.exp (η / 3 * n)) (Real.exp (aux_decl_269 T * n)) (aux_sym_9569 l (aux_sym_9569 m S))
      (aux_sym_9569 n T) := fun θ => by
    obtain ⟨J₁, hJ₁, hB⟩ := hA l (by rw [hnn]; nlinarith) θ
    have hB' := hB.rename (T' := aux_sym_6806 (aux_sym_9569 l (finset_aux (A := Fin J₀) univ)) (aux_sym_9569 l (aux_sym_9569 m T)))
      (fun _ => id)
      (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
      fun y => by simp only [aux_lem_1775, Equiv.apply_symm_apply]
    rw [finset_eq_lem_104] at hB'
    have hH : 1 ≤ aux_decl_269 (aux_sym_9569 l (aux_sym_9569 m T)) := by
      rw [aux_eq_lem_4828, aux_eq_lem_4828]; exact one_le_pow₀ (one_le_pow₀ aux_sym_2961)
    refine ((hB'.card_of_sum_lem hH le_rfl).right ((aux_sym_611 T l m).2.aux_lem_7599
      (AuxNs3608.aux_lem_14589 hT h0 (aux_le_lem_10656 T) (Nat.le.intro hn)))).mono le_rfl ?_ ?_
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      refine mul_le_mul (hJ₁.trans (Real.exp_le_exp.2 (by
        rw [hnn]; exact mul_le_mul_of_nonneg_left (by nlinarith) h_step_20807.le)))
        ((pow_le_pow_left₀ J₀.cast_nonneg hJ₀ l).trans ?_) (by positivity) (by positivity)
      rw [← Real.exp_nat_mul, hnn]
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [aux_eq_lem_4828, aux_eq_lem_4828, ← pow_mul, ← pow_add, mul_comm m l, Nat.add_sub_of_le (Nat.le.intro hn)]
      exact exp_le_lem_70 (aux_le_lem_2975 T) n
  subst hn
  have h_step_36781 : c ^ r ≤ (c + 1) ^ m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
  have hN : (c + 1) ^ m ≤ η / 3 * ((l * m + r : ℕ) : ℝ) :=
    ((div_le_iff₀ h_step_20807).1 hN2).trans_eq (by rw [hnn]; ring)
  refine (card_lem_91 aux_sym_7739 θ).mono ?_ ((mul_le_mul_of_nonneg_right (h_step_36781.trans
    (hN.trans (exp_le_lem_216 _))) (by positivity)).trans_eq ?_) le_rfl
  · refine (mul_le_mul_of_nonneg_right (h_step_36781.trans (hN1.trans (exp_le_lem_216 _)))
      (Real.exp_pos _).le).trans ?_
    have := mul_le_mul_of_nonneg_left hlm (by linarith : (0 : ℝ) ≤ 1 + C)
    rw [← Real.exp_add, hnn]
    exact Real.exp_le_exp.2 (by nlinarith [le_mul_of_one_le_left h_step_24082 hC])
  · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem AuxStruct18.AuxNs462.le {P : Type} {F : AuxStruct18 P} (hF : F.AuxNs462 O) (hT : Integral T) (h0 : T ≠ 0)
    (h : AuxNs3436 O S T) (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) :
    F.val (aux_sym_2072 S y) ≤ F.val (aux_sym_2072 T y) := by
  exact hF S T y hS hT hS0 h0 h

end aux_sym_4249
