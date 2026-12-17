import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs5780

section h_step_54897

variable {K : Type} [Field K]

noncomputable def aux_sym_9683 (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem aux_eq_lem_1733 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (aux_sym_9683 v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [aux_sym_9683, ← hn, WithTop.untopD_coe]

theorem aux_eq_lem_14957 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_9683 v (x * y) = aux_sym_9683 v x + aux_sym_9683 v y := by
  have h := v.map_mul x y
  rw [aux_eq_lem_1733 v hx, aux_eq_lem_1733 v hy, aux_eq_lem_1733 v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem aux_eq_zero_lem_375 (v : AddValuation K (WithTop ℤ)) : aux_sym_9683 v 1 = 0 := by
  have h := aux_eq_lem_1733 v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem aux_eq_lem_6717 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    aux_sym_9683 v x⁻¹ = - aux_sym_9683 v x := by
  have h := aux_eq_lem_14957 v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, aux_eq_zero_lem_375] at h
  omega

theorem aux_eq_lem_4508 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    aux_sym_9683 v (x ^ n) = n * aux_sym_9683 v x := by
  induction n with
  | zero => simp [aux_eq_zero_lem_375]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_14957 v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem aux_eq_lem_10088 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_9683 v (x / y) = aux_sym_9683 v x - aux_sym_9683 v y := by
  rw [div_eq_mul_inv, aux_eq_lem_14957 v hx (inv_ne_zero hy), aux_eq_lem_6717 v hy]
  ring

theorem aux_ne_zero_lem_1188 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (h : v x < v y) :
    x + y ≠ 0 ∧ aux_sym_9683 v (x + y) = aux_sym_9683 v x := by
  have e := AddValuation.map_add_eq_of_lt_left v h
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr hx e.symm
  refine ⟨hxy, ?_⟩
  rw [aux_eq_lem_1733 v hxy, aux_eq_lem_1733 v hx] at e
  exact_mod_cast e

theorem aux_ne_zero_lem_126 (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ aux_sym_9683 v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := aux_eq_lem_1733 v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem aux_eq_lem_5332 (v1 v2 : AddValuation K (WithTop ℤ)) (h_step_31248 h_step_20213 : K) (h1 : v1 h_step_31248 = 1)
    (h2 : v2 h_step_20213 = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨h_step_13317, e1⟩ := aux_ne_zero_lem_126 v1 h1
  obtain ⟨h_step_44567, e2⟩ := aux_ne_zero_lem_126 v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ aux_sym_9683 v2 a → 0 ≤ aux_sym_9683 v1 a := by
    intro a ha h
    have := H a (by rw [aux_eq_lem_1733 v2 ha]; exact_mod_cast h)
    rw [aux_eq_lem_1733 v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < aux_sym_9683 v1 a → 0 < aux_sym_9683 v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [aux_eq_lem_6717 v2 ha]; omega)
    rw [aux_eq_lem_6717 v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → aux_sym_9683 v2 y = 0 → aux_sym_9683 v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [aux_eq_lem_6717 v2 hy]; omega)
    rw [aux_eq_lem_6717 v1 hy] at a2
    omega
  have hπi : h_step_20213⁻¹ ≠ 0 := inv_ne_zero h_step_44567
  have hr : 0 < aux_sym_9683 v2 h_step_31248 := P h_step_31248 h_step_13317 (by omega)
  have hs : 1 ≤ aux_sym_9683 v1 h_step_20213 := by
    have h0 : 0 ≤ aux_sym_9683 v1 h_step_20213 := H' h_step_20213 h_step_44567 (by omega)
    by_contra hc
    have hz : aux_sym_9683 v1 h_step_20213 = 0 := by omega
    have hx0 : h_step_31248 * h_step_20213⁻¹ ^ ((aux_sym_9683 v2 h_step_31248).toNat + 1) ≠ 0 := mul_ne_zero h_step_13317 (pow_ne_zero _ hπi)
    have hpos : 0 < aux_sym_9683 v1 (h_step_31248 * h_step_20213⁻¹ ^ ((aux_sym_9683 v2 h_step_31248).toNat + 1)) := by
      rw [aux_eq_lem_14957 v1 h_step_13317 (pow_ne_zero _ hπi), aux_eq_lem_4508 v1 hπi, aux_eq_lem_6717 v1 h_step_44567, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [aux_eq_lem_14957 v2 h_step_13317 (pow_ne_zero _ hπi), aux_eq_lem_4508 v2 hπi, aux_eq_lem_6717 v2 h_step_44567, e2] at h3
    have h4 : ((aux_sym_9683 v2 h_step_31248).toNat : ℤ) = aux_sym_9683 v2 h_step_31248 := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → aux_sym_9683 v1 x = aux_sym_9683 v2 x * aux_sym_9683 v1 h_step_20213 := by
    intro x hx
    rcases le_or_gt 0 (aux_sym_9683 v2 x) with hk | hk
    · have hy : x * h_step_20213⁻¹ ^ (aux_sym_9683 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((aux_sym_9683 v2 x).toNat : ℤ) = aux_sym_9683 v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [aux_eq_lem_14957 v2 hx (pow_ne_zero _ hπi), aux_eq_lem_4508 v2 hπi, aux_eq_lem_6717 v2 h_step_44567, e2, h4]; ring)
      rw [aux_eq_lem_14957 v1 hx (pow_ne_zero _ hπi), aux_eq_lem_4508 v1 hπi, aux_eq_lem_6717 v1 h_step_44567, h4] at this
      linarith
    · have hy : x * h_step_20213 ^ (-aux_sym_9683 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ h_step_44567)
      have h4 : ((-aux_sym_9683 v2 x).toNat : ℤ) = -aux_sym_9683 v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [aux_eq_lem_14957 v2 hx (pow_ne_zero _ h_step_44567), aux_eq_lem_4508 v2 h_step_44567, e2, h4]; ring)
      rw [aux_eq_lem_14957 v1 hx (pow_ne_zero _ h_step_44567), aux_eq_lem_4508 v1 h_step_44567, h4] at this
      linarith
  have hs1 : aux_sym_9683 v1 h_step_20213 = 1 := by
    have := key h_step_31248 h_step_13317
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [aux_eq_lem_1733 v1 hx, aux_eq_lem_1733 v2 hx, key x hx, hs1, mul_one]

theorem aux_lem_1681 (v1 v2 : AddValuation K (WithTop ℤ)) (h_step_31248 h_step_20213 : K) (h1 : v1 h_step_31248 = 1)
    (h2 : v2 h_step_20213 = 1) (aux_sym_8036 : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ aux_sym_9683 v1 x < 0 ∧ 0 < aux_sym_9683 v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact aux_sym_8036 (aux_eq_lem_5332 v1 v2 h_step_31248 h_step_20213 h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact aux_sym_8036 (aux_eq_lem_5332 v2 v1 h_step_20213 h_step_31248 h2 h1 hc).symm
  obtain ⟨a, aux_sym_2090, aux_sym_4153⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at aux_sym_4153
  have aux_sym_989 : b ≠ 0 := by rintro rfl; simp at hb2
  rw [aux_eq_lem_1733 v2 ha0] at aux_sym_2090
  rw [aux_eq_lem_1733 v1 ha0] at aux_sym_4153
  rw [aux_eq_lem_1733 v1 aux_sym_989] at hb1
  rw [aux_eq_lem_1733 v2 aux_sym_989] at hb2
  norm_cast at aux_sym_2090 aux_sym_4153 hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 aux_sym_989, ?_, ?_⟩ <;> rw [aux_eq_lem_10088 _ ha0 aux_sym_989] <;> omega

theorem aux_lem_14989 {ι : Type} [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ))
    (pi : ι → K) (hpi : ∀ j, nu j (pi j) = 1) (hinj : Function.Injective nu) (j : ι) :
    ∀ S : Finset ι, j ∉ S → ∃ x : K, x ≠ 0 ∧ aux_sym_9683 (nu j) x < 0 ∧ ∀ i ∈ S, 0 < aux_sym_9683 (nu i) x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨hp, e⟩ := aux_ne_zero_lem_126 (nu j) (hpi j)
    refine ⟨(pi j)⁻¹, inv_ne_zero hp, ?_, by simp⟩
    rw [aux_eq_lem_6717 _ hp, e]
    norm_num
  | insert k S h_step_16911 ih =>
    intro hj
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha0, haj, haS⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    obtain ⟨b, aux_sym_989, hbj, h_step_2843⟩ :=
      aux_lem_1681 (nu j) (nu k) (pi j) (pi k) (hpi j) (hpi k) (fun h => hjk (hinj h))
    set n : ℕ := (∑ i ∈ S, |aux_sym_9683 (nu i) b|).toNat + 1 with hn
    have hnb : ∀ i ∈ S, -aux_sym_9683 (nu i) b < n := by
      intro i hi
      have h1 : |aux_sym_9683 (nu i) b| ≤ ∑ i ∈ S, |aux_sym_9683 (nu i) b| :=
        Finset.single_le_sum (f := fun i => |aux_sym_9683 (nu i) b|) (fun i _ => abs_nonneg _) hi
      have h2 : (∑ i ∈ S, |aux_sym_9683 (nu i) b|) ≤ ((∑ i ∈ S, |aux_sym_9683 (nu i) b|).toNat : ℤ) :=
        Int.self_le_toNat _
      have h3 := neg_abs_le (aux_sym_9683 (nu i) b)
      rw [hn]
      push_cast
      linarith
    have hn1 : (1 : ℤ) ≤ n := by rw [hn]; push_cast; omega
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
    by_cases hka : 0 ≤ aux_sym_9683 (nu k) a
    · refine ⟨a ^ n * b, mul_ne_zero han aux_sym_989, ?_, ?_⟩
      · rw [aux_eq_lem_14957 _ han aux_sym_989, aux_eq_lem_4508 _ ha0]
        nlinarith
      · intro i hi
        rw [aux_eq_lem_14957 _ han aux_sym_989, aux_eq_lem_4508 _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · have := haS i hi
          have := hnb i hi
          nlinarith
    · push Not at hka
      have aux_sym_7269 : ∀ i, aux_sym_9683 (nu i) a < 0 → a ^ n + 1 ≠ 0 ∧ aux_sym_9683 (nu i) (a ^ n + 1) = n * aux_sym_9683 (nu i) a := by
        intro i hi
        have hlt : nu i (a ^ n) < nu i 1 := by
          rw [AddValuation.map_one, aux_eq_lem_1733 _ han, aux_eq_lem_4508 _ ha0]
          exact_mod_cast (by nlinarith : (n : ℤ) * aux_sym_9683 (nu i) a < 0)
        obtain ⟨h1, h2⟩ := aux_ne_zero_lem_1188 (nu i) han hlt
        exact ⟨h1, by rw [h2, aux_eq_lem_4508 _ ha0]⟩
      have small : ∀ i ∈ S, aux_sym_9683 (nu i) (a ^ n + 1) = 0 := by
        intro i hi
        have hlt : nu i 1 < nu i (a ^ n) := by
          rw [AddValuation.map_one, aux_eq_lem_1733 _ han, aux_eq_lem_4508 _ ha0]
          have := haS i hi
          exact_mod_cast (by nlinarith : (0 : ℤ) < n * aux_sym_9683 (nu i) a)
        obtain ⟨_, h2⟩ := aux_ne_zero_lem_1188 (nu i) one_ne_zero hlt
        rw [add_comm, h2, aux_eq_zero_lem_375]
      obtain ⟨aux_sym_6653, hdj⟩ := aux_sym_7269 j haj
      have hdk := (aux_sym_7269 k hka).2
      refine ⟨a ^ n * b / (a ^ n + 1), div_ne_zero (mul_ne_zero han aux_sym_989) aux_sym_6653, ?_, ?_⟩
      · rw [aux_eq_lem_10088 _ (mul_ne_zero han aux_sym_989) aux_sym_6653, aux_eq_lem_14957 _ han aux_sym_989, aux_eq_lem_4508 _ ha0, hdj]
        linarith
      · intro i hi
        rw [aux_eq_lem_10088 _ (mul_ne_zero han aux_sym_989) aux_sym_6653, aux_eq_lem_14957 _ han aux_sym_989, aux_eq_lem_4508 _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hdk]; linarith
        · rw [small i hi]
          have := haS i hi
          have := hnb i hi
          nlinarith

end h_step_54897

end aux_sym_8266.X.AuxNs5780

namespace aux_sym_8266.X.AuxNs5780

section Poly

open Polynomial

variable {aux_sym_10288 K : Type} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]

theorem aux_sym_9730 (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : aux_sym_10288, c ≠ 0 → v (algebraMap aux_sym_10288 K c) = 0) (hs : 0 ≤ v σ) (p : aux_sym_10288[X]) :
    0 ≤ v (aeval σ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n a =>
    rw [aeval_monomial, AddValuation.map_mul, AddValuation.map_pow]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [h0 a ha, zero_add]; exact nsmul_nonneg hs n

theorem aeval_eq_zero_of_poly_alg_hom_lem (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : aux_sym_10288, c ≠ 0 → v (algebraMap aux_sym_10288 K c) = 0) (hs : 0 ≤ v σ) {q f : aux_sym_10288[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (hf : ¬ q ∣ f) : v (aeval σ f) = 0 := by
  obtain ⟨u, w, huw⟩ := (hq.coprime_iff_not_dvd).mpr hf
  have e := congrArg (aeval σ) huw
  rw [map_add, map_mul, map_mul, map_one] at e
  refine le_antisymm ?_ (aux_sym_9730 σ v h0 hs f)
  by_contra hlt
  push Not at hlt
  have h1 : 0 < v (aeval σ u * aeval σ q) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hqv (le_add_of_nonneg_left (aux_sym_9730 σ v h0 hs u))
  have h2 : 0 < v (aeval σ w * aeval σ f) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (aux_sym_9730 σ v h0 hs w))
  have h3 := v.map_lt_add h1 h2
  rw [e, v.map_one] at h3
  exact lt_irrefl _ h3

theorem aeval_ne_zero_of_poly_lem_3 {σ : K} (aux_sym_6778 : Transcendental aux_sym_10288 σ) {p : aux_sym_10288[X]} (hp : p ≠ 0) :
    aeval σ p ≠ 0 := fun h => hp (transcendental_iff.mp aux_sym_6778 p h)

theorem aeval_eq_of_poly_alg_hom_lem_8 (σ : K) (aux_sym_6778 : Transcendental aux_sym_10288 σ) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : aux_sym_10288, c ≠ 0 → v (algebraMap aux_sym_10288 K c) = 0) (hs : 0 ≤ v σ) {q : aux_sym_10288[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (n : ℕ) {f1 : aux_sym_10288[X]} (hf1 : f1 ≠ 0)
    (hnd : ¬ q ∣ f1) : aux_sym_9683 v (aeval σ (q ^ n * f1)) = n * aux_sym_9683 v (aeval σ q) := by
  have aux_sym_2439 := aeval_ne_zero_of_poly_lem_3 aux_sym_6778 hq.ne_zero
  have aux_sym_706 := aeval_ne_zero_of_poly_lem_3 aux_sym_6778 hf1
  rw [map_mul, map_pow, aux_eq_lem_14957 v (pow_ne_zero _ aux_sym_2439) aux_sym_706, aux_eq_lem_4508 v aux_sym_2439]
  have h := aeval_eq_zero_of_poly_alg_hom_lem σ v h0 hs hq hqv hnd
  rw [aux_eq_lem_1733 v aux_sym_706] at h
  have h' : aux_sym_9683 v (aeval σ f1) = 0 := by exact_mod_cast h
  rw [h', add_zero]

theorem aux_lt_lem_230 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (h : 0 < v x) :
    0 < aux_sym_9683 v x := by
  rw [aux_eq_lem_1733 v hx] at h
  exact_mod_cast h

theorem le_of_intermediate_field_poly_lem (σ : K) (aux_sym_6778 : Transcendental aux_sym_10288 σ) (v1 v2 : AddValuation K (WithTop ℤ))
    (aux_sym_3145 : ∀ c : aux_sym_10288, c ≠ 0 → v1 (algebraMap aux_sym_10288 K c) = 0) (hs1 : 0 ≤ v1 σ)
    (h_step_32407 : ∀ c : aux_sym_10288, c ≠ 0 → v2 (algebraMap aux_sym_10288 K c) = 0) (aux_sym_4074 : 0 ≤ v2 σ) {q : aux_sym_10288[X]}
    (hq : Irreducible q) (aux_sym_1386 : 0 < v1 (aeval σ q)) (aux_sym_5010 : 0 < v2 (aeval σ q)) {c : K}
    (hc : c ∈ IntermediateField.adjoin aux_sym_10288 {σ}) (h : 0 ≤ v1 c) : 0 ≤ v2 c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := aux_sym_10288) c).mp hc
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨a, r1, hra, rfl⟩ := WfDvdMonoid.max_power_factor hr hq
  obtain ⟨b, s1, aux_sym_8090, rfl⟩ := WfDvdMonoid.max_power_factor hs hq
  have hr1 : r1 ≠ 0 := by rintro rfl; exact hra (dvd_zero _)
  have h_step_28023 : s1 ≠ 0 := by rintro rfl; exact aux_sym_8090 (dvd_zero _)
  have hR := aeval_ne_zero_of_poly_lem_3 aux_sym_6778 hr
  have hS := aeval_ne_zero_of_poly_lem_3 aux_sym_6778 hs
  have aux_sym_2439 := aeval_ne_zero_of_poly_lem_3 aux_sym_6778 hq.ne_zero
  have e1 := aux_lt_lem_230 v1 aux_sym_2439 aux_sym_1386
  have e2 := aux_lt_lem_230 v2 aux_sym_2439 aux_sym_5010
  rw [aux_eq_lem_1733 v1 (div_ne_zero hR hS), aux_eq_lem_10088 v1 hR hS,
    aeval_eq_of_poly_alg_hom_lem_8 σ aux_sym_6778 v1 aux_sym_3145 hs1 hq aux_sym_1386 a hr1 hra,
    aeval_eq_of_poly_alg_hom_lem_8 σ aux_sym_6778 v1 aux_sym_3145 hs1 hq aux_sym_1386 b h_step_28023 aux_sym_8090] at h
  rw [aux_eq_lem_1733 v2 (div_ne_zero hR hS), aux_eq_lem_10088 v2 hR hS,
    aeval_eq_of_poly_alg_hom_lem_8 σ aux_sym_6778 v2 h_step_32407 aux_sym_4074 hq aux_sym_5010 a hr1 hra,
    aeval_eq_of_poly_alg_hom_lem_8 σ aux_sym_6778 v2 h_step_32407 aux_sym_4074 hq aux_sym_5010 b h_step_28023 aux_sym_8090]
  have h' : (0 : ℤ) ≤ a * aux_sym_9683 v1 (aeval σ q) - b * aux_sym_9683 v1 (aeval σ q) := by exact_mod_cast h
  have hab : (b : ℤ) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have : (0 : ℤ) ≤ a * aux_sym_9683 v2 (aeval σ q) - b * aux_sym_9683 v2 (aeval σ q) := by nlinarith
  exact_mod_cast this

end Poly

end aux_sym_8266.X.AuxNs5780

namespace aux_sym_8266.X.AuxNs5780

section Count

open Polynomial

variable {aux_sym_10288 K : Type} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]

theorem aeval_prod_eq_zero_of_poly_lem (σ : K) (v : AddValuation K (WithTop ℤ)) (s : Multiset aux_sym_10288[X])
    (h : ∀ q ∈ s, v (aeval σ q) = 0) : v (aeval σ s.prod) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul, v.map_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)), add_zero]

theorem intermediate_field_finrank_le_of_poly_lem_2 (σ : K) (aux_sym_6778 : Transcendental aux_sym_10288 σ)
    [FiniteDimensional (IntermediateField.adjoin aux_sym_10288 {σ}) K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K)
    (hP : ∀ j, aux_sym_8266.G.algHomDef_258 (κ := aux_sym_10288) σ (nu j) (pi j)) (hinj : Function.Injective nu)
    {q : aux_sym_10288[X]} (hq : Irreducible q) (G : Finset ι) (hG : ∀ j ∈ G, 0 < nu j (aeval σ q)) :
    G.card ≤ Module.finrank (IntermediateField.adjoin aux_sym_10288 {σ}) K := by
  classical
  set L := IntermediateField.adjoin aux_sym_10288 {σ} with hL
  have hx : ∀ j, ∃ x : K, x ≠ 0 ∧ aux_sym_9683 (nu j) x < 0 ∧
      ∀ i ∈ Finset.univ.erase j, 0 < aux_sym_9683 (nu i) x :=
    fun j => aux_lem_14989 nu pi (fun j => (hP j).2.2) hinj j _ (Finset.notMem_erase j _)
  choose x hx0 hxj hxi using hx
  have li : LinearIndependent L (fun j : G => x j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set T := Finset.univ.filter (fun i : G => g i ≠ 0) with hT
    obtain ⟨aux_sym_3336, h_step_19855, aux_sym_2099⟩ := Finset.exists_min_image T (fun i => aux_sym_9683 (nu j.1) (g i : K))
      ⟨j, by simp [hT, hj]⟩
    have h_step_9860 : g aux_sym_3336 ≠ 0 := (Finset.mem_filter.mp h_step_19855).2
    have h_step_30004 : (g aux_sym_3336 : K) ≠ 0 := by simpa using h_step_9860
    have h_step_36023 : ∀ i : G, 0 ≤ nu aux_sym_3336.1 ((g i : K) / (g aux_sym_3336 : K)) := by
      intro i
      by_cases hgi : g i = 0
      · simp [hgi]
      have h_step_8991 : (g i : K) ≠ 0 := by simpa using hgi
      have hmi := aux_sym_2099 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
      have h1 : 0 ≤ nu j.1 ((g i : K) / (g aux_sym_3336 : K)) := by
        rw [aux_eq_lem_1733 _ (div_ne_zero h_step_8991 h_step_30004), aux_eq_lem_10088 _ h_step_8991 h_step_30004]
        exact_mod_cast sub_nonneg.mpr hmi
      exact le_of_intermediate_field_poly_lem σ aux_sym_6778 (nu j.1) (nu aux_sym_3336.1) (hP j.1).1 (hP j.1).2.1 (hP aux_sym_3336.1).1
        (hP aux_sym_3336.1).2.1 hq (hG j.1 j.2) (hG aux_sym_3336.1 aux_sym_3336.2) (L.div_mem (g i).2 (g aux_sym_3336).2) h1
    have h_step_1239 : ∑ i : G, (g i : K) * x i.1 = 0 := by
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
    have hsum : ∑ i : G, ((g i : K) / (g aux_sym_3336 : K)) * x i.1 = 0 := by
      calc ∑ i : G, ((g i : K) / (g aux_sym_3336 : K)) * x i.1
          = (g aux_sym_3336 : K)⁻¹ * ∑ i : G, (g i : K) * x i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by rw [h_step_1239, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aux_sym_3336), div_self h_step_30004, one_mul] at hsum
    have hneg : nu aux_sym_3336.1 (x aux_sym_3336.1) < 0 := by
      rw [aux_eq_lem_1733 _ (hx0 aux_sym_3336.1)]
      exact_mod_cast hxj aux_sym_3336.1
    have hlt : nu aux_sym_3336.1 (x aux_sym_3336.1) <
        nu aux_sym_3336.1 (∑ i ∈ Finset.univ.erase aux_sym_3336, ((g i : K) / (g aux_sym_3336 : K)) * x i.1) := by
      apply AddValuation.map_lt_sum _ ((AddValuation.ne_top_iff _).mpr (hx0 aux_sym_3336.1))
      intro i hi
      have hij : i.1 ≠ aux_sym_3336.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
      rw [AddValuation.map_mul]
      have hpos : 0 < nu aux_sym_3336.1 (x i.1) := by
        rw [aux_eq_lem_1733 _ (hx0 i.1)]
        exact_mod_cast hxi i.1 aux_sym_3336.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      calc nu aux_sym_3336.1 (x aux_sym_3336.1) < 0 := hneg
        _ < nu aux_sym_3336.1 (x i.1) := hpos
        _ ≤ _ := le_add_of_nonneg_left (h_step_36023 i)
    have e := AddValuation.map_add_eq_of_lt_left _ hlt
    rw [hsum, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff _).mpr (hx0 aux_sym_3336.1) e.symm
  have := li.fintype_card_le_finrank
  simpa using this

theorem aux_lem_1465 : aux_sym_8266.X.intermediateFieldPolyFinrankDef_3 := by
  intro aux_sym_10288 K _ _ _ _ σ aux_sym_6778 hfin N ρ aux_sym_2809 hN aux_sym_8921 hρ ι _ nu pi hinj hP hpos
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors N).toFinset with hT
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hN
  have hex : ∀ j, ∃ q ∈ T, 0 < nu j (aeval σ q) := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors N, nu j (aeval σ q) = 0 :=
      fun q hq => le_antisymm (hc q (Multiset.mem_toFinset.mpr hq))
        (aux_sym_9730 σ (nu j) (hP j).1 (hP j).2.1 q)
    have aux_sym_8200 := aeval_prod_eq_zero_of_poly_lem σ (nu j) _ hz
    obtain ⟨r, hr, h_step_2826⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hu0 : nu j (aeval σ (u : aux_sym_10288[X])) = 0 := by
      rw [← h_step_2826, aeval_C]
      exact (hP j).1 r hr.ne_zero
    have h := hpos j
    rw [← hu, map_mul, AddValuation.map_mul, aux_sym_8200, hu0, add_zero] at h
    exact lt_irrefl _ h
  choose f h_step_48527 h_step_34814 using hex
  have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := T) (f := f)
    (fun j _ => h_step_48527 j)
  have h_step_39981 : ∀ q ∈ T, (Finset.univ.filter (fun j => f j = q)).card ≤ ρ := by
    intro q hq
    refine (intermediate_field_finrank_le_of_poly_lem_2 σ aux_sym_6778 nu pi hP hinj
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      _ ?_).trans hρ
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact h_step_34814 j
  have h_step_13241 : T.card ≤ aux_sym_2809 := by
    refine (Multiset.toFinset_card_le _).trans (le_trans ?_ aux_sym_8921)
    have h_step_13311 : N.natDegree = (Multiset.map Polynomial.natDegree
        (UniqueFactorizationMonoid.normalizedFactors N)).sum := by
      rw [← Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors N)]
      exact Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩).symm
    rw [h_step_13311]
    have := Multiset.card_nsmul_le_sum
      (s := Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors N))
      (a := 1) (by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos)
    simpa using this
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = _ := hcard
    _ ≤ T.card • ρ := Finset.sum_le_card_nsmul _ _ _ h_step_39981
    _ ≤ aux_sym_2809 * ρ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h_step_13241

end Count

end aux_sym_8266.X.AuxNs5780

namespace aux_sym_8266.X

theorem aux_lem_8552 : intermediateFieldPolyFinrankDef_3 := AuxNs5780.aux_lem_1465

end aux_sym_8266.X
