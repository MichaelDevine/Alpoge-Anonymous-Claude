module

public import Proofs.Topology.FilterExpLog11

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem aux_lt_lem_6 : (1 : ℚ) < ℓ := by
  exact_mod_cast hℓ.out.one_lt

private theorem aux_le_lem_8113 (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  unfold padicNorm; split_ifs
  · positivity
  · rfl

private theorem aux_le_lem_8778 {a b : ℚ} (ha : padicNorm ℓ a ≤ (ℓ : ℚ) ^ (-m))
    (hb : padicNorm ℓ b ≤ (ℓ : ℚ) ^ (-k)) : padicNorm ℓ (a * b) ≤ (ℓ : ℚ) ^ (-(m + k)) := by
  rw [padicNorm.mul, neg_add, zpow_add₀ (zero_lt_one.trans aux_lt_lem_6).ne']
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

namespace AuxNs4433

theorem mono (h : AuxNs4433 ℓ m S) (hk : k ≤ m) : AuxNs4433 ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ aux_lt_lem_6.le (neg_le_neg hk))

theorem aux_lem_526 (h : Integral S) : AuxNs4433 ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  rw [hn, neg_zero, zpow_zero]
  exact padicNorm.of_int n

theorem aux_sym_39 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, AuxNs4433 ℓ m (t j)) :
    AuxNs4433 ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (by positivity)

theorem add {S' : (∀ v, X v) → ℚ} (h : AuxNs4433 ℓ m S) (h' : AuxNs4433 ℓ m S') : AuxNs4433 ℓ m (S + S') :=
  fun x => padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem aux_sym_60 {S' : (∀ v, X v) → ℚ} (h : AuxNs4433 ℓ m S) (h' : AuxNs4433 ℓ m S') : AuxNs4433 ℓ m (S - S') :=
  fun x => padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem aux_sym_6806 (hS : AuxNs4433 ℓ m S) (hT : AuxNs4433 ℓ k T) : AuxNs4433 ℓ (m + k) (aux_sym_6806 S T) := fun z =>
  aux_le_lem_8778 (hS _) (hT _)

theorem aux_lem_7509 (h : AuxNs4433 ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) :
    AuxNs4433 ℓ (m + k) (c • S) := fun x =>
  (aux_le_lem_8778 hc (h x)).trans_eq (by rw [add_comm])

theorem smul (h : AuxNs4433 ℓ m S) (c : ℚ) : AuxNs4433 ℓ (m + padicValRat ℓ c) (c • S) :=
  h.aux_lem_7509 (aux_le_lem_8113 c)

theorem of_sum_lem_10 (h : AuxNs4433 ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ)
    (hS : ∀ x, S x = ∑ z, a x z * T z) : AuxNs4433 ℓ m S := fun x => by
  rw [hS x]
  refine padicNorm.sum_le' (fun z _ => ?_) (by positivity)
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem aux_decl_727 (h : AuxNs4433 ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    AuxNs4433 ℓ m (aux_decl_727 (fun v a b => (A v a b : ℚ)) T) :=
  h.of_sum_lem_10 (fun x y => ∏ v, A v (x v) (y v)) fun x => by simp [aux_sym_4249.aux_decl_727]

theorem aux_lem_18656 {b : ℕ} (h : AuxNs4433 ℓ b S) (hS : Integral S) (x : ∀ v, X v) :
    ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; ring⟩

end AuxNs4433

theorem aux_exists_lem_428 (S : (∀ v, X v) → ℚ) : ∃ m, AuxNs4433 ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (aux_le_lem_8113 _).trans
    (zpow_le_zpow_right₀ aux_lt_lem_6.le (neg_le_neg (hm x)))⟩

theorem sum_le_lem_239 {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ}
    (h : ∀ j, AuxNs4433 ℓ (m j) (t j)) {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) :
    ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra! hc
  have h2 := AuxNs4433.aux_sym_39 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_iff.2 (hc j))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ aux_lt_lem_6] at h2
  omega

private theorem coprime_lem_6 {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ.out]
  intro hd
  have hn : padicNorm ℓ c.num = 1 := (padicNorm.int_eq_one_iff _).2 fun hnum =>
    hℓ.out.not_dvd_one (c.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.1 hnum) hd)
  have hden := (padicNorm.nat_lt_one_iff _).2 hd
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hn
  linarith [mul_le_of_le_one_left (padicNorm.nonneg (p := ℓ) (c.den : ℚ)) h]

theorem AuxNs4433.aux_lem_3193 (h : AuxNs4433 ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ AuxNs4433 ℓ b (S - (M : ℚ) • S) := by
  obtain ⟨d, hd, h_step_37899⟩ : ∃ d : ℕ, d.Coprime ℓ ∧ ∀ x, (S x).den ∣ d :=
    ⟨∏ x, (S x).den, Nat.Coprime.prod_left fun x _ => coprime_lem_6 (by simpa using h x),
      fun x => dvd_prod_of_mem _ (mem_univ x)⟩
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, fun x => ?_⟩
  · obtain ⟨e, he⟩ := (h_step_37899 x).trans (dvd_pow_self d (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne')
    refine ⟨e * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he]
    push_cast
    rw [← Rat.mul_den_eq_num (S x)]
    ring
  · have hc := (padicNorm.dvd_iff_norm_le (p := ℓ) (z := 1 - (d ^ (ℓ ^ b).totient : ℕ))).1
      (by simpa using Nat.modEq_iff_dvd.1 (Nat.ModEq.pow_totient (hd.pow_right b)))
    simpa [sub_mul] using h.aux_lem_7509 hc x

end aux_sym_4249.AuxNs65
