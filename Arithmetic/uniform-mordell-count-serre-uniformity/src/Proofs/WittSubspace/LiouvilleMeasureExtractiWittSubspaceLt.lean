module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs760

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem witt_subspace_lt_lem : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.out.one_lt

private theorem witt_subspace_lt_lem_126 (m : ℤ) : (0 : ℚ) < (ℓ : ℚ) ^ (-m) := zpow_pos (one_pos.trans witt_subspace_lt_lem) _

private theorem padic_norm_padic_val_le_lem (m k : ℤ) : (ℓ : ℚ) ^ (-(m + k)) = (ℓ : ℚ) ^ (-m) * (ℓ : ℚ) ^ (-k) := by
  rw [neg_add, zpow_add₀ (one_pos.trans witt_subspace_lt_lem).ne']

private theorem padic_norm_padic_val_eq_zero_lem (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (padicNorm.eq_zpow_of_nonzero hc).le

namespace WittSubspaceNs760

theorem mono (h : WittSubspaceNs760 ℓ m S) (hk : k ≤ m) : WittSubspaceNs760 ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ witt_subspace_lt_lem.le (neg_le_neg hk))

theorem combinatorics_graph_prop_lem_4 (h : Integral S) : WittSubspaceNs760 ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  simpa [hn] using padicNorm.of_int n

theorem core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, WittSubspaceNs760 ℓ m (t j)) :
    WittSubspaceNs760 ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (witt_subspace_lt_lem_126 m).le

theorem add {S' : (∀ v, X v) → ℚ} (h : WittSubspaceNs760 ℓ m S) (h' : WittSubspaceNs760 ℓ m S') : WittSubspaceNs760 ℓ m (S + S') := fun x =>
  padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem core_arithmetic_prop_lem_12 {S' : (∀ v, X v) → ℚ} (h : WittSubspaceNs760 ℓ m S) (h' : WittSubspaceNs760 ℓ m S') : WittSubspaceNs760 ℓ m (S - S') := fun x =>
  padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem tensorKronecker (hS : WittSubspaceNs760 ℓ m S) (hT : WittSubspaceNs760 ℓ k T) : WittSubspaceNs760 ℓ (m + k) (tensorKronecker S T) := fun x => by
  rw [tensorKronecker, padicNorm.mul, padic_norm_padic_val_le_lem]
  exact mul_le_mul (hS _) (hT _) (padicNorm.nonneg _) (witt_subspace_lt_lem_126 m).le

theorem padic_norm_padic_val_eq_lem (h : WittSubspaceNs760 ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) : WittSubspaceNs760 ℓ (m + k) (c • S) :=
  fun x => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, padicNorm.mul, padic_norm_padic_val_le_lem]
    exact mul_le_mul (h _) hc (padicNorm.nonneg _) (witt_subspace_lt_lem_126 m).le

theorem smul (h : WittSubspaceNs760 ℓ m S) (c : ℚ) : WittSubspaceNs760 ℓ (m + padicValRat ℓ c) (c • S) := h.padic_norm_padic_val_eq_lem (padic_norm_padic_val_eq_zero_lem c)

theorem witt_subspace_prop_of_sum_lem_4 (h : WittSubspaceNs760 ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ) (hS : ∀ x, S x = ∑ z, a x z * T z) :
    WittSubspaceNs760 ℓ m S := fun x => by
  rw [hS]
  refine padicNorm.sum_le' (fun z _ => ?_) (witt_subspace_lt_lem_126 m).le
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem tensorLiouvilleDef_120 (h : WittSubspaceNs760 ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    WittSubspaceNs760 ℓ m (tensorLiouvilleDef_120 (fun v a b => (A v a b : ℚ)) T) :=
  h.witt_subspace_prop_of_sum_lem_4 (fun x z => ∏ v, A v (x v) (z v)) fun x => by simp [tensorLiouvilleDef_120]

theorem schemes_curves_eq_lem_2302 {b : ℕ} (h : WittSubspaceNs760 ℓ b S) (hS : Integral S) (x : ∀ v, X v) : ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; rfl⟩

end WittSubspaceNs760

theorem witt_subspace_exists_lem_142 (S : (∀ v, X v) → ℚ) : ∃ m, WittSubspaceNs760 ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (padic_norm_padic_val_eq_zero_lem _).trans (zpow_le_zpow_right₀ witt_subspace_lt_lem.le (neg_le_neg (hm x)))⟩

theorem padic_val_sum_exists_lem {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ} (h : ∀ j, WittSubspaceNs760 ℓ (m j) (t j))
    {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) : ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra hlt
  have := WittSubspaceNs760.core_arithmetic_prop_lem_8 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_of_lt (not_le.1 (not_exists.1 hlt j)))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ witt_subspace_lt_lem] at this
  omega

private theorem padic_norm_prime_coprime_eq_lem {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  refine ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 fun hd => ?_).symm
  have hnum : padicNorm ℓ (c.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 fun hn =>
    hℓ.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes c.reduced (Int.natCast_dvd.1 hn) hd)
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hnum
  have := (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans_lt ((padicNorm.nat_lt_one_iff _).2 hd)
  exact this.ne hnum

theorem WittSubspaceNs760.core_arithmetic_lt_lem_66 (h : WittSubspaceNs760 ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ WittSubspaceNs760 ℓ b (S - (M : ℚ) • S) := by
  set d := ∏ x, (S x).den
  have hd : d.Coprime (ℓ ^ b) :=
    (Nat.Coprime.prod_left fun x _ => padic_norm_prime_coprime_eq_lem (by simpa using h x)).pow_right b
  have hφ : (ℓ ^ b).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne'
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (dvd_prod_of_mem (fun x => (S x).den) (mem_univ x)).trans (dvd_pow_self d hφ)
    refine ⟨k * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hk, Int.cast_mul, ← Rat.den_mul_eq_num]
    push_cast
    ring
  · have hdvd := padicNorm.dvd_iff_norm_le.1 (Nat.ModEq.pow_totient hd).dvd
    simpa [sub_smul] using h.padic_norm_padic_val_eq_lem hdvd

end PlacedTensorLiouville.LiouvilleMeasureExtraction
