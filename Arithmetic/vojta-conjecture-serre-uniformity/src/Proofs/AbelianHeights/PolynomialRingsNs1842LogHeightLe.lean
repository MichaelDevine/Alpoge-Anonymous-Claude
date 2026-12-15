import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (artin_galois_prop_lem_3028)

private theorem log_height_le_lem_88 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abelian_heights_eq_lem_3122 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : PolynomialRingsNs10.CoreArithmeticNs1630 G) : PolynomialRingsNs10.CoreArithmeticNs1630 G' := by
  intro E g x y hx hy
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := hG E g x y hx hy
  exact ⟨artin_galois_prop_lem_3028 (h g) h1, artin_galois_prop_lem_3028 (h g) h2, artin_galois_prop_lem_3028 (h g) h3, artin_galois_prop_lem_3028 (h g) h4,
    fun i => artin_galois_prop_lem_3028 (h g) (h5 i), fun m hm => artin_galois_prop_lem_3028 (h g) (core_arithmetic_eq_lem_23628 m hm)⟩

private theorem abelian_heights_prop_lem_656 {a : ℕ} {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z : Fin n → K} (hG : IsMatrixDetSumNePred a G z) : IsMatrixDetSumNePred a G' z where
  quot := by
    intro g ι _ w x h1 h2 h3
    exact artin_galois_prop_lem_3028 (h g) (hG.quot g ι w x h1 h2 h3)
  base := by
    intro g ι _ y x h1 h2 h3 h4
    exact artin_galois_prop_lem_3028 (h g) (hG.base g ι y x h1 h2 h3 h4)
  det := by
    intro g M hM
    exact artin_galois_prop_lem_3028 (h g) (hG.det g M hM)
  deriv := by
    intro g D x h1 h2
    exact artin_galois_prop_lem_3028 (h g) (hG.deriv g D x h1 h2)

private theorem abelian_heights_prop_lem_168 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : Lang.AbelianHeightsNs158 G) :
    Lang.AbelianHeightsNs158 G' := by
  intro g F τ _ _ _ w x R hR hk hx
  refine (hG g F τ w x R hR hk hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => log_height_le_lem_88 (w l))

private theorem mono_eq_lem_134 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : IsSumLePred28 G) : IsSumLePred28 G' := by
  intro g F ι _ _ _ w x hx
  refine (hG g F ι w x hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => log_height_le_lem_88 (w l))

private theorem mono_le_lem_16 (a : ℕ) : Monotone (abelian_heights_le_lem_190 a) := fun b b' h => by
  unfold abelian_heights_le_lem_190
  exact Nat.pow_le_pow_left (by omega) _

private theorem abelian_heights_le_lem_648 (a b : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (10 ^ 5 * (a + 1))) : (b + 2) ^ k ≤ abelian_heights_le_lem_190 a b := by
  unfold abelian_heights_le_lem_190
  exact Nat.pow_le_pow_right (by omega) hk

private theorem core_arithmetic_le_lem_770 (a : ℕ) {m : ℕ} (hm : m ≤ 100 * (a + 1)) : 2 ^ m ≤ 2 ^ (10 ^ 5 * (a + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (hm.trans (Nat.mul_le_mul_right _ (by norm_num)))

private theorem abelian_heights_le_lem_548 (a b : ℕ) : b ≤ abelian_heights_le_lem_190 a b :=
  (Nat.le_add_right b 2).trans (by simpa using abelian_heights_le_lem_648 a b (k := 1) Nat.one_le_two_pow)

private theorem abelian_heights_exists_lem (a : ℕ) {i : ℕ} (hi : 0 < i) (b : ℕ) : abelian_heights_le_lem_190 a b ≤ (abelian_heights_le_lem_190 a)^[i] b := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le (fun x => abelian_heights_le_lem_548 a x) j (abelian_heights_le_lem_190 a b)

private theorem abelian_heights_le_lem_760 (a b : ℕ) : (a + b + 2) ^ 4 ≤ abelian_heights_le_lem_190 a b := by
  have e0 : a + b + 2 ≤ (a + 1) * (b + 2) := by nlinarith
  have e1 : (a + 1) * (b + 2) ≤ 2 ^ a * (b + 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have e2 : 2 ^ a * (b + 2) ≤ (b + 2) ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) a)
  have matrix_linear_eq_lem_9940 : (a + 1) * 4 ≤ 2 ^ (10 ^ 5 * (a + 1)) := by
    have f1 : (a + 1) * 4 ≤ 2 ^ (a + 1) * 4 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have f2 : 2 ^ (a + 1) * 4 = 2 ^ (a + 3) := by ring
    exact f1.trans (f2.le.trans (core_arithmetic_le_lem_770 a (by omega)))
  calc (a + b + 2) ^ 4 ≤ ((b + 2) ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left (e0.trans (e1.trans e2)) 4
    _ = (b + 2) ^ ((a + 1) * 4) := by rw [← pow_mul]
    _ ≤ abelian_heights_le_lem_190 a b := abelian_heights_le_lem_648 a b matrix_linear_eq_lem_9940

private theorem abelian_heights_le_lem_678 (a b : ℕ) : (b + 2) ^ 200 ≤ abelian_heights_le_lem_190 a b :=
  abelian_heights_le_lem_648 a b ((by norm_num : 200 ≤ 2 ^ 8).trans (core_arithmetic_le_lem_770 a (by omega)))

private theorem abelian_heights_le_lem_494 (hF : WittSubspaceNs66.IsCoreArithmeticLePred296) (a b : ℕ) : (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] b ≤ abelian_heights_le_lem_190 a b := by
  have h := (hF 0).2.1 9 b
  rw [Nat.zero_add, Nat.zero_add] at h
  refine h.trans (abelian_heights_le_lem_648 a b ?_)
  calc 11 ^ (2 * 9) ≤ (2 ^ 4) ^ (2 * 9) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (4 * (2 * 9)) := by rw [← pow_mul]
    _ ≤ 2 ^ (10 ^ 5 * (a + 1)) := core_arithmetic_le_lem_770 a (by omega)

theorem abelian_heights_eq_lem_2146 : PolynomialRingsNs1842.IsPolynomialRingsEqPred1118 := by
  intro hF h_mem_hyp_2498 h_eq_hyp_9156 hR hQ a i hi
  have hle := abelian_heights_exists_lem a hi
  refine ⟨(mono_le_lem_16 a).iterate i, fun b => (abelian_heights_le_lem_760 a b).trans (hle b),
    abelian_heights_eq_lem_3122 (fun g => (abelian_heights_le_lem_678 a g).trans (hle g)) h_mem_hyp_2498, ?_,
    abelian_heights_prop_lem_168 (fun g => (abelian_heights_le_lem_494 hF a g).trans (hle g)) hR,
    mono_eq_lem_134 (fun g => (abelian_heights_le_lem_494 hF a g).trans (hle g)) hQ⟩
  intro K _ _ n z hz hn
  exact abelian_heights_prop_lem_656 hle (h_eq_hyp_9156 a K n z hz hn)

end Arithmetic2.PolynomialRingsNs1842
