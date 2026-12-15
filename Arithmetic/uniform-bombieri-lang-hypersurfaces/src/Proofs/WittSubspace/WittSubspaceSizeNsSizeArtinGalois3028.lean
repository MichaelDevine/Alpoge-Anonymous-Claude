module
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10
public import Proofs.ArtinGalois.CoreArithmeticNs148ValuationDetProdMatrix
public import Proofs.WittSubspace.ArtinGaloisNs1686Prime14

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer.WittSubspaceSizeNs
open AbcStatement MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.CoreArithmeticNs144.CoreArithmeticNs148 Arithmetic2.V.MatrixLinearNs1664 MatrixLinearNs2526
open Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.Local2 (primeDef_14 prime_le_lem_14)

namespace Frames2

section Size
variable {τ K : Type} [CommRing K] {y : τ → K}

theorem artin_galois_prop_lem_3028 {x : K} {g g' : ℕ} (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

theorem matrix_linear_le_lem_1434 [Nontrivial K] {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, ?_⟩
  · rw [totalDegree_X]
    exact hg
  · simpa [support_X] using Nat.one_le_two_pow
  · simp

theorem matrix_linear_iff_of_inj_lem_10 {L : Type} [CommRing L] (f : K →+* L) (hf : Function.Injective f) {g : ℕ} {x : K} :
    AlgOfSize g (f ∘ y) (f x) ↔ AlgOfSize g y x := by
  have h_eq_hyp_9734 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o
    cases o <;> rfl
  unfold AlgOfSize Exceptional
  rw [h_eq_hyp_9734]
  refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← comp_aeval_apply]
  exact ⟨fun h => hf ((show f _ = 0 from h).trans (map_zero f).symm), fun h => by rw [h, map_zero]⟩

end Size

section Point
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [CoreArithmeticNs62.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  rw [← map_mul]
  rfl

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  simp only [CoreArithmeticNs62.val, z.A.one_mem, dite_true]
  rw [show (⟨1, z.A.one_mem⟩ : z.A) = 1 from rfl, map_one]

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  simp only [CoreArithmeticNs62.val, z.A.zero_mem, dite_true]
  rw [show (⟨0, z.A.zero_mem⟩ : z.A) = 0 from rfl, map_zero]

theorem abs_ne_zero_lem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, artin_galois_eq_zero_lem_6, inv_zero]
  · have h := artin_galois_mem_lem_24 z hx hx'
    rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2] at h
    exact eq_inv_of_mul_eq_one_right h.symm

theorem polynomial_rings_ne_zero_lem_4 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have h1 := artin_galois_mem_lem_24 z hx hx'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at h1
  exact one_ne_zero h1

theorem polynomial_rings_mem_lem_6 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) : z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, artin_galois_mem_lem_24 z hx hy', abs_ne_zero_lem z hy hy', div_eq_mul_inv]

end Point

section Place

theorem witt_subspace_eq_of_prime_lem_124 (q : Nat.Primes) : IsNonarchimedean (primeDef_14 (some q)) := by
  intro x y
  have := Fact.mk q.2
  simp only [prime_le_lem_14, padicNormAbsPrimeDef, Option.elim]
  have h := padicNorm.nonarchimedean (p := q) (q := x) (r := y)
  rw [le_max_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

theorem witt_subspace_le_of_prime_lem_10 {N : ℕ} (hN : 0 < N) (w : Option Nat.Primes) : 1 ≤ (N : ℝ) * padicNormAbsPrimeDef w N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  cases w with
  | none =>
    simp only [padicNormAbsPrimeDef, Option.elim, Rat.cast_natCast, Nat.abs_cast]
    nlinarith
  | some q =>
    have := Fact.mk q.2
    simp only [padicNormAbsPrimeDef, Option.elim]
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hN.ne'), padicValRat.of_nat, zpow_neg, zpow_natCast]
    have hd : (q : ℕ) ^ padicValNat q N ≤ N := Nat.le_of_dvd hN pow_padicValNat_dvd
    have hpos : (0 : ℝ) < ((q : ℕ) : ℝ) ^ padicValNat q N := by
      have : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.pos
      positivity
    push_cast
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
    exact_mod_cast hd

theorem witt_subspace_eq_of_prime_lem_132 {q : Nat.Primes} {N : ℕ} (hN : 0 < N) (hq : N < q) : padicNormAbsPrimeDef (some q) N = 1 := by
  have := Fact.mk q.2
  simp only [padicNormAbsPrimeDef, Option.elim]
  rw [(padicNorm.nat_eq_one_iff N).2 (fun h => absurd (Nat.le_of_dvd hN h) (not_le.2 hq)), Rat.cast_one]

end Place

section FinrankStruct144
variable {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {s : ℕ} {ξ : Fin s → K}
  {D : Fin s → Derivation ℚ K K}

theorem sum_eq_lem_2550 (ext : PolynomialRingsStruct226) (hξ : IsTranscendenceBasis κ ξ) (hD : IsArtinGaloisPropPred130 κ D ξ) {L : Type}
    [Field L] [CharZero L] [Algebra K L] (d : Derivation ℚ K L) (hd : ∀ x ∈ κ, d x = 0) (y : K) :
    d y = ∑ j, d (ξ j) / algebraMap K L (ξ j) * algebraMap K L (D j y) := by
  have h_ne_zero_hyp_416 : ∀ j, ξ j ≠ 0 := hξ.1.ne_zero
  have h_ne_zero_hyp_490 : ∀ j k, D j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    have h := hD.2 j k
    split_ifs at h ⊢ with hjk
    · exact (div_eq_one_iff_eq (h_ne_zero_hyp_416 k)).1 h
    · exact (div_eq_zero_iff.1 h).resolve_right (h_ne_zero_hyp_416 k)
  have h_step_hyp_394 : ∀ (f : Fin s → Derivation ℚ K L) (y : K), (∑ j, f j) y = ∑ j, f j y := fun f y => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have happ : ∀ y, (d - ∑ j, (d (ξ j) / algebraMap K L (ξ j)) • (Algebra.linearMap K L).compDer (D j)) y =
      d y - ∑ j, d (ξ j) / algebraMap K L (ξ j) * algebraMap K L (D j y) := fun y => by
    rw [Derivation.sub_apply, h_step_hyp_394]
    rfl
  have h0 := ext K κ L (Fin s) ξ hξ
    (d - ∑ j, (d (ξ j) / algebraMap K L (ξ j)) • (Algebra.linearMap K L).compDer (D j)) ?_ ?_
  · have h1 := happ y
    rw [h0, Derivation.zero_apply] at h1
    exact sub_eq_zero.1 h1.symm
  · intro x hx
    rw [happ, hd x hx]
    simp [hD.1 _ x hx]
  · intro k
    rw [happ]
    simp only [h_ne_zero_hyp_490, apply_ite, map_zero, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [div_mul_cancel₀ _ ((map_ne_zero _).2 (h_ne_zero_hyp_416 k)), sub_self]

theorem sum_prod_eq_of_matrix_det_lem (ext : PolynomialRingsStruct226) (hξ : IsTranscendenceBasis κ ξ) (hD : IsArtinGaloisPropPred130 κ D ξ) {L : Type}
    [Field L] [CharZero L] [Algebra K L] {b : ℕ} (Δ : Fin b → Derivation ℚ K L) (hΔ : ∀ a, ∀ x ∈ κ, Δ a x = 0)
    (u : Fin b → K) :
    (Matrix.of fun a i => Δ a (u i) / algebraMap K L (u i)).det =
      ∑ B : Fin b → Fin s, (∏ a, Δ a (ξ (B a)) / algebraMap K L (ξ (B a))) *
        algebraMap K L (abelianHeightsDef_608 (D ∘ B) u) := by
  let P : Matrix (Fin b) (Fin s) L := Matrix.of fun a j => Δ a (ξ j) / algebraMap K L (ξ j)
  let C : Matrix (Fin s) (Fin b) L := Matrix.of fun j i => algebraMap K L (D j (u i) / u i)
  have h_step_hyp_33864 : P * C = Matrix.of fun a i => Δ a (u i) / algebraMap K L (u i) := by
    ext a i
    simp only [Matrix.mul_apply, Matrix.of_apply, P, C, map_div₀]
    rw [sum_eq_lem_2550 κ ext hξ hD (Δ a) (hΔ a) (u i), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc]
  rw [← h_step_hyp_33864, det_prod_prop_of_matrix_lem_4]
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  simp only [abelianHeightsDef_608]
  rw [RingHom.map_det]
  congr 1

theorem det_exists_lem_36 (ext : PolynomialRingsStruct226) (hξ : IsTranscendenceBasis κ ξ) (hD : IsArtinGaloisPropPred130 κ D ξ)
    (O : ValuationSubring (AlgebraicClosure K)) {b : ℕ} (τ : Fin b → K) (h_le_hyp_8702 : ∀ i, τ i ≠ 0) (S : Fin b → Prop)
    (D'' : Fin b → Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K))
    (hκ : ∀ a, ∀ x ∈ κ, D'' a (algebraMap K _ x) = 0)
    (hτ : ∀ a i, D'' a (algebraMap K _ (τ i)) = if a = i then algebraMap K _ (τ i) else 0)
    (hL : ∀ a j, IsValLePred10 O (S a) (D'' a) (algebraMap K _ (ξ j))) :
    (∃ B : Fin b → Fin s, 1 ≤ O.valuation (algebraMap K _ (abelianHeightsDef_608 (D ∘ B) τ))) ∧
      ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap K _ (ξ j)) = 1) →
        ∃ B : Fin b → Fin s, 1 < O.valuation (algebraMap K _ (abelianHeightsDef_608 (D ∘ B) τ)) := by
  let Δ : Fin b → Derivation ℚ K (AlgebraicClosure K) := fun a => Derivation.compAlgebraMap K (D'' a)
  have hΔ : ∀ a y, Δ a y = D'' a (algebraMap K _ y) := fun _ _ => rfl
  have hsum := sum_prod_eq_of_matrix_det_lem κ ext hξ hD Δ (fun a x hx => by rw [hΔ]; exact hκ a x hx) τ
  have matrix_linear_le_lem_796 : (Matrix.of fun a i => Δ a (τ i) / algebraMap K (AlgebraicClosure K) (τ i)) = 1 := by
    ext a i
    rw [Matrix.of_apply, hΔ, hτ, Matrix.one_apply]
    split_ifs with h
    · exact div_self ((map_ne_zero _).2 (h_le_hyp_8702 i))
    · exact zero_div _
  rw [matrix_linear_le_lem_796, Matrix.det_one] at hsum
  refine ⟨?_, fun a₀ ha₀ hunit => ?_⟩
  · exact artin_galois_exists_of_sum_lem_12 O.valuation Finset.univ _ _
      (fun B => by rw [map_prod]; exact Finset.prod_le_one fun a _ => (hL a (B a)).1) hsum.symm
  · exact artin_galois_exists_of_sum_lem_8 O.valuation Finset.univ _ _ (fun B => by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
      exact (mul_le_of_le_one_right' (Finset.prod_le_one fun a _ => (hL a (B a)).1)).trans_lt
        ((hL a₀ (B a₀)).2 ha₀ (hunit _))) hsum.symm

end FinrankStruct144

end Frames2

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer.WittSubspaceSizeNs
