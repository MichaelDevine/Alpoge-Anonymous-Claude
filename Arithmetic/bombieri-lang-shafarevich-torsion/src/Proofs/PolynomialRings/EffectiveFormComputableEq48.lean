import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.TensorLiouville.TensorLiouvilleNs194MatrixLinearLe
set_option autoImplicit false
noncomputable section
open MvPolynomial Module NumberField
namespace SmoothHypersurfaces.EffectiveForm
open TensorLiouvilleNs194

def PolynomialRingsNs1610.ex (c c₂ c₃ σ : ℕ) : ℕ := 2 ^ (c₃ + (c₂ * (1 + 1) + c + 1) + 1 + ((6 * σ + 13) ^ σ + (σ + 0 + 1 + (c₂ * (1 + 1) + c + 1) + 1) + 1 + σ) + 1)

theorem PolynomialRingsNs1610.computable_eq_lem_48 (coreArithmeticDef_926 : IsComputableEqPred14) {c c₂ c₃ : ℕ → ℕ} (h : Computable c) (h₂ : Computable c₂) (h₃ : Computable c₃) : Computable fun σ => PolynomialRingsNs1610.ex (c σ) (c₂ σ) (c₃ σ) σ := by
  have ad := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((coreArithmeticDef_926 f g).2 p q).1
  have mu := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((coreArithmeticDef_926 f g).2 p q).2.1
  have tensorPower := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((coreArithmeticDef_926 f g).2 p q).2.2.1
  have k : ∀ m : ℕ, Computable fun _ : ℕ => m := fun m => Computable.const m
  have i : Computable fun σ : ℕ => σ := Computable.id
  have a := ad (ad (mu h₂ (k (1 + 1))) h) (k 1)
  exact tensorPower (k 2) (ad (ad (ad (ad h₃ a) (k 1)) (ad (ad (ad (tensorPower (ad (mu (k 6) i) (k 13)) i) (ad (ad (ad (ad i (k 0)) (k 1)) a) (k 1))) (k 1)) i)) (k 1))

theorem PolynomialRingsNs1610.abelian_heights_le_lem_14 (matrixLinearDef_486 : IsLogExpLePred10) {c c₂ c₃ n d σ : ℕ} {N E : ℝ} (WittSubspaceWeightNs10 : 1 ≤ N) (PolynomialRingsNs1206 : 0 ≤ E) (hE : E ≤ IsMvpolyPolyCardExistsPred10 c₂ 1 (IsMvpolyPolyCardExistsPred10 c 1 N)) (hn : n ≤ σ) (hd : d ≤ σ) :
    c₃ * IsMvpolyPolyCardExistsPred10 c₂ 1 (IsMvpolyPolyCardExistsPred10 c 1 N) * ((6 * n + 13) ^ n * (d * N * E)) ^ d ≤ (2 * N) ^ PolynomialRingsNs1610.ex c c₂ c₃ σ := by
  have MatrixLinearNs996 : 0 ≤ N := zero_le_one.trans WittSubspaceWeightNs10
  have p : ∀ x, N ≤ IsMvpolyPolyCardExistsPred10 x 1 N := fun x => (matrixLinearDef_486 x 0 1 1 0 N N le_rfl WittSubspaceWeightNs10).1
  have mul : ∀ {u v : ℝ} {x y : ℕ}, 0 ≤ v → u ≤ IsMvpolyPolyCardExistsPred10 x 1 N → v ≤ IsMvpolyPolyCardExistsPred10 y 1 N → u * v ≤ IsMvpolyPolyCardExistsPred10 (x + y + 1) 1 N := fun {_ _ x y} v0 hu core_arithmetic_eq_lem_15176 =>
    (mul_le_mul hu core_arithmetic_eq_lem_15176 v0 (MatrixLinearNs996.trans (p x))).trans (matrixLinearDef_486 x y 1 1 0 N N le_rfl WittSubspaceWeightNs10).2.2.2.1
  have nat : ∀ {k K : ℕ}, k ≤ K → (k : ℝ) ≤ IsMvpolyPolyCardExistsPred10 K 1 N := fun {_ K} h => (Nat.cast_le.2 h).trans (matrixLinearDef_486 0 0 1 1 K N N le_rfl WittSubspaceWeightNs10).2.1
  have a := ((matrixLinearDef_486 c₂ c 1 1 1 N N le_rfl WittSubspaceWeightNs10).2.2.2.2.2.2.1 le_rfl).1
  have linear_recurrence_eq_lem_844 : ((6 * n + 13) ^ n : ℝ) ≤ IsMvpolyPolyCardExistsPred10 ((6 * σ + 13) ^ σ) 1 N := by
    have := nat ((Nat.pow_le_pow_left (by omega : 6 * n + 13 ≤ 6 * σ + 13) n).trans (Nat.pow_le_pow_right (by omega) hn))
    push_cast at this
    exact this
  have b := mul (by positivity) linear_recurrence_eq_lem_844 (mul PolynomialRingsNs1206 (mul MatrixLinearNs996 (nat hd) (p 0)) (hE.trans a))
  have b' := ((pow_le_pow_left₀ (by positivity) b d).trans (matrixLinearDef_486 _ 0 1 1 d N N le_rfl WittSubspaceWeightNs10).2.2.2.2.1).trans
    ((matrixLinearDef_486 _ _ 1 1 0 N N le_rfl WittSubspaceWeightNs10).2.2.1 (Nat.add_le_add_left hd _) le_rfl le_rfl)
  exact mul (by positivity) (mul (PolynomialRingsNs1206.trans hE) (nat (le_refl c₃)) a) b'

theorem mvpoly_poly_discr_exists_lem : IsComputableEqPred14 → IsLogExpLePred10 → IsMvpolyPolyEqPred100 → PrimeSpectrumIdealValStruct2 → IsMvpolyPolyFinrankExistsPred56 → IsMvpolyPolyCoeffLePred22 → IsMatrixCoeffNormLePred → IsFinrankNormAbsExistsPred → IsDiscrFinrankCoeffExistsPred2 → MatrixLinearNs1456 := by
  rintro coreArithmeticDef_926 matrixLinearDef_486 artin_galois_le_lem_2234 absDef_184 ⟨f₂, k₂, tm⟩ matrixDef_726 ⟨f₃, k₃, sum_le_lem_288⟩ matrix_linear_exists_lem_470 ⟨f, k₁, ms⟩
  refine ⟨_, PolynomialRingsNs1610.computable_eq_lem_48 coreArithmeticDef_926 k₁ k₂ k₃, fun n d hd F D hF CoreArithmeticNs646 hD => ?_⟩
  have hc : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 1 → ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → AbsStruct18 N F →
      ∃ g : GL (Fin n) K, ∀ α, PolynomialRingsNs56 (IsMvpolyPolyCardExistsPred10 (f (n + d)) 1 (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α) := fun K _ _ e N F p q r => by
    have := ms (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) hd K N F p q r
    rwa [e] at this
  have h₂ : ∀ (L : Type) [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) (H : ℝ), finrank ℚ L = 1 → 1 ≤ H → F.IsHomogeneous d → IsSmoothForm F → (∀ α, PolynomialRingsNs10 H (F.coeff α)) →
      ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ IsMvpolyPolyCardExistsPred10 (f₂ (n + d)) 1 H ∧ ArtinGaloisNs2378 d D (IsMvpolyPolyCardExistsPred10 (f₂ (n + d)) 1 H) (C ((b : L) ^ d) * F) := fun L _ _ F H e p q r t => by
    obtain ⟨b, D, matrix_linear_eq_lem_4104, CoreArithmeticNs646, l, u⟩ := tm (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) (by omega) L F H p q r t
    have u' := u L
    rw [Algebra.algebraMap_self, MvPolynomial.map_id] at u'
    rw [e] at l u'
    exact ⟨b, D, matrix_linear_eq_lem_4104, CoreArithmeticNs646, l, u'⟩
  have h₃ := sum_le_lem_288 (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _)
  have h₄ := matrix_linear_exists_lem_470 n
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨-, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898, -⟩ := artin_galois_le_lem_2234 n ℚ (map (Int.castRingHom ℚ) F)
  obtain ⟨g, hg⟩ := hc ℚ (finrank_self ℚ) D.natAbs _ (Int.natAbs_pos.2 CoreArithmeticNs646) hQ fun O h => ⟨map (Int.castRingHom O) F, by rw [map_map, RingHom.ext_int (RingHom.comp _ _)],
    matrix_linear_le_lem_2338 hD ((O.valuation_eq_one_iff _).2 (by
      show O.valuation (D : ℚ) = 1
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rcases abs_choice (D : ℚ) with e | e
      · rwa [e] at h
      · rwa [e, Valuation.map_neg] at h))⟩
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs CoreArithmeticNs646
  have H1 : 1 ≤ IsMvpolyPolyCardExistsPred10 (f (n + d)) 1 |(D : ℝ)| := WittSubspaceWeightNs10.trans (matrixLinearDef_486 _ 0 1 1 0 _ 0 le_rfl WittSubspaceWeightNs10).1
  simp only [discr_rat, Int.cast_one, abs_one, mul_one, Nat.cast_natAbs, Int.cast_abs] at hg
  obtain ⟨b, E, matrix_linear_eq_lem_4104, PolynomialRingsNs1206, hE, t1, t2, matrix_linear_le_lem_2088⟩ := h₂ ℚ _ _ (finrank_self ℚ) H1 (witt_subspace_eq_lem_2272 g.val d hQ) (witt_subspace_le_lem_560 g (matrix_linear_le_lem_2338 hD (Int.cast_ne_zero.2 CoreArithmeticNs646).isUnit)) fun α =>
    ⟨⟨1, one_pos, Nat.cast_one.trans_le H1, by rw [Nat.cast_one, one_mul]; exact (hg α).1⟩, (hg α).2⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) ℚ, γ.val = (b : ℚ) • g.val := ⟨Units.mk0 (b : ℚ) (Nat.cast_ne_zero.2 matrix_linear_eq_lem_4104.ne') • g, rfl⟩
  rw [← witt_subspace_eq_lem_3180 _ _ d hQ, ← hγ] at t1 t2 matrix_linear_le_lem_2088
  have io (y : ℚ) : (∀ O : ValuationSubring ℚ, y ∈ O) ↔ IsIntegral ℤ y := by simpa using absDef_184.1 ℚ 1 y one_pos
  have t0 : (d * D * E : ℤ) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) CoreArithmeticNs646) (by omega)
  have core_arithmetic_iff_lem_206 (O : ValuationSubring ℚ) := (matrixDef_726 n d ℚ O _ hQ).2.2 γ ((d * D * E : ℤ) : ℚ) hd (intCast_mem O _) (fun α => ⟨by rw [coeff_map]; exact intCast_mem O _, (io _).2 (t1 α) O⟩)
    (by push_cast; exact (matrixDef_726 n d ℚ O _ hQ).2.1 _ _ (natCast_mem O E) (low hF hD O)) (by
      rw [mul_comm]
      push_cast
      exact (matrixDef_726 n d ℚ O _ (witt_subspace_eq_lem_2272 γ.val d hQ)).2.1 _ _ (mul_mem (natCast_mem O d) (intCast_mem O D)) (t2 O))
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := matrixDef t0 fun i j => ⟨(io _).1 fun O => (core_arithmetic_iff_lem_206 O i j).1, (io _).1 fun O => (core_arithmetic_iff_lem_206 O i j).2⟩
  obtain ⟨β, hβ⟩ := h₄ _ _ Q (finrank_fin_fun ℤ) witt_subspace_eq_lem_336
  obtain ⟨u, hu⟩ := core_arithmetic_exists_lem_182 _ β hβ
  refine ⟨u, fun α => ?_⟩
  have T1 : (1 : ℝ) ≤ |((d * D * E : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs t0
  have combinatoricsGraphDef_290 : (1 : ℝ) ≤ (6 * n + 13) ^ n := one_le_pow₀ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have k := (h₃ _ _ ((witt_subspace_eq_lem_2272 γ.val d hQ).map (algebraMap ℚ ℂ)) ((Nat.one_le_cast.2 PolynomialRingsNs1206).trans hE)).2 (((γ⁻¹).val * u.val.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) _ (matrix_linear_le_lem_2088 _).1
    (one_le_mul_of_one_le_of_one_le combinatoricsGraphDef_290 T1) hu α
  rw [← ((artin_galois_le_lem_2234 n ℚ _).2.2.2.2.2.1 ℂ _).1, s2, Units.mul_inv_cancel_left, ← ((artin_galois_le_lem_2234 n ℤ F).2.2.2.2.2.1 ℚ _).1, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at k
  rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at k
  have := k.trans (PolynomialRingsNs1610.abelian_heights_le_lem_14 matrixLinearDef_486 WittSubspaceWeightNs10 (Nat.cast_nonneg E) hE (Nat.le_add_right n d) (Nat.le_add_left d n))
  exact_mod_cast this
end SmoothHypersurfaces.EffectiveForm
