module
public import Proofs.Prime.PrimeEnnrealFinsetLe
public import Proofs.Matrix.MatrixSubmoduleLinearMap44
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureIntegralPoly7
public import Proofs.Measure.MeasureIntegrableIntegralLe73
public import Proofs.Measure.MeasurableMeasureIntegrableLe44

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽}

theorem finset_sum_le_of_prime_lem (v : aux_sym_9762 (M.Sub Unit)) (ib : MatrixComapStruct M v.T)
    (hib : ∀ S : M.Sub Unit, ib.aux_sym_2528 S = v.aux_sym_2528 S) {P : ℕ} (hP : P.Prime) (h_step_31185 : v.T.AuxNs4 P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toAuxStruct262.X) (hx : v.aux_sym_10069 x = 0) {φ : ℝ} (hxb : v.T.aux_sym_388 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : AuxStruct209 M) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.aux_sym_347 (((v₀ + P * j : ℤ) : 𝔽), 1)) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.aux_sym_347 (((v₁ + P * j : ℤ) : 𝔽), 1)) x +
        2 ^ (K - 1) * (4 * (K + 1) * h.aux_sym_92) := by
  classical
  have hxL : x.pt.1 ∈ v.T.L Unit := x.pt.2
  have aux_sym_10642 : v.T.toAuxStruct262.aux_sym_10069 x.pt.1 = 0 := hx
  have aux_sym_5024 : ∀ (p : 𝔽 × 𝔽) (a : ℝ), (h.aux_sym_347 p).step a = (h.step a).aux_sym_347 p := fun p a =>
    AuxNs639.aux_sym_1662 _ a
  have hfin : ∀ p : 𝔽 × 𝔽, (Set.range (h.aux_sym_347 p).step).Finite := fun p =>
    (h.fin.image fun B => B.aux_sym_347 p).subset (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h.step a, ⟨a, rfl⟩, (aux_sym_5024 p a).symm⟩)
  have aux_sym_706 : v.T.aux_sym_6907 (v.aux_sym_2528 ⊥) x.pt.1 = 0 := by
    rw [aux_sym_9762.aux_eq_lem_7196]
    exact aux_sym_223.aux_eq_zero_lem_1671 hxL
  have h_step_48527 : v.T.aux_sym_6907 (v.aux_sym_2528 ⊤) x.pt.1 = 0 := by
    rw [aux_sym_9762.aux_eq_lem_9487]
    have h4 := aux_sym_223.card_eq_lem_13 (ι := Unit) hxL
    rw [aux_sym_223.aux_eq_lem_16223] at h4
    rw [h4, aux_sym_10642]
    simp
  have hint : ∀ p : 𝔽 × 𝔽, MeasureTheory.Integrable fun a => v.T.aux_sym_6907 (v.aux_sym_2528 ((h.aux_sym_347 p).step a)) x.pt.1 :=
    fun p => by
      have h5 := AuxNs6445.integrable_le_lem_6 (f := fun S => v.T.aux_sym_6907 (v.aux_sym_2528 S) x.pt.1) aux_sym_706 (hfin p)
      simpa [h_step_48527] using h5
  have h_step_8698 : ∀ p : 𝔽 × 𝔽, v.b (h.aux_sym_347 p) x = ∫ a, v.T.aux_sym_6907 (v.aux_sym_2528 ((h.aux_sym_347 p).step a)) x.pt.1 := fun p =>
    v.integral_eq_lem_105 _ (hfin p) x hx
  have aux_sym_2202 : ∀ a : ℝ,
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.aux_sym_6907 (v.aux_sym_2528 ((h.aux_sym_347 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 ≤
        ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.aux_sym_6907 (v.aux_sym_2528 ((h.aux_sym_347 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 +
          2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).aux_sym_92 := by
    intro a
    obtain ⟨G, -, hGf, -, h_step_43943⟩ := aux_eq_lem_1488 (h.step a) (h.deg a)
    have aux_sym_10106 := finset_sum_le_of_prime_lem_3 ib G hP h_step_31185 hK hxL hxb hφ v₀ v₁
    simp only [hGf, hib, h_step_43943] at aux_sym_10106
    simp only [aux_sym_5024]
    have e : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * (h.step a).aux_sym_92) =
        2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).aux_sym_92 := by ring
    linarith
  have hI0 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₀ + P * j : ℤ) : 𝔽), 1))
  have hI1 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₁ + P * j : ℤ) : 𝔽), 1))
  have hD := (aux_sym_10033.AuxNs6356.integrable_lem_10 h).const_mul ((2 : ℝ) ^ (K - 1) * (4 * (K + 1)))
  have I := MeasureTheory.integral_mono hI0 (hI1.add hD) (fun a => aux_sym_2202 a)
  simp only [Pi.add_apply] at I
  rw [MeasureTheory.integral_add hI1 hD, MeasureTheory.integral_finset_sum _ (fun j _ => hint _),
    MeasureTheory.integral_finset_sum _ (fun j _ => hint _), MeasureTheory.integral_const_mul] at I
  have e0 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.aux_sym_347 (((v₀ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.aux_sym_6907 (v.aux_sym_2528 ((h.aux_sym_347 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => h_step_8698 _
  have e1 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.aux_sym_347 (((v₁ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.aux_sym_6907 (v.aux_sym_2528 ((h.aux_sym_347 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => h_step_8698 _
  have aux_sym_4448 : h.aux_sym_92 = ∫ a, (h.step a).aux_sym_92 := rfl
  have e2 : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * h.aux_sym_92) =
      2 ^ (K - 1) * (4 * (K + 1)) * ∫ a, (h.step a).aux_sym_92 := by rw [aux_sym_4448]; ring
  rw [e0, e1]
  linarith

theorem le_of_prime_lem_87 (v : aux_sym_9762 (M.Sub Unit)) (ib : MatrixComapStruct M v.T)
    (hib : ∀ S : M.Sub Unit, ib.aux_sym_2528 S = v.aux_sym_2528 S) {P : ℕ} (hP : P.Prime) (h_step_31185 : v.T.AuxNs4 P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toAuxStruct262.X) (hx : v.aux_sym_10069 x = 0) {φ : ℝ} (hxb : v.T.aux_sym_388 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : AuxStruct209 M) (v₀ v₁ : ℤ) :
    ∃ j₀ : ℕ, j₀ < 2 ^ (K - 1) ∧ ∃ j₁ : ℕ, j₁ < 2 ^ (K - 1) ∧
      v.b (h.aux_sym_347 (((v₀ + P * j₀ : ℤ) : 𝔽), 1)) x ≤
        v.b (h.aux_sym_347 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.aux_sym_92 := by
  classical
  have hs := finset_sum_le_of_prime_lem v ib hib hP h_step_31185 hK x hx hxb hφ h v₀ v₁
  have aux_sym_8036 : (Finset.range (2 ^ (K - 1))).Nonempty := ⟨0, Finset.mem_range.2 (by positivity)⟩
  obtain ⟨j₀, aux_sym_1391, h₀⟩ := Finset.exists_min_image _
    (fun j : ℕ => v.b (h.aux_sym_347 (((v₀ + P * j : ℤ) : 𝔽), 1)) x) aux_sym_8036
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_max_image _
    (fun j : ℕ => v.b (h.aux_sym_347 (((v₁ + P * j : ℤ) : 𝔽), 1)) x) aux_sym_8036
  refine ⟨j₀, Finset.mem_range.1 aux_sym_1391, j₁, Finset.mem_range.1 hj₁, ?_⟩
  have aux_sym_7933 := Finset.card_nsmul_le_sum _ _ _ h₀
  have l1 := Finset.sum_le_card_nsmul _ _ _ h₁
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at aux_sym_7933 l1
  have aux_sym_5952 : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_contra hc
  push_neg at hc
  have h7 := mul_lt_mul_of_pos_left hc aux_sym_5952
  have e : (2 : ℝ) ^ (K - 1) * (v.b (h.aux_sym_347 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.aux_sym_92) =
      2 ^ (K - 1) * v.b (h.aux_sym_347 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 2 ^ (K - 1) * (4 * (K + 1) * h.aux_sym_92) :=
    mul_add _ _ _
  linarith

end aux_sym_9833.Field.AuxNs4887
