module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisMvpolyPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial GeneratedCotangent

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
  {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} {ω : ArtinGaloisHelpersNs4 ρ} {Z : PolynomialRingsNs116 k r}

theorem artin_galois_eq_zero_lem_290
    (h_step_hyp_47926 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.sum_eq_lem_32 ω a δ') - δ' (Z.sum_eq_lem_32 ω a δ) = Z.sum_eq_lem_32 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  rw [PolynomialRingsNs116.sum_eq_lem_2372 δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← h_step_hyp_47926]
  simp only [hδ]
  split_ifs <;> simp

theorem artin_galois_eq_lem_5070
    (h_step_hyp_47926 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.sum_eq_lem_32 ω a δ') - δ' (Z.sum_eq_lem_32 ω a δ) = Z.sum_eq_lem_32 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.sum_eq_lem_32 ω a (δ q)) = δ q (Z.sum_eq_lem_32 ω a (δ p)) := by
  have h := h_step_hyp_47926 a (δ p) (δ q)
  have h0 : Z.sum_eq_lem_32 ω a 0 = 0 := by simp [PolynomialRingsNs116.sum_eq_lem_32]
  rw [artin_galois_eq_zero_lem_290 h_step_hyp_47926 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

private theorem sum_eq_lem_1888 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.sum_eq_lem_32 ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (PolynomialRingsNs116.sum_eq_lem_2372 δ hδ X)

private theorem coeff_sum_mem_lem_34 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.sum_eq_lem_32 ω a X = ∑ p, Z.sum_eq_lem_32 ω (I₀ p) X * Z.sum_eq_lem_32 ω a (δ p) := by
  have h := congrArg (Z.artinGaloisDef_240 ω a) (PolynomialRingsNs116.sum_eq_lem_2372 δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, PolynomialRingsNs116.artin_galois_eq_lem_9282] using h

theorem artin_galois_prop_of_sum_lem_56
    (h_step_hyp_47926 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.sum_eq_lem_32 ω a δ') - δ' (Z.sum_eq_lem_32 ω a δ) = Z.sum_eq_lem_32 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (h_mem_hyp_2074 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (h_step_hyp_14332 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.sum_eq_lem_32 ω a (δ q)) = 0)
    (h_step_hyp_10226 : ∀ i j, Z.sum_eq_lem_32 ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.sum_eq_lem_32 ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.sum_eq_lem_32 ω (I₀ p) (V j) * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0 := fun j a q => by
    rw [← sum_eq_lem_1888 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.sum_eq_lem_32 ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.sum_eq_lem_32 ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.sum_eq_lem_32 ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.sum_eq_lem_32 ω (P i) (δ p), fun _ _ => rfl⟩
  have h_step_hyp_6126 : ∀ j p, Z.sum_eq_lem_32 ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (h_mem_hyp_2074 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have h_coeff_hyp_36 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h_step_hyp_10226 i j, coeff_sum_mem_lem_34 δ hδ (P i) (V j)]
    simp only [hH, h_step_hyp_6126, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_diff_on_diff_hyp_40 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [sum_eq_lem_1888 δ hδ]
    exact h_step_hyp_14332 _ (hu c) s p
  have h_le_hyp_10642 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, h_diff_on_diff_hyp_40, hV]
  have h_step_hyp_26224 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => matrix_linear_eq_zero_of_matrix_lem_4 (V c) (mul_eq_one_comm.mp h_coeff_hyp_36) (h_le_hyp_10642 c) s j
  have h_step_hyp_39682 : ∀ i j a, V i (Z.sum_eq_lem_32 ω a (V j)) = 0 := fun i j a => by
    rw [coeff_sum_mem_lem_34 δ hδ a (V j)]
    simp [h_step_hyp_6126, Finset.sum_mul, Derivation.leibniz, h_step_hyp_26224, h_diff_on_diff_hyp_40, hV]
  refine ⟨fun i j => ?_, h_step_hyp_39682⟩
  rw [PolynomialRingsNs116.sum_eq_lem_2372 δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← h_step_hyp_47926 (I₀ p) (V i) (V j), h_step_hyp_39682, h_step_hyp_39682, sub_zero, zero_smul]

theorem matrix_exists_lem_304 (h_le_hyp_14450 : SumStruct54)
    (h_step_hyp_47926 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.sum_eq_lem_32 ω a δ') - δ' (Z.sum_eq_lem_32 ω a δ) = Z.sum_eq_lem_32 ω a ⁅δ, δ'⁆)
    (I₀ : Fin Z.n → Fin ω.g) (hI₀ : Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.artin_galois_eq_lem_56 ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.artin_galois_eq_lem_56 ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.artin_galois_eq_lem_56 ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.artin_galois_eq_lem_56 ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.artin_galois_eq_lem_56 ω I₀ I) = 0) →
        (∀ i j, Z.sum_eq_lem_32 ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.sum_eq_lem_32 ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, h_lt_hyp_1316, h_step_hyp_8582⟩ := schemes_curves_eq_of_deriv_lem_2 Z.D (Z.artinGaloisDef_240 ω) I₀ hI₀
  have prop_fld_1140 : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have log_height_finrank_le_lem_62 : ∀ I, Z.artin_galois_eq_lem_56 ω I₀ I = (Matrix.of fun i p => Z.sum_eq_lem_32 ω (I i) (δ p)).det := h_lt_hyp_1316
  have zmodDef_48 : ∀ a p, Z.sum_eq_lem_32 ω a (δ p) = Z.artin_galois_eq_lem_56 ω I₀ (Function.update I₀ p a) :=
    fun a p => (h_step_hyp_8582 a p).trans (log_height_finrank_le_lem_62 _).symm
  set N := submoduleDef_194 (fun p => δ p) fun artin_galois_le_lem_2152 : Fin ω.g × Fin Z.n => Z.sum_eq_lem_32 ω artin_galois_le_lem_2152.1 (δ artin_galois_le_lem_2152.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h artin_galois_le_lem_2152 => h artin_galois_le_lem_2152.1 artin_galois_le_lem_2152.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (artin_galois_eq_zero_lem_290 h_step_hyp_47926 δ prop_fld_1140 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v core_arithmetic_eq_lem_15176 u hu
    rw [hmem] at core_arithmetic_eq_lem_15176 hu ⊢
    exact h_le_hyp_14450 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.sum_eq_lem_32 ω t (δ q)) hcomm
      (fun t p q => artin_galois_eq_lem_5070 h_step_hyp_47926 δ prop_fld_1140 t p q) v u core_arithmetic_eq_lem_15176 hu
  obtain ⟨m, e, σ, heN, h_step_hyp_48218, h_mem_hyp_2074, h_step_hyp_14332⟩ := sum_exists_of_submodule_lem_8 (fun p => δ p) N hN
  have h_eq_hyp_4730 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => h_mem_hyp_2074 u ((hmem u).2 hu)
  have hfin := PolynomialRingsNs116.matrix_linear_prop_of_matrix_det_lem_20 δ log_height_finrank_le_lem_62 zmodDef_48 e σ (fun s => (hmem _).1 (heN s)) h_step_hyp_48218 h_eq_hyp_4730
  obtain ⟨c, R, h_step_hyp_38864, h_step_hyp_52190⟩ :=
    lin_indep_exists_lem_2 fun I => matrixLinearDef_494 (Z.artin_galois_eq_lem_56 ω I₀ I)
  have det_exists_lem_30 : (⨅ i, LinearMap.ker (matrixLinearDef_494 (Z.artin_galois_eq_lem_56 ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (matrixLinearDef_494 (Z.artin_galois_eq_lem_56 ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, submodule_eq_lem_184] at hX ⊢
    · exact h_step_hyp_52190 X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := matrix_det_ne_zero_of_finrank_lin_indep_lem Z.D
    (fun i => matrixLinearDef_494 (Z.artin_galois_eq_lem_56 ω I₀ (R i))) h_step_hyp_38864 (by rw [det_exists_lem_30, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => h_step_hyp_52190 X hX I, fun P V hV h_step_hyp_10226 => ?_⟩
  · refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine polynomial_rings_prop_lem_1072 _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (matrixLinearDef_494 (Z.artin_galois_eq_lem_56 ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (PolynomialRingsNs116.artin_galois_iff_lem_322 I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact artin_galois_prop_of_sum_lem_56 h_step_hyp_47926 δ prop_fld_1140 e σ h_eq_hyp_4730
      (fun u hu => h_step_hyp_14332 u ((hmem u).2 hu)) P V
      (fun j => (PolynomialRingsNs116.artin_galois_iff_of_matrix_det_lem δ log_height_finrank_le_lem_62 zmodDef_48 (V j)).1 (hV j)) h_step_hyp_10226

end Corollaries.LogCotangent
