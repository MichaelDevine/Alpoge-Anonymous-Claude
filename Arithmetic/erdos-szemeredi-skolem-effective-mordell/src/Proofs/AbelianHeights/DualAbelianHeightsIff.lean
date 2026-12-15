module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs2570IdealPrimeMem
public import Proofs.ArtinGalois.NeronArtinGalois180
public import Proofs.CoreArithmetic.NeronCoreArithmeticEqPart6

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open NumberField IsDedekindDomain Module Neron
open scoped NNReal ENNReal

namespace AbelianHeightsNs254

theorem abelian_heights_iff_lem_78 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem val_iff_of_prime_spectrum_lem_32 {s : ArtinGaloisDefsNs6} {L : Type} [Field L] [NumberField L] {a : L →+* ArtinGaloisStruct462}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.WittSubspaceWeightNs2 a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [abelian_heights_iff_lem_78 _ ((map_ne_zero a).2 hc), abelian_heights_iff_lem_78 _ hc, ← map_inv₀, hw]

theorem abelian_heights_prop_of_prime_spectrum_lem_20 {s : ArtinGaloisDefsNs6} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* ArtinGaloisStruct462} {a' : L' →+* ArtinGaloisStruct462} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.WittSubspaceWeightNs2 a w) (hw' : s.WittSubspaceWeightNs2 a' w') :
    IsAbovePlace w w' := fun c => by
  rw [← val_iff_of_prime_spectrum_lem_32 hw', ← val_iff_of_prime_spectrum_lem_32 hw, ← RingHom.comp_apply, hb]

theorem abelian_heights_exists_lem_46 {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g n : ℕ} {s : ArtinGaloisDefsNs6} {φ : F} {x : Fin g → F}
    {r : ℝ≥0} (hn : 0 < n) (h : 1 < (r : ℝ≥0∞) * artinGaloisDef_1520 s φ x ^ n) :
    ∃ (v : Valuation F ℝ≥0) (t : ℝ≥0), IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t ∧ 1 < r * t ^ n := by
  unfold artinGaloisDef_1520 at h
  simp only [ENNReal.iSup_pow_of_ne_zero hn.ne', ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨v, t, hvt, h⟩ := h
  exact ⟨v, t, hvt, by exact_mod_cast h⟩

theorem sum_eq_of_prime_spectrum_lem {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : IsChart w O T) (f : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hc.smooth.1 f with hf | hf
  · obtain ⟨a, -, ha⟩ := hc.span f hf
    exact ⟨a, ha⟩
  rcases eq_or_ne f 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨a, -, ha⟩ := hc.span f⁻¹ hf
  refine ⟨fun i => -(f ^ 2) * a i, ?_⟩
  have h1 := (KaehlerDifferential.D L K).leibniz f f⁻¹
  rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero] at h1
  have h2 : f • (f • KaehlerDifferential.D L K f⁻¹ + f⁻¹ • KaehlerDifferential.D L K f) = 0 := by
    rw [← h1, smul_zero]
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h0, one_smul] at h2
  have key : KaehlerDifferential.D L K f = -(f ^ 2) • KaehlerDifferential.D L K f⁻¹ := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, sq]
    exact h2
  rw [key, ha, Finset.smul_sum]
  simp only [smul_smul]

theorem abelian_heights_exists_of_prime_spectrum_lem_2 (hB : MatrixLinearRelationsNs) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : IsChart w O T) (φ : K)
    (x : Fin g → K) : ∃ e, sum_eq_lem_32 L φ x = sum_eq_lem_32 L e T := by
  choose A hA using fun i => sum_eq_of_prime_spectrum_lem hc (x i)
  exact ⟨φ * (Matrix.of A).det, (hB L K g T).1 φ x (Matrix.of A) fun i => by simpa using hA i⟩

theorem abelian_heights_eq_lem_140 (hB : MatrixLinearRelationsNs) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    {T : Fin g → F} (hT : AlgebraicIndependent L T) {e e' : F} (h : sum_eq_lem_32 L e T = sum_eq_lem_32 L e' T) : e = e' := by
  have h0 := ((hB L F g T).2.1).1 hT
  have h1 : (e - e') • sum_eq_lem_32 L 1 T = 0 := by
    unfold sum_eq_lem_32 at h ⊢
    rw [one_smul, sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0)

theorem abelian_heights_eq_lem_336 (hM : SchemesCurvesNs386) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L'] [Field F']
    [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F')
    (hψ : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {g : ℕ} {φ e : F} {x T : Fin g → F}
    (h : sum_eq_lem_32 L φ x = sum_eq_lem_32 L e T) : sum_eq_lem_32 L' (ψ φ) (ψ ∘ x) = sum_eq_lem_32 L' (ψ e) (ψ ∘ T) := by
  have h1 := (hM L F L' F' a ψ g 2 ![φ, -e] ![x, T] hψ).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [h]
    unfold sum_eq_lem_32
    rw [neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  unfold sum_eq_lem_32 at h1 ⊢
  rw [neg_smul, add_neg_eq_zero] at h1
  exact h1

theorem det_card_mem_of_submodule_matrix_lem {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (O : Subalgebra (𝓞 L) K)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  let M' : Matrix (Fin g) (Fin g) O := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (algebraMap O K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2

theorem abelian_heights_mem_of_prime_spectrum_lem_4 (hB : MatrixLinearRelationsNs) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {g : ℕ} {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : IsChart w O T) {e : K}
    (h : RegularOn L (O : Set K) (sum_eq_lem_32 L e T)) : e ∈ O := by
  obtain ⟨N, a, f, hmem, hω⟩ := h
  choose B h_mem_hyp_1060 hB' using fun j i => hc.span (f j i) ((hmem j).2 i)
  have hj : ∀ j, sum_eq_lem_32 L (a j) (f j) = sum_eq_lem_32 L (a j * (Matrix.of (B j)).det) T := fun j =>
    (hB L K g T).1 (a j) (f j) (Matrix.of (B j)) fun i => by simpa using hB' j i
  have hsum : sum_eq_lem_32 L e T = sum_eq_lem_32 L (∑ j, a j * (Matrix.of (B j)).det) T := by
    rw [hω]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    unfold sum_eq_lem_32
    rw [Finset.sum_smul]
  rw [abelian_heights_eq_lem_140 hB hc.indep hsum]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hmem j).1
    (det_card_mem_of_submodule_matrix_lem O _ fun i k => by simpa using h_mem_hyp_1060 j i k)

end AbelianHeightsNs254

open AbelianHeightsNs254 AbelianHeightsNs164.ArtinGaloisNs2570 in
public theorem abelian_heights_eq_lem_1126 : IsCoreArithmeticEqPred2092 := by
  intro hB hM hC hD L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g m s w n d h_step_hyp_14074 hlt hn
  obtain ⟨v, t, hvt, h1⟩ := abelian_heights_exists_lem_46 hn hlt
  obtain ⟨T, h_step_hyp_42084, hch, h_step_hyp_2468, h_step_hyp_40246⟩ := ((hC F s v g).2 _ t hvt).1
  obtain ⟨L₂, K₂, _, _, _, _, _, b, a', ψ₂, w₂, O, T₂, _, hcomp, hab, h_closed_hyp_18, hψ₂, h_step_hyp_31372, h_step_hyp_260, hT, -, hO⟩ :=
    hD L K F a ψ polynomial_rings_eq_lem_148 g s v T h_step_hyp_42084 hch
  letI : Algebra L L₂ := b.toAlgebra
  have hw₂ : IsAbovePlace w w₂ := abelian_heights_prop_of_prime_spectrum_lem_20 hab h_step_hyp_14074 h_step_hyp_31372
  obtain ⟨e, he⟩ := abelian_heights_exists_of_prime_spectrum_lem_2 hB h_step_hyp_260 (algebraMap K K₂ (m.coeff : K))
    fun j => algebraMap K K₂ (m.coord j : K)
  have heF : ψ₂ e = h_step_hyp_42084 := by
    have h := abelian_heights_eq_lem_336 hM a' ψ₂ h_closed_hyp_18.1 he
    have hx : ψ₂ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => ψ (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hψ₂ _
    rw [hx, hT, show ψ₂ (algebraMap K K₂ (m.coeff : K)) = ψ m.coeff from RingHom.congr_fun hψ₂ _, h_step_hyp_2468] at h
    exact (abelian_heights_eq_lem_140 hB hch.frame.basis.1 h).symm
  have hb : ∀ z : L₂, ψ₂ (algebraMap L₂ K₂ z) = algebraMap ArtinGaloisStruct462 F (a' z) := fun z =>
    RingHom.congr_fun h_closed_hyp_18.1 z
  have matrix_det_le_of_cont_lem : a' (b d) = a d := RingHom.congr_fun hab d
  have hvy : 1 < v (ψ₂ (algebraMap L₂ K₂ (b d) * e ^ n)) := by
    simp only [map_mul, map_pow, hb, hch.place.const, heF, h_step_hyp_40246, matrix_det_le_of_cont_lem]
    exact h1
  have hy0 : algebraMap L₂ K₂ (b d) * e ^ n ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hvy
    exact absurd hvy (not_lt.2 zero_le_one)
  have h_mem_hyp_2612 : (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ O := by
    rw [hO, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hvy.le
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := artin_galois_eq_lem_4266 L L₂ w w₂ hw₂
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L'' K'' _ _ _ _ _ b' h_step_hyp_59068 j hj w'' c hc h_step_hyp_28640
  have h_step_hyp_15650 : j = b'.comp a₁ := RingHom.ext fun z =>
    (algebraMap L'' K'').injective (RingHom.congr_fun (hj.trans h_step_hyp_59068.1) z)
  subst h_step_hyp_15650
  obtain ⟨β, hβ, h_mem_hyp_2432⟩ := hL₁ L'' b' w'' h_step_hyp_28640
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  obtain ⟨κ, hκ, h_step_hyp_52656⟩ := CoreArithmeticNs2758.schemes_curves_le_lem_68 β (algebraMap L'' K'') (algebraMap K K'') hcomp
    (by rw [hβ]; exact h_step_hyp_59068)
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₂ L'')
  letI : Algebra L₂ L'' := β.toAlgebra
  letI : Algebra K₂ K'' := κ.toAlgebra
  obtain ⟨h_step_hyp_15784, h_step_hyp_21650, h_step_hyp_37314⟩ := core_arithmetic_eq_lem_19230 L₂ K₂ g w₂ O T₂ h_step_hyp_260 L'' K'' w'' h_step_hyp_52656 h_mem_hyp_2432
  have h_step_hyp_12510 : m.primeSpectrumCoeffDef L'' K'' = sum_eq_lem_32 L'' (κ e) (algebraMap K₂ K'' ∘ T₂) := by
    have h := abelian_heights_eq_lem_336 hM β κ h_step_hyp_52656.1 he
    have hx : κ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => algebraMap K K'' (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hκ _
    rw [hx, show κ (algebraMap K K₂ (m.coeff : K)) = algebraMap K K'' (m.coeff : K) from
      RingHom.congr_fun hκ _] at h
    exact h
  have hreg : RegularOn L'' (h_step_hyp_15784 : Set K'')
      (sum_eq_lem_32 L'' (algebraMap L'' K'' c * κ e) (algebraMap K₂ K'' ∘ T₂)) := by
    have h := hc h_step_hyp_15784 h_step_hyp_21650.smooth fun r => (h_step_hyp_21650.above _).2 (w''.valuation_le_one (K := L'') r)
    rw [h_step_hyp_12510] at h
    unfold sum_eq_lem_32 at h ⊢
    rwa [smul_smul] at h
  have hce : algebraMap L'' K'' c * κ e ∈ h_step_hyp_15784 := abelian_heights_mem_of_prime_spectrum_lem_4 hB h_step_hyp_21650 hreg
  have h_step_hyp_27804 : κ (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ h_step_hyp_15784 := h_step_hyp_37314 _ h_mem_hyp_2612
  have h_step_hyp_34100 : κ (algebraMap L₂ K₂ (b d)) = algebraMap L'' K'' ((b'.comp a₁) d) := by
    rw [← RingHom.congr_fun hβ d]
    exact RingHom.congr_fun h_step_hyp_52656.1 (b d)
  have h_step_hyp_9268 : κ (algebraMap L₂ K₂ (b d) * e ^ n) ≠ 0 := (map_ne_zero κ).2 hy0
  rw [map_mul, map_pow, h_step_hyp_34100] at h_step_hyp_9268
  have core_arithmetic_exists_lem_828 : (b'.comp a₁) d ≠ 0 := fun h0 => h_step_hyp_9268 (by rw [h0, map_zero, zero_mul])
  have he0 : κ e ≠ 0 := fun h0 => h_step_hyp_9268 (by rw [h0, zero_pow hn.ne', mul_zero])
  have hmem : algebraMap L'' K'' (c ^ n / (b'.comp a₁) d) ∈ h_step_hyp_15784 := by
    have h := h_step_hyp_15784.mul_mem (h_step_hyp_15784.pow_mem hce n) h_step_hyp_27804
    rw [map_inv₀, map_mul, map_pow, h_step_hyp_34100] at h
    convert h using 1
    rw [map_div₀, map_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (pow_ne_zero n he0), mul_one]
  rw [h_step_hyp_21650.above, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 core_arithmetic_exists_lem_828))] at hmem
  exact hmem

end Arithmetic2.AbelianHeights.Dual
