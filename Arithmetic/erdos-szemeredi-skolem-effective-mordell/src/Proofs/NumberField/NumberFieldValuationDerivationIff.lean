module
public import Proofs.General.AuxLemmas259
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank9
public import Proofs.General.AuxLemmas605

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open NumberField IsDedekindDomain Module AuxNs4886
open scoped NNReal ENNReal

namespace AuxNs3041

theorem iff_of_valuation_lem_16 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem iff_of_number_field_ring_hom_lem_3 {s : aux_sym_3292} {L : Type} [Field L] [NumberField L] {a : L →+* aux_sym_7787}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.AuxNs4698 a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [iff_of_valuation_lem_16 _ ((map_ne_zero a).2 hc), iff_of_valuation_lem_16 _ hc, ← map_inv₀, hw]

theorem of_number_field_ring_hom_lem_10 {s : aux_sym_3292} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* aux_sym_7787} {a' : L' →+* aux_sym_7787} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.AuxNs4698 a w) (hw' : s.AuxNs4698 a' w') :
    IsAbovePlaceInternal w w' := fun c => by
  rw [← iff_of_number_field_ring_hom_lem_3 hw', ← iff_of_number_field_ring_hom_lem_3 hw, ← RingHom.comp_apply, hb]

theorem valuation_nnreal_lt_of_ennreal_lem {F : Type} [Field F] [Algebra aux_sym_7787 F] {g n : ℕ} {s : aux_sym_3292} {φ : F} {x : Fin g → F}
    {r : ℝ≥0} (hn : 0 < n) (h : 1 < (r : ℝ≥0∞) * valuationEnnrealNnrealDef s φ x ^ n) :
    ∃ (v : Valuation F ℝ≥0) (t : ℝ≥0), valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t ∧ 1 < r * t ^ n := by
  unfold valuationEnnrealNnrealDef at h
  simp only [ENNReal.iSup_pow_of_ne_zero hn.ne', ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨v, t, hvt, h⟩ := h
  exact ⟨v, t, hvt, by exact_mod_cast h⟩

theorem kaehler_sum_eq_of_number_field_lem {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : AuxStruct170 w O T) (f : K) :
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

theorem aux_lem_25460 (hB : AuxNs1400) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : AuxStruct170 w O T) (φ : K)
    (x : Fin g → K) : ∃ e, aux_sym_198 L φ x = aux_sym_198 L e T := by
  choose A hA using fun i => kaehler_sum_eq_of_number_field_lem hc (x i)
  exact ⟨φ * (Matrix.of A).det, (hB L K g T).1 φ x (Matrix.of A) fun i => by simpa using hA i⟩

theorem aux_eq_lem_901 (hB : AuxNs1400) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    {T : Fin g → F} (hT : AlgebraicIndependent L T) {e e' : F} (h : aux_sym_198 L e T = aux_sym_198 L e' T) : e = e' := by
  have h0 := ((hB L F g T).2.1).1 hT
  have h1 : (e - e') • aux_sym_198 L 1 T = 0 := by
    unfold aux_sym_198 at h ⊢
    rw [one_smul, sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0)

theorem aux_lem_3786 (hM : AuxNs2730) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L'] [Field F']
    [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F')
    (hψ : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {g : ℕ} {φ e : F} {x T : Fin g → F}
    (h : aux_sym_198 L φ x = aux_sym_198 L e T) : aux_sym_198 L' (ψ φ) (ψ ∘ x) = aux_sym_198 L' (ψ e) (ψ ∘ T) := by
  have h1 := (hM L F L' F' a ψ g 2 ![φ, -e] ![x, T] hψ).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [h]
    unfold aux_sym_198
    rw [neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  unfold aux_sym_198 at h1 ⊢
  rw [neg_smul, add_neg_eq_zero] at h1
  exact h1

theorem det_lem_55 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (O : Subalgebra (𝓞 L) K)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  let M' : Matrix (Fin g) (Fin g) O := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (algebraMap O K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2

theorem mem_of_subalgebra_lem_28 (hB : AuxNs1400) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {g : ℕ} {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : AuxStruct170 w O T) {e : K}
    (h : RegularOnInternal L (O : Set K) (aux_sym_198 L e T)) : e ∈ O := by
  obtain ⟨N, a, f, hmem, hω⟩ := h
  choose B h_step_13224 hB' using fun j i => hc.span (f j i) ((hmem j).2 i)
  have hj : ∀ j, aux_sym_198 L (a j) (f j) = aux_sym_198 L (a j * (Matrix.of (B j)).det) T := fun j =>
    (hB L K g T).1 (a j) (f j) (Matrix.of (B j)) fun i => by simpa using hB' j i
  have hsum : aux_sym_198 L e T = aux_sym_198 L (∑ j, a j * (Matrix.of (B j)).det) T := by
    rw [hω]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    unfold aux_sym_198
    rw [Finset.sum_smul]
  rw [aux_eq_lem_901 hB hc.indep hsum]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hmem j).1
    (det_lem_55 O _ fun i k => by simpa using h_step_13224 j i k)

end AuxNs3041

open AuxNs3041 AuxNs1945.AuxNs5624 in
public theorem aux_lem_11484 : auxDef_9923 := by
  intro hB hM hC hD L K F _ _ _ _ _ _ a ψ aux_sym_446 g m s w n d h_step_12413 hlt hn
  obtain ⟨v, t, hvt, h1⟩ := valuation_nnreal_lt_of_ennreal_lem hn hlt
  obtain ⟨T, h_step_37119, hch, h_step_2117, h_step_35531⟩ := ((hC F s v g).2 _ t hvt).1
  obtain ⟨L₂, K₂, _, _, _, _, _, b, a', ψ₂, w₂, O, T₂, _, hcomp, hab, h_step_5447, hψ₂, h_step_27674, h_step_206, hT, -, hO⟩ :=
    hD L K F a ψ aux_sym_446 g s v T h_step_37119 hch
  letI : Algebra L L₂ := b.toAlgebra
  have hw₂ : IsAbovePlaceInternal w w₂ := of_number_field_ring_hom_lem_10 hab h_step_12413 h_step_27674
  obtain ⟨e, he⟩ := aux_lem_25460 hB h_step_206 (algebraMap K K₂ (m.coeff : K))
    fun j => algebraMap K K₂ (m.coord j : K)
  have heF : ψ₂ e = h_step_37119 := by
    have h := aux_lem_3786 hM a' ψ₂ h_step_5447.1 he
    have hx : ψ₂ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => ψ (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hψ₂ _
    rw [hx, hT, show ψ₂ (algebraMap K K₂ (m.coeff : K)) = ψ m.coeff from RingHom.congr_fun hψ₂ _, h_step_2117] at h
    exact (aux_eq_lem_901 hB hch.frame.basis.1 h).symm
  have hb : ∀ z : L₂, ψ₂ (algebraMap L₂ K₂ z) = algebraMap aux_sym_7787 F (a' z) := fun z =>
    RingHom.congr_fun h_step_5447.1 z
  have aux_sym_5150 : a' (b d) = a d := RingHom.congr_fun hab d
  have hvy : 1 < v (ψ₂ (algebraMap L₂ K₂ (b d) * e ^ n)) := by
    simp only [map_mul, map_pow, hb, hch.place.const, heF, h_step_35531, aux_sym_5150]
    exact h1
  have hy0 : algebraMap L₂ K₂ (b d) * e ^ n ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hvy
    exact absurd hvy (not_lt.2 zero_le_one)
  have h_step_33697 : (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ O := by
    rw [hO, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hvy.le
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := aux_lem_13855 L L₂ w w₂ hw₂
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L'' K'' _ _ _ _ _ b' h_step_52278 j hj w'' c hc h_step_25307
  have h_step_13812 : j = b'.comp a₁ := RingHom.ext fun z =>
    (algebraMap L'' K'').injective (RingHom.congr_fun (hj.trans h_step_52278.1) z)
  subst h_step_13812
  obtain ⟨β, hβ, h_step_31464⟩ := hL₁ L'' b' w'' h_step_25307
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  obtain ⟨κ, hκ, h_step_46623⟩ := AuxNs4712.aux_lem_4996 β (algebraMap L'' K'') (algebraMap K K'') hcomp
    (by rw [hβ]; exact h_step_52278)
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₂ L'')
  letI : Algebra L₂ L'' := β.toAlgebra
  letI : Algebra K₂ K'' := κ.toAlgebra
  obtain ⟨h_step_13931, h_step_19151, h_step_32937⟩ := aux_lem_24929 L₂ K₂ g w₂ O T₂ h_step_206 L'' K'' w'' h_step_46623 h_step_31464
  have h_step_11046 : m.kaehlerAlgHomCoeffDef L'' K'' = aux_sym_198 L'' (κ e) (algebraMap K₂ K'' ∘ T₂) := by
    have h := aux_lem_3786 hM β κ h_step_46623.1 he
    have hx : κ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => algebraMap K K'' (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hκ _
    rw [hx, show κ (algebraMap K K₂ (m.coeff : K)) = algebraMap K K'' (m.coeff : K) from
      RingHom.congr_fun hκ _] at h
    exact h
  have hreg : RegularOnInternal L'' (h_step_13931 : Set K'')
      (aux_sym_198 L'' (algebraMap L'' K'' c * κ e) (algebraMap K₂ K'' ∘ T₂)) := by
    have h := hc h_step_13931 h_step_19151.smooth fun r => (h_step_19151.above _).2 (w''.valuation_le_one (K := L'') r)
    rw [h_step_11046] at h
    unfold aux_sym_198 at h ⊢
    rwa [smul_smul] at h
  have hce : algebraMap L'' K'' c * κ e ∈ h_step_13931 := mem_of_subalgebra_lem_28 hB h_step_19151 hreg
  have h_step_24578 : κ (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ h_step_13931 := h_step_32937 _ h_step_33697
  have h_step_30057 : κ (algebraMap L₂ K₂ (b d)) = algebraMap L'' K'' ((b'.comp a₁) d) := by
    rw [← RingHom.congr_fun hβ d]
    exact RingHom.congr_fun h_step_46623.1 (b d)
  have h_step_8148 : κ (algebraMap L₂ K₂ (b d) * e ^ n) ≠ 0 := (map_ne_zero κ).2 hy0
  rw [map_mul, map_pow, h_step_30057] at h_step_8148
  have aux_sym_6653 : (b'.comp a₁) d ≠ 0 := fun h0 => h_step_8148 (by rw [h0, map_zero, zero_mul])
  have he0 : κ e ≠ 0 := fun h0 => h_step_8148 (by rw [h0, zero_pow hn.ne', mul_zero])
  have hmem : algebraMap L'' K'' (c ^ n / (b'.comp a₁) d) ∈ h_step_13931 := by
    have h := h_step_13931.mul_mem (h_step_13931.pow_mem hce n) h_step_24578
    rw [map_inv₀, map_mul, map_pow, h_step_30057] at h
    convert h using 1
    rw [map_div₀, map_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (pow_ne_zero n he0), mul_one]
  rw [h_step_19151.above, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 aux_sym_6653))] at hmem
  exact hmem

end aux_sym_5167.aux_sym_6953.Dual
