module
public import Proofs.ArtinGalois.LiftArtinGaloisNs2676

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.Lift
open Module
open scoped NNReal

private theorem matrix_det_eq_lem_334 {F : Type} [Field F] {g : ℕ} (i : Fin g) (r : Fin g → F) :
    ((1 : Matrix (Fin g) (Fin g) F).updateRow i r).det = r i := by
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i r
  rw [Matrix.det_one, smul_eq_mul, mul_one] at h
  rw [← h]
  congr 2
  ext j
  simp [Matrix.one_apply, Finset.sum_apply]

private theorem artin_galois_eq_lem_2908 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    sum_eq_lem_32 L (-φ) x = -sum_eq_lem_32 L φ x := by
  simp [sum_eq_lem_32, neg_smul]

private theorem schemes_curves_eq_of_sum_lem (hB : MatrixLinearRelationsNs) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (T T' : Fin g → F) (i : Fin g) (r : Fin g → F) (ψ : F) (hk : ∀ k, k ≠ i → T k = T' k)
    (hi : KaehlerDifferential.D L F (T i) = ∑ j, r j • KaehlerDifferential.D L F (T' j)) :
    sum_eq_lem_32 L ψ T = sum_eq_lem_32 L (ψ * r i) T' := by
  have h := (hB L F g T').1 ψ T ((1 : Matrix (Fin g) (Fin g) F).updateRow i r) ?_
  · rwa [matrix_det_eq_lem_334] at h
  intro k
  by_cases h : k = i
  · subst h
    simpa [Matrix.updateRow_self] using hi
  · rw [Matrix.updateRow_ne h, hk k h]
    simp [Matrix.one_apply, ite_smul]

public theorem schemes_curves_ne_zero_lem_192 : IsFinrankLePred2 := by
  intro hB hM hC hV h_card_hyp_78 hP hW E F _ _ _ _ _ _ s g v T x φ ψ f u σ z ζ c hp hT sumDef_264 hζ hc hc1 hu hres hf hfu hz hσ
  classical
  have hp0 : s.p ≠ 0 := s.prime.ne_zero
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (by rw [hp]; exact s.prime.pos)
  obtain ⟨w, hw⟩ := hV E F v
  have hcomap : w.comap (algebraMap E F) = v := by
    ext y
    rw [Valuation.comap_apply, hw]
  obtain ⟨i, hi⟩ := hP E s v g T u hT hu hres
  set T' := Function.update T i u with h_step_hyp_27412
  have hwc : ∀ a : ArtinGaloisStruct462, w (algebraMap ArtinGaloisStruct462 F a) = s.v a := by
    intro a
    rw [IsScalarTower.algebraMap_apply ArtinGaloisStruct462 E F, hw]
    exact hT.place.const a
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hwz : w z = 1 := by
    have h1 : w z ^ s.p = 1 := by rw [← map_pow, hz, hw, hf]
    exact (pow_eq_one_iff_of_nonneg zero_le hp0).1 h1
  set MatrixLinearNs730 := algebraMap ArtinGaloisStruct462 F c
  have h_norm_lt_hyp_2 : z ^ s.p = 1 + MatrixLinearNs730 ^ s.p * algebraMap E F (T' i) := by
    rw [h_step_hyp_27412, Function.update_self, hz, hfu]
    simp [MatrixLinearNs730, IsScalarTower.algebraMap_apply ArtinGaloisStruct462 E F]
  obtain ⟨matrix_linear_eq_lem_8968, hfr, h_step_hyp_22900⟩ := hW E F s w g T' i z ζ c σ hp (by rw [hcomap]; exact hT.place)
    (by rw [hcomap]; exact hi) (fun t => by rw [hw]; simpa [T'] using hres t) hζ hc hc1 hwz h_norm_lt_hyp_2 hσ
  obtain ⟨a, ha, h_eq_hyp_8248⟩ := hi.span (T i) (hT.frame.mem i)
  have hE : sum_eq_lem_32 ArtinGaloisStruct462 ψ T = sum_eq_lem_32 ArtinGaloisStruct462 (ψ * a i) T' :=
    schemes_curves_eq_of_sum_lem hB T T' i a ψ (fun k hk => (Function.update_of_ne hk u T).symm) h_eq_hyp_8248
  have hnorm : IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 ψ T) (v ψ) := ⟨hT.place, T, ψ, hT.frame, rfl, rfl⟩
  have hle : v ψ ≤ v (ψ * a i) := ((h_card_hyp_78 E s v g).2 _ _ hnorm).2 T' (ψ * a i) hi.mem hE
  have hva : v (ψ * a i) = v ψ :=
    le_antisymm (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (ha i)) hle
  have hF : sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F φ) (algebraMap E F ∘ x) =
      sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') := by
    have h0 : ∑ j : Fin 2, sum_eq_lem_32 ArtinGaloisStruct462 (![φ, -(ψ * a i)] j) (![x, T'] j) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [artin_galois_eq_lem_2908, sumDef_264, hE, add_neg_cancel]
    have h1 := (hM ArtinGaloisStruct462 E ArtinGaloisStruct462 F (RingHom.id ArtinGaloisStruct462) (algebraMap E F) g 2 _ _
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])).1 h0
    rw [Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
    rw [artin_galois_eq_lem_2908] at h1
    exact add_neg_eq_zero.1 h1
  set y := (z - 1) / MatrixLinearNs730 with h_step_hyp_12596
  have h_ne_zero_hyp_1842 : MatrixLinearNs730 ≠ 0 := by simp [MatrixLinearNs730, hc0]
  have hzy : MatrixLinearNs730 * y = z - 1 := by
    rw [h_step_hyp_12596]
    field_simp
  set D := KaehlerDifferential.D ArtinGaloisStruct462 F
  have h_step_hyp_35522 : D MatrixLinearNs730 = 0 := Derivation.map_algebraMap _ _
  have hDz : D z = MatrixLinearNs730 • D y := by
    have : z = 1 + MatrixLinearNs730 * y := by rw [hzy]; ring
    conv_lhs => rw [this]
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, h_step_hyp_35522, smul_zero, add_zero]
  have hu' : MatrixLinearNs730 ^ s.p * algebraMap E F u = z ^ s.p - 1 := by
    rw [hz, hfu]
    simp [MatrixLinearNs730, IsScalarTower.algebraMap_apply ArtinGaloisStruct462 E F]
  set m : F := (MatrixLinearNs730 ^ s.p)⁻¹ * ((s.p : F) * z ^ (s.p - 1) * MatrixLinearNs730) with h_step_hyp_22828
  have h_step_hyp_36800 : D (algebraMap E F u) = m • D y := by
    have h1 := congrArg D hu'
    rw [Derivation.leibniz, Derivation.leibniz_pow, h_step_hyp_35522] at h1
    simp only [smul_zero, add_zero] at h1
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, hDz, ← Nat.cast_smul_eq_nsmul F,
      smul_smul, smul_smul] at h1
    rw [h_step_hyp_22828, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h_ne_zero_hyp_1842), one_smul]
  set T'' := Function.update (algebraMap E F ∘ T') i y with h_step_hyp_34444
  have val_fld_2760 : sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') =
      sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F (ψ * a i) * (Pi.single i m : Fin g → F) i) T'' := by
    refine schemes_curves_eq_of_sum_lem hB (algebraMap E F ∘ T') T'' i (Pi.single i m : Fin g → F) _
      (fun k hk => (Function.update_of_ne hk _ _).symm) ?_
    simp only [Function.comp_apply, T', T'', Function.update_self, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h_step_hyp_36800
  have hwp : w (s.p : F) = s.v (s.p : ArtinGaloisStruct462) := by rw [← map_natCast (algebraMap ArtinGaloisStruct462 F), hwc]
  have h_lt_hyp_1256 : w m = (s.v (ζ - 1) / s.v c) ^ (s.p - 1) := by
    have h_exp_le_hyp_16 : s.v c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    rw [h_step_hyp_22828, map_mul, map_inv₀, map_pow, map_mul, map_mul, map_pow, hwz, one_pow, mul_one, hwp, hwc,
      ← ((hC s).2.2.2 s.p ζ s.prime hζ).1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp0
    rw [hk, Nat.succ_sub_one, div_pow, pow_succ]
    field_simp
  refine ⟨w, ⟨matrix_linear_eq_lem_8968, T'', _, hfr, hF.trans val_fld_2760, ?_⟩, h_step_hyp_22900⟩
  rw [Pi.single_eq_same, map_mul, hw, hva, h_lt_hyp_1256]

end Arithmetic2.AbelianHeights.Dual.Lift
