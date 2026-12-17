module
public import Proofs.IntermediateField.IntermediateFieldValuationPoly3

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.Lift
open Module
open scoped NNReal

private theorem matrix_det_eq_lem_108 {F : Type} [Field F] {g : ℕ} (i : Fin g) (r : Fin g → F) :
    ((1 : Matrix (Fin g) (Fin g) F).updateRow i r).det = r i := by
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i r
  rw [Matrix.det_one, smul_eq_mul, mul_one] at h
  rw [← h]
  congr 2
  ext j
  simp [Matrix.one_apply, Finset.sum_apply]

private theorem aux_eq_lem_4813 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    aux_sym_198 L (-φ) x = -aux_sym_198 L φ x := by
  simp [aux_sym_198, neg_smul]

private theorem eq_of_kaehler_sum_lem_2 (hB : AuxNs1400) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (T T' : Fin g → F) (i : Fin g) (r : Fin g → F) (ψ : F) (hk : ∀ k, k ≠ i → T k = T' k)
    (hi : KaehlerDifferential.D L F (T i) = ∑ j, r j • KaehlerDifferential.D L F (T' j)) :
    aux_sym_198 L ψ T = aux_sym_198 L (ψ * r i) T' := by
  have h := (hB L F g T').1 ψ T ((1 : Matrix (Fin g) (Fin g) F).updateRow i r) ?_
  · rwa [matrix_det_eq_lem_108] at h
  intro k
  by_cases h : k = i
  · subst h
    simpa [Matrix.updateRow_self] using hi
  · rw [Matrix.updateRow_ne h, hk k h]
    simp [Matrix.one_apply, ite_smul]

public theorem aux_lem_32786 : valuationFinrankAlgHomDef := by
  intro hB hM hC hV h_step_24630 hP hW E F _ _ _ _ _ _ s g v T x φ ψ f u σ z ζ c hp hT aux_sym_4336 hζ hc hc1 hu hres hf hfu hz hσ
  classical
  have hp0 : s.p ≠ 0 := s.prime.ne_zero
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (by rw [hp]; exact s.prime.pos)
  obtain ⟨w, hw⟩ := hV E F v
  have hcomap : w.comap (algebraMap E F) = v := by
    ext y
    rw [Valuation.comap_apply, hw]
  obtain ⟨i, hi⟩ := hP E s v g T u hT hu hres
  set T' := Function.update T i u with h_step_24242
  have hwc : ∀ a : aux_sym_7787, w (algebraMap aux_sym_7787 F a) = s.v a := by
    intro a
    rw [IsScalarTower.algebraMap_apply aux_sym_7787 E F, hw]
    exact hT.place.const a
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hwz : w z = 1 := by
    have h1 : w z ^ s.p = 1 := by rw [← map_pow, hz, hw, hf]
    exact (pow_eq_one_iff_of_nonneg zero_le hp0).1 h1
  set aux_sym_2554 := algebraMap aux_sym_7787 F c
  have h_step_2415 : z ^ s.p = 1 + aux_sym_2554 ^ s.p * algebraMap E F (T' i) := by
    rw [h_step_24242, Function.update_self, hz, hfu]
    simp [aux_sym_2554, IsScalarTower.algebraMap_apply aux_sym_7787 E F]
  obtain ⟨aux_sym_7039, hfr, h_step_20271⟩ := hW E F s w g T' i z ζ c σ hp (by rw [hcomap]; exact hT.place)
    (by rw [hcomap]; exact hi) (fun t => by rw [hw]; simpa [T'] using hres t) hζ hc hc1 hwz h_step_2415 hσ
  obtain ⟨a, ha, h_step_47264⟩ := hi.span (T i) (hT.frame.mem i)
  have hE : aux_sym_198 aux_sym_7787 ψ T = aux_sym_198 aux_sym_7787 (ψ * a i) T' :=
    eq_of_kaehler_sum_lem_2 hB T T' i a ψ (fun k hk => (Function.update_of_ne hk u T).symm) h_step_47264
  have hnorm : valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 ψ T) (v ψ) := ⟨hT.place, T, ψ, hT.frame, rfl, rfl⟩
  have hle : v ψ ≤ v (ψ * a i) := ((h_step_24630 E s v g).2 _ _ hnorm).2 T' (ψ * a i) hi.mem hE
  have hva : v (ψ * a i) = v ψ :=
    le_antisymm (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (ha i)) hle
  have hF : aux_sym_198 aux_sym_7787 (algebraMap E F φ) (algebraMap E F ∘ x) =
      aux_sym_198 aux_sym_7787 (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') := by
    have h0 : ∑ j : Fin 2, aux_sym_198 aux_sym_7787 (![φ, -(ψ * a i)] j) (![x, T'] j) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [aux_eq_lem_4813, aux_sym_4336, hE, add_neg_cancel]
    have h1 := (hM aux_sym_7787 E aux_sym_7787 F (RingHom.id aux_sym_7787) (algebraMap E F) g 2 _ _
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])).1 h0
    rw [Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
    rw [aux_eq_lem_4813] at h1
    exact add_neg_eq_zero.1 h1
  set y := (z - 1) / aux_sym_2554 with h_step_11123
  have h_step_48950 : aux_sym_2554 ≠ 0 := by simp [aux_sym_2554, hc0]
  have hzy : aux_sym_2554 * y = z - 1 := by
    rw [h_step_11123]
    field_simp
  set D := KaehlerDifferential.D aux_sym_7787 F
  have h_step_31317 : D aux_sym_2554 = 0 := Derivation.map_algebraMap _ _
  have hDz : D z = aux_sym_2554 • D y := by
    have : z = 1 + aux_sym_2554 * y := by rw [hzy]; ring
    conv_lhs => rw [this]
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, h_step_31317, smul_zero, add_zero]
  have hu' : aux_sym_2554 ^ s.p * algebraMap E F u = z ^ s.p - 1 := by
    rw [hz, hfu]
    simp [aux_sym_2554, IsScalarTower.algebraMap_apply aux_sym_7787 E F]
  set m : F := (aux_sym_2554 ^ s.p)⁻¹ * ((s.p : F) * z ^ (s.p - 1) * aux_sym_2554) with h_step_20199
  have h_step_32482 : D (algebraMap E F u) = m • D y := by
    have h1 := congrArg D hu'
    rw [Derivation.leibniz, Derivation.leibniz_pow, h_step_31317] at h1
    simp only [smul_zero, add_zero] at h1
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, hDz, ← Nat.cast_smul_eq_nsmul F,
      smul_smul, smul_smul] at h1
    rw [h_step_20199, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h_step_48950), one_smul]
  set T'' := Function.update (algebraMap E F ∘ T') i y with h_step_30360
  have aux_sym_4641 : aux_sym_198 aux_sym_7787 (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') =
      aux_sym_198 aux_sym_7787 (algebraMap E F (ψ * a i) * (Pi.single i m : Fin g → F) i) T'' := by
    refine eq_of_kaehler_sum_lem_2 hB (algebraMap E F ∘ T') T'' i (Pi.single i m : Fin g → F) _
      (fun k hk => (Function.update_of_ne hk _ _).symm) ?_
    simp only [Function.comp_apply, T', T'', Function.update_self, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h_step_32482
  have hwp : w (s.p : F) = s.v (s.p : aux_sym_7787) := by rw [← map_natCast (algebraMap aux_sym_7787 F), hwc]
  have h_step_31256 : w m = (s.v (ζ - 1) / s.v c) ^ (s.p - 1) := by
    have h_step_8070 : s.v c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    rw [h_step_20199, map_mul, map_inv₀, map_pow, map_mul, map_mul, map_pow, hwz, one_pow, mul_one, hwp, hwc,
      ← ((hC s).2.2.2 s.p ζ s.prime hζ).1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp0
    rw [hk, Nat.succ_sub_one, div_pow, pow_succ]
    field_simp
  refine ⟨w, ⟨aux_sym_7039, T'', _, hfr, hF.trans aux_sym_4641, ?_⟩, h_step_20271⟩
  rw [Pi.single_eq_same, map_mul, hw, hva, h_step_31256]

end aux_sym_5167.aux_sym_6953.Dual.Lift
