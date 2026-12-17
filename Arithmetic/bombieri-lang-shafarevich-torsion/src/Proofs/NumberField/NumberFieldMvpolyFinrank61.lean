import Proofs.Galois.GaloisIntermediateFieldNumberField18
import Proofs.General.AuxLeLemmas4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe2
set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_7646.E aux_sym_7646.B aux_sym_7646.C Set Module

namespace aux_sym_7646.L

theorem aux_lem_9132 : AuxStruct259 → numberFieldFinrankRingHomDef_29 := by
  intro o
  obtain ⟨q, aux_sym_8218, hq⟩ := o.fld_206
  have ad := fun {f g} a b => ((o.fld_1204 f g).2 a b).1
  refine ⟨fun s => (s + 2) * (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) + q (s + 1) * s + (q (s + 1) + (s + 1 + 1)),
    ad (C.aux_sym_2402.aux_decl_406 o.fld_1204 aux_sym_8218) (ad (aux_sym_8218.comp Computable.succ) (Computable.succ.comp Computable.succ)), ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨aux_sym_425, R₀, _, _, x₀, h_step_24766, -, aux_sym_3431, -⟩ ⟨e, -, χ, a, f, aux_sym_551, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := C.aux_sym_2402.aux_decl_209 (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, h_step_31668, aux_sym_9041⟩ := C.aux_sym_2402.aux_decl_124 o.fld_641 hχ
  have aux_sym_1319 := NumberField.of_module_finite K L
  obtain ⟨⟨R, _, _, j, li⟩, up⟩ := (o.fld_2073 N d K R₀ J G x₀ aux_sym_425.1 h_step_24766).2.2.2 L (algebraMap K L)
  obtain ⟨aux_sym_6690, -⟩ := up R j aux_sym_3431 li
  obtain ⟨g₁, -, -, g₂⟩ := (o.gen N K J G).2.2.2 L (algebraMap K L)
  have h_step_36667 := g₂ n d 0 0 aux_sym_425
  have mm : ∀ (M : ℕ) (P : aux_sym_123 M K), map (algebraMap K ℂ) P = map (algebraMap L ℂ) (map (algebraMap K L) P) := fun M P => by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have aux_sym_1749 : aux_sym_10091 (algebraMap K ℂ) G = aux_sym_10091 (algebraMap L ℂ) (aux_sym_10091 (algebraMap K L) G) := funext fun i => mm N (G i)
  have ev : ∀ (M : ℕ) (P : aux_sym_123 M L) (u : Fin M → ℂ), eval u (map (algebraMap L ℂ) P) = aeval u P := fun M P u => eval_map _ u P
  rw [aux_sym_1749] at h h'
  rw [mm] at h
  simp only [ev] at h h'
  have on : aux_sym_7508 (gen (aux_sym_10091 (algebraMap K L) G)) (algebraMap L R) (j ∘ x₀) := (o.fld_2073 N d L R J _ _ h_step_36667.1 aux_sym_6690).1.1
  obtain ⟨t, t₁, t₂⟩ := C.aux_sym_2402.aux_sym_5256 (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) aux_sym_6690.1.1 aux_sym_6690.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((C.aux_sym_2402.aux_sym_7754 o.toAuxStruct3 h_step_36667.2.1 H).2 u)) (fun H m u z => (C.aux_sym_2402.aux_sym_7754 o.toAuxStruct3 h_step_36667.2.1 H).1 ((aux_sym_6690.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  beta_reduce
  generalize (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) = E at pos dg ⊢
  have aux_sym_801 : E ≤ (s + 2) * E := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨L, R, inferInstance, aux_sym_1319, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, aux_sym_6690.2⟩, t₁,
    fun z => aux_sym_551 (by rw [z, map_zero]), t₂, h_step_31668.trans ((AuxNs49.aux_sym_13 r2 k).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun α => (C.aux_sym_2402.aux_sym_373 (A := 0) (s := s + finrank ℚ K) (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (aux_sym_9041 α))).trans
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans b))⟩
  · exact (finrank_mul_finrank ℚ K L).ge.trans ((AuxNs49.aux_sym_255 (AuxNs49.aux_sym_74 _) (dg.trans (AuxNs49.aux_sym_13 r2 E))).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact aux_sym_6690.1.2 H m u
  · rw [zero_add]
    exact_mod_cast (AuxNs49.aux_sym_255 (AuxNs49.aux_sym_13 r2 _) (AuxNs49.ad r2 (AuxNs49.aux_sym_13 r2 s) (AuxNs49.aux_sym_74 _))).trans (Nat.pow_le_pow_right (by omega) (by omega))

end aux_sym_7646.L
