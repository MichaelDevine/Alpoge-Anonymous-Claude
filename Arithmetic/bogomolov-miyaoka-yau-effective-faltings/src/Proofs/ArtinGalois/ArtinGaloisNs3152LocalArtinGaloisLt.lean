import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

theorem artin_galois_lt_lem_554 (hb : CoreArithmeticCountNs L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {c : Ω} (hc : b c ≤ 1) : b (γ c - c) < 1 := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  have h1 : γ c - c = γ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hL]; ring
  rw [h1]
  exact b.map_sub_lt (by rwa [← hγ]) hl

theorem artin_galois_eq_of_poly_lem (hK : CoeffStruct8 L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a)) (p : Polynomial Ω) :
    mvpolyPolySuppDef_90 b (p.map γ) = mvpolyPolySuppDef_90 b p := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hK.core_arithmetic_le_of_exp_norm_lem (p.map γ)
    rw [hk, coeff_map, ← hγ]
    exact hK.coeff p k
  · obtain ⟨k, hk⟩ := hK.core_arithmetic_le_of_exp_norm_lem p
    rw [hk, hγ, ← coeff_map]
    exact hK.coeff _ k

theorem artin_galois_lt_of_poly_lem_4 (hb : CoreArithmeticCountNs L b) (hK : CoeffStruct8 L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {p : Polynomial Ω} (hp : mvpolyPolySuppDef_90 b p ≤ 1) :
    mvpolyPolySuppDef_90 b (p.map γ - p) < 1 := by
  obtain ⟨k, hk⟩ := hK.core_arithmetic_le_of_exp_norm_lem (p.map γ - p)
  rw [hk, coeff_sub, coeff_map]
  exact artin_galois_lt_lem_554 hb γ hγ hL ((hK.coeff p k).trans hp)

end Local

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem artin_galois_eq_of_poly_lem_6 (C : AbelianHeightsStateNs L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (p : Polynomial Ω) :
    C.ρ γ (aeval C.X.x p) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [aeval_monomial, C.mvpoly_poly_eq_lem_416, C.fix]

theorem artin_galois_eq_lem_6320 (C : AbelianHeightsStateNs L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (l : L) :
    γ (algebraMap L Ω l) = algebraMap L Ω l := by
  have hy : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have hz : algebraMap L Ω l ∈ C.N.1 := C.N.1.algebraMap_mem (⟨algebraMap L Ω l, hy⟩ : L⟮t⟯)
  exact γ.commutes (⟨algebraMap L Ω l, hz⟩ : C.N.1)

theorem abs_eq_lem_40
    (h_eq_hyp_3546 : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b) :
    ∀ (n : ℕ) (p : Fin n → ArtinGaloisDefsNs6 L t → Prop), (∀ j, WittSubspaceNs266 (p j)) → WittSubspaceNs266 fun b => ∀ j, p j b
  | 0, _, _ => ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩
  | n + 1, p, h => by
    obtain ⟨a, ha, H⟩ := h_eq_hyp_3546 _ _ (h 0) (abs_eq_lem_40 h_eq_hyp_3546 n (fun j => p j.succ) fun j => h j.succ)
    exact ⟨a, ha, fun b hb => Fin.forall_fin_succ.2 (H b hb)⟩


theorem artin_galois_lt_of_poly_lem_2 {b : Valuation Ω ℝ≥0} (hb : CoreArithmeticCountNs L b) (hK : CoeffStruct8 L b) (C : AbelianHeightsStateNs L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (hγ : ∀ a, b a = b (γ a)) {w : Valuation F ℝ≥0}
    (hw : ∀ p, w (aeval C.X.x p) = mvpolyPolySuppDef_90 b p) {c : F} {p q : Polynomial Ω} (hq : mvpolyPolySuppDef_90 b q = 1) (hp : mvpolyPolySuppDef_90 b p ≤ 1)
    (h_le_hyp_2628 : c * aeval C.X.x q = aeval C.X.x p) : w (C.ρ γ c - c) < 1 := by
  have hL : ∀ l : L, (γ : Ω →+* Ω) (algebraMap L Ω l) = algebraMap L Ω l := artin_galois_eq_lem_6320 C γ
  have hγ' : ∀ a, b a = b ((γ : Ω →+* Ω) a) := hγ
  have hρ : C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω)) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
    rw [← artin_galois_eq_of_poly_lem_6, ← artin_galois_eq_of_poly_lem_6, ← map_mul, h_le_hyp_2628]
  have hq' : w (aeval C.X.x (q.map (γ : Ω →+* Ω))) = 1 := by
    rw [hw, artin_galois_eq_of_poly_lem hK _ hγ', hq]
  have h_mem_hyp_3336 : w (C.ρ γ c) ≤ 1 := by
    have h1 := congrArg w hρ
    rw [map_mul, hq', mul_one, hw, artin_galois_eq_of_poly_lem hK _ hγ'] at h1
    rw [h1]
    exact hp
  have coreArithmeticDef_2274 : (C.ρ γ c - c) * aeval C.X.x q =
      aeval C.X.x (p.map (γ : Ω →+* Ω) - p) - C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω) - q) := by
    simp only [map_sub]
    linear_combination hρ - h_le_hyp_2628
  have hlt : w ((C.ρ γ c - c) * aeval C.X.x q) < 1 := by
    rw [coreArithmeticDef_2274]
    apply w.map_sub_lt
    · rw [hw]
      exact artin_galois_lt_of_poly_lem_4 hb hK _ hγ' hL hp
    · rw [map_mul, hw]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) h_mem_hyp_3336)
        (artin_galois_lt_of_poly_lem_4 hb hK _ hγ' hL hq.le)
  rwa [map_mul, hw, hq, mul_one] at hlt

theorem artin_galois_eq_lem_4226 : IsArtinGaloisEqPred1838 := by
  intro hC hA hPL h_eq_hyp_2758 h_eq_hyp_9156 h_step_hyp_22550 h_mem_hyp_4116 h_coeff_ne_zero_hyp_14 hAI hAF L Ω F _ _ _ _ _ _ t ht C
  have hML := hA.mean L Ω t ht
  have hnc : ∀ c : Ω, C.X.x ≠ algebraMap Ω F c := by
    intro c h
    have h1 := C.X.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have hfd : FiniteDimensional Ω⟮C.X.x⟯ F := (hC.artinGaloisDef_748 Ω F C.X.x hnc).1
  have : CharZero Ω := MatrixLinearNs232.val_fld_5046 (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero Ω⟮C.X.x⟯ := inferInstance
  have matrix_linear_mem_lem_1702 : Transcendental Ω C.X.x := core_arithmetic_eq_lem_23400 hnc
  let e := Module.finBasis Ω⟮C.X.x⟯ F
  let d := (Algebra.traceForm Ω⟮C.X.x⟯ F).dualBasis (traceForm_nondegenerate Ω⟮C.X.x⟯ F) e
  choose ArtinGaloisNs2240 h_eq_hyp_2344 using fun i => C.cont (d i)
  obtain ⟨a0, ha0, H⟩ := abs_eq_lem_40 hML.both _
    (fun i b => (∀ γ : Ω ≃ₐ[C.N.1] Ω, b.ConvexMeasureNs1152 γ b → ∀ a ∈ (ArtinGaloisNs2240 i).1, γ a = a) ∧
      (∀ w, ArtinGaloisNs1820 b.1 w C.X.x → w (d i) ≤ 1) ∧ (∀ w, ArtinGaloisNs1820 b.1 w C.X.x → w (e i) ≤ 1))
    fun i => hML.both _ _ (hAF L Ω t ht C.N (ArtinGaloisNs2240 i))
      (hML.both _ _ (hAI L Ω F t ht _ _ hnc) (hAI L Ω F t ht _ _ hnc))
  refine ⟨a0, ha0, fun b hb γ hγ f hf w hw => ?_⟩
  have H' := H b hb
  have h_step_hyp_40382 : CoreArithmeticCountNs L b.1 := h_mem_hyp_4116 L Ω t ht b
  have hK : CoeffStruct8 L b.1 := hPL L Ω b.1 h_step_hyp_40382
  obtain ⟨n, v, -, core_arithmetic_eq_lem_15176⟩ := h_eq_hyp_9156 L Ω F b.1 h_step_hyp_40382 C.X.x matrix_linear_mem_lem_1702 hfd
  obtain ⟨j, rfl⟩ := (core_arithmetic_eq_lem_15176 w).1 hw
  have h_step_hyp_7080 : ∀ j', ArtinGaloisNs1820 b.1 (v j') C.X.x := fun j' => (core_arithmetic_eq_lem_15176 (v j')).2 ⟨j', rfl⟩
  have hc : ∀ i, v j (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) ≤ 1 := fun i =>
    (h_step_hyp_22550 L Ω F b.1 h_step_hyp_40382 C.X.x (Fin (n + 1)) v core_arithmetic_eq_lem_15176 (f * e i)
      (fun j' => by rw [map_mul]; exact mul_le_one' (hf _ (h_step_hyp_7080 j')) ((H' i).2.2 _ (h_step_hyp_7080 j'))) j).1
  have matrix_linear_eq_lem_5150 : f = ∑ i, (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) * d i := by
    conv_lhs => rw [← d.sum_repr f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
    rfl
  have h_eq_hyp_2024 := h_eq_hyp_2758 L Ω F b.1 h_step_hyp_40382 (v j) C.X.x hw
  rw [matrix_linear_eq_lem_5150, map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, h_eq_hyp_2344 i γ ((H' i).1 γ hγ), ← sub_mul, map_mul]
  obtain ⟨p, q, hq, hpq⟩ := h_eq_hyp_2024.2.2 Unit fun _ => Algebra.trace Ω⟮C.X.x⟯ F (f * e i)
  have hp : mvpolyPolySuppDef_90 b.1 (p ()) ≤ 1 := (hpq ()).1 ▸ hc i
  exact (mul_le_of_le_one_right (by positivity) ((H' i).2.1 _ hw)).trans_lt
    (artin_galois_lt_of_poly_lem_2 h_step_hyp_40382 hK C γ hγ h_eq_hyp_2024.1 hq hp (hpq ()).2)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
