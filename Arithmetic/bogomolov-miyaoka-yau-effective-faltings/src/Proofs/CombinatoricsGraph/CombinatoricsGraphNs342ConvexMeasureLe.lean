import Proofs.CombinatoricsGraph.CombinatoricsGraphNs342CombinatoricsGraphMem
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem convex_measure_le_lem_668 (hK : CoreArithmeticStruct422) {L : Type} [Field L] {S : MatrixLinearNs2202 L} {β : S.CoreArithmeticNs3758} (hβ : β ∈ S.convexMeasureDef_14)
    (h : S.val (S.matrix_linear_eq_lem_3368 β).1 ≤ 2) {γ : S.CoreArithmeticNs3758} (hγ : γ ∈ S.convexMeasureDef_14) (e : γ.1 = (S.matrix_linear_eq_lem_3368 β).1) :
    γ = S.matrix_linear_eq_lem_3368 β ∨ γ = S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) := by
  rcases h.eq_or_lt with h | h
  · exact (((hK L S).2.2.2.1 β hβ h).2.2.2 γ hγ).mp e
  · exact .inl (Finset.card_le_one.mp (Nat.le_of_lt_succ h) _ (Finset.mem_filter.mpr ⟨hγ, e⟩) _
      (Finset.mem_filter.mpr ⟨S.artin_galois_ne_zero_lem_92.mpr hβ, rfl⟩))

theorem combinatorics_graph_eq_lem_1010 : IsArtinGaloisEqPred1430 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  have hM' := K.fill L Ω F t hB X b S M hM
  have A : ∀ a, (∀ x, M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 β).1 x → x.suppSumProdDef 0 a) → M.v β.1 a ≤ 1 → M.v (S.log_eventually_lem_8 β).1 a ≤ 1 →
      M.v (S.matrix_linear_eq_lem_3368 β).1 a ≤ 1 → ∀ γ : S.CoreArithmeticNs3758, γ.1 = (S.matrix_linear_eq_lem_3368 β).1 → a ∈ M.CoreArithmeticNs16 γ := by
    intro a h1 h3 h4 h5 γ e
    refine ⟨fun x hx => h1 x ⟨γ, e, hx⟩, e ▸ h5, ?_⟩
    by_cases hγ : γ ∈ S.convexMeasureDef_14
    · rcases convex_measure_le_lem_668 K.skel hβ h2 hγ e with rfl | rfl <;> rwa [S.prop_fld_1118]
    · rwa [S.core_arithmetic_iff_lem_156.mp hγ, e]
  intro a h1 h3 h4
  refine A a h1 h3 h4 (not_lt.mp fun h => ?_)
  obtain ⟨c, -, hc⟩ := hM'.combinatorics_graph_ne_zero_lem_158 (S.matrix_linear_eq_lem_3368 β).1 (a := a) fun e => by simp [e] at h
  have c1 : b.1 c < 1 := not_le.mp fun h' => (one_lt_mul_of_le_of_lt h' h).ne' (hV.core_arithmetic_le_lem_834 _ c a ▸ hc)
  have lt : ∀ i, M.v i a ≤ 1 → M.v i (c • a) < 1 := fun i h => hV.core_arithmetic_le_lem_834 i c a ▸ mul_lt_one_of_lt_of_le c1 h
  have B := A (c • a) (fun x hx => Algebra.smul_def c a ▸ x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_eq_lem_1500 hC.val_fld_270 c) (h1 x hx))
    (lt _ h3).le (lt _ h4).le hc.le
  obtain ⟨l, hl⟩ := hC.val_fld_4084 L _ (M.red (S.matrix_linear_eq_lem_3368 β).1 (c • a)) fun P => (hM'.value ⟨_, P⟩ _ (B _ rfl)).1
  have v := hM'.combinatorics_graph_eq_lem_5750 b.2.1 (M.artin_galois_iff_lem_772 β ▸ B _ rfl)
  rw [(hV.core_arithmetic_eq_zero_lem_196 _ _ (lt _ h3).le).mpr (lt _ h3), (β.2.matrix_linear_iff_lem_4 hC (.inl rfl)).mpr (.inl rfl), hl,
    Place.val_iff_lem_102 _ hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] at v
  exact (hV.core_arithmetic_iff_lem_1046 hc.le).mp hc (by rw [hl, ← v, map_zero])

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
