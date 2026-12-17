import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff12

set_option autoImplicit false
open MvPolynomial NumberField
namespace aux_sym_4033
open aux_sym_5752
theorem aux_lem_5490 : auxDef_9113 → derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_21 → AuxNs1184 → intermediateFieldNumberFieldFinrankDef_38 → numberFieldFinrankAlgHomDef_4 → AuxNs3918 → intermediateFieldNumberFieldMvpolyDef_13 := by
  intro aux_sym_2758 aux_sym_6682 gi fb aux_sym_10434 sh sp n d K _ _ x d3 top
  obtain ⟨e⟩ := aux_sym_2758 n d
  obtain ⟨ψ, aux_sym_1573⟩ : ∃ ψ : Fin e.s → MvPolynomial (finsetDef_141 n d) ℚ, ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : finsetDef_141 n d → F), O.valuation (d : F) = 1 →
      (AuxNs6688 O (aux_decl_791 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := ⟨fun l => val (aux_decl_791 X) (e.φ l), fun F _ _ O y h => by
    refine (gi n d e F O (aux_decl_791 y) (hom y) h).trans (and_congr aux_decl_411 (exists_congr fun l => Eq.congr_left (congrArg _ ?_)))
    refine Eq.trans (congrArg (val · _) ?_) (((aux_sym_6682 n _ (aux_decl_791 X)).2.2.2.2.2.1 F (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] F).toRingHom).2.2.2.1 _)
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (aeval_X y α)))).symm⟩
  have aux_sym_5955 : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => aux_sym_7407.2 ⟨h, trivial, trivial⟩
  have d0 : d ≠ 0 := by omega
  by_cases z : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, by simp, fun r => ⟨0, fun F _ _ N y _ aux_sym_3759 go h _ => ?_⟩⟩
    obtain ⟨l, u⟩ := ((aux_sym_1573 F ⊤ y (aux_sym_5955 (Nat.cast_ne_zero.2 d0))).1 (go ⊤ (aux_sym_5955 (Nat.cast_ne_zero.2 aux_sym_3759.ne')))).2
    exact (z ⟨l, mt (h _) (aux_sym_7407.1 u).1⟩).elim
  have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
      (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
    simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, aux_sym_7407]
    exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, aux_sym_208 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
  obtain ⟨F₀, aux_sym_8653, aux_sym_10448⟩ := (aux_sym_1573 K ⊤ x (aux_sym_5955 (Nat.cast_ne_zero.2 d0))).2 ⟨fun _ => trivial, z.imp fun _ => aux_sym_5955⟩
  replace aux_sym_10448 := ((aux_sym_6682 n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 aux_sym_10448
  rw [aux_sym_8653] at aux_sym_10448
  obtain ⟨p, m, τ, f, g, ind, aux_sym_1305, al, fr⟩ := fb n d ℚ K (aux_decl_791 x) _ d3 (hom x) aux_sym_10448 ((Set.toFinite _).image _) fun T u O o v => ⟨aux_decl_791 x, 1,
    (aux_sym_1573 K O x (aux_sym_7407.2 ⟨Nat.cast_ne_zero.2 d0, natCast_mem O d, by simpa using o (d : ℚ)⁻¹⟩)).2 ((tt O o).1 ⟨T, u, v⟩), (aux_sym_6682 n _ _).1.symm⟩
  obtain ⟨u₀, w, u0, hw, h1⟩ := aux_sym_10434 K _ e.s p m x ψ τ f top z ind aux_sym_1305 fun O o => by
    simpa only [tt O o] using fr O o
  choose Q hQ using fun α => den (k := ℚ) (al α)
  obtain ⟨u, u1, h2⟩ := sp n d p K x τ g Q u₀ w top hw hQ
  refine ⟨u * u₀, by rw [map_mul]; exact mul_ne_zero u1 u0, fun r => ?_⟩
  obtain ⟨a, h1⟩ := h1 r
  obtain ⟨b, h2⟩ := h2 r
  obtain ⟨c, aux_sym_10091, h3⟩ := aux_sym_373 a (Nat.pos_of_ne_zero d0) b
  refine ⟨c, fun F _ _ N y hr aux_sym_3759 go h ne => ?_⟩
  obtain ⟨H, H1, l1, aux_sym_1247⟩ := h3 N |(discr F : ℝ)| aux_sym_3759 (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have aux_sym_1403 : ∀ {L : Type} [Field L] {A B : ℝ} {t : L}, A ≤ B → AuxNs32 A t → AuxNs32 B t := fun l s => ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩
  obtain ⟨L, _, _, _, g', rk, s⟩ := h2 F y H hr H1 h ne fun j => aux_sym_1403 (l1 _ (h1 F y (N * d) hr (Nat.mul_pos aux_sym_3759 (Nat.pos_of_ne_zero d0)) h
    (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (aux_sym_1573 F O y (aux_sym_10539 (mul_comm N d ▸ v))).1 (go O (aux_sym_10539 v))) j)) (sh F _).1
  exact ⟨L, _, ‹_›, _, g', rk.trans aux_sym_10091, fun α => aux_sym_1403 aux_sym_1247 (s α)⟩
end aux_sym_4033
