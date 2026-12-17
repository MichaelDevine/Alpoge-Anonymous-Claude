import Proofs.Finset.FinsetEq3
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_sym_1955 (hK : auxDef_11286) {L : Type} [Field L] {S : AuxNs5357 L} {β : S.aux_sym_10325} (hβ : β ∈ S.aux_decl_114)
    (h : S.val (S.aux_sym_2786 β).1 ≤ 2) {γ : S.aux_sym_10325} (hγ : γ ∈ S.aux_decl_114) (e : γ.1 = (S.aux_sym_2786 β).1) :
    γ = S.aux_sym_2786 β ∨ γ = S.aux_sym_2786 (S.aux_sym_3399 β) := by
  rcases h.eq_or_lt with h | h
  · exact (((hK L S).2.2.2.1 β hβ h).2.2.2 γ hγ).mp e
  · exact .inl (Finset.card_le_one.mp (Nat.le_of_lt_succ h) _ (Finset.mem_filter.mpr ⟨hγ, e⟩) _
      (Finset.mem_filter.mpr ⟨S.aux_sym_1375.mpr hβ, rfl⟩))

theorem aux_lem_5986 : auxDef_9405 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  have hM' := K.fill L Ω F t hB X b S M hM
  have A : ∀ a, (∀ x, M.aux_sym_348 (S.aux_sym_2786 β).1 x → x.aux_decl_218 0 a) → M.v β.1 a ≤ 1 → M.v (S.aux_sym_3399 β).1 a ≤ 1 →
      M.v (S.aux_sym_2786 β).1 a ≤ 1 → ∀ γ : S.aux_sym_10325, γ.1 = (S.aux_sym_2786 β).1 → a ∈ M.AuxStruct4 γ := by
    intro a h1 h3 h4 h5 γ e
    refine ⟨fun x hx => h1 x ⟨γ, e, hx⟩, e ▸ h5, ?_⟩
    by_cases hγ : γ ∈ S.aux_decl_114
    · rcases aux_sym_1955 K.skel hβ h2 hγ e with rfl | rfl <;> rwa [S.aux_sym_5386]
    · rwa [S.aux_iff_lem_272.mp hγ, e]
  intro a h1 h3 h4
  refine A a h1 h3 h4 (not_lt.mp fun h => ?_)
  obtain ⟨c, -, hc⟩ := hM'.ne_zero_of_valuation_nnreal_lem_5 (S.aux_sym_2786 β).1 (a := a) fun e => by simp [e] at h
  have c1 : b.1 c < 1 := not_le.mp fun h' => (one_lt_mul_of_le_of_lt h' h).ne' (hV.aux_eq_lem_1998 _ c a ▸ hc)
  have lt : ∀ i, M.v i a ≤ 1 → M.v i (c • a) < 1 := fun i h => hV.aux_eq_lem_1998 i c a ▸ mul_lt_one_of_lt_of_le c1 h
  have B := A (c • a) (fun x hx => Algebra.smul_def c a ▸ x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1816 hC.fld_124 c) (h1 x hx))
    (lt _ h3).le (lt _ h4).le hc.le
  obtain ⟨l, hl⟩ := hC.fld_1799 L _ (M.red (S.aux_sym_2786 β).1 (c • a)) fun P => (hM'.value ⟨_, P⟩ _ (B _ rfl)).1
  have v := hM'.eq_of_valuation_alg_hom_lem_11 b.2.1 (M.aux_lem_29337 β ▸ B _ rfl)
  rw [(hV.aux_sym_2057 _ _ (lt _ h3).le).mpr (lt _ h3), (β.2.aux_iff_lem_8 hC (.inl rfl)).mpr (.inl rfl), hl,
    aux_sym_9762.alg_hom_eq_lem_71 _ hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] at v
  exact (hV.aux_iff_lem_2068 hc.le).mp hc (by rw [hl, ← v, map_zero])

end aux_sym_5167.AuxNs6291.AuxNs2339
