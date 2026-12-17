import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEqZero3
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEq4
import Proofs.IntermediateField.IntermediateFieldValuationMatrix22

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

open AuxNs897 (aux_decl_323)

namespace AuxNs163

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}
  {P : Finset S.aux_sym_10325} {t : Ω} {b : aux_sym_3292 L t} {ε : F} {β : S.aux_sym_10325} {V : ValuationSubring F}

theorem aux_eq_lem_1505 (hM : AuxNs4937 b.1 M) (hP : P ⊆ S.aux_decl_114) (hε : ε = 1 ∨ ε = -1) (β : S.aux_sym_10325) :
    M.v β.1 (aux_decl_323 M P ε β) = 1 := by
  unfold aux_decl_323
  split_ifs with h
  exacts [AuxNs58.eq_of_valuation_nnreal_lem_20 hM (AuxNs58.mem_of_finset_lem_90 hP h) hε, map_one _]

theorem aux_eq_lem_3369 (hM : AuxNs4937 b.1 M) (β : S.aux_sym_10325) : M.v β.1 (aux_sym_4166 M P β) = 1 := by
  unfold aux_sym_4166
  split_ifs
  exacts [AuxNs58.aux_eq_lem_2278 hM β, map_one _]

theorem aux_ne_zero_lem_559 (hM : AuxNs4937 b.1 M) (β : S.aux_sym_10325) : aux_sym_4166 M P β ≠ 0 := fun h => by simpa [h] using aux_eq_lem_3369 (P := P) hM β

theorem aux_mem_lem_618 (hM : AuxNs4937 b.1 M) (hε : ε = 1 ∨ ε = -1) (h : aux_sym_6738 M P β V) : aux_decl_323 M P ε β / aux_sym_4166 M P β ∈ V := by
  have h0 := aux_ne_zero_lem_559 (P := P) hM β
  have h1 := h.2
  simp only [aux_decl_323, aux_sym_4166, AuxNs58.iff_of_finset_lem] at h0 h1 ⊢
  split_ifs at h0 h1 ⊢
  · rw [add_div, div_self h0, mul_div_assoc]
    exact add_mem V.one_mem (mul_mem (h.1 _ (AuxNs58.aux_mem_lem_1073 M β hε)) h1)
  · exact h1

omit [Algebra L Ω] in
theorem aux_lem_403 : 0 ∈ M.AuxStruct4 β := ⟨fun _ _ => .inl rfl, by simp, by simp⟩

variable [hF : AuxNs699 Ω F]

theorem aux_sym_889 (k : AuxStruct41) (a : F) : {x : aux_sym_9762 Ω F | ¬x.aux_decl_218 0 a}.Finite := by
  by_cases h : a = 0
  · exact Set.finite_empty.subset fun x hx => hx (.inl h)
  · exact (k.aux_sym_5632.fld_2726 Ω F a h).subset fun x hx h0 => hx (.inr h0.ge)

theorem aux_le_lem_10549 (k : AuxStruct41) (hM : AuxNs4937 b.1 M) (h : aux_sym_6738 M P β V) :
    V.valuation (aux_sym_4166 M P β) ≤ max (V.valuation (aux_decl_323 M P 1 β)) (V.valuation (aux_decl_323 M P (-1) β)) := by
  have := hF.fld_2218
  have h0 : (2 : F) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero (algebraMap Ω F)).2 two_ne_zero
  have h2 : (2 : F)⁻¹ ∈ V := by
    simpa [map_ofNat] using h.1 (algebraMap Ω F (algebraMap L Ω 2⁻¹)) ⟨fun x _ => x.aux_sym_1816 k.aux_sym_5632.fld_124 _,
      (hM.ext _ _).trans_le (b.alg_hom_le_lem _), (hM.ext _ _).trans_le (b.alg_hom_le_lem _)⟩
  have e : aux_sym_4166 M P β = 2⁻¹ * (aux_decl_323 M P 1 β + aux_decl_323 M P (-1) β) := by
    unfold aux_sym_4166 aux_decl_323
    split_ifs <;> field_simp <;> ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h2)).trans (V.valuation.map_add _ _)

theorem aux_sym_352 (o : AuxStruct3) (hB : AuxNs311 L t) (hM : AuxNs4937 b.1 M) (G : S.aux_sym_10325 → F) (k : S.aux_sym_10325 → ℕ)
    (h : ∀ ε : F, ε = 1 ∨ ε = -1 → AuxStruct59 M (fun β => G β * aux_decl_323 M P ε β ^ k β) ∧
      ∀ i, S.d i + 2 < auxDef_3817 M (fun β => G β * aux_decl_323 M P ε β ^ k β) i) : ∃ J : Finset F,
    (∀ a ∈ J, ∃ ε, (ε = 1 ∨ ε = -1) ∧ a ∈ auxDef_3305 M fun β => G β * aux_decl_323 M P ε β ^ k β) ∧
      ∀ β V, aux_sym_6738 M P β V → J.sup V.valuation = V.valuation (G β * aux_sym_4166 M P β ^ k β) := by
  obtain ⟨X⟩ := o.k.aux_lem_30523 (Ω := Ω) (F := F)
  choose s h1 h2 using fun ε hε => o.span L Ω F t hB X b S M hM _ (h ε hε).1 (h ε hε).2
  refine ⟨s 1 (.inl rfl) ∪ s (-1) (.inr rfl), fun a ha => (Finset.mem_union.1 ha).elim
    (fun ha => ⟨_, .inl rfl, h1 _ _ a ha⟩) fun ha => ⟨_, .inr rfl, h1 _ _ a ha⟩, fun β V hV => ?_⟩
  have e : ∀ ε hε, (s ε hε).sup V.valuation = V.valuation (G β) * V.valuation (aux_decl_323 M P ε β) ^ k β := fun ε hε => by
    obtain ⟨a, a1, a2, a3, -⟩ := h2 ε hε β
    rw [← map_pow, ← map_mul]
    exact le_antisymm (Finset.sup_le fun a ha => (aux_lem_474 V ((h ε hε).1.ne β)).2 (hV.1 _ (h1 ε hε a ha β)))
      (((aux_lem_474 V a2).2 (hV.1 _ a3)).trans (Finset.le_sup a1))
  have le := fun ε hε => (aux_lem_474 V (aux_ne_zero_lem_559 hM β)).2 (aux_mem_lem_618 (ε := ε) hM hε hV)
  rw [Finset.sup_union, e, e, map_mul, map_pow]
  refine le_antisymm (sup_le (mul_le_mul_right (pow_le_pow_left' (le _ (.inl rfl)) _) _)
    (mul_le_mul_right (pow_le_pow_left' (le _ (.inr rfl)) _) _)) (le_sup_iff.2 ((le_max_iff.1 (aux_le_lem_10549 o.k hM hV)).imp
      (fun h => mul_le_mul_right (pow_le_pow_left' h _) _) fun h => mul_le_mul_right (pow_le_pow_left' h _) _))

theorem aux_sym_2895 (o : AuxStruct3) (hB : AuxNs311 L t) (hM : AuxNs4937 b.1 M) (hP : P ⊆ S.aux_decl_114) {G : S.aux_sym_10325 → F} {k : S.aux_sym_10325 → ℕ}
    (hR : AuxNs1240 M P G k) (hε : ε = 1 ∨ ε = -1) (h : S.aux_sym_10325 → F) (a : F) (h1 : ∀ β, h (S.aux_sym_2786 β) = h β)
    (h2 : ∀ β, M.v β.1 (h β - a) ≤ M.v β.1 (G β)) (h3 : {x : aux_sym_9762 Ω F | ¬x.aux_decl_218 0 (h (M.sp x))}.Finite) :
    ∃ φ, ∀ β V, aux_sym_6738 M P β V → (φ - h β) / (G β * aux_sym_4166 M P β ^ k β) ∈ V := by
  obtain ⟨X⟩ := o.k.aux_lem_30523 (Ω := Ω) (F := F)
  obtain ⟨g1, g2⟩ := hR.2.2 ε hε (aux_decl_323 M P ε) fun _ => rfl
  have le := fun β => (h2 β).trans (le_of_eq_of_le (by simp [aux_eq_lem_1505 hM hP hε]) (AuxNs2708.aux_le_lem_10450 g1 β))
  obtain ⟨φ, hφ⟩ := o.aux_sym_3262.aux_sym_2895 L Ω F t hB X b S M hM _ ∅ g1 ⟨fun β _ h => by simp at h, fun i hi => by simp at hi,
    fun i _ => by have := g2 i; omega⟩ h (fun β => by simpa [h1] using aux_lem_403) (fun i Q Q' => by
      rw [← sub_sub_sub_cancel_right _ _ a]
      exact ((M.v i).map_sub _ _).trans (max_le (le ⟨i, Q⟩) (le ⟨i, Q'⟩))) h3
  refine ⟨φ, fun β V hV => ?_⟩
  have := mul_mem (hV.1 _ (hφ β)) (pow_mem (aux_mem_lem_618 hM hε hV) (k β))
  rwa [div_pow, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul (g1.ne β))] at this

end AuxNs163

theorem aux_sym_1822 : auxDef_9815 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP G k hR
  refine ⟨(AuxNs163.aux_sym_352 o hB hM.pre G k fun ε hε => hR.2.2 ε hε _ fun _ => rfl).imp fun _ h => h.2, fun β₀ =>
    AuxNs163.aux_sym_2895 o hB hM.pre hP.sub hR (.inl rfl) _ 0 (fun β => by simp only [S.aux_sym_5386, or_comm]) (fun β => ?_)
      ((AuxNs163.aux_sym_889 o.k (G β₀)).subset fun x hx h => hx ?_)⟩
  · rw [sub_zero]
    split_ifs with h
    · rcases h with rfl | rfl
      · rfl
      · have := (hR.1.aux_sym_2786 β).2.1
        rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using hR.1.ne β)] at this
    · simp
  · split_ifs
    exacts [h, .inl rfl]

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
