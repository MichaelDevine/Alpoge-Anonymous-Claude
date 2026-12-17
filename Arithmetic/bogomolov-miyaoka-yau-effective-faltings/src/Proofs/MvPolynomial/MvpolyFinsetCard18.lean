module
public import Proofs.MvPolynomial.MvpolyMatrixDet144

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

namespace MvpolyFinsetNs7

theorem aux_sym_6714 {g g' : ℕ} {α : Type} {P : MvPolynomial α ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_sym_10023 {g : ℕ} {α β : Type} {f : α → β} (hf : Function.Injective f) {P : MvPolynomial α ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem aux_lem_1031 {g : ℕ} {τ τ' K : Type} [CommRing K] {y : τ → K} {y' : τ' → K} {x : K}
    (e : τ' ≃ τ) (hy : ∀ p, y' p = y (e p)) (hx : aux_sym_9536 g y x) : aux_sym_9536 g y' x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, ?_, aux_sym_10023 hinj hb, ?_⟩
  · exact fun h => hH (rename_injective _ hinj (by rw [h, map_zero]))
  · rw [aeval_rename]
    convert hz using 3
    funext o
    cases o with
    | none => rfl
    | some t => simp [hy]

def finsetDef_63 {σ : Type} (ν : Type) (S : AuxNs343 σ) : S.U ⊕ S.T → finsetDef_289 ν S :=
  Sum.elim (fun u => ⟨.inl u, Finset.inl_mem_disjSum.2 u.2⟩)
    fun t => ⟨.inr (.inl t), Finset.inr_mem_disjSum.2 (Finset.mem_map_of_mem _ t.2)⟩

theorem aux_bijective_lem_28 {σ : Type} (ν : Type) (S : AuxNs343 σ) : Function.Bijective (finsetDef_63 ν S) := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    have aux_sym_1515 : Subtype.val ∘ finsetDef_63 ν S = Sum.map Subtype.val (Sum.inl ∘ Subtype.val) := by
      funext p
      rcases p with p | p <;> rfl
    rw [aux_sym_1515]
    exact Sum.map_injective.2 ⟨Subtype.val_injective, Sum.inl_injective.comp Subtype.val_injective⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_disjSum.1 hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨.inr ⟨t, ht⟩, rfl⟩

theorem of_mvpoly_lem_414 {g : ℕ} {σ ν : Type} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {S : AuxNs343 σ}
    (hρ : ∀ i, aux_sym_388 g (ρ i)) (hS : S.AuxNs32 g) (i : S.γ ⊕ (σ ⊕ ν)) : aux_sym_388 g (mvpolyDef_331 ρ S i) := by
  rcases i with j | i | k
  · exact aux_sym_10023 Sum.inl_injective (hS.2.1 j)
  · refine aux_sym_10023 ?_ (hS.2.2 i)
    rintro (a | a) (b | b) h <;> simp_all
  · exact aux_sym_10023 Sum.inr_injective (hρ k)

end MvpolyFinsetNs7

open MvpolyFinsetNs7 in
theorem aux_lem_24966 : mvpolyCardDef_16 := by
  intro G hG g σ ν K _ _ _ _ _ _ ρ S w hcard hρ hS h_step_53491 h_step_9457
  refine ⟨fun j => ?_, fun l => ?_⟩
  · exact hG (2 * g) S.γ K S.U S.H (w ∘ .inl) (by have := hS.1; omega)
      (fun j _ => aux_sym_6714 (by omega) (hS.2.1 j)) h_step_9457 j
  · have hsize := hG (2 * g) (S.γ ⊕ (σ ⊕ ν)) K (finsetDef_289 ν S) (mvpolyDef_331 ρ S) w
      (by rw [Fintype.card_sum]; have := hS.1; omega)
      (fun i _ => aux_sym_6714 (by omega) (of_mvpoly_lem_414 hρ hS i)) h_step_53491 l
    refine aux_lem_1031 (Equiv.ofBijective _ (aux_bijective_lem_28 ν S)) ?_ hsize
    rintro (p | p) <;> rfl

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16
