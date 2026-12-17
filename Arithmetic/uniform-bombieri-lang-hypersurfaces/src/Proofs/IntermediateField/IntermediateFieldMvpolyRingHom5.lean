import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2488
open Filter MvPolynomial Set IntermediateField GT aux_sym_10583

section
variable {k F E μ : Type} [Field k] [CharZero k] [Field F] [Field E] [Algebra F E] [Algebra k E] [Finite μ]

theorem up (sub : aux_sym_9017.auxDef_6731) [Algebra k F] [IsScalarTower k F E] (w : μ → E) (h : auxDef_13048 k (adjoin k (range w))) :
    auxDef_13048 F (adjoin F (range w)) := by
  have le : ∀ z ∈ adjoin k (range w), z ∈ adjoin F (range w) := fun z m =>
    (adjoin_le_iff (T := (adjoin F (range w)).restrictScalars k)).2 (subset_adjoin F _) m
  let j : adjoin k (range w) →ₐ[k] adjoin F (range w) :=
    { toFun := fun z => ⟨z.1, le _ z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have top : ⊤ ≤ adjoin F (range j) := (aux_lem_30252 w).ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i =>
    mem_range_self (f := j) ⟨w i, subset_adjoin k _ ⟨i, rfl⟩⟩))
  exact sub k F _ _ j h ⟨(finite_range _).toFinset, by rw [Finite.coe_toFinset]; exact aux_lem_30252 w⟩
    ⟨fun z => isAlgebraic_algebraMap (⟨z, top trivial⟩ : adjoin F (range j))⟩

theorem up' (sub : aux_sym_9017.auxDef_6731) (k₀ : IntermediateField k E) (h0 : ∀ z ∈ k₀, z ∈ (algebraMap F E).fieldRange) (w : μ → E)
    (h : auxDef_13048 k₀ (adjoin k₀ (range w))) : auxDef_13048 F (adjoin F (range w)) := by
  let φ : k₀ →+* F := (algebraMap F E).rangeRestrictFieldEquiv.symm.toRingHom.comp
    (k₀.val.toRingHom.codRestrict _ fun z => h0 _ z.2)
  letI := φ.toAlgebra
  haveI : IsScalarTower k₀ F E := .of_algebraMap_eq fun z =>
    (congrArg Subtype.val ((algebraMap F E).rangeRestrictFieldEquiv.apply_symm_apply ⟨z.1, h0 _ z.2⟩)).symm
  exact up sub w h
end

theorem aux_lem_15459 (sub : aux_sym_9017.auxDef_6731) (aux_sym_425 : aux_sym_9017.algHomDef_39) {k F G E σ μ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : AuxNs6770 π) (aux_sym_6553 : AuxNs6770 ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Fintype σ] [Fintype μ]
    [Algebra k F] [Algebra k E] [IsScalarTower k F E] (hk : ∀ r, algebraMap k F r = π fun _ => r) {y : σ → E}
    (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (pt : ∀ x : ℕ → σ → k,
      (∀ Q : MvPolynomial σ F, aeval y Q = 0 → aeval (fun i => π fun n => x n i) Q = 0) →
        ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval (x n) P = 0)
    (e : μ → σ) {W : ∀ n, IntermediateField k (B n)} (hW : ∀ n, W n = adjoin k (range (ξ n ∘ e))) (g : ∀ n, auxDef_13048 k (W n)) :
    auxDef_13048 F (adjoin F (range (y ∘ e))) := by
  obtain ⟨S, hS⟩ := spec l aux_sym_6553 ρ h hk hy pt
  obtain ⟨s, s0, hs⟩ := aux_sym_425 k E S σ μ (algebraMap F E ∘ Subtype.val) y e
  obtain ⟨n, c, e1, e2, aux_sym_7858⟩ := hS s s0
  have g' := g n
  rw [hW n] at g'
  have le : adjoin k (range (algebraMap F E ∘ (Subtype.val : S → F))) ≤ (IsScalarTower.toAlgHom k F E).fieldRange :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => AlgHom.mem_fieldRange.2 ⟨i.1, rfl⟩)
  exact up' sub _ (fun z m => RingHom.mem_fieldRange.2 (AlgHom.mem_fieldRange.1 (le m))) _
    (hs c (B n) (ξ n) e1 (fun P m => e2 P m) (fun x m P p => aux_sym_7858 x (fun Q q => m q) P p) g')

theorem aux_lem_5625 : aux_sym_9017.auxDef_8904 := by
  intro sub aux_sym_6331 aux_sym_425 k _ _ _ N δ d
  by_contra H
  have H' : ∀ n, ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ d ∧
      ∃ Y : Set (Fin N → k), AuxStruct27.AuxNs200 δ Y ∧ AuxStruct27.AuxNs4911 δ Y ∧ ∀ P : MvPolynomial (Fin N) k, P.totalDegree ≤ n →
        (∀ x ∈ AuxStruct27.aux_decl_252 (K : Set k) Y, eval x P = 0) → ∀ x ∈ Y, eval x P = 0 := fun n => by
    by_contra! c
    exact H ⟨n, fun t ht K hK Y hY hD => (c t ht K hK Y hY hD).imp fun P p => ⟨p.1, p.2.2, p.2.1⟩⟩
  choose t ht K hK Y hY hD hP using H'
  choose L fL aux_sym_10696 ξ a b W hξ ha hb hW aux_sym_5737 aux_sym_3884 using hD
  choose T hT hY using hY
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, aux_sym_6553, h, hk, hy, top⟩ := aux_lem_10969 k ξ
  obtain ⟨Ω, _, _, _, _, _, U, aux_sym_8060, fU, hU⟩ := submodule_alg_hom_mem_of_intermediate_field_lem E l ht K hK
  have aux_sym_3389 (n) : aeval (ξ n) (b n) ≠ 0 := fun z => aux_sym_5737 n ((hW n).trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [z, div_zero]; exact zero_mem _)))
  have aux_sym_4153 (n) (o : Option (Fin δ)) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, ha n _]
  obtain ⟨η, hη⟩ := aux_sym_38 aux_sym_6553 ρ h aux_sym_4153 hb aux_sym_3389 hy
  have g := aux_lem_15459 sub aux_sym_425 l aux_sym_6553 ρ h hk hη (aux_sym_124 l ρ h hξ hT hY aux_sym_4153 hb aux_sym_3389 none (fun _ => rfl) hη) (fun i => .inr (some i)) hW aux_sym_3884
  have aux_sym_9054 : ∀ P ∉ aux_sym_407 F y, ∃ x : Fin N → F, (∀ i, x i ∈ U) ∧ aux_sym_407 F y ≤ aux_sym_407 F x ∧ P ∉ aux_sym_407 F x := fun P m => by
    obtain ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ := aux_lem_168 l aux_sym_6553 ρ h hξ hy (Z := fun n => AuxStruct27.aux_decl_252 (K n : Set k) (Y n)) (fun n _ p => p.1) hP P m
    exact ⟨fun i => π fun n => x n i, fun i => hU (fun n => x n i) (x1.mono fun n p => p.2 i), fun Q q => aux_sym_9368 Q q, aux_sym_9616⟩
  obtain ⟨n, hn⟩ := const l aux_sym_6553 ρ h (ξ := fun n i => aeval (ξ n) (a n i) / aeval (ξ n) (b n)) (fun i => hη (.inr (some i)))
    (aux_sym_6331 Ω F E l.aux_decl_184 aux_sym_8060 U fU _ y top aux_sym_9054 _ g)
  exact aux_sym_5737 n ((hW n).trans hn)

end aux_sym_9017.AuxNs2488
