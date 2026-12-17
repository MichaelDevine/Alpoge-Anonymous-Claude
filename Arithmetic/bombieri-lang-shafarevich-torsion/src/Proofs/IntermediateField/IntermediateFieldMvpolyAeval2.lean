import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomLe
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs776
open IntermediateField GT Set MvPolynomial
theorem aux_sym_90 (le : AuxNs2186.AuxNs4880) {q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop} (h : AuxNs2186.aux_sym_10349 q)
    (i : ∀ (B : ℕ) (Ω : Type) [Field Ω] (s σ N : ℕ) (π : Fin s → Fin σ) (T : Fin σ → MvPolynomial (Fin N) Ω) (P : MvPolynomial (Fin N) Ω), q B Ω (T ∘ π) P → q B Ω T P) : AuxNs2186.AuxStruct27.aux_sym_10349 q := by
  obtain ⟨c, cc, lc, hc⟩ := aux_sym_110 le
  obtain ⟨G, cG, hG⟩ := h
  refine ⟨_, cG.comp cc, fun Ω k R _ _ _ _ _ _ _ σ N T ξ l d ge n gt => ?_⟩
  obtain ⟨π, s⟩ := rep n l (lc σ)
  have e : ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) ↔ ∀ i, aeval x ((T ∘ π) i) = 0 := fun x => s.forall
  obtain ⟨P, a, ⟨x, b, b'⟩, r⟩ := hG Ω k R (c σ) N (T ∘ π) ξ (l.trans (lc σ)) (fun i => (d _).trans (lc σ)) (fun P => (ge P).trans (forall_congr' fun x => imp_congr_left (e x))) n
    (hc σ N l ξ (adjoin k (range ξ)).val (fun w => w.2) gt)
  exact ⟨P, a, ⟨x, (e x).2 b, b'⟩, i _ Ω _ _ _ π T P r⟩
theorem aux_sym_2003 : AuxNs2186.aux_sym_8900 := by
  rintro le ⟨G, cG, hG⟩ aux_sym_4002 nu
  refine ⟨?_, aux_sym_90 le aux_sym_4002 ?_, aux_sym_90 le nu ?_⟩
  · obtain ⟨c, cc, lc, hc⟩ := aux_sym_110 le
    exact ⟨_, cG.comp cc, fun k _ _ _ σ N X l aux_sym_1771 R _ _ ξ ge gt => hG k (c σ) N X (l.trans (lc σ)) (aux_sym_23 (lc σ) aux_sym_1771) R ξ ge (hc σ N l ξ (adjoin k (range ξ)).val (fun w => w.2) gt)⟩
  · intro B Ω _ s σ N π T P h k E _ _ _ _ _ _ H a
    exact (h k E H fun i => a _).imp_right fun b y z => b y fun i => z _
  · intro B Ω _ s σ N π T P h F _ _ _ H a
    exact (h F H fun i => a _).imp_right fun b y z => b y fun i => z _
end AuxNs2186.AuxNs776
