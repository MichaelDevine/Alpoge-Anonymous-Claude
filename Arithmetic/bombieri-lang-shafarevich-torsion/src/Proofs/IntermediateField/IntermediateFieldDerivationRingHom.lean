module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open _root_.aux_sym_5167.aux_sym_6953.Dual _root_.aux_sym_5167.aux_sym_6953.AuxNs4104 IntermediateField

namespace IntermediateFieldDerivationNs16

theorem aux_lem_18188 [Algebra aux_sym_7787 ℂ] {X Y : Set ℂ} (h : X ⊆ Y) {y : ℂ}
    (hy : IsAlgebraic (adjoin aux_sym_7787 X) y) : IsAlgebraic (adjoin aux_sym_7787 Y) y := by
  have hle : adjoin aux_sym_7787 X ≤ adjoin aux_sym_7787 Y := adjoin.mono _ _ _ h
  let : Algebra (adjoin aux_sym_7787 X) (adjoin aux_sym_7787 Y) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoin aux_sym_7787 X) (adjoin aux_sym_7787 Y) ℂ := .of_algebraMap_eq fun _ => rfl
  exact hy.extendScalars (IntermediateField.inclusion hle).injective

theorem aux_sym_2550 [Algebra aux_sym_7787 ℂ] {X S : Set ℂ} (h : ∀ s ∈ S, IsAlgebraic (adjoin aux_sym_7787 X) s)
    {y : ℂ} (hy : y ∈ adjoin aux_sym_7787 S) : IsAlgebraic (adjoin aux_sym_7787 X) y := by
  have hle : adjoin aux_sym_7787 S ≤ (algebraicClosure (adjoin aux_sym_7787 X) ℂ).restrictScalars aux_sym_7787 :=
    adjoin_le_iff.2 fun s hs => (mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 (h s hs))
  exact mem_algebraicClosure_iff.1 ((mem_restrictScalars _).1 (hle hy))

theorem of_ring_hom_complex_lem_73 [Algebra aux_sym_7787 ℂ] (k : AuxStruct341) {K : aux_decl_563} {A : AuxNs6036 K} {g : ℕ}
    {x : Fin g → A.auxDef_212} (hx : AuxNs146 K x) {P : A.aux_decl_252 (aux_sym_363 K)} {χ : A.auxDef_212 →+* ℂ}
    (hP : auxDef_6025 P χ) : AlgebraicIndependent aux_sym_7787 (χ ∘ x) := by
  have hc : χ.comp (algebraMap K A.auxDef_212) = aux_sym_363 K := ((k.aux_sym_2087 K ℂ A (aux_sym_363 K)).2.1 P χ hP).1
  let χ' : A.auxDef_212 →ₐ[K] ℂ := { χ with commutes' := fun c => RingHom.congr_fun hc c }
  have h1 : AlgebraicIndependent K (χ' ∘ x) := hx.1.map' χ'.toRingHom.injective
  exact h1.extendScalars aux_sym_7787

end IntermediateFieldDerivationNs16

public theorem aux_lem_3096 : AuxStruct341 → AuxNs4363 → AuxNs5180 → numberFieldDerivationRingHomDef := by
  intro k aux_sym_2511 hex _ K _ A g φ x R I _ _ t P χ hx aux_sym_6778 hind hP
  classical
  have key : ∀ s : Finset R, ∃ ζ : A.auxDef_212 →+* ℂ, auxDef_6025 (P none + ∑ r ∈ s, P (some r)) ζ ∧
      (∀ y, auxDef_11208 (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)
        (ζ y)) ∧ ∀ D : Fin g → Derivation aux_sym_7787 ℂ ℂ, (∀ k, ∀ r ∈ s, ∀ i, D k (t (some r) i) = 0) →
          aux_sym_42 φ x ζ D = aux_sym_42 φ x (χ none) D ∨ aux_sym_42 φ x ζ D = -aux_sym_42 φ x (χ none) D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨χ none, by simpa using (hP none).1, fun y => ?_, fun D _ => Or.inl rfl⟩
      refine IntermediateFieldDerivationNs16.aux_lem_18188 ?_ ((hP none).2 y)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(none, i), Or.inl rfl⟩, rfl⟩
    | insert r₀ s hr₀ ih =>
      obtain ⟨ζ, h_step_20015, h_step_53646, h_step_10842⟩ := ih
      have hB : ∀ y ∈ adjoin aux_sym_7787 (Set.range (χ (some r₀))), auxDef_11208 (t (some r₀)) y := fun y hy =>
        IntermediateFieldDerivationNs16.aux_sym_2550 (by rintro _ ⟨z, rfl⟩; exact (hP (some r₀)).2 z) hy
      have hinj : Function.Injective (Sum.elim (fun i : I => (some r₀, i))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => p.1)) := by
        have hout : ∀ i : I, ¬((some r₀, i).1 = none ∨ ∃ r ∈ s, (some r₀, i).1 = some r) := by
          rintro i (hq | ⟨r, hr, hq⟩)
          · simp at hq
          · simp only [Option.some.injEq] at hq
            subst hq
            exact hr₀ hr
        rintro (i | ⟨p, hp⟩) (j | ⟨q, hq⟩) h
        · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at h
          rw [h]
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hq (hout i)
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hp (hout j)
        · simp only [Sum.elim_inr] at h
          subst h
          rfl
      have hsum : AlgebraicIndependent aux_sym_7787 (Sum.elim (t (some r₀))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)) := by
        convert hind.comp _ hinj using 1
        funext z
        cases z <;> rfl
      have h_step_31574 : AlgebraicIndependent (adjoin aux_sym_7787 (Set.range (χ (some r₀)))) (ζ ∘ x) :=
        (hex I _ (t (some r₀)) _ _ hsum).1 hB (Fin g) (ζ ∘ x)
          (IntermediateFieldDerivationNs16.of_ring_hom_complex_lem_73 k hx h_step_20015) fun j => h_step_53646 (x j)
      obtain ⟨ζ', h_step_25056, h_step_51527, h_step_8855⟩ := aux_sym_6778.2 _ _ ζ (χ (some r₀)) (adjoin aux_sym_7787 (Set.range (χ (some r₀)))) h_step_20015 (hP (some r₀)).1
        (fun y => subset_adjoin _ _ ⟨y, rfl⟩) h_step_31574
      refine ⟨ζ', ?_, fun y => ?_, fun D hD => ?_⟩
      · rw [Finset.sum_insert hr₀]
        convert h_step_25056 using 1
        abel
      · refine IntermediateFieldDerivationNs16.aux_sym_2550 ?_ (h_step_51527 y)
        rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
        · refine IntermediateFieldDerivationNs16.aux_lem_18188 ?_ (h_step_53646 z)
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          exact ⟨⟨p, hp.imp id fun ⟨r, hr, h⟩ => ⟨r, Finset.mem_insert_of_mem hr, h⟩⟩, rfl⟩
        · refine IntermediateFieldDerivationNs16.aux_lem_18188 ?_ ((hP (some r₀)).2 z)
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨(some r₀, i), Or.inr ⟨r₀, Finset.mem_insert_self _ _, rfl⟩⟩, rfl⟩
      · have h1 : ∀ k y, D k (χ (some r₀) y) = 0 := fun k y =>
          ((aux_sym_2511 I (t (some r₀))).2 (D k) _ ((hP (some r₀)).2 y)).1 (hD k r₀ (Finset.mem_insert_self _ _))
        rcases h_step_8855 D h1 with h | h <;>
          rcases h_step_10842 D (fun k r hr i => hD k r (Finset.mem_insert_of_mem hr) i) with h' | h' <;>
          simp [h, h']
  obtain ⟨ζ, h_step_20015, -, h_step_10842⟩ := key Finset.univ
  exact ⟨ζ, by rwa [Fintype.sum_option], fun D hD => h_step_10842 D fun k r _ i => hD k r i⟩

end aux_sym_5167.aux_sym_6953.AuxNs108
