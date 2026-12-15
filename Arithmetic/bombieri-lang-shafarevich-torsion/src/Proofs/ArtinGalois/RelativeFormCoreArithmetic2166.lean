module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open _root_.Arithmetic2.AbelianHeights.Dual _root_.Arithmetic2.AbelianHeights.CoreArithmeticNs2408 IntermediateField

namespace ArtinGaloisNs874

theorem core_arithmetic_prop_lem_2166 [Algebra ArtinGaloisStruct462 ℂ] {X Y : Set ℂ} (h : X ⊆ Y) {y : ℂ}
    (hy : IsAlgebraic (adjoin ArtinGaloisStruct462 X) y) : IsAlgebraic (adjoin ArtinGaloisStruct462 Y) y := by
  have hle : adjoin ArtinGaloisStruct462 X ≤ adjoin ArtinGaloisStruct462 Y := adjoin.mono _ _ _ h
  let : Algebra (adjoin ArtinGaloisStruct462 X) (adjoin ArtinGaloisStruct462 Y) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoin ArtinGaloisStruct462 X) (adjoin ArtinGaloisStruct462 Y) ℂ := .of_algebraMap_eq fun _ => rfl
  exact hy.extendScalars (IntermediateField.inclusion hle).injective

theorem artin_galois_prop_lem_708 [Algebra ArtinGaloisStruct462 ℂ] {X S : Set ℂ} (h : ∀ s ∈ S, IsAlgebraic (adjoin ArtinGaloisStruct462 X) s)
    {y : ℂ} (hy : y ∈ adjoin ArtinGaloisStruct462 S) : IsAlgebraic (adjoin ArtinGaloisStruct462 X) y := by
  have hle : adjoin ArtinGaloisStruct462 S ≤ (algebraicClosure (adjoin ArtinGaloisStruct462 X) ℂ).restrictScalars ArtinGaloisStruct462 :=
    adjoin_le_iff.2 fun s hs => (mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 (h s hs))
  exact mem_algebraicClosure_iff.1 ((mem_restrictScalars _).1 (hle hy))

theorem artin_galois_prop_lem_2852 [Algebra ArtinGaloisStruct462 ℂ] (k : CoreArithmeticStruct526) {K : Ground} {A : AbelianVariety K} {g : ℕ}
    {x : Fin g → A.SchemesCurvesStruct8} (hx : LinearRecurrenceNs4 K x) {P : A.points_2 (ArtinGaloisStruct12 K)} {χ : A.SchemesCurvesStruct8 →+* ℂ}
    (hP : IsArtinGaloisPropPred76 P χ) : AlgebraicIndependent ArtinGaloisStruct462 (χ ∘ x) := by
  have hc : χ.comp (algebraMap K A.SchemesCurvesStruct8) = ArtinGaloisStruct12 K := ((k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).2.1 P χ hP).1
  let χ' : A.SchemesCurvesStruct8 →ₐ[K] ℂ := { χ with commutes' := fun c => RingHom.congr_fun hc c }
  have h1 : AlgebraicIndependent K (χ' ∘ x) := hx.1.map' χ'.toRingHom.injective
  exact h1.extendScalars ArtinGaloisStruct462

end ArtinGaloisNs874

public theorem sum_exists_lem_18 : CoreArithmeticStruct526 → PolynomialRingsNs1502 → WittSubspaceNs896 → IsSumExistsPred56 := by
  intro k diff_deriv_eq_lem_12 hex _ K _ A g φ x R I _ _ t P χ hx matrix_linear_mem_lem_1702 hind hP
  classical
  have key : ∀ s : Finset R, ∃ ζ : A.SchemesCurvesStruct8 →+* ℂ, IsArtinGaloisPropPred76 (P none + ∑ r ∈ s, P (some r)) ζ ∧
      (∀ y, IsMvpolyPolyExistsPred264 (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)
        (ζ y)) ∧ ∀ D : Fin g → Derivation ArtinGaloisStruct462 ℂ ℂ, (∀ k, ∀ r ∈ s, ∀ i, D k (t (some r) i) = 0) →
          value_2 φ x ζ D = value_2 φ x (χ none) D ∨ value_2 φ x ζ D = -value_2 φ x (χ none) D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨χ none, by simpa using (hP none).1, fun y => ?_, fun D _ => Or.inl rfl⟩
      refine ArtinGaloisNs874.core_arithmetic_prop_lem_2166 ?_ ((hP none).2 y)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(none, i), Or.inl rfl⟩, rfl⟩
    | insert r₀ s hr₀ ih =>
      obtain ⟨ζ, h_le_hyp_5576, h_step_hyp_60604, h_step_hyp_12302⟩ := ih
      have hB : ∀ y ∈ adjoin ArtinGaloisStruct462 (Set.range (χ (some r₀))), IsMvpolyPolyExistsPred264 (t (some r₀)) y := fun y hy =>
        ArtinGaloisNs874.artin_galois_prop_lem_708 (by rintro _ ⟨z, rfl⟩; exact (hP (some r₀)).2 z) hy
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
      have hsum : AlgebraicIndependent ArtinGaloisStruct462 (Sum.elim (t (some r₀))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)) := by
        convert hind.comp _ hinj using 1
        funext z
        cases z <;> rfl
      have h_supp_mem_hyp_54 : AlgebraicIndependent (adjoin ArtinGaloisStruct462 (Set.range (χ (some r₀)))) (ζ ∘ x) :=
        (hex I _ (t (some r₀)) _ _ hsum).1 hB (Fin g) (ζ ∘ x)
          (ArtinGaloisNs874.artin_galois_prop_lem_2852 k hx h_le_hyp_5576) fun j => h_step_hyp_60604 (x j)
      obtain ⟨ζ', h_step_hyp_28352, h_step_hyp_58226, h_step_hyp_10068⟩ := matrix_linear_mem_lem_1702.2 _ _ ζ (χ (some r₀)) (adjoin ArtinGaloisStruct462 (Set.range (χ (some r₀)))) h_le_hyp_5576 (hP (some r₀)).1
        (fun y => subset_adjoin _ _ ⟨y, rfl⟩) h_supp_mem_hyp_54
      refine ⟨ζ', ?_, fun y => ?_, fun D hD => ?_⟩
      · rw [Finset.sum_insert hr₀]
        convert h_step_hyp_28352 using 1
        abel
      · refine ArtinGaloisNs874.artin_galois_prop_lem_708 ?_ (h_step_hyp_58226 y)
        rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
        · refine ArtinGaloisNs874.core_arithmetic_prop_lem_2166 ?_ (h_step_hyp_60604 z)
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          exact ⟨⟨p, hp.imp id fun ⟨r, hr, h⟩ => ⟨r, Finset.mem_insert_of_mem hr, h⟩⟩, rfl⟩
        · refine ArtinGaloisNs874.core_arithmetic_prop_lem_2166 ?_ ((hP (some r₀)).2 z)
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨(some r₀, i), Or.inr ⟨r₀, Finset.mem_insert_self _ _, rfl⟩⟩, rfl⟩
      · have h1 : ∀ k y, D k (χ (some r₀) y) = 0 := fun k y =>
          ((diff_deriv_eq_lem_12 I (t (some r₀))).2 (D k) _ ((hP (some r₀)).2 y)).1 (hD k r₀ (Finset.mem_insert_self _ _))
        rcases h_step_hyp_10068 D h1 with h | h <;>
          rcases h_step_hyp_12302 D (fun k r hr i => hD k r (Finset.mem_insert_of_mem hr) i) with h' | h' <;>
          simp [h, h']
  obtain ⟨ζ, h_le_hyp_5576, -, h_step_hyp_12302⟩ := key Finset.univ
  exact ⟨ζ, by rwa [Fintype.sum_option], fun D hD => h_step_hyp_12302 D fun k r _ i => hD k r i⟩

end Arithmetic2.AbelianHeights.RelativeForm
