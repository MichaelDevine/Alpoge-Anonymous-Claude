import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1510

theorem aux_lem_4295 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Module.Finite R S ∧ Algebra.FormallyUnramified R S :=
  ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, ⟨Module.subsingleton S _⟩⟩

abbrev aux_sym_352 {F : Type} [Field F] (C : AuxNs2369 F) (x : C.AuxStruct13) : Pair F :=
  ⟨C, x, ∅, by simp, by simp⟩

theorem aux_iff_lem_1631 {F : Type} [Field F] (C : AuxNs2369 F) (x : C.AuxStruct13) (O : ValuationSubring F) :
    (aux_sym_352 C x).auxDef_2097 O ↔ C.schemeDef_166 {x.aux_decl_415} O := by
  simp [Pair.auxDef_2097]

end AuxNs1510

open AuxNs1510 in
theorem AuxNs1510 : auxDef_11493 := by
  intro b aux_sym_6637 h_step_25322 aux_sym_952 F _ _ C x w O hO
  have first : C.schemeDef_3 O ↔ C.schemeDef_166 {x.aux_decl_415} O := by
    constructor
    · intro h
      obtain ⟨V, κ, L, _, _, _, ρ, φ, hk⟩ := (b.aux_sym_3701 F C w O hO).1 h
      obtain ⟨j, hj⟩ := (b.aux_sym_6148 F C).1 x
      have hg := (b.words' F C).2.2.1
      obtain ⟨μ, Φ, -, -, hn⟩ :=
        aux_sym_6637 F C.field C.aux_sym_2928 w O j hO hg hj.1 V φ ⟨κ, L, _, _, _, ρ, hk⟩
      obtain ⟨f, -, -, -, hf⟩ := hn (2 * C.aux_sym_2928 + 1) (by omega)
      have hw : laurentAlgHomDef_18 C.aux_sym_2928 w.1 O j (aux_decl_41 ((aux_sym_352 C x).Δ : Set C.X)) := by
        have : Subsingleton (aux_sym_354 O f.1 ⧸ (⊤ : Ideal (aux_sym_354 O f.1))) :=
          Ideal.Quotient.subsingleton_iff.2 rfl
        refine ⟨V, f, hf (by omega), ⊤, fun _ => ?_, aux_lem_4295.1, aux_lem_4295.2⟩
        simp [aux_decl_41]
      exact (aux_iff_lem_1631 C x O).1 (h_step_25322 F (aux_sym_352 C x) w O j hO hj hw)
    · rintro ⟨𝒳, Z, t, i, z, hs, hp, hpb, -, -, -⟩
      exact ⟨𝒳, t, i, hs, hp, hpb⟩
  refine ⟨first, fun j hg hj => ?_⟩
  have hI : (aux_sym_352 C x).laurentIdealAlgHomDef j ⊤ := by
    intro f a _
    simp
  rw [first, ← aux_iff_lem_1631, (aux_sym_952 F (aux_sym_352 C x) w O hO).1 j ⊤ hg hj hI]
  constructor
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5, -, -⟩
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
    have : Subsingleton (B ⧸ (⊤ : Ideal (regularOff_2 j)).comap B.val) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.comap_top)
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5, aux_lem_4295.1, aux_lem_4295.2⟩

end aux_sym_5167.AuxNs2369
