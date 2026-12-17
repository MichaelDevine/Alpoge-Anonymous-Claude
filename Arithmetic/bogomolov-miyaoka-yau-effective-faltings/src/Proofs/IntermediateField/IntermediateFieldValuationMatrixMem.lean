import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_4321

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem aux_mem_lem_1782 (k : AuxStruct41) [AuxNs699 Ω F] {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (j : AuxNs1877 Ω F F)
    {g : F} (hg : j.σ g = g) {β : S.aux_sym_10325} (h : g ∈ M.AuxStruct4 β) : g ∈ (M.move j).AuxStruct4 β := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : j.σ.symm g = g := by rw [RingEquiv.symm_apply_eq]; exact hg.symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hx' : g ∈ (x.aux_sym_166 j).R := (k.aux_sym_5632.aux_sym_1768 Ω F _ g).mpr (h1 (x.aux_sym_166 j) hx)
    change g ∈ x.R.comap j.σ.symm.toRingHom at hx'
    rw [ValuationSubring.mem_comap] at hx'
    refine (k.aux_sym_5632.aux_sym_1768 Ω F x g).mp ?_
    have hs' : j.σ.symm.toRingHom g = g := hs
    rwa [hs'] at hx'
  · show M.v β.1 (j.σ g) ≤ 1
    rw [hg]; exact h2
  · show M.v (S.aux_sym_2786 β).1 (j.σ g) ≤ 1
    rw [hg]; exact h3

end aux_sym_4321

theorem aux_sym_4321 : AuxNs1179 := by
  intro k aux_sym_4661 aux_sym_2993 aux_sym_9529 L Ω F _ _ _ _ _ _ t h X Φ
  obtain ⟨C, -⟩ := k.family L Ω F t h X
  obtain ⟨⟨C', -, -, hfix⟩, -⟩ := aux_sym_4661 L Ω F t h C Φ
  obtain ⟨a, ha0, aux_sym_10493⟩ := aux_sym_9529 L Ω F t h X Φ
  obtain ⟨s, hs⟩ := (k.aux_sym_5298 h).finite C'.N (fun b => b.1 a = 1) ⟨a, ha0, fun b hb => hb⟩
  have hfm : ∀ b : aux_sym_3292 L t, ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 X b.1 M ∧ AuxNs1035 M Φ :=
    fun b => by
      obtain ⟨S, M, h1, h2, -⟩ := aux_sym_2993 L Ω F t h X b Φ
      exact ⟨S, M, h1, h2⟩
  choose S₀ M₀ h_step_7816 using hfm
  have aux_sym_7039 : ∀ (b : aux_sym_3292 L t) (i : (S₀ b).ι), Nonempty (aux_sym_9762 L ((S₀ b).K i)) := fun b i =>
    @Infinite.nonempty _ (k.aux_sym_5632.fld_2430 L ((S₀ b).K i))
  let R₀ : ∀ b : aux_sym_3292 L t, Finset (S₀ b).aux_sym_10325 := fun b =>
    (S₀ b).aux_decl_114 ∪ Finset.univ.image fun i => (⟨i, (aux_sym_7039 b i).some⟩ : (S₀ b).aux_sym_10325)
  let Z : Finset (F → L) := s.biUnion fun b => (R₀ b).image fun β u => (M₀ b).ev β u
  have key : ∀ b : aux_sym_3292 L t, ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs4937 b.1 M ∧ AuxNs1035 M Φ ∧
      (b.1 a = 1 → Subsingleton S.ι ∧ ∀ i, AuxNs4021 b.1 (M.v i) X.x) ∧
      (Subsingleton S.ι ∨ ∃ R : Set S.aux_sym_10325, (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ S.aux_decl_114, β ∈ R) ∧
        ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, M.ev β u = ζ u) := by
    intro b
    by_cases hb : b.1 a = 1
    · obtain ⟨S, M, h1, h2, h3, h4⟩ := aux_sym_10493 b hb
      exact ⟨S, M, h1.pre, h2, fun _ => ⟨h3, fun i => (h4 _).mpr ⟨i, rfl⟩⟩, Or.inl h3⟩
    · obtain ⟨b', h_step_41691, h_step_44515⟩ := (hs b).resolve_left hb
      obtain ⟨γ, hγ⟩ := (k.aux_sym_5298 h).conj C'.N b' b fun x hx => (h_step_44515 x hx).symm
      let j : AuxNs1877 Ω F F := ⟨C'.ρ γ, γ.toRingEquiv, fun c => C'.aux_sym_1933 γ c⟩
      have hL : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c := fun c => by
        have hm : algebraMap L Ω c ∈ C'.N.1 :=
          C'.N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
        exact γ.commutes ⟨_, hm⟩
      have hpre := k.loc.move L Ω F t h X b' (S₀ b') (M₀ b') (h_step_7816 b').1.pre F j hL
      have hb1 : b'.1.comap j.τ.toRingHom = b.1 :=
        Valuation.ext fun x => by rw [Valuation.comap_apply]; exact (hγ x).symm
      have h_step_27251 : ∀ u ∈ Φ, j.σ u = u := fun u hu => hfix γ u hu
      refine ⟨S₀ b', (M₀ b').move j, hb1 ▸ hpre, fun u hu β => ?_, fun h' => absurd h' hb,
        Or.inr ⟨(R₀ b' : Set (S₀ b').aux_sym_10325), fun i => ?_, fun β hβ => ?_, fun β hβ => ?_⟩⟩
      · rcases (h_step_7816 b').2 u hu β with h1 | h1
        · exact Or.inl (aux_sym_4321.aux_mem_lem_1782 k _ j (h_step_27251 u hu) h1)
        · exact Or.inr (aux_sym_4321.aux_mem_lem_1782 k _ j (by rw [map_inv₀, h_step_27251 u hu]) h1)
      · exact ⟨⟨i, (aux_sym_7039 b' i).some⟩, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hβ)
      · refine ⟨fun u => (M₀ b').ev β u, Finset.mem_biUnion.mpr
          ⟨b', h_step_41691, Finset.mem_image.mpr ⟨β, Finset.mem_coe.mp hβ, rfl⟩⟩, fun u hu => ?_⟩
        show β.2.val ((M₀ b').red β.1 (j.σ u)) = _
        rw [h_step_27251 u hu]
        rfl
  choose S M hM using key
  exact ⟨⟨S, M⟩, fun b => (hM b).1, fun b => (hM b).2.1, ⟨a, ha0, fun b hb => (hM b).2.2.1 hb⟩,
    ⟨Z, fun b => (hM b).2.2.2⟩⟩

end aux_sym_5167.AuxNs6225.AuxNs36
