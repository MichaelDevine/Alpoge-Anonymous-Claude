import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_31568 : auxDef_13889 := by
  intro b aux_sym_4289 aux_sym_8854 hkf hfr aux_sym_6778 F K _ _ _ _ g w O j hO hg ht 𝒜 P₀ T h𝒜 hP₀ hT hoff h_step_12597 h_step_6903
  have : PerfectField F := PerfectField.ofCharZero
  obtain ⟨⟨h_step_14422, hfin⟩, -⟩ := b.aux_sym_1798 F K w O 𝒜 g hO
  have h_step_55675 : auxDef_3164 F K := (((b.aux_sym_3531 F K).1 g).1 hg).1
  let M : AuxNs400 := { O := O, F := F, K := K, function := h_step_55675, aux_sym_10633 := 𝒜, atlas := h𝒜 }
  obtain ⟨Γ⟩ := b.aux_sym_8651 M
  let _ := Γ.field
  let _ : Algebra M.auxDef_206 Γ.L := Γ.algebra
  obtain ⟨h_step_54951, φ₀, h_step_35349, h_step_47511⟩ := b.aux_sym_9740 M Γ g hg
  obtain ⟨-, aux_sym_3753, -, hconst, -⟩ := b.aux_sym_9035 M Γ
  have h_step_5657 : Γ.ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap M.auxDef_206 Γ.L).range := by
    ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hmem : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨c, rfl⟩ := (hconst a).1 hmem
      have hf : f = ⟨_, Γ.base c⟩ :=
        Subtype.ext (by rw [← ha]; exact (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm)
      exact ⟨IsLocalRing.residue M.O c, by rw [hf, Γ.const]⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨⟨_, Γ.base c⟩,
        ⟨algebraMap M.O M.F c, (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm⟩, Γ.const c⟩
  have aux_sym_6142 : auxDef_9106 g w.1 φ₀ := by
    refine ⟨M.auxDef_206, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, fun a => ?_, Γ.aux_sym_1139, h_step_5657,
      h_step_54951, fun h => h_step_35349 ?_, h_step_47511⟩
    · refine (hconst a).trans ⟨fun ⟨c, hc⟩ => hc ▸ (hO _).1 c.2, fun h => ⟨⟨a, (hO a).2 h⟩, rfl⟩⟩
    · obtain ⟨r, hr⟩ := h
      exact hr ▸ isAlgebraic_algebraMap r
  obtain ⟨μ, Φ, -, -, hn⟩ := aux_sym_8854 F K g w O j hO hg ht Γ.V φ₀ aux_sym_6142
  obtain ⟨φ, -, -, -, hφ⟩ := hn (2 * g + 1) (by omega)
  have hfoc : laurentAlgHomDef_3 g w.1 j φ := hφ (by omega)
  obtain ⟨hB, hadj, -, -⟩ := hfr F K g w O j hO hg ht Γ.V φ hfoc
  have h_step_7944 : Transcendental F φ.1 := by
    have hneg := hfoc.2.2
    exact (aux_sym_4289 F K g j hg ht φ.1 (-(j φ.1).order).toNat hfoc.2.1 (by omega) (by omega)).1
  obtain ⟨h_step_18344, h_step_23817⟩ := hkf F K g w O j hO hg ht Γ.V φ M.auxDef_206 Γ.L Γ.ρ hfoc.1 Γ.aux_sym_1139 h_step_5657
  have h_step_37864 : ∀ f, Field.laurentAlgHomDef_5 j f ↔ ∀ P ≠ P₀, Over F P → f ∈ P := by
    intro f
    constructor
    · intro hf P aux_sym_8036 hP
      refine hf P hP ?_
      by_contra hno
      push Not at hno
      exact aux_sym_8036 (ValuationSubring.ext _ _ fun y => ⟨fun hy => (hP₀ y).1 (hno y hy),
        fun hy => (b.aux_sym_2113 F K g j hg ht).2 P hP hno y ((hP₀ y).2 hy)⟩)
    · rintro hf P hP ⟨y, hy, hyo⟩
      refine hf P ?_ hP
      rintro rfl
      exact absurd ((hP₀ y).2 hy) (not_le.2 hyo)
  have h_step_2912 : Over F P₀ := fun c => (hP₀ _).1 (by
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C])
  have h_step_40780 : P₀ ≠ ⊤ := by
    obtain ⟨t, h_step_36891⟩ := ht
    intro h
    have aux_sym_9449 : j t ≠ 0 := by
      intro h0
      rw [h0, HahnSeries.order_zero] at h_step_36891
      exact one_ne_zero h_step_36891.symm
    have hle : 0 ≤ (j t⁻¹).order := (hP₀ _).2 (by rw [h]; exact ValuationSubring.mem_top _)
    have htne : t ≠ 0 := fun h0 => aux_sym_9449 (by rw [h0, map_zero])
    have hinv : j t⁻¹ * j t = 1 := by rw [← map_mul, inv_mul_cancel₀ htne, map_one]
    have aux_sym_8036 : j t⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    have h_step_26621 := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul aux_sym_8036 aux_sym_9449, HahnSeries.order_one, h_step_36891] at h_step_26621
    omega
  have hout : SubalgebraStruct Γ P₀ T (aux_sym_354 O φ.1) :=
    { finite := hT
      off := hoff
      place := by
        intro P hP
        rcases Set.mem_insert_iff.1 hP with rfl | hP
        · exact ⟨h_step_2912, h_step_40780⟩
        · exact h_step_12597 P hP
      aux_sym_939 := h_step_6903
      mem := fun f => (hB f).trans (and_comm.trans (and_congr_right' (h_step_37864 f)))
      aux_sym_7162 := by
        rw [hadj]
        exact (b.aux_sym_2939 F K h_step_55675.1 φ.1 h_step_7944).1.1
      fibre := ⟨aux_sym_354 M.auxDef_206 (Γ.ρ φ), h_step_23817.symm, (b.aux_sym_2939 M.auxDef_206 Γ.L aux_sym_3753 (Γ.ρ φ) h_step_18344).1.1⟩ }
  exact ⟨Γ.V, φ, hfoc, aux_sym_6778 M Γ P₀ T _ hout⟩

end aux_sym_5167.AuxNs2369
