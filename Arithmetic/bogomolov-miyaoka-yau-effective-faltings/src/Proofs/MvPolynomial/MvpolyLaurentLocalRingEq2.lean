import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxLemmas773

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853

open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace AuxNs6379

theorem aux_eq_lem_220 {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk aux_sym_7455 f =>
    simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem eq_of_ring_hom_lem_181 {R R' : Type} [CommRing R] [CommRing R'] {g N : ℕ} (C : AuxStruct209 R g)
    (ρ : R →+* R') (co : Fin N → ℕ × ℤ) : (C.map ρ).aux_sym_313 co = ρ ∘ C.aux_sym_313 co :=
  rfl

theorem of_ring_hom_finset_lem (cells : AuxNs66) {K R' : Type} [Field K] [CommRing R'] {g : ℕ} {S₀ : Finset ℕ}
    (C : AuxStruct209 K g) (hC : C.AuxNs2025 S₀) (ρ : K →+* R') : (C.map ρ).AuxNs2025 S₀ := by
  have hm := ((cells.aux_sym_10313.aux_sym_9134 K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem aux_lem_25317 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem aux_lem_16657 (cells : AuxNs66) {K : Type} [Field K] {g : ℕ} (C D : AuxStruct209 K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.AuxNs199 D 1 Φ) : D.AuxNs199 C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.aux_sym_10313.aux_sym_7914 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

end AuxNs6379

theorem AuxNs6379 : auxDef_11298 := by
  intro cells h_step_44926 g S₀ Q co cell hg h_step_8254 K _ _ r C C' aux_sym_9179 hP h_step_16026
  have hsK : IsUnit (small g : K) := AuxNs6379.aux_lem_25317 g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    rw [← AuxNs6379.eq_of_ring_hom_lem_181] at hz
    obtain ⟨b, D, hS, hD⟩ :=
      (h_step_8254.aux_sym_4531 L' (C.map ρ) (AuxNs6379.of_ring_hom_finset_lem cells C aux_sym_9179 ρ) z).1 hz
    obtain ⟨a, ha⟩ := h_step_16026.2 L' ρ (cell z.1) b D hS
    obtain ⟨b', hb'⟩ := h_step_16026.1 a
    have aux_sym_3898 : (C' a).aux_sym_7455 = cell z.1 := by
      rw [← hS.1.2.2.1, ha]
      rfl
    refine ⟨(z.1, (C' a).aux_sym_313 co), ?_, ?_⟩
    · refine (h_step_8254.aux_sym_4531 K C aux_sym_9179 _).2 ⟨b', C' a, ?_, rfl⟩
      show C.AuxNs6072 (cell z.1) b' (C' a)
      rw [← aux_sym_3898]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ (C' a).aux_sym_313 co
      rw [← hD, ha]
      rfl
  · obtain ⟨b, D, hD, -⟩ := (cells.normalForm K g C hg hsK aux_sym_9179.1 aux_sym_9179.2.1).2.1
    obtain ⟨a, -⟩ := h_step_16026.2 K (RingHom.id K) C.aux_sym_7455 b D (by rw [AuxNs6379.aux_eq_lem_220]; exact hD)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (h_step_8254.aux_sym_4531 K C aux_sym_9179 z).1 hz
      obtain ⟨a, ha⟩ := h_step_16026.2 K (RingHom.id K) (cell z.1) b D (by rw [AuxNs6379.aux_eq_lem_220]; exact hS)
      exact ⟨a, by rw [← hD, ha, AuxNs6379.aux_eq_lem_220]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h_step_16026.1 a
      have hcell : auxDef_2399 g (C' a).aux_sym_7455 := ⟨hb.1.2.1.card, hb.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (C' a).aux_sym_7455 ∈ Set.range cell := by
        rw [h_step_8254.cells.2.2]
        exact hcell
      refine ⟨(S, (C' a).aux_sym_313 co), (h_step_8254.aux_sym_4531 K C aux_sym_9179 _).2 ⟨b, C' a, ?_, rfl⟩, rfl⟩
      show C.AuxNs6072 (cell S) b (C' a)
      rw [hS]
      exact hb
  · intro a
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨b, hSt, hN, -⟩ := h_step_16026.1 a
    obtain ⟨-, hV', -, Φ, h_step_37681, -⟩ := hSt
    have h_step_36141 : (C' a).aux_sym_9380 := (cells.aux_sym_7213 K g (C' a) hg hV').2.1 hsK.ne_zero hN aux_sym_8036
    have h_step_54407 : C.aux_sym_9380 := (cells.aux_sym_7213 K g (C' a) hg hV').2.2.1 C _ _
      (AuxNs6379.aux_lem_16657 cells C (C' a) Φ h_step_37681) h_step_36141
    let ι := algebraMap K (AlgebraicClosure K)
    have h_step_39308 : (C.map ι).aux_sym_9380 := (cells.aux_sym_7213 K g C hg aux_sym_9179.1).2.2.2 _ ι h_step_54407
    have h_step_51497 := AuxNs6379.of_ring_hom_finset_lem cells C aux_sym_9179 ι
    have hnot := (cells.aux_sym_7213 _ g (C.map ι) hg h_step_51497.1).1 h_step_39308
    have h_step_26686 : (C.map ι).aux_sym_7455 = cell Q.base := by
      rw [h_step_8254.cells.1]
      exact h_step_51497.2.2.2
    have hdisc := h_step_8254.discr (AlgebraicClosure K) (C.map ι) Q.base
      (AuxNs6379.aux_lem_25317 g) h_step_51497.1 h_step_51497.2.2.1 h_step_26686
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ C.aux_sym_313 co) (Q.δ Q.base l) ≠ 0
      rw [MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [AuxNs6379.aux_eq_lem_220] at hic
    exact hnot hic

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
