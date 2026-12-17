import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxDefs45

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907

open AuxNs3968.AuxNs4853
open AuxNs3968.AuxNs4853 Set Cone AuxNs3968
open scoped LaurentSeries

namespace AuxNs4124

theorem ring_hom_eq_lem_38 {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g) :
    C.map (RingHom.id R) = C := by
  cases C with
  | mk aux_sym_7455 f =>
    simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem aux_eq_lem_220 {R : Type} [CommRing R] {g n : ℕ} (M : aux_sym_126 R g n) :
    M.map (RingHom.id R) = M := by
  show (⟨M.toAuxStruct209.map (RingHom.id R), fun i => (RingHom.id R) ∘ M.val i⟩ : aux_sym_126 R g n) = M
  rw [ring_hom_eq_lem_38]
  rfl

theorem eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : aux_sym_126 R g n)
    (ρ : R →+* R') : (M.map ρ).aux_sym_201 = ρ ∘ M.aux_sym_201 := by
  funext p
  cases p <;> rfl

theorem of_ring_hom_finset_lem_5 (cells : AuxNs3968.AuxNs204.AuxNs66) {K R' : Type} [Field K] [CommRing R'] {g : ℕ}
    {S₀ : Finset ℕ} (C : AuxStruct209 K g) (hC : C.AuxNs2025 S₀) (ρ : K →+* R') : (C.map ρ).AuxNs2025 S₀ := by
  have hm := ((cells.aux_sym_10313.aux_sym_9134 K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem aux_lem_25317 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem of_ring_hom_finset_lem (aux_sym_7778 : aux_decl_610) (aux_sym_2062 : ringHomDef_16) {K R' : Type} [Field K] [CommRing R']
    {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g) (hs : IsUnit (small g : K)) (M : aux_sym_126 K g n)
    (hM : M.AuxNs2025 S₀) (ρ : K →+* R') : (M.map ρ).AuxNs2025 S₀ :=
  ⟨of_ring_hom_finset_lem_5 aux_sym_7778.cells M.toAuxStruct209 hM.1 ρ, (aux_sym_2062 g n K R' (Fin 1) ρ M hg hs hM.2).1⟩

theorem aux_lem_16657 (cells : AuxNs3968.AuxNs204.AuxNs66) {K : Type} [Field K] {g : ℕ} (C D : AuxStruct209 K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.AuxNs199 D 1 Φ) : D.AuxNs199 C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.aux_sym_10313.aux_sym_7914 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

theorem alg_hom_lem_196 {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g) : C.AuxNs199 C 1 AlgEquiv.refl := by
  refine ⟨fun k y hy => ⟨fun m hm => by simpa using hy m hm, by simp⟩, ?_⟩
  rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]

theorem of_finset_lem_356 (aux_sym_7778 : aux_decl_610) {K : Type} [Field K] {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g)
    (hs : IsUnit (small g : K)) (M : aux_sym_126 K g n) (hM : M.AuxNs2025 S₀) : M.AuxNs6072 M.aux_sym_7455 0 M := by
  have aux_sym_875 : (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (M.aux_sym_262 (0 : Fin (2 * g) → K)) =
      HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [AlgEquiv.coe_refl, id, AuxStruct209.aux_sym_262, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact hM.1.2.2.1.1
  refine ⟨⟨⟨fun _ _ => rfl, hM.1.1, rfl, AlgEquiv.refl, alg_hom_lem_196 M.toAuxStruct209, aux_sym_875⟩, hM.1.2.2.1,
    (aux_sym_7778.cells.normalForm K g M.toAuxStruct209 hg hs hM.1.1 hM.1.2.1).1⟩, hM.2, AlgEquiv.refl,
    ⟨alg_hom_lem_196 M.toAuxStruct209, fun i j => ?_⟩, aux_sym_875⟩
  rw [AlgEquiv.coe_refl, id]
  exact (((aux_sym_7778.aux_sym_2087 K g M.toAuxStruct209 hM.1.1).2 (M.val i) (hM.2.2 i)).2.1 j).symm

end AuxNs4124

theorem AuxNs4124 : auxDef_11509 := by
  intro aux_sym_7778 aux_sym_2062 g n S₀ Q co cell hg h_step_8254 K _ _ r M M' aux_sym_9179 hP h_step_16026
  have hsK : IsUnit (small g : K) := AuxNs4124.aux_lem_25317 g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    have hx : ρ ∘ (M.aux_sym_201 ∘ co) = (M.map ρ).aux_sym_201 ∘ co := by
      rw [AuxNs4124.eq_of_ring_hom_lem_424, Function.comp_assoc]
    rw [hx] at hz
    obtain ⟨b, D, hS, hD⟩ := (h_step_8254.aux_sym_4531 L' (M.map ρ)
      (AuxNs4124.of_ring_hom_finset_lem aux_sym_7778 aux_sym_2062 hg hsK M aux_sym_9179 ρ) z).1 hz
    obtain ⟨a, ha⟩ := h_step_16026.2 L' ρ (cell z.1) b D hS
    subst ha
    obtain ⟨b', hb'⟩ := h_step_16026.1 a
    have aux_sym_3898 : (M' a).aux_sym_7455 = cell z.1 := hS.1.1.2.2.1
    refine ⟨(z.1, (M' a).aux_sym_201 ∘ co), ?_, ?_⟩
    · refine (h_step_8254.aux_sym_4531 K M aux_sym_9179 _).2 ⟨b', M' a, ?_, rfl⟩
      show M.AuxNs6072 (cell z.1) b' (M' a)
      rw [← aux_sym_3898]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ ((M' a).aux_sym_201 ∘ co)
      rw [← hD, AuxNs4124.eq_of_ring_hom_lem_424, Function.comp_assoc]
  · obtain ⟨a, -⟩ := h_step_16026.2 K (RingHom.id K) M.aux_sym_7455 0 M (by
      rw [AuxNs4124.aux_eq_lem_220]
      exact AuxNs4124.of_finset_lem_356 aux_sym_7778 hg hsK M aux_sym_9179)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (h_step_8254.aux_sym_4531 K M aux_sym_9179 z).1 hz
      obtain ⟨a, ha⟩ := h_step_16026.2 K (RingHom.id K) (cell z.1) b D
        (by rw [AuxNs4124.aux_eq_lem_220]; exact hS)
      exact ⟨a, by rw [← hD, ha, AuxNs4124.aux_eq_lem_220]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h_step_16026.1 a
      have hcell : auxDef_2399 g (M' a).aux_sym_7455 := ⟨hb.1.1.2.1.card, hb.1.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (M' a).aux_sym_7455 ∈ Set.range cell := by
        rw [h_step_8254.cells.2.2]
        exact hcell
      refine ⟨(S, (M' a).aux_sym_201 ∘ co), (h_step_8254.aux_sym_4531 K M aux_sym_9179 _).2 ⟨b, M' a, ?_, rfl⟩, rfl⟩
      show M.AuxNs6072 (cell S) b (M' a)
      rw [hS]
      exact hb
  · intro a
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨b, ⟨⟨-, hVc, -, Φ, h_step_37681, -⟩, hN, -⟩, -, -⟩ := h_step_16026.1 a
    have hne' : ∀ p ∈ AuxNs3968.finsetDef_352 g, (M' a).c p.1 p.2 = 0 := fun p hp =>
      aux_sym_8036 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    have h_step_36141 : (M' a).toAuxStruct209.aux_sym_9380 :=
      (aux_sym_7778.cells.aux_sym_7213 K g (M' a).toAuxStruct209 hg hVc).2.1 hsK.ne_zero hN hne'
    have h_step_54407 : M.toAuxStruct209.aux_sym_9380 := (aux_sym_7778.cells.aux_sym_7213 K g (M' a).toAuxStruct209 hg hVc).2.2.1 M.toAuxStruct209
      _ _ (AuxNs4124.aux_lem_16657 aux_sym_7778.cells M.toAuxStruct209 (M' a).toAuxStruct209 Φ h_step_37681) h_step_36141
    let ι := algebraMap K (AlgebraicClosure K)
    have h_step_39308 : (M.map ι).toAuxStruct209.aux_sym_9380 :=
      (aux_sym_7778.cells.aux_sym_7213 K g M.toAuxStruct209 hg aux_sym_9179.1.1).2.2.2 _ ι h_step_54407
    have h_step_51497 := AuxNs4124.of_ring_hom_finset_lem aux_sym_7778 aux_sym_2062 hg hsK M aux_sym_9179 ι
    have hnot := (aux_sym_7778.cells.aux_sym_7213 _ g (M.map ι).toAuxStruct209 hg h_step_51497.1.1).1 h_step_39308
    have h_step_26686 : (M.map ι).aux_sym_7455 = cell Q.base := by
      rw [h_step_8254.cells.1]
      exact h_step_51497.1.2.2.2
    have hdisc := h_step_8254.discr (AlgebraicClosure K) (M.map ι) Q.base
      (AuxNs4124.aux_lem_25317 g) h_step_51497.2 h_step_51497.1.2.2.1 h_step_26686
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval ((M.map (algebraMap K (AlgebraicClosure K))).aux_sym_201 ∘ co)
        (Q.δ Q.base l) ≠ 0
      rw [AuxNs4124.eq_of_ring_hom_lem_424, Function.comp_assoc, MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [AuxNs4124.aux_eq_lem_220] at hic
    exact hnot hic.1

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907
