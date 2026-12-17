import Proofs.General.AuxLemmas747

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
open AuxNs204

variable {R : Type} [CommRing R] {g : ℕ}

private lemma AuxStruct209.AuxNs4645.aux_lem_392 {C C' C'' : AuxStruct209 R g} {μ : Rˣ} (h' : C.AuxNs4645 μ C')
    (h'' : C.AuxNs4645 μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨h_step_55590, aux_sym_1661⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext n
    have h1 := hc' j (n + j)
    have h2 := aux_sym_1661 j (n + j)
    simp only [AuxStruct209.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' h_step_55590
  subst hf
  rw [hg', h_step_55590]

private lemma AuxStruct209.AuxNs199.aux_lem_13857 (cells : AuxNs66) {C D : AuxStruct209 R g} (hC : C.AuxNs91) (hD : D.AuxNs91)
    {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.AuxNs199 D μ Φ) (hd : C.AuxNs1743 fun _ : Unit => (1 : R)) :
    D.AuxNs1743 fun _ : Unit => (1 : R) := by
  intro L _ _ ρ
  refine ⟨fun _ => ?_, fun _ => ⟨(), by simp⟩⟩
  obtain ⟨Φ', h_step_43071, hcomm⟩ := (((cells.aux_sym_10313.aux_sym_7914 R).2 μ).2 Φ hiso.1).2.2.1 L ρ
  have h_step_42482 := ((cells.aux_sym_10313.aux_sym_9134 R g C hC).2.2.2.2.2.1 L ρ).2.2.2.2 D μ Φ Φ' hD hiso h_step_43071 hcomm
  have hic : IsIntegrallyClosed (C.map ρ).ring := (hd L ρ).1 ⟨(), by simp⟩
  rw [← h_step_42482.2]
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (C.map ρ).ring).toRingEquiv

private lemma AuxStruct209.aux_eq_lem_195 {R' R'' : Type} [CommRing R'] [CommRing R''] (C : AuxStruct209 R g) (ρ : R →+* R')
    (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map]

private lemma AuxStruct209.of_ring_hom_lem_43 (cells : AuxNs66) {C : AuxStruct209 R g} (hg : 0 < g) (hC : C.AuxNs91)
    (hd : C.AuxNs1743 fun _ : Unit => (1 : R)) (L : Type) [Field L] (ρ : R →+* L) : ¬ (C.map ρ).aux_sym_9380 := by
  intro h_step_21078
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  have aux_sym_6589 : (C.map ρ).AuxNs91 := ((cells.aux_sym_10313.aux_sym_9134 R g C hC).2.2.2.2.2.1 L ρ).1
  have hv' : (C.map (ι.comp ρ)).AuxNs91 :=
    ((cells.aux_sym_10313.aux_sym_9134 R g C hC).2.2.2.2.2.1 _ (ι.comp ρ)).1
  have h_step_12357 : (C.map (ι.comp ρ)).aux_sym_9380 := by
    rw [← AuxStruct209.aux_eq_lem_195]
    exact (cells.aux_sym_7213 L g (C.map ρ) hg aux_sym_6589).2.2.2 _ ι h_step_21078
  have hic : IsIntegrallyClosed (C.map (ι.comp ρ)).ring := (hd _ (ι.comp ρ)).1 ⟨(), by simp⟩
  exact (cells.aux_sym_7213 _ g _ hg hv').1 h_step_12357 hic

private lemma AuxStruct209.AuxNs6072.aux_sym_226 (cells : AuxNs66) {C D C' D' : AuxStruct209 R g} (hC : C.AuxNs91) {μ : Rˣ}
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hC' : C.AuxNs4645 μ C') (hD' : D.AuxNs4645 μ D')
    (hs : C.AuxNs6072 S b D) : ∃ b', C'.AuxNs6072 S b' D' := by
  obtain ⟨⟨aux_sym_989, h_step_38058, h_step_48966, Φ, hiso, aux_sym_875⟩, hN, h_step_4656⟩ := hs
  obtain ⟨C₁, aux_sym_2595, -, hC₁, h_step_10371, h_step_7858, -, -, -⟩ := (cells.aux_sym_10313.aux_sym_9134 R g C hC).2.2.2.2.1 μ
  obtain ⟨D₁, h_step_13421, h_step_20319, h_step_41229, h_step_22877, h_step_26462, h_step_34931, h_step_22190, -⟩ :=
    (cells.aux_sym_10313.aux_sym_9134 R g D h_step_38058).2.2.2.2.1 μ
  obtain rfl := AuxStruct209.AuxNs4645.aux_lem_392 hC' hC₁
  obtain rfl := AuxStruct209.AuxNs4645.aux_lem_392 hD' h_step_41229
  have h_step_53332 := cells.aux_sym_10313.aux_sym_7914 R
  have hsymm := ((h_step_53332.2 μ).2 aux_sym_2595 h_step_10371.1).1
  have h1 := ((h_step_53332.2 1).2 Φ hiso.1).2.1 μ h_step_13421 h_step_22877.1
  have h2 := ((h_step_53332.2 μ⁻¹).2 aux_sym_2595.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have aux_sym_4595 : ∀ (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩), Ψ (r • y) = r • Ψ y := fun Ψ r y => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [← h]
    exact Ψ.commutes r
  have hf : ∀ j, C'.f j = (μ : R) ^ j • aux_sym_2595 (C.f j) := by
    intro j
    ext n
    have h := hC'.2 j (n + j)
    simp only [AuxStruct209.c, add_sub_cancel_right] at h
    rw [h, HahnSeries.coeff_smul, h_step_7858, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have aux_sym_7267 : C'.aux_sym_262 (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • aux_sym_2595 (C.aux_sym_262 b) := by
    simp only [AuxStruct209.aux_sym_262, hf, map_add, map_sum, aux_sym_4595, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, h_step_20319, ?_, aux_sym_2595.symm.trans (Φ.trans h_step_13421), ⟨h2, ?_⟩, ?_⟩, h_step_22190 hN, ?_⟩⟩
  · simp [aux_sym_989 h (hC'.1 ▸ hh)]
  · rw [hD'.1, h_step_48966]
  · rw [← h_step_22877.2, ← hiso.2, ← h_step_10371.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  · rw [aux_sym_7267, AlgEquiv.trans_apply, AlgEquiv.trans_apply, aux_sym_4595, AlgEquiv.symm_apply_apply,
      aux_sym_4595, aux_sym_875, aux_sym_4595]
    ext n
    rw [HahnSeries.coeff_smul, h_step_26462, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  · rw [h_step_34931]
    exact h_step_4656

theorem AuxNs1329 : auxDef_9471 := by
  intro cells R _ g C D hg hC
  exact ⟨fun _ _ _ _ _ hC' hD' hs => AuxStruct209.AuxNs6072.aux_sym_226 cells hC hC' hD' hs,
    fun _ _ hD hiso hd => AuxStruct209.AuxNs199.aux_lem_13857 cells hC hD hiso hd,
    fun hd L _ ρ => AuxStruct209.of_ring_hom_lem_43 cells hg hC hd L ρ⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
