module
public import Proofs.WittSubspace.PolynomialRingsNs518WittSubspaceNs1066

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

namespace ArtinGaloisNs2696

variable {F : Type} [Field F] [CharZero F] (E : IntermediateField ℚ F)

def artinGaloisDef_1178 (x : Fin 2 → E) : Fin 2 → F := fun i => (x i : F)

lemma artin_galois_ne_zero_lem_620 {x : Fin 2 → E} (hx : x ≠ 0) : artinGaloisDef_1178 E x ≠ 0 := by
  intro h0
  apply hx
  funext i
  have := congrFun h0 i
  simpa [artinGaloisDef_1178] using this

lemma artin_galois_eq_lem_5630 (a : E) (x : Fin 2 → E) : artinGaloisDef_1178 E (a • x) = (a : F) • artinGaloisDef_1178 E x := by
  funext i
  simp [artinGaloisDef_1178]

def artinGaloisDef_820 (Q : Projectivization E (Fin 2 → E)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (artinGaloisDef_1178 E Q.rep) (artin_galois_ne_zero_lem_620 E Q.rep_nonzero)

lemma artin_galois_eq_lem_9342 (x : Fin 2 → E) (hx : x ≠ 0) :
    artinGaloisDef_820 E (Projectivization.mk E x hx) = Projectivization.mk F (artinGaloisDef_1178 E x) (artin_galois_ne_zero_lem_620 E hx) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
  unfold artinGaloisDef_820
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨((a : E) : F), by rw [← ha, Units.smul_def, artin_galois_eq_lem_5630]⟩

end ArtinGaloisNs2696

open ArtinGaloisNs2696 in
theorem abs_ne_zero_lem_154 : ArtinGaloisNs2696 := by
  intro h_step_hyp_37434 h_step_hyp_60222 F _ _ E δ f h c hc hf hE B hB
  have key : ∀ (x : Fin 2 → E) (hx : x ≠ 0), f.IsAbelianHeightsExistsPred148 (artinGaloisDef_1178 E x) →
      Projectivization.mk F (artinGaloisDef_1178 E x) (artin_galois_ne_zero_lem_620 E hx) ∈
        artinGaloisDef_820 E '' {Q : Projectivization E (Fin 2 → E) | h.IsAbelianHeightsExistsPred148 Q.rep} := by
    intro x hx hfx
    refine ⟨Projectivization.mk E x hx, ?_, artin_galois_eq_lem_9342 E x hx⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
    show h.IsAbelianHeightsExistsPred148 (Projectivization.mk E x hx).rep
    rw [← ha, Units.smul_def, h_step_hyp_60222 _ _ h _ _ a.ne_zero, h_step_hyp_37434 F E δ f h c hc hf x]
    exact hfx
  have hsub : {P : Projectivization F (Fin 2 → F) | f.IsAbelianHeightsExistsPred148 P.rep} ⊆
      artinGaloisDef_820 E '' {Q : Projectivization E (Fin 2 → E) | h.IsAbelianHeightsExistsPred148 Q.rep} := by
    intro P hP
    have hP' : f.IsAbelianHeightsExistsPred148 P.rep := hP
    have hr := P.rep_nonzero
    by_cases h1 : P.rep 1 = 0
    · have h0 : P.rep 0 ≠ 0 := by
        intro h0
        apply hr
        funext i
        fin_cases i <;> simp [h0, h1]
      have core_arithmetic_eq_lem_15176 : P.rep = P.rep 0 • ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [h1]
      have hx : (![1, 0] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      have hc' : artinGaloisDef_1178 E ![1, 0] = ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [artinGaloisDef_1178]
      have hfx : f.IsAbelianHeightsExistsPred148 (artinGaloisDef_1178 E ![1, 0]) := by
        rw [hc', ← h_step_hyp_60222 _ _ f _ _ h0, ← core_arithmetic_eq_lem_15176]
        exact hP'
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 0, by rw [hc', ← core_arithmetic_eq_lem_15176]⟩
    · set t := P.rep 0 / P.rep 1 with ht
      have core_arithmetic_eq_lem_15176 : P.rep = P.rep 1 • ![t, 1] := by
        funext i
        fin_cases i <;> simp [ht, mul_div_cancel₀ _ h1]
      have htp : f.IsAbelianHeightsExistsPred148 ![t, 1] := by
        rw [← h_step_hyp_60222 _ _ f _ _ h1, ← core_arithmetic_eq_lem_15176]
        exact hP'
      have h_mem_hyp_104 := hE t htp
      have hx : (![⟨t, h_mem_hyp_104⟩, 1] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 1)
      have hc' : artinGaloisDef_1178 E ![⟨t, h_mem_hyp_104⟩, 1] = ![t, 1] := by
        funext i
        fin_cases i <;> simp [artinGaloisDef_1178]
      have hfx : f.IsAbelianHeightsExistsPred148 (artinGaloisDef_1178 E ![⟨t, h_mem_hyp_104⟩, 1]) := by
        rw [hc']
        exact htp
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 1, by rw [hc', ← core_arithmetic_eq_lem_15176]⟩
  calc {P : Projectivization F (Fin 2 → F) | f.IsAbelianHeightsExistsPred148 P.rep}.encard
      ≤ (artinGaloisDef_820 E '' {Q : Projectivization E (Fin 2 → E) | h.IsAbelianHeightsExistsPred148 Q.rep}).encard :=
        Set.encard_le_encard hsub
    _ ≤ {Q : Projectivization E (Fin 2 → E) | h.IsAbelianHeightsExistsPred148 Q.rep}.encard := Set.encard_image_le _ _
    _ ≤ B := hB

end Arithmetic2.PolynomialRingsNs518
