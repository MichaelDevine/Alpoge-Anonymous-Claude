import Proofs.MvPolynomial.MvpolyPolyLaurent
import Proofs.MvPolynomial.MvpolyPolyLaurentExists3

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem complex_exists_lem_21 (cl : AuxNs2638) (aux_sym_8265 : laurentSubalgebraComplexDef_3) (pf : AuxNs3069) (nm : laurentSubalgebraComplexDef_2) (sf : complexDef_370)
    {g k d : ℕ} {C : AuxStruct209 ℂ g} (hC : C.AuxNs91) (hn : IsIntegrallyClosed C.ring) (hg : 2 * g + 6 ≤ k)
    (hd : d + 1 = 2 * g + k) : ∃ a : Fin k → ℤ, ∀ (a' : Fin (k + 1) → ℂ) (u : AuxNs1909 k d),
      AuxNs6060 C (fun j => (a j : ℂ)) a' u → (aux_decl_332 u.2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  obtain ⟨φ, hφ, hβ⟩ := sf g k C hC hn hg
  obtain ⟨a, ha⟩ := ((cl g ℂ C hC).2.2.2.1 k hg' φ.1).1 ⟨φ.2, hφ⟩
  obtain ⟨f, hf, -⟩ := cl.aux_lem_3381 hC (hg'.trans k.le_succ) 0
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.aux_sym_7455 (fun _ => C) (fun _ => a) (fun _ => 0) hk hg' hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  have h_step_52168 := (nm C.ring g k d φ f (w ()) (aux_sym_8265.1 g C hC) hk ((hw () φ f ha hf _).2 rfl)).2.2 hn hβ
  obtain ⟨Q, hQ⟩ := complex_eval_iff_lem_2 cl pf hC hk hg' hd
  have hQa := (hQ a 0 (w ()) fun φ f hφ hf => (hw () φ f hφ hf _).2 rfl).1 h_step_52168.2
  obtain ⟨b, hb⟩ := mvpoly_complex_ne_zero_lem_33 (Q := Q) fun h => hQa (by rw [h, map_zero])
  exact ⟨b, fun a' u hu => (hQ _ a' u hu).2 hb⟩

theorem ring_hom_complex_iff_lem_5 (cl : AuxNs2638) (aux_sym_5381 : polyLaurentRingHomDef_2) {g k d : ℕ} {R : Type} [CommRing R]
    {C : AuxStruct209 R g} (hC : C.AuxNs91) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (a : Fin k → ℤ) : ∃ h : R, ∀ (ρ : R →+* ℂ) (φ f : (C.map ρ).ring), φ.1 = shift (C.map ρ) k (fun j => a j) →
      f.1 = shift (C.map ρ) (k + 1) 0 → ∃ u : AuxNs1909 k d, AuxNs3650 φ f u ∧ ((aux_decl_332 u.2).Separable ↔ ρ h ≠ 0) := by
  obtain ⟨c, hc, H⟩ := aux_sym_5381 g k d hk hd
  obtain ⟨φ, hφ, hφ'⟩ := cl.aux_lem_3381 hC hg fun j => (a j : R)
  obtain ⟨f, hf, hf'⟩ := cl.aux_lem_3381 hC (hg.trans k.le_succ) 0
  obtain ⟨e, D, hD⟩ := H R C φ.1 f.1 hC φ.2 f.2 hφ' hf'
  obtain ⟨h, hh⟩ := poly_ring_hom_iff_lem D d
  refine ⟨h, fun ρ φ' f' h₁ h₂ => ?_⟩
  obtain ⟨u, hu, -, hu'⟩ := hD ρ φ' f' (by simp only [h₁, hφ, ← aux_sym_10422, map_intCast])
    (by rw [h₂, hf, aux_lem_18303, aux_lem_18303]; rfl)
  exact ⟨u, hu, hh ρ c _ (Int.cast_ne_zero.2 hc) (poly_of_complex_lem_3 _) (poly_eq_of_complex_lem_7 _) hu'⟩

theorem aux_lem_19890 : auxDef_644 := by
  intro cl aux_sym_8265 dl aux_sym_5381 pf nm sf g k d R _ _ _ _ C hC hS hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hV : ∀ ρ : R →+* ℂ, (C.map ρ).AuxNs91 := fun ρ => ((cl g R C hC).2.2.2.2 ℂ ρ).1
  obtain ⟨ι, hι⟩ := ring_hom_complex_exists_lem_4 R
  obtain ⟨a, ha⟩ := complex_exists_lem_21 cl aux_sym_8265 pf nm sf (hV ι) (hS ℂ ι hι) hg hd
  obtain ⟨h, hh⟩ := ring_hom_complex_iff_lem_5 cl aux_sym_5381 hC hk hg' hd a
  refine ⟨a, h, ?_, fun ρ φ f u hρ hφ hu => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := cl.aux_lem_3381 (hV ι) hg' fun j => (a j : ℂ)
    obtain ⟨f, hf, -⟩ := cl.aux_lem_3381 (hV ι) (hg'.trans k.le_succ) 0
    obtain ⟨u, hu, hs⟩ := hh ι φ f hφ hf
    have aux_sym_8036 := hs.1 (ha 0 u fun φ' f' h₁ h₂ => by
      rwa [Subtype.ext (h₁.trans hφ.symm), Subtype.ext (h₂.trans hf.symm)])
    exact fun h0 => aux_sym_8036 (by rw [h0, map_zero])
  · obtain ⟨f', hf', -⟩ := cl.aux_lem_3381 (hV ρ) (hg'.trans k.le_succ) 0
    obtain ⟨v, aux_sym_6589, hs⟩ := hh ρ φ f' hφ hf'
    have hA := aux_sym_8265.1 g _ (hV ρ)
    have huv : aux_decl_332 u.2 = aux_decl_332 v.2 := (dl _ g k φ f hA hk hu.1 hu.2.1).1.unique
      ⟨poly_of_complex_lem_3 _, hu.2.2.2⟩ ⟨poly_of_complex_lem_3 _, aux_sym_6589.2.2.2⟩
    exact (nm _ g k d φ f u hA hk hu).2.1 (huv ▸ hs.2 hρ)

end aux_sym_5167.aux_sym_7962.AuxNs5282
