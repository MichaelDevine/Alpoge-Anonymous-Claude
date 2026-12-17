import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs2452
open KaehlerDifferential

variable {E K : Type} [Field E] [Field K] [Algebra E K]

def aux_sym_8606 (R : Subring K) (κ : K) (ϑ : Ω[K⁄E]) (g : K) : Prop :=
  ∃ e ∈ R, D E K g = (e * κ) • ϑ

theorem aux_lem_25030 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g h : K} (hg : g ∈ R) (hh : h ∈ R)
    (hg' : aux_sym_8606 R κ ϑ g) (hh' : aux_sym_8606 R κ ϑ h) : aux_sym_8606 R κ ϑ (g * h) := by
  obtain ⟨e₁, he₁, h₁⟩ := hg'
  obtain ⟨e₂, he₂, h₂⟩ := hh'
  refine ⟨g * e₂ + h * e₁, add_mem (mul_mem hg he₂) (mul_mem hh he₁), ?_⟩
  rw [Derivation.leibniz, h₁, h₂, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem aux_lem_19176 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g : K} (hg : g⁻¹ ∈ R)
    (hg' : aux_sym_8606 R κ ϑ g) : aux_sym_8606 R κ ϑ g⁻¹ := by
  obtain ⟨e, he, h⟩ := hg'
  refine ⟨-(g⁻¹ ^ 2 * e), neg_mem (mul_mem (pow_mem hg 2) he), ?_⟩
  rw [Derivation.leibniz_inv, h, smul_smul]
  congr 1
  ring

theorem of_subring_lem_18 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {S : Set K}
    (hR : (Algebra.adjoin E S : Set K) ⊆ R) (hS : ∀ s ∈ S, aux_sym_8606 R κ ϑ s) {g : K}
    (hg : g ∈ Algebra.adjoin E S) : aux_sym_8606 R κ ϑ g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, he₁, h₁⟩ := hx
    obtain ⟨e₂, he₂, h₂⟩ := hy
    exact ⟨e₁ + e₂, add_mem he₁ he₂, by rw [map_add, h₁, h₂, ← add_smul, add_mul]⟩
  | mul x y hx' hy' hx hy => exact aux_lem_25030 (hR hx') (hR hy') hx hy

end AuxNs2452

theorem AuxNs2452 : auxDef_390 := by
  intro hG hU hV hR hP hS hF hN Φ E _ _ φ ϑ aux_sym_4395 z
  have hη : aux_sym_234 φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have aux_sym_2720 : aux_sym_234 φ.q ⤳ φ.i z := hη ▸ (genericPoint_specializes z).map φ.i.continuous
  have h_step_32919 : Φ.c (aux_sym_234 φ.q) ≠ 0 := (hS Φ (aux_sym_234 φ.q)).1
  have hunit : AuxNs5534 (aux_sym_234 φ.q) (Φ.c (φ.i z) / Φ.c (aux_sym_234 φ.q)) := (hS Φ (φ.i z)).2.2.1 _ aux_sym_2720
  obtain ⟨⟨v, aux_sym_6589, aux_sym_10642⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have aux_sym_6165 : ∀ a b α β, algHomDef_4 φ.q a α → algHomDef_4 φ.q b β → algHomDef_4 φ.q (a * b) (α * β) := by
    intro a b α β ha hb
    obtain ⟨aux_sym_4153, rfl⟩ := (aux_sym_6589 _ _).1 ha
    obtain ⟨hb1, rfl⟩ := (aux_sym_6589 _ _).1 hb
    exact (aux_sym_6589 _ _).2 ⟨mul_mem aux_sym_4153 hb1, by rw [← map_mul]; rfl⟩
  set κ := v ⟨_, hunit.2.1⟩ with hκ
  have h_step_18868 : κ ≠ 0 := (aux_sym_10642 _).2 hunit
  have h_step_34571 : algHomDef_4 φ.q (Φ.c (φ.i z) / Φ.c (aux_sym_234 φ.q)) κ := (aux_sym_6589 _ _).2 ⟨_, rfl⟩
  have step : ∀ F e, Φ.AuxNs215 (Φ.c (φ.i z)) F e → e ∈ AuxNs2369.aux_sym_5398 (φ.i z) → ∀ f',
      algHomDef_4 φ.q F f' → ∃ e' ∈ AuxNs2369.aux_sym_5398 z, (AuxNs5534 z e' ↔ AuxNs5534 (φ.i z) e) ∧
        KaehlerDifferential.D E φ.C.field f' = (e' * κ) • ϑ := by
    intro F e aux_sym_8119 he f' hf'
    obtain ⟨e', h_step_49447, h_step_21787, h_step_2451, -⟩ := (hR φ.C.X Φ.X φ.i).2 z e he
    refine ⟨e', h_step_21787, h_step_2451, aux_sym_4395.2 F (e * (Φ.c (φ.i z) / Φ.c (aux_sym_234 φ.q))) f' (e' * κ) ?_ hf'
      (aux_sym_6165 _ _ _ _ h_step_49447 h_step_34571)⟩
    unfold AuxStruct314.AuxNs215 at aux_sym_8119 ⊢
    rw [aux_sym_8119]
    congr 1
    field_simp
  refine ⟨κ, h_step_18868, h_step_34571, ?_, ?_⟩
  · intro f hf
    obtain ⟨χ, h_step_2605⟩ := Φ.aux_lem_7012 (φ.i z)
    have h_step_3894 : aux_sym_234 φ.q ∈ χ.U := aux_sym_2720.mem_open χ.U.isOpen h_step_2605
    obtain ⟨t, ρ, hres⟩ := ((hF Φ E φ) χ.toAuxStruct203).1 h_step_3894
    obtain ⟨-, hW, hadj, -⟩ := ((hF Φ E φ) χ.toAuxStruct203).2 t ρ hres
    have h_step_11129 : genericPoint φ.C.X ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := by
      show φ.i (genericPoint φ.C.X) ∈ χ.U
      rw [← hη]
      exact h_step_3894
    have h_step_52143 : z ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := h_step_2605
    have h_step_6888 := hG.sections' E φ.C.X φ.C.hom ((TopologicalSpace.Opens.map φ.i.base).obj χ.U) h_step_11129
    have hsub : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) ⊆ AuxNs2369.aux_sym_5398 z := by
      intro g hg
      rw [hadj] at hg
      exact (h_step_6888.2.1 g).1 hg z h_step_52143
    have hgen : ∀ s ∈ Set.range ρ, AuxNs2452.aux_sym_8606 (AuxNs2369.aux_sym_5398 z) κ ϑ s := by
      rintro _ ⟨a, rfl⟩
      have h_step_16711 := ((hU Φ.X).2.2 χ.U χ.mem a (φ.i z) h_step_2605).1
      obtain ⟨e, he, aux_sym_8119⟩ := (hS Φ (φ.i z)).2.2.2 _ h_step_16711
      obtain ⟨e', aux_sym_7719, -, hD⟩ := step _ e aux_sym_8119 he (ρ a) (hres.2.2 a)
      exact ⟨e', aux_sym_7719, hD⟩
    obtain ⟨s, h_step_12165, hs0, h_step_32981, h_step_23553⟩ := (h_step_6888.2.2 hW).1 z h_step_52143 f hf
    rw [← hadj] at h_step_12165 h_step_23553
    have hgs := AuxNs2452.of_subring_lem_18 hsub hgen h_step_12165
    have h_step_46417 := AuxNs2452.of_subring_lem_18 hsub hgen h_step_23553
    have hfe : f = s * f * s⁻¹ := by field_simp
    rw [hfe]
    exact AuxNs2452.aux_lem_25030 (hsub h_step_23553) h_step_32981 h_step_46417 (AuxNs2452.aux_lem_19176 h_step_32981 hgs)
  · obtain ⟨F, hF', e, aux_sym_8119, h_step_8547⟩ := (hN Φ E φ).1 z
    obtain ⟨f', h_step_8595, h_step_33245, -, -⟩ := (hR φ.C.X Φ.X φ.i).2 z F hF'
    obtain ⟨e', -, h_step_2451, hD⟩ := step F e aux_sym_8119 h_step_8547.2.1 f' h_step_8595
    exact ⟨f', h_step_33245, e', h_step_2451.2 h_step_8547, hD⟩

end aux_sym_5167.AuxNs2369.AuxNs409
