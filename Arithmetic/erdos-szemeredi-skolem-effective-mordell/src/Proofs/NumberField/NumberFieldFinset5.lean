module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.Finset.FinsetSumLe17
public import Proofs.NumberField.NumberFieldFinset6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldFinsetNs4
open Finset NumberField IsDedekindDomain AuxNs6555 NumberFieldFinsetNs7
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem of_finset_lem_178 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (aux_sym_4778.aux_sym_250 s).sumDef_69 := by
  refine ⟨fun _ => by simp [aux_sym_4778.aux_sym_250], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [aux_sym_4778.aux_sym_250, this]

theorem aux_lem_19987 {B C : Finset K} {σ : AuxNs343 K} (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (σ.aux_decl_3 B C).sumDef_69 :=
  of_finset_lem_178 (hA.product (hB.product hC))

theorem aux_le_lem_139 {Ω : Type} (μ : aux_sym_4778 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.aux_sym_10912 E ≤ μ.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω
  intro ω hω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem aux_le_lem_2722 {Ω γ : Type} (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (μ.aux_decl_2 W).w p := by
  unfold aux_sym_4778.aux_decl_2
  exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (sum_nonneg fun ω _ => hμ.1 ω)

theorem eq_of_finset_lem_10 {C : Finset K} (σ : AuxNs343 K) {ω ω' : K × K × K} (h : σ.aux_sym_4220 ω = σ.aux_sym_4220 ω') :
    σ.aux_sym_10513 C ω.1 ω.2.2 = σ.aux_sym_10513 C ω'.1 ω'.2.2 := by
  simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq, Quotient.eq] at h
  obtain ⟨hz, hl, hm⟩ := h
  unfold AuxNs343.aux_sym_10513
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans (σ.lam.iseqv.symm hl) h2, σ.mu.iseqv.trans (σ.mu.iseqv.symm hm) h3⟩
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans hl h2, σ.mu.iseqv.trans hm h3⟩


theorem le_of_finset_lem_79 {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : AuxNs343 K}
    (hB : B.Nonempty) (hC : C.Nonempty) (h_step_30890 : (0 : K) ∉ C) (aux_sym_6589 : σ.AuxNs91 P A C) (q : HeightOneSpectrum (𝓞 K))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ) (R₀ : ℕ) (τ : Quotient σ.F → ℤ × Set K) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (h : κ' ≤ (σ.aux_decl_3 B C).aux_sym_10912 fun ω =>
      (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (lift Δ + aux_sym_217 q m Δ ω.2.2) ω.2.2) = τ (Quotient.mk σ.F (ω.1, ω.2.2)) ∧
        R₀ ≤ σ.aux_sym_10513 C ω.1 ω.2.2) :
    κ' ^ 2 ≤ σ.auxDef_1209 B C q Δ R₀ := by
  set μ := σ.aux_decl_3 B C with h_step_44800
  have hμ : μ.sumDef_69 := aux_lem_19987 aux_sym_6589.2.1 hB hC
  set T : K × K × K → ℤ × Set K := fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (lift Δ + aux_sym_217 q m Δ ω.2.2) ω.2.2)
  let rep : K × Quotient σ.lam × Quotient σ.mu → K × K × K := fun w =>
    if hw : ∃ ω ∈ μ.supp, σ.aux_sym_4220 ω = w then hw.choose else (0, 0, 0)
  have hrep : ∀ ω ∈ μ.supp, rep (σ.aux_sym_4220 ω) ∈ μ.supp ∧ σ.aux_sym_4220 (rep (σ.aux_sym_4220 ω)) = σ.aux_sym_4220 ω := by
    intro ω hω
    have hw : ∃ ω' ∈ μ.supp, σ.aux_sym_4220 ω' = σ.aux_sym_4220 ω := ⟨ω, hω, rfl⟩
    simp only [rep, hw, ↓reduceDIte]
    exact hw.choose_spec
  let τ' : K × Quotient σ.lam × Quotient σ.mu → ℤ × Set K := fun w =>
    τ (Quotient.mk σ.F ((rep w).1, (rep w).2.2))
  let G : K × Quotient σ.lam × Quotient σ.mu → Prop := fun w => R₀ ≤ σ.aux_sym_10513 C (rep w).1 (rep w).2.2
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
    intro ω hω
    simpa [h_step_44800, AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, mem_product] using hω
  have hF : ∀ ω ∈ μ.supp, Quotient.mk σ.F ((rep (σ.aux_sym_4220 ω)).1, (rep (σ.aux_sym_4220 ω)).2.2) = Quotient.mk σ.F (ω.1, ω.2.2) := by
    intro ω hω
    obtain ⟨hr, hw⟩ := hrep ω hω
    have h1 := hsupp _ hr
    have h2 := hsupp ω hω
    simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq, Quotient.eq] at hw
    exact Quotient.sound (aux_sym_6589.2.2.2.1 _ h1.1 _ h2.1 _ h1.2.2 _ h2.2.2 hw.1 hw.2.2)
  have hG : ∀ ω ∈ μ.supp, G (σ.aux_sym_4220 ω) ↔ R₀ ≤ σ.aux_sym_10513 C ω.1 ω.2.2 := by
    intro ω hω
    simp only [G]
    rw [eq_of_finset_lem_10 σ (hrep ω hω).2]
  have h' : κ' ≤ μ.aux_sym_10912 fun ω => T ω = τ' (σ.aux_sym_4220 ω) ∧ G (σ.aux_sym_4220 ω) := by
    refine h.trans (aux_le_lem_139 μ hμ.1 fun ω hω hE => ?_)
    refine ⟨?_, (hG ω hω).2 hE.2⟩
    simp only [τ', T]
    rw [hF ω hω]
    exact hE.1
  have hsq := FinsetSumNs5.aux_le_lem_4613 μ σ.aux_sym_4220 T τ' G hμ hκ' h'
  refine hsq.trans (aux_le_lem_139 _ (aux_le_lem_2722 μ hμ σ.aux_sym_4220) fun x hx hE => ?_)
  have hx' : x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp := by
    simp only [aux_sym_4778.aux_decl_2, mem_filter, mem_product] at hx
    exact hx.1
  refine ⟨(hG x.1 hx'.1).1 hE.2, ?_⟩
  have hc0 : x.1.2.2 ≠ 0 := fun h0 => h_step_30890 (h0 ▸ (hsupp _ hx'.1).2.2)
  obtain ⟨hl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hE.1
  have hmem : x.2.2.2 ∈ auxDef_1106 q (lift Δ + aux_sym_217 q m Δ x.1.2.2) x.1.2.2 := by
    rw [hs]
    simp [auxDef_1106]
  exact aux_le_lem_905 q m hΔ hc0 hmem

end AuxNs3019.AuxNs6261.NumberFieldFinsetNs4
