module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.MvPolynomial.MvpolyPolyMatrix127
public import Proofs.Matrix.MatrixRingHomZmodEq8
public import Proofs.Matrix.MatrixRingHomSubring2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem det_eq_lem_14 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem eq_of_ring_hom_subfield_lem (h_step_19722 : mvpolyPolyRingHomDef) (h_step_52469 : complexDef_59) (aux_sym_5952 : complexDef_569)
    {p : ℕ} [Fact p.Prime] {A r : ℕ} {b : Fin r → ℍ → ℂ} {ι : Type}
    [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (γ : ι → ℕ → aux_sym_540 p)
    (c : Fin r → ι) (hfc : ∀ i, f (c i) = b i) (hsurj : ∀ a, ∃ i, c i = a)
    (aux_sym_4200 : ∀ a, AuxNs6518 p A (f a) fun k => (γ a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : aux_sym_540 p ≃+* aux_sym_540 p) (u : Equiv.Perm (Fin r)) (l : ι ≃ ι)
    (hl : ∀ a k, σ (γ a k) = γ (l a) k)
    (hlc : ∀ i, l (c i) = c (u i)) (E : Subfield ℂ) (hE : ∀ x ∈ aux_sym_540 p, x ∈ E)
    (s : E →+* ℂ) (hs : ∀ x (hx : x ∈ aux_sym_540 p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ : ℍ) (hb : ∀ i, b i τ₀ ∈ E) (hj : aux_sym_10519 τ₀ ∈ E) :
    ∃ (τ' : ℍ) (g : SL(2, ℤ)), aux_sym_10519 τ' = s ⟨aux_sym_10519 τ₀, hj⟩ ∧
      ∀ i (h : b i (g⁻¹ • τ₀) ∈ E), s ⟨b i (g⁻¹ • τ₀), h⟩ = b (u i) τ' := by
  have := Fintype.ofFinite ι
  have aux_sym_6589 : ∀ a, f a τ₀ ∈ E := by
    intro a
    obtain ⟨i, rfl⟩ := hsurj a
    rw [hfc]
    exact hb i
  obtain ⟨τ', hτ'⟩ := aux_sym_5952.1 (s ⟨aux_sym_10519 τ₀, hj⟩)
  obtain ⟨g, hg⟩ :=
    eq_of_ring_hom_subfield_lem_2 h_step_19722 h_step_52469 f γ A aux_sym_4200 hinv σ l hl E hE s hs τ₀ τ' aux_sym_6589 hj hτ'
  refine ⟨τ', g, hτ', fun i h => ?_⟩
  have e₁ : f (g • c i) τ₀ = b i (g⁻¹ • τ₀) := by
    rw [← hfc i, ← hinv g (c i) (g⁻¹ • τ₀), smul_inv_smul]
  rw [← hfc (u i), ← hlc, ← hg (c i)]
  exact congrArg s (Subtype.ext e₁.symm)

theorem AuxNs1031.matrix_det_eq_of_ring_hom_lem_2 (h_step_19722 : mvpolyPolyRingHomDef) (h_step_52469 : complexDef_59) (aux_sym_5952 : complexDef_569)
    {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hcyc : ∀ x ∈ aux_sym_540 p, x ∈ ι.fieldRange) (hL : AuxNs1031 t N A r b β n m R)
    (τ₁ τ₂ : ℍ) (hb : ∀ i, b i τ₁ ∈ ι.fieldRange ∧ b i τ₂ ∈ ι.fieldRange) (j₁ j₂ : L)
    (hj₁ : ι j₁ = aux_sym_10519 τ₁) (hj₂ : ι j₂ = aux_sym_10519 τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (σ : L →+* ℂ) :
    ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁' τ₂' : ℍ), ψ'.det = t ∧ aux_sym_10519 τ₁' = σ j₁ ∧
      aux_sym_10519 τ₂' = σ j₂ ∧ σ ρ = R ψ' τ₁' τ₂' := by
  let s : ι.fieldRange →+* ℂ := σ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom
  have h_step_34743 : ∀ (x : L) (h : ι x ∈ ι.fieldRange), s ⟨ι x, h⟩ = σ x := by
    intro x h
    change σ (ι.rangeRestrictFieldEquiv.symm ⟨ι x, h⟩) = σ x
    congr 1
    apply ι.injective
    exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply ι _
  have h_step_2048 : ∀ (x : L) (z : ℂ) (hz : z ∈ ι.fieldRange), ι x = z → s ⟨z, hz⟩ = σ x := by
    rintro x z hz rfl
    exact h_step_34743 x hz
  obtain ⟨h_step_21984, h_step_34771⟩ := ring_hom_eq_of_subfield_complex_lem ι.fieldRange hcyc s
  obtain ⟨u, hu, h_step_50472⟩ := hL.twist h_step_21984
  obtain ⟨ι', _, _, f, γ, c, hfc, -, hsurj, aux_sym_4200, hinv, hrel⟩ := hL.aux_lem_31564
  obtain ⟨l, hl, hlc⟩ := hrel h_step_21984 u hu
  have h_step_26383 : aux_sym_10519 τ₁ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₁, hj₁⟩
  have h_step_47214 : aux_sym_10519 τ₂ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₂, hj₂⟩
  obtain ⟨τ₁', g₁, h_step_35889, hg₁⟩ := eq_of_ring_hom_subfield_lem h_step_19722 h_step_52469 aux_sym_5952 f γ c hfc hsurj
    aux_sym_4200 hinv h_step_21984 u l hl hlc ι.fieldRange hcyc s h_step_34771 τ₁ (fun i => (hb i).1) h_step_26383
  obtain ⟨τ₂', g₂, h_step_25644, hg₂⟩ := eq_of_ring_hom_subfield_lem h_step_19722 h_step_52469 aux_sym_5952 f γ c hfc hsurj
    aux_sym_4200 hinv h_step_21984 u l hl hlc ι.fieldRange hcyc s h_step_34771 τ₂ (fun i => (hb i).2) h_step_47214
  have hψ₁ : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [det_mul, det_eq_lem_14, hψ, mul_one]
  set h_step_45066 := (g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) with h_step_25732
  have hψs : h_step_45066.det = t := by
    rw [h_step_25732, det_mul, hψ₁, det_eq_lem_14, one_mul]
  have hR : R ψ τ₁ τ₂ = R h_step_45066 (g₁⁻¹ • τ₁) (g₂⁻¹ • τ₂) := by
    have e₁ := (hL.aux_sym_7223 ψ g₁ 1 (g₁⁻¹ • τ₁) τ₂ hψ).2
    have e₂ := (hL.aux_sym_7223 _ 1 g₂⁻¹ (g₁⁻¹ • τ₁) τ₂ hψ₁).1
    rw [smul_inv_smul] at e₁
    rw [e₁, ← e₂]
  obtain ⟨ψ', h_step_19196, hψ'⟩ := h_step_50472 h_step_45066 hψs
  refine ⟨ψ', τ₁', τ₂', h_step_19196, ?_, ?_, ?_⟩
  · rw [h_step_35889]
    exact h_step_2048 j₁ _ h_step_26383 hj₁
  · rw [h_step_25644]
    exact h_step_2048 j₂ _ h_step_47214 hj₂
  have hbx : ∀ (g : SL(2, ℤ)) (τ : ℍ), (∀ i, b i τ ∈ ι.fieldRange) →
      ∀ i, b i (g⁻¹ • τ) ∈ ι.fieldRange := by
    intro g τ h i
    obtain ⟨i', hi'⟩ := hL.fld_647 g⁻¹ i
    rw [hi']
    exact h i'
  have h_step_23522 := hbx g₁ τ₁ fun i => (hb i).1
  have h_step_55038 := hbx g₂ τ₂ fun i => (hb i).2
  choose μ hμ using fun i i' => RingHom.mem_fieldRange.1 (hcyc _ (m h_step_45066 i i').2)
  choose α₁ hα₁ using fun i => RingHom.mem_fieldRange.1 (h_step_23522 i)
  choose α₂ hα₂ using fun i => RingHom.mem_fieldRange.1 (h_step_55038 i)
  have key : (n : L) * ρ = ∑ i, ∑ i', μ i i' * α₁ i * α₂ i' := by
    apply ι.injective
    rw [map_mul, map_natCast, hρ, hR, hL.tensor h_step_45066 _ _ hψs]
    simp only [map_sum, map_mul, hμ, hα₁, hα₂]
  have h_step_53862 : ∀ i i', σ (μ i i') = h_step_21984 (m h_step_45066 i i') :=
    fun i i' => (h_step_2048 _ _ (hcyc _ (m h_step_45066 i i').2) (hμ i i')).symm.trans (h_step_34771 _ _)
  have h_step_25289 : ∀ i, σ (α₁ i) = b (u i) τ₁' :=
    fun i => (h_step_2048 _ _ (h_step_23522 i) (hα₁ i)).symm.trans (hg₁ i _)
  have h_step_19703 : ∀ i, σ (α₂ i) = b (u i) τ₂' :=
    fun i => (h_step_2048 _ _ (h_step_55038 i) (hα₂ i)).symm.trans (hg₂ i _)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
  apply mul_left_cancel₀ hn
  rw [hψ' τ₁' τ₂', ← map_natCast σ n, ← map_mul, key]
  simp only [map_sum, map_mul, h_step_53862, h_step_25289, h_step_19703]

end AuxNs3019
