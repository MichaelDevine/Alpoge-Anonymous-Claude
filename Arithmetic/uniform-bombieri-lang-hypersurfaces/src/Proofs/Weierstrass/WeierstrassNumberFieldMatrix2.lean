module
public import Proofs.NumberField.NumberFieldMatrixDetEq16
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixIff
public import Proofs.Weierstrass.WeierstrassComplex
public import Proofs.Weierstrass.WeierstrassMatrixZmodEqZero
public import Proofs.Matrix.MatrixZmodCard
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open WeierstrassCurve.Affine
open scoped MatrixGroups Classical

private noncomputable def complexDef_266 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by rw [inv_mul_cancel_left₀ hc]; exact l.2)⟩
  invFun l := ⟨c⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma eq_of_complex_lem_682 {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (n : ℕ) : L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (complexDef_266 L L' hc h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((c * l : ℂ) ^ n)⁻¹ = (c ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma weierstrass_eq_of_complex_lem_14 {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (complexDef_266 L L' hc h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (c * z - c * l) ^ 2 - 1 / (c * l) ^ 2 = (c ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma eq_of_weierstrass_zmod_lem_7 {V : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ}
    {σ : ℍ} (p : ℕ) (hΛ : weierstrassComplexDef_10 V Λ) (hc : c ≠ 0)
    (h_step_27084 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (aux_sym_2315 σ).lattice, z = c * ω) (u : Fin 2 → ZMod p) :
    zmodComplexDef_17 0 p u σ = V.c₄ * V.c₆ / V.Δ * (aux_sym_2585 V Λ (c * aux_sym_728 p u σ) + V.b₂ / 12) := by
  have h : ∀ z, z ∈ Λ.lattice ↔ c⁻¹ * z ∈ (aux_sym_2315 σ).lattice := fun z => by
    rw [h_step_27084]
    refine ⟨?_, fun hz => ⟨_, hz, (mul_inv_cancel_left₀ hc z).symm⟩⟩
    rintro ⟨ω, hω, rfl⟩
    rwa [inv_mul_cancel_left₀ hc]
  have hg₂ : Λ.g₂ = (c ^ 4)⁻¹ * (aux_sym_2315 σ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, eq_of_complex_lem_682 hc h]
    ring
  have hg₃ : Λ.g₃ = (c ^ 6)⁻¹ * (aux_sym_2315 σ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, eq_of_complex_lem_682 hc h]
    ring
  have h₄ : V.c₄ = (c ^ 4)⁻¹ * complexDef_157 σ := by
    have h₁ := hΛ.1
    rw [hg₂] at h₁
    rw [complexDef_157]
    linear_combination (-12 : ℂ) * h₁
  have h₆ : V.c₆ = (c ^ 6)⁻¹ * complexDef_214 σ := by
    have h₁ := hΛ.2
    rw [hg₃] at h₁
    rw [complexDef_214]
    linear_combination (-216 : ℂ) * h₁
  have hΔ : V.Δ = (c ^ 12)⁻¹ * complexDef_55 σ := by
    have hr := V.c_relation
    rw [h₄, h₆] at hr
    rw [complexDef_55]
    linear_combination (1 / 1728 : ℂ) * hr
  have hx : aux_sym_2585 V Λ (c * aux_sym_728 p u σ) + V.b₂ / 12 = (c ^ 2)⁻¹ * weierstrassZmodComplexDef p u σ := by
    rw [aux_sym_2585, sub_add_cancel, weierstrass_eq_of_complex_lem_14 hc h, weierstrassZmodComplexDef]
  have hk : (c ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  rw [h₄, h₆, hΔ, hx]
  rw [show (c ^ 4)⁻¹ * complexDef_157 σ * ((c ^ 6)⁻¹ * complexDef_214 σ) / ((c ^ 12)⁻¹ * complexDef_55 σ) *
      ((c ^ 2)⁻¹ * weierstrassZmodComplexDef p u σ) =
      (c ^ 12)⁻¹ * (complexDef_157 σ * complexDef_214 σ * weierstrassZmodComplexDef p u σ) / ((c ^ 12)⁻¹ * complexDef_55 σ) by ring,
    mul_div_mul_left _ _ hk]
  rfl

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem ring_hom_zmod_eq_of_alg_hom_lem_3 (f : Frame W p L) (hj : aux_sym_4971 W ≠ 0) (hj' : aux_sym_4971 W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (τ : ℂ ≃+* ℂ) (hτ : ∀ x, τ (f.ι x) = f.ι (s x))
    {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ : ℂ} (h_step_23900 : weierstrassComplexDef_10 (W.map (f.ι.comp a)) Λ₁) (hc₁ : c₁ ≠ 0)
    (h_step_40284 : ∀ z, z ∈ Λ₁.lattice ↔ ∃ ω ∈ (aux_sym_2315 (f.τ a)).lattice, z = c₁ * ω)
    (h_step_42910 : weierstrassComplexDef_10 (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂) (hc₂ : c₂ ≠ 0)
    (h_step_2093 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (aux_sym_2315 (f.τ ((s : L →+* L).comp a))).lattice, z = c₂ * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp ((s : L →+* L).comp a))) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      auxDef_8265 (τ : ℂ →+* ℂ) h (aux_sym_8733 (W.map (f.ι.comp a)) Λ₁ (c₁ * aux_sym_728 p v (f.τ a))) =
        aux_sym_8733 (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂
          (c₂ * aux_sym_728 p ((ε • f.S s a) *ᵥ v) (f.τ ((s : L →+* L).comp a))) := by
  set b := (s : L →+* L).comp a
  set h_step_55606 := W.map (f.ι.comp a)
  set aux_sym_1473 := W.map (f.ι.comp b) with h_step_39649
  have hF := aux_sym_6140
  obtain ⟨e₁, he₁, h_step_14869⟩ := zmod_eq_of_weierstrass_prime_lem (f.τ a) p h_step_23900 hc₁ h_step_40284
  obtain ⟨e₂, he₂, h_step_38919⟩ := zmod_eq_of_weierstrass_prime_lem (f.τ b) p h_step_42910 hc₂ h_step_2093
  have hΔ : W.Δ ≠ 0 := fun h₀ => hj (by simp [aux_sym_4971, h₀])
  have h₄ : W.c₄ ≠ 0 := fun h₀ => hj (by simp [aux_sym_4971, h₀])
  have h₆ : W.c₆ ≠ 0 := fun h₀ => hj' (by
    rw [aux_sym_4971, div_eq_iff hΔ]
    linear_combination (-1 : F) * W.c_relation + W.c₆ * h₀)
  have hK : aux_sym_1473.c₄ * aux_sym_1473.c₆ / aux_sym_1473.Δ ≠ 0 := by
    rw [h_step_39649, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
    exact div_ne_zero (mul_ne_zero ((map_ne_zero _).2 h₄) ((map_ne_zero _).2 h₆))
      ((map_ne_zero _).2 hΔ)
  have aux_sym_6395 : (f.S s a).det ≠ 0 := by
    intro h₀
    have h₁ := f.det s a
    rw [h₀, ZMod.val_zero, pow_zero] at h₁
    exact f.root.ne_one (Fact.out : p.Prime).one_lt (s.injective (h₁.trans (map_one s).symm))
  have hX : ∀ v, (τ : ℂ →+* ℂ) (aux_sym_2585 h_step_55606 Λ₁ (c₁ * aux_sym_728 p v (f.τ a))) =
      aux_sym_2585 aux_sym_1473 Λ₂ (c₂ * aux_sym_728 p (f.S s a *ᵥ v) (f.τ b)) := by
    intro v
    have key : τ (zmodComplexDef_17 0 p v (f.τ a)) = zmodComplexDef_17 0 p (f.S s a *ᵥ v) (f.τ b) := by
      rw [← f.fld_2317, hτ, f.aux_sym_10310, f.fld_2317]
    rw [eq_of_weierstrass_zmod_lem_7 p h_step_23900 hc₁ h_step_40284 v,
      eq_of_weierstrass_zmod_lem_7 p h_step_42910 hc₂ h_step_2093 (f.S s a *ᵥ v)] at key
    have hc₄ : τ h_step_55606.c₄ = aux_sym_1473.c₄ := by rw [← h]; exact (WeierstrassCurve.map_c₄ h_step_55606 (τ : ℂ →+* ℂ)).symm
    have h_step_48336 : τ h_step_55606.c₆ = aux_sym_1473.c₆ := by rw [← h]; exact (WeierstrassCurve.map_c₆ h_step_55606 (τ : ℂ →+* ℂ)).symm
    have hd : τ h_step_55606.Δ = aux_sym_1473.Δ := by rw [← h]; exact (WeierstrassCurve.map_Δ h_step_55606 (τ : ℂ →+* ℂ)).symm
    have hb₂ : τ h_step_55606.b₂ = aux_sym_1473.b₂ := by rw [← h]; exact (WeierstrassCurve.map_b₂ h_step_55606 (τ : ℂ →+* ℂ)).symm
    simp only [map_mul, map_div₀, map_add, map_ofNat, hc₄, h_step_48336, hd, hb₂] at key
    exact add_right_cancel (mul_left_cancel₀ hK key)
  have aux_sym_6094 : ∀ v, weierstrassMatrixZmodDef e₁ e₂ (auxDef_8265 (τ : ℂ →+* ℂ) h) *ᵥ v = f.S s a *ᵥ v ∨
      weierstrassMatrixZmodDef e₁ e₂ (auxDef_8265 (τ : ℂ →+* ℂ) h) *ᵥ v = -(f.S s a *ᵥ v) := by
    intro v
    by_cases aux_sym_6589 : v = 0
    · left
      simp [aux_sym_6589]
    refine Or.imp (fun e => he₂.1 e) (fun e => he₂.1 e) ?_
    rw [matrix_eq_of_zmod_lem_4 he₂, map_neg, h_step_14869, h_step_38919]
    have hza : c₁ * aux_sym_728 p v (f.τ a) ∉ Λ₁.lattice := by
      rw [← iff_of_complex_lem_109 hF h_step_23900, ← h_step_14869]
      exact fun h₀ => aux_sym_6589 (he₁.1 (h₀.trans (map_zero e₁).symm))
    have hzb : c₂ * aux_sym_728 p (f.S s a *ᵥ v) (f.τ b) ∉ Λ₂.lattice := by
      rw [← iff_of_complex_lem_109 hF h_step_42910, ← h_step_38919]
      exact fun h₀ => aux_sym_6589 (eq_zero_of_mulVec_eq_zero aux_sym_6395 (he₂.1 (h₀.trans (map_zero e₂).symm)))
    obtain ⟨hna, hPa⟩ := eq_of_complex_lem_283 hF h_step_23900 hza
    obtain ⟨hnb, hPb⟩ := eq_of_complex_lem_283 hF h_step_42910 hzb
    obtain ⟨h', aux_sym_5060⟩ := aux_eq_lem_948 (τ : ℂ →+* ℂ) h hna
    rw [hPa, hPb, aux_sym_5060, Point.neg_some]
    rcases Y_eq_of_X_eq h'.1 hnb.1 (hX v) with hy | hy
    · left
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
    · right
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
  obtain ⟨U, hU, hMU⟩ := aux_lem_8941 p {1, -1} (weierstrassMatrixZmodDef e₁ e₂
      (auxDef_8265 (τ : ℂ →+* ℂ) h)) (f.S s a) (by omega) (Finset.card_le_two.trans (by norm_num))
    fun v => (aux_sym_6094 v).elim (fun e => ⟨1, by simp, by simpa using e⟩)
      (fun e => ⟨-1, by simp, by simpa [neg_mulVec] using e⟩)
  have hε : ∀ ε : ZMod p, U = ε • 1 → ∀ v,
      auxDef_8265 (τ : ℂ →+* ℂ) h (aux_sym_8733 h_step_55606 Λ₁ (c₁ * aux_sym_728 p v (f.τ a))) =
        aux_sym_8733 aux_sym_1473 Λ₂ (c₂ * aux_sym_728 p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    intro ε hεU v
    rw [← h_step_14869, ← h_step_38919, ← matrix_eq_of_zmod_lem_4 he₂, hMU, hεU, smul_mul_assoc, one_mul]
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, Or.inl rfl, hε 1 (by rw [hU, one_smul])⟩
  · exact ⟨-1, Or.inr rfl, hε (-1) (by rw [Finset.mem_singleton.1 hU, neg_one_smul])⟩

end AuxNs3019.AuxNs273
