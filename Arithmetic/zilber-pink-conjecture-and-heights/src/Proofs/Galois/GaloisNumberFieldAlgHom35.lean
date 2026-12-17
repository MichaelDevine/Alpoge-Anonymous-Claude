module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.ZMod.ZmodExpNnrealLe2
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.Galois.GaloisNumberFieldAlgHom39

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.aux_sym_8696
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_nnreal_lem_387 (w : AuxNs1686 L) (sc : AuxStruct286) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, AuxNs5949 sc.n (a k)) {V : σ → aux_sym_1797 → 𝓞 L} {x : w.W.M.F} (h : w.AuxNs6522 sc a V x) :
    w.AuxNs6522 sc (fun t : τ × (L ≃ₐ[ℚ] L) => a (e t.1, t.2)) (fun t => V (e t)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, AuxNs26.AuxNs6603.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨h_step_50981, h_step_36968⟩ := hE
  let e' : τ × (L ≃ₐ[ℚ] L) ≃ σ × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e (Equiv.refl _)
  have h_step_42058 : AuxNs2909 fun o k => E (e'.symm k) o := AuxNs2909.aux_sym_89 (by convert h_step_50981) e'.symm.injective
  have hp' : ∀ α τ', aux_sym_297 (fun o => E (e'.symm (α, τ')) o ≠ w.aux_sym_3555 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := h_step_36968 (e.symm α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert h_step_42058, hp'⟩
  have hb := aux_sym_9833.aux_sym_8696.finset_of_zmod_nnreal_lem_2 w.aux_sym_345 P sc.n e' ha h_step_42058
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (aux_sym_4518 Finset.univ fun t : τ × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P sc.n (a (e t.1, t.2)) (E t)) =
      aux_sym_4518 Finset.univ fun k => w.aux_sym_345.aux_decl_194 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.aux_sym_27 P x)) hb').le.trans hd

theorem aux_le_lem_6599 (w : AuxNs1686 L) (aux_sym_5829 : L ≃ₐ[ℚ] L) {aux_sym_2186 aux_sym_1177 : ℕ} [NeZero aux_sym_2186] [NeZero aux_sym_1177]
    {X : aux_sym_1797 → aux_sym_8728 w.D aux_sym_2186} {Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_1177} (h : AuxNs2909 (aux_sym_352 X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 * NumberField.house (π : L) * aux_sym_1177 ≤ τ * aux_sym_2186) :
    aux_sym_297 (fun ω => w.algHomDef_175 1 (w.auxDef_6287 aux_sym_5829 X fun o => -(π * w.algHomDef_175 aux_sym_5829 Y o)) ω ≠
      w.algHomDef_175 1 X ω + (aux_sym_5829⁻¹ • (-π)) * w.algHomDef_175 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := aux_sym_3104.1 h
  have hb := w.fld_2853.of_galois_number_field_lem_11 aux_sym_5829
  set t : aux_sym_1797 → 𝓞 L := fun o => -(π * w.algHomDef_175 aux_sym_5829 Y o) with h_step_26333
  have hi : Indep X t :=
    hXY.mono (aux_sym_1069.aux_lem_22342 X)
      (aux_sym_1069.aux_lem_24822 Y (fun y => -(π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) y)))
  have hc0 : 0 ≤ w.aux_sym_9065 ^ 3 * NumberField.house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) (NumberField.house_nonneg _)
  have hB : ∀ o, finsetDef_86 (w.aux_decl_33 aux_sym_5829) (t o) ≤ ⌊w.aux_sym_9065 ^ 3 * NumberField.house (π : L) * aux_sym_1177⌋₊ := by
    intro o
    apply Nat.le_floor
    have hneg : finsetDef_86 (w.aux_decl_33 aux_sym_5829) (t o) = finsetDef_86 (w.aux_decl_33 aux_sym_5829) (π * w.algHomDef_175 aux_sym_5829 Y o) := by
      simp [h_step_26333, finsetDef_86, map_neg, Int.natAbs_neg]
    rw [hneg]
    refine (hb.number_field_le_lem_8 π _).trans ?_
    have hY : (finsetDef_86 (w.aux_decl_33 aux_sym_5829) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (Y o)) : ℝ) ≤ aux_sym_1177 := by
      exact_mod_cast (aux_lt_lem_1163 (w.aux_decl_33 aux_sym_5829) (Y o)).le
    exact mul_le_mul_of_nonneg_left hY hc0
  have hw := card_le_lem_85 (w.aux_decl_33 aux_sym_5829) hX hi hB
  have hsub : ∀ ω, (w.algHomDef_175 1 (w.auxDef_6287 aux_sym_5829 X t) ω ≠ w.algHomDef_175 1 X ω + (aux_sym_5829⁻¹ • (-π)) * w.algHomDef_175 1 Y ω) →
      aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (auxDef_3892 (w.aux_decl_33 aux_sym_5829) (X ω) (t ω)) ≠ aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (X ω) + t ω := by
    intro ω aux_sym_8036 heq
    apply aux_sym_8036
    have h1 : w.algHomDef_175 aux_sym_5829 (w.auxDef_6287 aux_sym_5829 X t) ω = w.algHomDef_175 aux_sym_5829 X ω + t ω := heq
    rw [w.eq_of_alg_hom_lem_149 aux_sym_5829, w.eq_of_alg_hom_lem_149 aux_sym_5829 X] at h1
    have h2 := congrArg (fun z => aux_sym_5829⁻¹ • z) h1
    simp only [inv_smul_smul, smul_add] at h2
    rw [h2, h_step_26333]
    simp only [w.eq_of_alg_hom_lem_149 aux_sym_5829 Y, smul_neg, smul_mul', inv_smul_smul, neg_mul]
  refine (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 hsub).trans (hw.trans ?_)
  have hq : (0 : ℝ) < aux_sym_2186 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_2186)
  have hfl : (⌊w.aux_sym_9065 ^ 3 * NumberField.house (π : L) * aux_sym_1177⌋₊ : ℝ) ≤ w.aux_sym_9065 ^ 3 * NumberField.house (π : L) * aux_sym_1177 :=
    Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg _))
  rw [div_le_iff₀ hq]
  have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hfl hD]

def finsetDef_337 (w : AuxNs1686 L) (aux_sym_5829 : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {aux_sym_2186 aux_sym_1177 : σ → ℕ}
    (A : Finset σ) (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_1177 α)) :
    ∀ k : σ ⊕ σ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_9833.aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k)
  | .inl β => if β ∈ A then w.auxDef_6287 aux_sym_5829 (U β) (fun o => -(π * w.algHomDef_175 aux_sym_5829 (aux_sym_3093 β) o)) else U β
  | .inr β => aux_sym_3093 β

end aux_sym_9833.Field.AuxNs305.aux_sym_8696
