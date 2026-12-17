module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
import Proofs.NumberField.NumberFieldValuationMatrix3
import Proofs.NumberField.NumberFieldValuationMvpoly15
import Proofs.Weierstrass.WeierstrassNumberFieldRingHomEqZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe3
import Proofs.NumberField.NumberFieldMatrixFinrankLe18
import Proofs.NumberField.NumberFieldPlacePolyEq2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical
private lemma le_of_number_field_lem_98 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : 0 ≤ aux_sym_7900 w x) : w.valuation L x ≤ 1 := by
  have h' : WithZero.log (w.valuation L x) ≤ 0 := by
    unfold aux_sym_7900 at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

private lemma aux_lt_lem_43 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (hx : x ≠ 0) (h : w.valuation L x < 1) :
    0 < aux_sym_7900 w x := by
  have aux_sym_6589 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (w.valuation L x) < 0 :=
    (WithZero.log_lt_iff_lt_exp aux_sym_6589).2 (by simpa using h)
  unfold aux_sym_7900
  omega

private lemma aux_eq_lem_83 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {x : F} (hx : IntermediateField.adjoin ℚ {x} = ⊤) {a b : F →+* L} (h : a x = b x) : a = b := by
  let e := (IntermediateField.topEquiv (F := ℚ) (E := F)).toAlgHom
  have key : a.toRatAlgHom.comp e = b.toRatAlgHom.comp e := by
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ hx.symm ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h
  ext y
  exact congrArg (fun φ => φ ⟨y, IntermediateField.mem_top⟩) key

private lemma le_of_intermediate_field_number_field_lem_2 {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l d : ℕ} (hl : l.Prime) (hE : finrank ℚ E ≤ d ^ 2) (hd : 0 < d)
    {y : L} (hy : y ∈ E) (hpos : 0 < aux_sym_7900 w y) :
    (aux_sym_7900 w (l : L) : ℝ) / d ^ 2 ≤ aux_sym_7900 w y := by
  have h1 : (aux_sym_7900 w (l : L) : ℝ) ≤ (finrank ℚ E : ℝ) * aux_sym_7900 w y := by
    exact_mod_cast finrank_le_of_intermediate_field_number_field_lem E hl hy hpos
  have h2 : (finrank ℚ E : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hE
  have h3 : (0 : ℝ) < aux_sym_7900 w y := by exact_mod_cast hpos
  have aux_sym_5488 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ aux_sym_5488]
  nlinarith
theorem finrank_ideal_le_of_weierstrass_lem_5 (h_step_30293 : numberFieldMatrixDetDef_8) {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (f : Frame W p L) (hW : weierstrassIntermediateFieldNumberFieldDef W p) (hd : finrank ℚ F ≤ d) (hp : 10 ^ 40 ≤ p)
    {a b : F →+* L} (hab : a ≠ b) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_step_38366 : matrixZmodDef_4 ψ (f.τ a) (f.τ b)) (Z : Finset (HeightOneSpectrum (𝓞 L)))
    (r : HeightOneSpectrum (𝓞 L) → ℕ)
    (aux_sym_5944 : ∀ w ∈ Z, (r w).Prime ∧ w.valuation L (r w : L) < 1 ∧ aux_sym_7900 w (6 * p : L) = 0 ∧
      0 ≤ aux_sym_7900 w (a (aux_sym_4971 W)) ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a = b ∧
          ((f.S s a).adjugate * ψ).trace = 0) :
    (∑ w ∈ Z, (aux_sym_7900 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      16 * 10 ^ 30 * d ^ 2 * (2 * ht (aux_sym_4971 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hΔ, aux_sym_7610, hadj, -⟩ := hW
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have aux_sym_6653 : 0 < d := hF.trans_le hd
  have h_step_55963 : finrank ℚ F ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hj0 := ne_zero_of_weierstrass_number_field_lem_2 hΔ aux_sym_7610
  have h_step_30919 := ne_of_weierstrass_number_field_lem hΔ aux_sym_7610
  have h_step_43328 : a (aux_sym_4971 W) ≠ 0 := (map_ne_zero a).2 hj0
  have h_step_2271 : a (aux_sym_4971 W) ≠ 1728 := by
    intro h
    apply h_step_30919
    apply a.injective
    rw [h, map_ofNat]
  have h_step_51959 : b (aux_sym_4971 W) ≠ 0 := (map_ne_zero b).2 hj0
  have h_step_33941 : b (aux_sym_4971 W) ≠ 1728 := by
    intro h
    apply h_step_30919
    apply b.injective
    rw [h, map_ofNat]
  have hab' : a (aux_sym_4971 W) ≠ b (aux_sym_4971 W) := fun h => hab (aux_eq_lem_83 hadj h)
  have hG := h_step_30293 L f.ι p ![f.τ a, f.τ b] ![a (aux_sym_4971 W), b (aux_sym_4971 W)] ![f.ξ a, f.ξ b] ψ Z
    (fun w => (aux_sym_7900 w (r w : L) : ℝ) / d ^ 2) hp ?_ hab' hψ h_step_38366 ?_
  rotate_left
  · intro i
    fin_cases i
    · exact ⟨f.invariant a, h_step_43328, h_step_2271, f.fld_2317 a⟩
    · exact ⟨f.invariant b, h_step_51959, h_step_33941, f.fld_2317 b⟩
  · intro w hw
    obtain ⟨hr, hrv, aux_sym_10106, h_step_26083, s, hs, hcomp, aux_sym_6778⟩ := aux_sym_5944 w hw
    obtain ⟨E, h_step_52434, h_step_36039, hE⟩ := intermediate_field_finrank_le_of_number_field_lem_3 a b (aux_sym_4971 W)
    have h_step_24047 : finrank ℚ E ≤ d ^ 2 := hE.trans h_step_55963
    have hbs : b (aux_sym_4971 W) = s (a (aux_sym_4971 W)) := by rw [← hcomp]; rfl
    have hint : w.valuation L (a (aux_sym_4971 W)) ≤ 1 := le_of_number_field_lem_98 h_step_26083
    have hpos : 0 < aux_sym_7900 w (a (aux_sym_4971 W) - b (aux_sym_4971 W)) := by
      refine aux_lt_lem_43 (sub_ne_zero.2 hab') ?_
      rw [← Valuation.map_neg, neg_sub, hbs]
      exact hs _ hint
    refine ⟨aux_sym_10106, h_step_26083, ?_, ?_, ?_, ⟨f.S s a, ?_, aux_sym_6778, ?_⟩⟩
    · have := aux_lt_lem_976 (L := L) hr.ne_zero hrv
      have : (0 : ℝ) < aux_sym_7900 w (r w : L) := by exact_mod_cast this
      positivity
    · exact le_of_intermediate_field_number_field_lem_2 E hr h_step_24047 aux_sym_6653 (sub_mem h_step_52434 h_step_36039) hpos
    · intro c hc hcpos
      have h_step_34580 : c ∈ E := by
        rcases hc with rfl | rfl
        · exact zero_mem E
        · simp
      exact le_of_intermediate_field_number_field_lem_2 E hr h_step_24047 aux_sym_6653 (sub_mem h_step_52434 h_step_34580) hcpos
    · exact eq_of_number_field_alg_hom_lem_8 f.root aux_sym_10106 hs (f.det s a)
    · intro k v aux_sym_6589
      have hact := f.aux_sym_10310 s a k v
      rw [hcomp] at hact
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hact]
      exact hs _ (le_of_number_field_ring_hom_lem_5 f.ι f.root aux_sym_10106 (f.invariant a) h_step_26083 aux_sym_6589
        (f.fld_2317 a k v))
  have aux_sym_7163 : ht (a (aux_sym_4971 W)) = ht (aux_sym_4971 W) := by
    let := a.toAlgebra
    exact alg_hom_eq_of_number_field_lem_2 (aux_sym_4971 W)
  have aux_sym_8993 : ht (b (aux_sym_4971 W)) = ht (aux_sym_4971 W) := by
    let := b.toAlgebra
    exact alg_hom_eq_of_number_field_lem_2 (aux_sym_4971 W)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_7163, aux_sym_8993] at hG
  set h_step_20781 := ∑ w ∈ Z, (aux_sym_7900 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) with h_step_14414
  have hsum : ∑ w ∈ Z, (aux_sym_7900 w (r w : L) : ℝ) / d ^ 2 * log (Ideal.absNorm w.asIdeal) =
      h_step_20781 / d ^ 2 := by
    rw [h_step_14414, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsum] at hG
  have hP : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have key : h_step_20781 / finrank ℚ L = (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (h_step_20781 / d ^ 2) / finrank ℚ L *
      (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by
    field_simp
  rw [key]
  calc _ ≤ 4 * 10 ^ 30 * (ht (aux_sym_4971 W) + ht (aux_sym_4971 W) + log p ^ 3) *
        (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

end AuxNs3019.AuxNs273
