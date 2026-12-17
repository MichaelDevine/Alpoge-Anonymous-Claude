module
public import Proofs.Derivation.DerivationMvpolyMatrix27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464

namespace AuxNs5464

theorem eq_zero_of_derivation_submodule_lem {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

theorem sum_ne_zero_of_derivation_ring_hom_lem {K L : Type} [Field K] [CharZero K] [Field L] (ι : K →+* L) (wronskian : AuxNs192)
    {r : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (hx : derivationSumDef_11 v x) (y : τ → L) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), ∑ b, y b * ι (aux_sym_133 (v ∘ a) (x b)) ≠ 0 := by
  obtain ⟨m, a, aux_sym_6395⟩ := wronskian K r τ v x hx
  set M : Matrix τ τ K := Matrix.of fun b l => aux_sym_133 (v ∘ a b) (x l) with h_step_20107
  have hM : (ι.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero ι).mpr aux_sym_6395
  have aux_sym_8036 : Matrix.mulVec (ι.mapMatrix M) y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp aux_sym_8036
  refine ⟨m b, a b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, h_step_20107, Matrix.of_apply,
    Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end AuxNs5464

theorem aux_lem_7317 : auxDef_10507 := by
  intro commuting span wronskian independent small order 𝒮 X Φ r v lam aux_sym_6910 hΦ aux_sym_6589 h_step_54498
  by_contra hno
  obtain ⟨v', h_step_31574, h_step_26873, hcomm⟩ := commuting 𝒮 X r v aux_sym_6589
  have h_step_8847 : ∀ Φ', X.AuxNs2493 Φ' → Φ ⊆ Φ' → X.derivationMatrixDetDef_15 Φ' v' (-lam) :=
    fun Φ' h₁ h₂ => span 𝒮 X Φ' r v v' (-lam) aux_sym_6589.1 h_step_26873 (h_step_54498 Φ' h₁ h₂)
  have h_step_37749 : ¬ X.derivationDef_68 v' := by
    rintro ⟨b, t, hb, ht, h_step_12634⟩
    refine hno ⟨b, t, hb, ht, fun a k => ?_⟩
    refine AuxNs5464.eq_zero_of_derivation_submodule_lem (s := Set.range v') ?_ ?_
    · rintro d ⟨c, rfl⟩
      exact h_step_12634 c k
    · rw [h_step_26873]
      exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨t, aux_sym_9449, hind⟩ := independent 𝒮 X r v' h_step_31574 h_step_37749
  obtain ⟨H, hH⟩ := order 𝒮 X (r + 1) t aux_sym_9449
  obtain ⟨k, y, hy0, h_step_54505, h_step_17180⟩ := small 𝒮 X r v' t (⌈H / lam⌉₊ + 1) h_step_31574 hcomm
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hy0 (funext fun b => (b 0).elim0))
  classical
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.ι (aux_sym_133 (v' ∘ a) (aux_decl_196 t b)) ≠ 0 :=
    AuxNs5464.sum_ne_zero_of_derivation_ring_hom_lem X.ι wronskian v' (aux_decl_196 t) (hind k) y hy0
  have hm : (Nat.find hex : ℝ) * lam ≤ k * H := hH Φ r k (Nat.find hex) v' lam y hΦ h_step_31574 h_step_8847 h_step_54505
    (fun j hj a => by
      by_contra h
      exact Nat.find_min hex hj ⟨a, h⟩)
    (Nat.find_spec hex)
  have h_step_5159 : (⌈H / lam⌉₊ + 1) * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (h_step_17180 _ (not_le.mp h) a)
  have h_step_12433 : ((⌈H / lam⌉₊ : ℝ) + 1) * k ≤ Nat.find hex := by exact_mod_cast h_step_5159
  have hA : H < ((⌈H / lam⌉₊ : ℝ) + 1) * lam := by
    have h := Nat.le_ceil (H / lam)
    rw [div_le_iff₀ aux_sym_6910] at h
    nlinarith
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right h_step_12433 aux_sym_6910.le, mul_lt_mul_of_pos_left hA h_step_53081]

end aux_sym_5167.V.aux_sym_6479.AuxNs5464
