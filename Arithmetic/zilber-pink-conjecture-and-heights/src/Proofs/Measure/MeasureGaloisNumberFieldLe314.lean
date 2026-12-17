module
public import Proofs.Measure.MeasureGaloisNumberField360
public import Proofs.General.CardExists2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1511
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_of_alg_hom_lem_5 {w : AuxNs1686 L} {c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.AuxNs421 N) {X : aux_sym_1797 → aux_sym_8728 w.D N} (hX : AuxNs2909 X) :
    ∃ (m : ℕ) (R : aux_sym_1797 → Fin m), AuxNs2909 R ∧ Indep (auxDef_7175 p X) R ∧
      Setoid.ker (aux_sym_352 (auxDef_7175 p X) R) = Setoid.ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ Fintype.card w.D := by
  classical
  have hPN : (p.1.P : ℕ) ∣ N := by
    obtain ⟨k, hk⟩ := K.fld_1039
    have aux_sym_6142 : k ≠ 0 := by
      rintro rfl
      rw [hk, pow_zero] at hΓ
      exact lt_irrefl _ hΓ
    have h1 : (p.1.P : ℕ) ∣ K.Γ := by
      rw [hk]
      exact dvd_pow_self _ aux_sym_6142
    exact h1.trans ((dvd_pow_self _ two_ne_zero).trans hN.2.1)
  let φ : aux_sym_8728 w.D N →+ aux_sym_7243 p.1.P :=
    { toFun := fun x => ∑ c, ZMod.castHom hPN (aux_sym_7243 p.1.P) (x c) * p.1.ι (w.aux_decl_33 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, auxDef_7175 p X o = φ (X o) := by
    intro o
    simp only [auxDef_7175, AuxNs1686.algHomDef_175, aux_sym_1850, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : aux_sym_8728 w.D N →+ φ.range := φ.rangeRestrict
  let E : aux_sym_1797 → φ.range := fun o => f (X o)
  have hE : AuxNs2909 E := hX.comp (aux_lem_30302 f φ.rangeRestrict_surjective)
  have h_step_15341 : ∀ o, auxDef_7175 p X o = (E o : aux_sym_7243 p.1.P) := fun o => hcap o
  have h_step_5971 : 0 < Fintype.card (aux_sym_8728 w.D N) := Fintype.card_pos_iff.2 ⟨X (Classical.arbitrary aux_sym_1797)⟩
  have h_step_4067 : 0 < Fintype.card φ.range := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary aux_sym_1797)⟩
  have h_step_23817 : ∀ d, Fintype.card {a // f a = d} * Fintype.card φ.range = Fintype.card (aux_sym_8728 w.D N) := by
    intro d
    have h1 : aux_sym_297 (fun ω => E ω = d) = 1 / Fintype.card φ.range := hE.2 d
    rw [aux_eq_lem_2616 hX (fun a => f a = d), aux_sym_10343.aux_sym_297] at h1
    rw [Fintype.card_subtype]
    have h_step_30608 : (0 : ℝ) < Fintype.card (aux_sym_8728 w.D N) := by exact_mod_cast h_step_5971
    have h_step_52902 : (0 : ℝ) < Fintype.card φ.range := by exact_mod_cast h_step_4067
    rw [div_eq_div_iff h_step_30608.ne' h_step_52902.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := Fintype.card (aux_sym_8728 w.D N) / Fintype.card φ.range with h_step_20199
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left h_step_4067.ne' (h_step_23817 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : aux_sym_8728 w.D N ≃ φ.range × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  set R : aux_sym_1797 → Fin m := fun ω => (Φ (X ω)).2 with h_step_40938
  have hp : aux_sym_352 E R = fun ω => Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : AuxNs2909 (aux_sym_352 E R) := by
    rw [hp]
    exact aux_sym_1069.aux_lem_17925 hX Φ
  obtain ⟨-, hR, h_step_6700⟩ := aux_sym_3104.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine h_step_6700.mono ?_ (aux_lem_22342 R)
    intro ω ω' h
    rw [h_step_15341, h_step_15341, h]
  · ext ω ω'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      simp only [aux_sym_352, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [h_step_15341, h_step_15341] at this
      exact this
    · intro h
      simp only [aux_sym_352, Prod.mk.injEq]
      exact ⟨by rw [h_step_15341, h_step_15341]; simp only [E, h], by simp only [h_step_40938, h]⟩
  · have h1 : m ≤ Fintype.card (aux_sym_8728 w.D N) := Nat.div_le_self _ _
    have h2 : Fintype.card (aux_sym_8728 w.D N) = N ^ Fintype.card w.D := by
      rw [Fintype.card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1511
