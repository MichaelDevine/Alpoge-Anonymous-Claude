module
public import Proofs.Measure.MeasureGaloisNumberField335
public import Proofs.Ideal.IdealRingHomZmodLt
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.ZMod.ZmodFinsetCard35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs589
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

theorem aux_eq_lem_1790 {K : Type} [Field K] (W : AuxStruct53 K) {A Γ Γ' Δ : Type} (f : A → Γ) (g : A → Δ)
    (hfg : Setoid.ker f = Setoid.ker g) (φ : Γ → Γ') (hφ : Function.Injective φ) (Y : aux_sym_1797 → A) :
    aux_sym_9505 W (fun o => φ (f (Y o))) = aux_sym_9505 W (fun o => g (Y o)) := by
  have hk : ∀ x y : A, f x = f y ↔ g x = g y := fun x y => Setoid.ext_iff.mp hfg x y
  apply aux_eq_lem_12077
  · intro o o' h
    exact congrArg φ ((hk (Y o) (Y o')).mpr h)
  · intro o o' h
    exact (hk (Y o) (Y o')).mp (hφ h)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) {X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753}

open Classical in
theorem ideal_finset_eq_lem_7 (hX : AuxNs2909 fun o i => X i o) {p : aux_sym_360 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    aux_sym_4518 Finset.univ (fun i : κ × Fin D.N => (D.aux_sym_4639 i.1 p).toNNReal • aux_sym_9505 w.W (fun o =>
      (Ideal.Quotient.mk (D.aux_sym_7517 p) (w.algHomDef_175 D.σ (X i) o), auxDef_12181 (D.Ω i.1) (X i o), ()))) = D.auxDef_9225 X p := by
  classical
  have hm0 : w.m0 ≠ 0 := w.fld_2853.fld_2322.ne'
  haveI : NeZero w.m0 := ⟨hm0⟩
  have h_step_290 : ∀ α, aux_sym_3147 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.fld_1219 α]; simp only [aux_sym_7425.M, aux_sym_7425.N₀, mul_assoc]
  have h_step_45410 : ∀ α, w.m0 * D.M α * D.v₁ ≠ 0 := fun α => by rw [← h_step_290 α]; exact NeZero.ne _
  have h_step_13625 : ∀ i : κ × Fin D.N, NeZero (D.M i.1) ∧ NeZero D.v₁ ∧ NeZero (D.v' i.1) := fun i => by
    have h := h_step_45410 i.1
    refine ⟨⟨fun h' => h (by rw [h', mul_zero, zero_mul])⟩, ⟨fun h' => h (by rw [h', mul_zero])⟩,
      ⟨fun h' => NeZero.ne aux_sym_9753 (by rw [D.fld_713 i.1, h', mul_zero])⟩⟩
  have hσ' : ∀ j, w.aux_decl_33 D.σ j = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv (w.aux_decl_33 1 j) := fun j => by
    simp only [Ext.aux_decl_33, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, MulSemiringAction.toAlgEquiv_apply,
      one_smul]
    rfl
  by_cases hPs : p ∈ D.Ps
  · have aux_sym_2720 := D.fld_2683 p hPs
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h
      rw [CharP.cast_eq_zero_iff (aux_sym_7243 p.1.P) (p.1.P : ℕ)] at h
      have hle : ((p.1.P : ℕ) : ℝ) ≤ (w.m0 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
      linarith [w.fld_2853.fld_754, aux_sym_2720.2.1]
    have e1 : ∀ i : κ × Fin D.N, aux_sym_9505 w.W (fun o =>
        (Ideal.Quotient.mk (D.aux_sym_7517 p) (w.algHomDef_175 D.σ (X i) o), auxDef_12181 (D.Ω i.1) (X i o), ())) =
          aux_sym_9505 w.W (D.auxDef_8531 X p i) := by
      intro i
      haveI := (h_step_13625 i).1; haveI := (h_step_13625 i).2.1; haveI := (h_step_13625 i).2.2
      exact aux_eq_lem_1790 w.W (idealDef_11 (w.aux_decl_33 D.σ) (D.aux_sym_7517 p) w.m0 (D.M i.1) (q := aux_sym_9753))
        (fun x : aux_sym_8728 w.D aux_sym_9753 => (p.1.ι (aux_sym_1850 (w.aux_decl_33 1) (zmodDef_208 w.m0 (D.M i.1) x)),
          auxDef_7646 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (of_ideal_ring_hom_lem_22 (aux_sym_3147 := aux_sym_3147 i.1) (h_step_290 i.1) (D.fld_713 i.1) (w.aux_decl_33 1) (w.aux_decl_33 D.σ) _ hσ' p.1.ι hι
          (fun a => aux_sym_2720.1 a) (by simp only [aux_sym_7425.aux_sym_7517, if_pos hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    unfold aux_sym_7425.auxDef_9225
    rw [if_pos hPs]
    simp only [aux_sym_4646]
    congr 1
    funext i
    rw [e1 i]
    simp only [aux_sym_7425.aux_sym_4639, if_pos hPs]
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.mp hp).resolve_left hPs
    have e2 : ∀ i : κ × Fin D.N, aux_sym_9505 w.W (fun o =>
        (Ideal.Quotient.mk (D.aux_sym_7517 p) (w.algHomDef_175 D.σ (X i) o), auxDef_12181 (D.Ω i.1) (X i o), ())) =
          aux_sym_9505 w.W (D.auxDef_7190 X i) := by
      intro i
      haveI := (h_step_13625 i).1; haveI := (h_step_13625 i).2.1; haveI := (h_step_13625 i).2.2
      exact aux_eq_lem_1790 w.W (idealDef_11 (w.aux_decl_33 D.σ) (D.aux_sym_7517 p) w.m0 (D.M i.1) (q := aux_sym_9753))
        (fun x : aux_sym_8728 w.D aux_sym_9753 => (zmodDef_268 (w.aux_decl_33 1) D.N₀ (aux_sym_1850 (w.aux_decl_33 1) (zmodDef_208 w.m0 (D.M i.1) x)),
          auxDef_7646 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (of_ideal_ring_hom_lem_21 (aux_sym_3147 := aux_sym_3147 i.1) (h_step_290 i.1) (D.fld_713 i.1) (w.aux_decl_33 1) (w.aux_decl_33 D.σ) _ hσ'
          (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp only [aux_sym_7425.aux_sym_7517, if_neg hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    have hU := aux_iff_lem_1763.mp hX
    have h_step_23585 : AuxNs2970 (D.auxDef_7190 X) := aux_lem_30452 hU.2 (fun i (x : aux_sym_8728 w.D aux_sym_9753) =>
      (zmodDef_268 (w.aux_decl_33 1) D.N₀ (aux_sym_1850 (w.aux_decl_33 1) (zmodDef_208 w.m0 (D.M i.1) x)), auxDef_7646 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
    have h_step_46249 : ∀ i, Loc (D.auxDef_7190 X i) := h_step_23585.1
    unfold aux_sym_7425.auxDef_9225
    rw [if_neg hPs, aux_sym_7425.aux_sym_3981, ← aux_eq_lem_4154 w.W h_step_23585 h_step_46249, ← eq_of_nnreal_lem_318]
    simp only [aux_sym_4646]
    congr 1
    funext i
    rw [e2 i]
    simp only [aux_sym_7425.aux_sym_4639, if_neg hPs, if_pos hP2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

end aux_sym_9833.Field.AuxNs305.AuxNs589
