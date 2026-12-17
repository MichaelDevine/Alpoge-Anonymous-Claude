module
public import Proofs.Measure.MeasureGaloisNumberField284
public import Proofs.Measure.MeasureGaloisNumberField338
public import Proofs.Galois.GaloisNumberFieldAlgHom33
public import Proofs.Galois.GaloisNumberFieldDist19
public import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace MeasureGaloisNs192

theorem aux_sym_10174 (w : AuxNs1686 L) {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : w.W.M.F) := fun g _ => aux_sym_9332 g

theorem aux_sym_610 (w : AuxNs1686 L) : AuxNs3846 (0 : w.W.M.F) := by
  have h0 : AuxNs3846 (aux_sym_9505 w.W (fun _ : aux_sym_1797 => ())) := aux_lem_13361 ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.aux_lem_1820).2.2 0 _ h0
  rwa [aux_sym_10020.nnreal_eq_zero_lem_2] at this

theorem aux_lem_13750 (w : AuxNs1686 L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, AuxNs3846 (u i)) :
    AuxNs3846 (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => exact aux_sym_610 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.aux_lem_1820).2.1 _ _ (hu a) ih

theorem zmod_eq_lem_49 {m0 aux_sym_3147 q : ℕ} [NeZero aux_sym_3147] (hd : m0 ∣ aux_sym_3147) (x : ZMod q) :
    ((x.val : ℕ) : ZMod m0) = ((((x.val : ZMod aux_sym_3147)).val : ℕ) : ZMod m0) := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_mod]
  rw [Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

theorem aux_lem_16360 {D : Type} [Fintype D] {m0 M v₁ aux_sym_3147 q : ℕ} [NeZero aux_sym_3147] (hA : aux_sym_3147 = m0 * M * v₁)
    (Y : aux_sym_1797 → aux_sym_8728 D q) :
    auxDef_10189 (fun o => zmodDef_25 m0 M v₁ aux_sym_3147 (Y o)) (fun o => zmodDef_18 aux_sym_3147 (Y o)) := by
  intro o o' h
  have h' : zmodDef_18 aux_sym_3147 (Y o) = zmodDef_18 aux_sym_3147 (Y o') := h
  have hd : m0 ∣ aux_sym_3147 := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [zmodDef_25]
  refine Prod.ext (funext fun j => by simp only [h']) (funext fun j => ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [zmod_eq_lem_49 (aux_sym_3147 := aux_sym_3147) hd (Y o j), zmod_eq_lem_49 (aux_sym_3147 := aux_sym_3147) hd (Y o' j)]
  exact congrArg (fun t : ZMod aux_sym_3147 => ((t.val : ℕ) : ZMod m0)) (congrFun h' j)

end MeasureGaloisNs192

namespace AuxNs4346

theorem dist_le_lem_384 (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) {a : ℕ} (ha : 20 ≤ a) {s s₁ sU : AuxStruct286}
    (hs : auxDef_11449 D a s) (h₁ : auxDef_6478 s s₁) (hU : logCardDef_5 w s sU)
    (aux_sym_4873 : ∀ α, w.AuxNs3805 s₁ 1 (aux_sym_3147 α) (D.g.nnrealFinsetIndicatorDef_9 (D.iA α) (D.aux_sym_6470 α)))
    (JB : ∀ α, w.AuxNs3805 s D.σ aux_sym_9753 ((D.aux_sym_8806 α).nnrealFinsetIndicatorDef (D.iA α)))
    (h_step_9553 : ∀ α, w.AuxNs3805 s D.σ (aux_sym_3147 α) ((D.aux_sym_8806 α).nnrealFinsetIndicatorDef (D.iA α)))
    (J : ∀ α, w.AuxNs3532 s (D.M α) (fun τ' => (algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').aux_sym_3831))
    (α : κ) (Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) (hY : AuxNs2909 Y) :
    dist ((((aux_sym_4873 α).Y (fun o => zmodDef_18 (aux_sym_3147 α) (Y o))) ⊞₂ ((JB α).Y Y ⊞₂
        aux_sym_9505 w.W (fun o => auxDef_9061 (aux_sym_3147 α) (D.v' α) (Y o)))) ⊞₂ aux_sym_9505 w.W (fun o => zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) (Y o)))
      (w.aux_sym_8035 (J α) (fun o => zmodDef_208 w.m0 (D.M α) (Y o)) ⊞₂
        aux_sym_9505 w.W (fun o => auxDef_7646 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))) ≤ 50 * s.e + 50 * sU.e := by
  classical
  have := w.toExt.aux_lem_6289
  have : NeZero w.m0 := aux_lem_4120 D
  obtain ⟨-, -, -, -, -, -, -, -, h_step_4520⟩ := hs
  obtain ⟨h_step_40022, h_step_31824, h_step_53592, h_step_17385, h_step_7975, h_step_33630, h_step_25026, h_step_42335⟩ := h₁
  obtain ⟨h_step_10365, h_step_20974, h_step_8077, hUY, hUT, h_step_16255, -, h_step_55333, h_step_25461, h_step_171, h_step_6681⟩ := hU
  obtain ⟨⟨-, hW⟩, -, -, h_step_49661⟩ := h_step_4520
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := hW
  have h_step_49552 : (100 : ℝ) ≤ s.T := s.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ s.T := by linarith
  have h_step_14040 : w.aux_sym_9065 ≤ s.T := by
    by_cases h : w.aux_sym_9065 ≤ 1
    · linarith
    · exact (le_self_pow₀ (by linarith) (by norm_num)).trans h_step_49661
  have h_step_10953 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) h_step_10953
  have aux_sym_10464 : s.T ^ 2 ≤ (D.g.β * s.T) ^ a :=
    (pow_le_pow_right₀ aux_sym_9572 (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) h_step_45884 a)
  have h_step_19834 : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo : w.aux_sym_9065 < s.lo := lt_of_le_of_lt h_step_14040 h_step_19834
  have hm0 : (w.m0 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.fld_754
  have hA : aux_sym_3147 α = w.m0 * D.M α * D.v₁ := by
    rw [D.fld_1219 α]; simp only [aux_sym_7425.M, aux_sym_7425.N₀]; ring
  have hq : aux_sym_9753 = aux_sym_3147 α * D.v' α := D.fld_713 α
  obtain ⟨h_step_46843, h_step_40124, hlt⟩ := aux_sym_3104.1 (aux_lem_26697 hA hq hY)
  obtain ⟨h_step_8364, h_step_28073, h_step_47363⟩ := (aux_sym_3104 (E := fun o => zmodDef_208 w.m0 (D.M α) (Y o))
    (E' := aux_sym_352 (fun o => zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) (Y o)) (fun o => auxDef_9061 (aux_sym_3147 α) (D.v' α) (Y o)))).1
    (aux_lem_13196 hA hq hY)
  obtain ⟨h_step_46151, -, hct⟩ := aux_sym_3104.1 h_step_28073
  have hAN := (aux_sym_4873 α).toAuxStruct96.aux_sym_3123 _ h_step_46843
  have hAF := (aux_sym_4873 α).toAuxStruct96.fix _ h_step_46843
  have hBN := (h_step_9553 α).toAuxStruct96.aux_sym_3123 _ h_step_46843
  have aux_sym_9408 := (h_step_9553 α).toAuxStruct96.fix _ h_step_46843
  have h_step_51156 := (w.toExt.aux_lem_1820).2.1 _ _ hAN hBN
  have h_step_8197 := (Eqv.box (aux_sym_4873 α).eqv (h_step_9553 α).eqv).aux_sym_35 h_step_46843
  have h_step_46317 := aux_sym_9660 (W := w.W) h_step_40124.1
  have h_step_55363 := aux_sym_9660 (W := w.W) h_step_46151.1
  have h_step_53290 := aux_lem_13361 (W := w.W) h_step_46151.1
  have h_step_8103 := h_step_55363.mono (MeasureGaloisNs192.aux_lem_16360 hA Y)
  have h_step_9226 := (w.toExt.aux_lem_1820).2.1 _ _ h_step_51156 h_step_53290
  have aux_sym_10896 := (dist_eq_lem_155 hlt hAN hBN h_step_51156 hAF aux_sym_9408 (MeasureGaloisNs192.aux_sym_10174 w _) h_step_46317).2.2
  simp only [aux_sym_4274, aux_sym_3680] at aux_sym_10896
  have aux_sym_8738 := (dist_eq_lem_155 hlt h_step_51156 h_step_53290 h_step_9226 h_step_8197 h_step_8103 h_step_46317 (MeasureGaloisNs192.aux_sym_10174 w _)).2.2
  simp only [aux_sym_4274] at aux_sym_8738
  have aux_sym_3307 := (GaloisNumberFieldNs34.of_alg_hom_nnreal_lem_29 w (J α)).aux_sym_35 h_step_8364
  have hMN : AuxNs3846 (w.aux_sym_8035 (J α) fun o => zmodDef_208 w.m0 (D.M α) (Y o)) :=
    MeasureGaloisNs192.aux_lem_13750 w _ _ fun τ' => (J α τ').toAuxStruct96.aux_sym_3123 _ h_step_8364
  have h_step_20770 := h_step_55363.mono (fun o o' h => congrArg Prod.fst h :
    auxDef_10189 (fun o => zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) (Y o))
      (aux_sym_352 (fun o => zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) (Y o)) (fun o => auxDef_9061 (aux_sym_3147 α) (D.v' α) (Y o))))
  have h_step_33688 := h_step_46317.mono (fun o o' h => congrArg Prod.snd h :
    auxDef_10189 (fun o => auxDef_9061 (aux_sym_3147 α) (D.v' α) (Y o))
      (aux_sym_352 (fun o => zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) (Y o)) (fun o => auxDef_9061 (aux_sym_3147 α) (D.v' α) (Y o))))
  have aux_sym_4538 := (dist_eq_lem_155 h_step_47363 hMN (MeasureGaloisNs192.aux_sym_610 w) (by rwa [aux_sym_4274]) aux_sym_3307
    (MeasureGaloisNs192.aux_sym_10174 w _) h_step_20770 h_step_33688).2.2
  simp only [aux_sym_4274, aux_sym_3680] at aux_sym_4538
  have hk := aux_lem_11805 (D := w.D) (m0 := w.m0) (M := D.M α) (v₁ := D.v₁) (v' := D.v' α) (q := aux_sym_9753) hA hq
  have key : ∀ x y : aux_sym_8728 w.D aux_sym_9753, auxDef_7646 w.m0 (D.M α) (D.v₁ * D.v' α) x = auxDef_7646 w.m0 (D.M α) (D.v₁ * D.v' α) y ↔
      (zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) x, auxDef_9061 (aux_sym_3147 α) (D.v' α) x) =
        (zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) y, auxDef_9061 (aux_sym_3147 α) (D.v' α) y) := fun x y =>
    Setoid.ext_iff.mp hk x y
  have hPR : auxDef_10189 (aux_sym_352 (fun o => zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) (Y o)) (fun o => auxDef_9061 (aux_sym_3147 α) (D.v' α) (Y o)))
      (fun o => auxDef_7646 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h => (key _ _).1 h
  have h_step_33053 : auxDef_10189 (fun o => auxDef_7646 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))
      (aux_sym_352 (fun o => zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) (Y o)) (fun o => auxDef_9061 (aux_sym_3147 α) (D.v' α) (Y o))) :=
    fun o o' h => (key _ _).2 h
  rw [← (aux_sym_9780 (W := w.W) hct).1, aux_eq_lem_12077 hPR h_step_33053] at aux_sym_4538
  have h1 := w.dist_le_of_alg_hom_nnreal_lem s h_step_14040 hlo (D.fld_713 α) (JB α) (h_step_9553 α) Y hY
  have h2 := w.dist_le_of_alg_hom_log_lem s s₁ sU D.g h_step_40022 h_step_31824 h_step_53592 h_step_17385 h_step_7975 h_step_33630 h_step_25026 h_step_42335 h_step_14040 hUT.ge h_step_10365 h_step_20974 h_step_8077 hUY
    h_step_16255.le h_step_25461 h_step_171 (by rw [h_step_55333, hUT]) h_step_6681 D.σ (D.aux_sym_8806 α) (D.iA α) (D.aux_sym_6470 α) (D.tiles α).2.1 (D.tiles α).2.2
    hA hq hm0 hclo (by rw [h_step_16255]; exact (J α 1).hat) (aux_sym_4873 α) (h_step_9553 α) (J α) Y hY
  refine (dist_triangle _ ((((aux_sym_4873 α).Y fun o => zmodDef_18 (aux_sym_3147 α) (Y o)) ⊞₂ ((h_step_9553 α).Y (fun o => zmodDef_18 (aux_sym_3147 α) (Y o)) ⊞₂
    aux_sym_9505 w.W (fun o => auxDef_9061 (aux_sym_3147 α) (D.v' α) (Y o)))) ⊞₂ aux_sym_9505 w.W (fun o => zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact h1
  · rw [aux_sym_10896, aux_sym_8738, ← aux_sym_4538]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2

end AuxNs4346
end aux_sym_9833.Field.AuxNs305
