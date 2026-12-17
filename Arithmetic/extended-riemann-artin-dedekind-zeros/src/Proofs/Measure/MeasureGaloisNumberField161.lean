module

public import Proofs.Measure.MeasureGaloisNumberField39
public import Proofs.Galois.GaloisNumberFieldNnrealEq7
public import Proofs.Measure.MeasureGaloisNumberFieldLe242
public import Proofs.Galois.GaloisNumberFieldDistLe21
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero40
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Measure.MeasureFilterDist22
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureDistLogLe13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs6032
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs23

variable {E : AuxNs3964 L}

theorem aux_lem_27952 (F : E.AuxNs1635) : AuxNs2909 fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j) := by
  have h := F.X.aux_lem_18355 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) ≃
      ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N j) × aux_sym_8728 E.w.D F.S.aux_sym_3030) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : AuxNs2909 (aux_sym_352 (fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    aux_sym_1069.aux_lem_17925 h e
  exact AuxNs2909.aux_decl_90 h2

theorem aux_lem_12231 (F : E.AuxNs1635) : AuxNs2909 (F.X.X 0) := by
  have h := F.X.aux_lem_18355 0 (Nat.zero_le _)
  have h1 := AuxNs2909.aux_decl_90 (AuxNs2909.snd h)
  exact (aux_iff_lem_1763.1 h1).1 ⟨0, by omega⟩

def auxDef_10377 (F : E.AuxNs1635) (k : Fin F.S.r) :=
  aux_sym_352 (fun ω (j : Fin F.S.r) => aux_sym_9732 F j ω) fun ω (j : {j : Fin F.S.r // j ≠ k}) => F.X.U ω j.1

theorem aux_lem_2611 (F : E.AuxNs1635) (k : Fin F.S.r) : AuxNs2909 (aux_sym_352 (fun ω => F.X.U ω k) (auxDef_10377 F k)) := by
  have hU := aux_lem_27952 F
  have key := AuxNs2796.aux_lem_29502 hU
    (f := fun x : ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N j) × aux_sym_8728 E.w.D F.S.aux_sym_3030) =>
      ((x k).2, ((fun j => (x j).1), fun j : {j : Fin F.S.r // j ≠ k} => (x j.1).2)))
  refine key ⟨?_, ?_⟩
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hk, h1, h2⟩ := hxy
    funext j
    refine Prod.ext (congrFun h1 j) ?_
    by_cases hj : j = k
    · subst hj; exact hk
    · exact congrFun h2 ⟨j, hj⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun j => (b j, if hj : j = k then a else c ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem aux_lem_12232 (F : E.AuxNs1635) (k j : Fin F.S.r) : auxDef_10189 (aux_sym_9732 F j) (auxDef_10377 F k) := by
  intro ω ω' h
  simp only [auxDef_10377, aux_sym_352, Prod.mk.injEq] at h
  exact congrFun h.1 j

theorem aux_lem_21510 (F : E.AuxNs1635) {j k : Fin F.S.r} (hj : j ≠ k) :
    auxDef_10189 (fun ω => F.X.U ω j) (auxDef_10377 F k) := by
  intro ω ω' h
  simp only [auxDef_10377, aux_sym_352, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

abbrev aux_sym_2394 (F : E.AuxNs1635) (j : Fin F.S.r) : E.w.W.M.F :=
  (E.A⁻¹ * (F.σ j).toNNReal) • aux_sym_9505 E.w.W fun ω => F.X.U ω j

abbrev aux_decl_390 (F : E.AuxNs1635) : E.w.W.M.F :=
  E.finsetDef_88 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.aux_sym_3030) (fun j ω => F.X.U ω j) ⊞₂ E.A⁻¹ • finsetDef_253 F

theorem finset_eq_lem_54 (F : E.AuxNs1635) : E.A⁻¹ • finsetDef_158 F = aux_sym_4518 Finset.univ (aux_sym_2394 F) := by
  unfold finsetDef_158
  rw [aux_sym_9833.aux_sym_670]
  congr 1
  funext j
  exact (mul_smul _ _ _).symm

theorem aux_sym_8143 (E : AuxNs3964 L) : 0 < E.A := by
  unfold AuxNs3964.A
  exact Real.toNNReal_pos.2 (mul_pos E.g.fld_2271 (by linarith [E.aux_sym_5516]))

theorem aux_eq_zero_lem_784 (F : E.AuxNs1635) (hr : F.S.r ≠ 0) :
    F.B.aux_sym_181 = 0 ∧ (aux_decl_390 F).aux_sym_181 = 0 ∧ (E.A⁻¹ • finsetDef_158 F).aux_sym_181 = 0 ∧
      aux_sym_6129 (E.S.aux_sym_27 (aux_decl_390 F)) (E.S.aux_sym_27 (E.A⁻¹ • finsetDef_158 F)) = aux_sym_6129 (aux_decl_390 F) (E.A⁻¹ • finsetDef_158 F) := by
  have hP := aux_lem_27952 F
  have hZU : ∀ j : Fin F.S.r, AuxNs2909 fun ω => (aux_sym_9732 F j ω, F.X.U ω j) := fun j => (aux_iff_lem_1763.1 hP).1 j
  have h_step_10613 : ∀ j : Fin F.S.r, Loc (aux_sym_9732 F j) := fun j => (AuxNs2909.aux_decl_90 (hZU j)).1
  have h_step_7917 : ∀ j : Fin F.S.r, AuxNs2909 fun ω => F.X.U ω j := fun j => AuxNs2909.snd (hZU j)
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (h_step_7917 j).1
  have h_step_54353 := aux_lem_12231 F
  have h_step_6903 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have hBN : AuxNs3846 F.B := E.ℛ.aux_sym_3123 (F.X.X 0) h_step_6903 F.aux_sym_10919.2.2.2.2 h_step_54353
  have h_step_7475 := Ext.aux_lem_1820 E.w.toExt
  have h_step_1813 : AuxNs5943 {x : E.w.W.M.F | AuxNs3846 x} := ⟨by
      have h0 := aux_lem_13361 (W := E.w.W)
        (Loc.aux_decl_1006 (hLU ⟨0, Nat.pos_of_ne_zero hr⟩) (Z' := fun _ : aux_sym_1797 => ()) (fun _ _ _ => rfl))
      rwa [aux_eq_zero_lem_579] at h0, fun c x hx => h_step_7475.2.2 c x hx, fun x hx y hy => h_step_7475.2.1 x y hx hy⟩
  have h_step_12297 : ∀ j : Fin F.S.r, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.fld_1701 F.aux_sym_2600, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, AuxNs2764.AuxNs1879.aux_lem_20776 F j⟩
  have h_step_14946 : ∀ j : Fin F.S.r, AuxNs3846 (E.ℛ.aux_sym_3555 (F.e j) F.S.aux_sym_3030 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.aux_sym_3123 _ (h_step_12297 j) F.fld_755 (h_step_7917 j)
  have h_step_47733 : ∀ j : Fin F.S.r, aux_sym_34 (fun ω => F.X.U ω j) (E.ℛ.aux_sym_3555 (F.e j) F.S.aux_sym_3030 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (h_step_12297 j) F.fld_755 (h_step_7917 j)
  have h_step_14239 : AuxNs3846 (aux_decl_390 F) :=
    h_step_1813.box _ (h_step_1813.aux_sym_4518 fun j _ => h_step_14946 j) _
      (h_step_1813.smul _ _ (h_step_1813.aux_sym_4518 fun j _ => h_step_1813.smul _ _ (aux_lem_13361 (h_step_10613 j))))
  have h_step_35341 : AuxNs3846 (E.A⁻¹ • finsetDef_158 F) :=
    h_step_1813.smul _ _ (h_step_1813.aux_sym_4518 fun j _ => h_step_1813.smul _ _ (aux_lem_13361 (hLU j)))
  refine ⟨hBN.aux_sym_181, h_step_14239.aux_sym_181, h_step_35341.aux_sym_181, ?_⟩
  have hgr : ∀ i : Fin F.S.r, ∃ u' : E.w.W.M.F, AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_2394 F i) ∧ AuxNs305.AuxNs6591 E.w.toAuxStruct6 u' ∧
      aux_sym_6440.aux_sym_9799 (aux_sym_2394 F i) u' ∧ aux_sym_6440.AuxNs5301 (aux_sym_2394 F i) u' (aux_decl_390 F) ∧
      ∀ j ∈ Finset.univ, aux_sym_6440.AuxNs5301 (aux_sym_2394 F i) u' (aux_sym_2394 F j) := by
    intro i
    obtain ⟨u', hu', h_step_19063, h_step_42868, h_step_47642⟩ :=
      aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) (aux_lem_2611 F i) (E.A⁻¹ * (F.σ i).toNNReal)
    have h_step_38190 := (aux_lem_5172 (X := E.w.W.M.F) (auxDef_10377 F i)).1
    have hK : AuxNs5943 {y : E.w.W.M.F | aux_sym_6440.AuxNs5301 (aux_sym_2394 F i) u' y} :=
      ⟨h_step_47642 0 h_step_1813.zero h_step_38190.zero, fun c x hx => h_step_19063.aux_sym_5039 hx c,
        fun x hx y hy => h_step_19063.aux_lem_29127 hx hy⟩
    refine ⟨u', AuxNs305.AuxNs6591.smul (AuxNs305.aux_lem_23461 (hLU i)) _, hu', h_step_19063, ?_, fun j _ => ?_⟩
    · refine hK.box _ (hK.aux_sym_4518 fun j _ => ?_) _ (hK.smul _ _ (hK.aux_sym_4518 fun j _ => ?_))
      · by_cases hj : j = i
        · subst hj; exact h_step_42868 _ (h_step_47733 j)
        · exact h_step_47642 _ (h_step_14946 j) (aux_sym_34.mono (h_step_47733 j) (aux_lem_21510 F hj))
      · exact h_step_47642 _ (h_step_1813.smul _ _ (aux_lem_13361 (h_step_10613 j)))
          (h_step_38190.smul _ _ (aux_sym_34.mono (aux_sym_9660 (h_step_10613 j)) (aux_lem_12232 F i j)))
    · by_cases hj : j = i
      · subst hj; exact h_step_19063.aux_sym_5519
      · exact h_step_47642 _ (h_step_1813.smul _ _ (aux_lem_13361 (hLU j)))
          (h_step_38190.smul _ _ (aux_sym_34.mono (aux_sym_9660 (hLU j)) (aux_lem_21510 F hj)))
  choose u' hu' using hgr
  rw [finset_eq_lem_54 F]
  exact aux_sym_10207.AuxNs2966.GaloisNumberFieldNs4.eq_of_finset_lem_244 E.S Finset.univ (aux_sym_2394 F) u' (aux_decl_390 F)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩) fun i _ => hu' i

end MeasureGaloisNs23

theorem aux_le_lem_8214 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 (AuxNs2213.aux_sym_5034 F ⊞₂ AuxNs2213.finsetDef_253 F)) + aux_sym_6129 F.B (AuxNs2213.finsetDef_158 F) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.aux_sym_344 ((AuxNs2213.aux_sym_5034 F ⊞₂ AuxNs2213.finsetDef_253 F) ⊞₂ AuxNs2213.finsetDef_158 F)) := by
  intro k
  obtain ⟨κ, c1, hN⟩ := MeasureGaloisNs57.aux_sym_9458 (L := L)
  obtain ⟨k', c2, hR⟩ := aux_eq_zero_lem_283 (L := L) κ k
  refine ⟨0, max c1 c2, fun E hE F _ => ?_⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1806 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have := E.g.fld_2271
    have : 0 < E.Z := by linarith
    positivity
  by_cases hr : F.S.r = 0
  · have h0 : AuxNs2213.finsetDef_158 F = 0 := by
      haveI : IsEmpty (Fin F.S.r) := by rw [hr]; infer_instance
      simp [AuxNs2213.finsetDef_158, aux_sym_4518, Finset.univ_eq_empty]
    rw [h0, aux_sym_4274, aux_eq_zero_lem_235]
    linarith
  obtain ⟨aux_sym_6050, nu, aux_sym_9502⟩ := hN E (hE.mono (le_max_left _ _)) F
  obtain ⟨aux_sym_8287, mu, aux_sym_4542, h_step_45035⟩ := MeasureGaloisNs23.aux_eq_zero_lem_784 F hr
  have hA := MeasureGaloisNs23.aux_sym_8143 E
  have h_step_41257 : ∀ y : E.w.W.M.F, E.A • (E.A⁻¹ • y) = y := fun y => by
    rw [← mul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have ex : AuxNs2213.aux_sym_5034 F ⊞₂ AuxNs2213.finsetDef_253 F = E.A • MeasureGaloisNs23.aux_decl_390 F := by
    unfold AuxNs2213.aux_sym_5034
    rw [MeasureGaloisNs23.aux_decl_390, aux_sym_7451, h_step_41257]
  have aux_sym_5223 : (AuxNs2213.aux_sym_5034 F ⊞₂ AuxNs2213.finsetDef_253 F) ⊞₂ AuxNs2213.finsetDef_158 F =
      E.A • (MeasureGaloisNs23.aux_decl_390 F ⊞₂ E.A⁻¹ • AuxNs2213.finsetDef_158 F) := by
    rw [aux_sym_7451, ← ex, h_step_41257]
  have h_step_14119 : aux_sym_6129 F.B (AuxNs2213.finsetDef_158 F) = (E.A : ℝ) * aux_sym_6129 F.B (E.A⁻¹ • AuxNs2213.finsetDef_158 F) := by
    rw [AuxNs3948.eq_of_nnreal_lem_359, NNReal.coe_inv, ← mul_assoc,
      mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA.ne'), one_mul]
  have h_step_616 : aux_sym_6129 (E.S.aux_sym_27 (MeasureGaloisNs23.aux_decl_390 F)) (E.S.aux_sym_27 (E.A⁻¹ • AuxNs2213.finsetDef_158 F)) -
      aux_sym_6129 (MeasureGaloisNs23.aux_decl_390 F) (E.A⁻¹ • AuxNs2213.finsetDef_158 F) ≤ (E.Z ^ k')⁻¹ := by
    rw [h_step_45035, sub_self]
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have h := hR E (hE.mono (le_max_right _ _)) F.B (MeasureGaloisNs23.aux_decl_390 F) (E.A⁻¹ • AuxNs2213.finsetDef_158 F) aux_sym_8287 mu aux_sym_4542 aux_sym_6050 nu
    aux_sym_9502 h_step_616
  rw [aux_sym_5223, ex, h_step_14119]
  exact h

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs6032

end
