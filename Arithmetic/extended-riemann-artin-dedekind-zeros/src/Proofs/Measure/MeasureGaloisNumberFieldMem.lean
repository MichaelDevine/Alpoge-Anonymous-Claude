module

public import Proofs.Measure.MeasureGaloisNumberField39
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero40
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureFilterDist22

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544 aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs99

theorem aux_mem_lem_2314 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X} (h : AuxNs5943 𝒦) {σ : Type}
    (u : σ → X) : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | a :: l, hl => h.box _ (hl a List.mem_cons_self) _
      (aux_mem_lem_2314 h u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

section AuxNs4832

variable {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D]

theorem aux_lem_167 (X : AuxNs4832 S D) {ω ω' : aux_sym_1797} (h0 : X.aux_sym_1535 ω = X.aux_sym_1535 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω'
  | 0 => by funext c; simp [AuxNs4832.T, h0]
  | j + 1 => by
    have ih := aux_lem_167 X h0 h1 h2 j
    have ha : X.aux_sym_7132 j ω = X.aux_sym_7132 j ω' := by funext c; simp [AuxNs4832.aux_sym_7132, h1, h2]
    funext c
    simp only [AuxNs4832.T]
    rw [ih, ha]

theorem aux_eq_lem_6330 (X : AuxNs4832 S D) {ω ω' : aux_sym_1797} (h0 : X.aux_sym_1535 ω = X.aux_sym_1535 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  have hX : ∀ i, X.X i ω = X.X i ω' := by
    intro i
    have ha : X.aux_sym_7132 i ω = X.aux_sym_7132 i ω' := by funext c; simp [AuxNs4832.aux_sym_7132, h1, h2]
    funext c
    simp only [AuxNs4832.X]
    rw [ha, aux_lem_167 X h0 h1 h2 i]
  funext c
  simp only [AuxNs4832.X']
  rw [hX j, hX (j + 1)]

def aux_sym_5108 (X : AuxNs4832 S D) (k : Fin S.r) :=
  aux_sym_352 (aux_sym_352 X.aux_sym_1535 (aux_sym_352 X.V X.A)) fun ω (j : {j : Fin S.r // j ≠ k}) => X.U ω j.1

theorem aux_lem_23454 (X : AuxNs4832 S D) (k : Fin S.r) : AuxNs2909 (aux_sym_352 (fun ω => X.U ω k) (aux_sym_5108 X k)) := by
  have hU : AuxNs2909 (aux_sym_352 X.aux_sym_1535 (aux_sym_352 X.V (aux_sym_352 X.A X.U))) := X.aux_sym_4795
  have key := AuxNs2796.aux_lem_29502 hU
    (f := fun x => (x.2.2.2 k, ((x.1, x.2.1, x.2.2.1), fun j : {j : Fin S.r // j ≠ k} => x.2.2.2 j.1)))
  refine key ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hk, ⟨rfl, rfl, rfl⟩, hd⟩ := h
    have h_step_12493 : d = d' := by
      funext j
      by_cases hj : j = k
      · subst hj; exact hk
      · exact congrFun hd ⟨j, hj⟩
    rw [h_step_12493]
  · rintro ⟨u, ⟨a, b, c⟩, d⟩
    refine ⟨(a, b, c, fun j => if hj : j = k then u else d ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem aux_lem_16723 (X : AuxNs4832 S D) {j k : Fin S.r} (hj : j ≠ k) : auxDef_10189 (fun ω => X.U ω j) (aux_sym_5108 X k) := by
  intro ω ω' h
  simp only [aux_sym_5108, aux_sym_352, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

theorem aux_lem_19175 (X : AuxNs4832 S D) (k : Fin S.r) (j : ℕ) : auxDef_10189 (X.X' j) (aux_sym_5108 X k) := by
  intro ω ω' h
  simp only [aux_sym_5108, aux_sym_352, Prod.mk.injEq] at h
  exact aux_eq_lem_6330 X h.1.1 h.1.2.1 h.1.2.2 j

theorem aux_lem_13724 (X : AuxNs4832 S D) (k : Fin S.r) : auxDef_10189 (aux_sym_352 X.aux_sym_1535 X.V) (aux_sym_5108 X k) := by
  intro ω ω' h
  simp only [aux_sym_5108, aux_sym_352, Prod.mk.injEq] at h
  simp only [aux_sym_352, h.1.1, h.1.2.1]

theorem aux_lem_18811 (X : AuxNs4832 S D) (k : Fin S.r) : auxDef_10189 (fun ω => X.U ω k) (aux_sym_352 X.A X.U) := by
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h
  simp only [h.2]

end AuxNs4832

variable {E : AuxNs3964 L}

theorem aux_eq_lem_2548 (F : E.AuxNs1635) :
    E.S.b F.B (E.S.aux_sym_344 ((aux_sym_5034 F ⊞₂ F.finsetDef_305) ⊞₂ finsetDef_158 F)) = E.S.b F.B (E.S.aux_sym_344 (aux_sym_5034 F ⊞₂ F.finsetDef_305)) := by
  have hU : AuxNs2909 (aux_sym_352 F.X.aux_sym_1535 (aux_sym_352 F.X.V (aux_sym_352 F.X.A F.X.U))) := F.X.aux_sym_4795
  obtain ⟨h_step_51372, h_step_6601, h_step_29798⟩ := aux_sym_3104.1 hU
  obtain ⟨hV, hAU, h_step_44672⟩ := aux_sym_3104.1 h_step_6601
  obtain ⟨-, h_step_27764, -⟩ := aux_sym_3104.1 hAU
  have h_step_21057 : aux_sym_4249.aux_sym_1256.Indep (aux_sym_352 F.X.aux_sym_1535 F.X.V) (aux_sym_352 F.X.A F.X.U) := (Indep.aux_lem_58 h_step_29798 h_step_44672).1
  have h_step_7917 : ∀ j : Fin F.S.r, AuxNs2909 fun ω => F.X.U ω j :=
    ((aux_iff_lem_1763 (E := fun j ω => F.X.U ω j)).1 h_step_27764).1
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (h_step_7917 j).1
  have h_step_23191 : ∀ j : ℕ, Loc (F.X.X' j) := by
    intro j
    refine hU.1.aux_decl_1006 ?_
    intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    exact aux_eq_lem_6330 F.X h.1 h.2.1 h.2.2.1 j
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h0 := F.X.aux_lem_18355 0 (Nat.zero_le _)
    have h1 := (aux_sym_3104.1 (aux_sym_3104.1 h0).2.1).1
    exact (aux_iff_lem_1763.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_step_6903 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have hBN : AuxNs3846 F.B := E.ℛ.aux_sym_3123 (F.X.X 0) h_step_6903 F.aux_sym_10919.2.2.2.2 h_step_54353
  have aux_sym_9408 : aux_sym_34 (aux_sym_352 F.X.aux_sym_1535 F.X.V) F.B :=
    aux_sym_34.mono (E.ℛ.fix (F.X.X 0) h_step_6903 F.aux_sym_10919.2.2.2.2 h_step_54353) (AuxNs6460.aux_lem_24267 F.X)
  have h_step_7475 := Ext.aux_lem_1820 E.w.toExt
  have h_step_1813 : AuxNs5943 {x : E.w.W.M.F | AuxNs3846 x} := ⟨by
      have h0 := aux_lem_13361 (W := E.w.W) (Loc.aux_decl_1006 h_step_51372.1 (Z' := fun _ : aux_sym_1797 => ()) (fun _ _ _ => rfl))
      rwa [aux_eq_zero_lem_579] at h0, fun c x hx => h_step_7475.2.2 c x hx, fun x hx y hy => h_step_7475.2.1 x y hx hy⟩
  have h_step_12297 : ∀ j : Fin F.S.r, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.fld_1701 F.aux_sym_2600, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, AuxNs2764.AuxNs1879.aux_lem_20776 F j⟩
  have h_step_14946 : ∀ j : Fin F.S.r, AuxNs3846 (E.ℛ.aux_sym_3555 (F.e j) F.S.aux_sym_3030 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.aux_sym_3123 _ (h_step_12297 j) F.fld_755 (h_step_7917 j)
  have h_step_47733 : ∀ j : Fin F.S.r, aux_sym_34 (fun ω => F.X.U ω j) (E.ℛ.aux_sym_3555 (F.e j) F.S.aux_sym_3030 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (h_step_12297 j) F.fld_755 (h_step_7917 j)
  have h_step_14238 : AuxNs3846 (aux_sym_5034 F ⊞₂ F.finsetDef_305) :=
    h_step_1813.box _ (h_step_1813.smul _ _ (h_step_1813.aux_sym_4518 fun j _ => h_step_14946 j)) _
      (h_step_1813.aux_sym_4518 fun j _ => h_step_1813.smul _ _ (aux_lem_13361 (h_step_23191 j)))
  have : E.w.W.IsDense := Ext.aux_lem_6289 E.w.toExt
  have aux_sym_10209 : ∀ l : List (Fin F.S.r), l.Nodup →
      E.S.b F.B (E.S.aux_sym_344 ((aux_sym_5034 F ⊞₂ F.finsetDef_305) ⊞₂
        (l.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0)) =
      E.S.b F.B (E.S.aux_sym_344 (aux_sym_5034 F ⊞₂ F.finsetDef_305)) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil, aux_sym_4274]
    | cons k t ih =>
      intro hl
      obtain ⟨hk, ht⟩ := List.nodup_cons.1 hl
      have ih := ih ht
      simp only [List.map_cons, List.foldr_cons]
      by_cases hσ : (F.σ k).toNNReal = 0
      · rw [hσ, AuxNs6460.nnreal_eq_zero_lem_18, aux_sym_3680]
        exact ih
      have h_step_16059 := aux_lem_23454 F.X k
      obtain ⟨u', hu', h_step_19063, h_step_42868, h_step_47642⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_16059 (F.σ k).toNNReal
      have hu : AuxNs305.AuxNs6591 E.w.toAuxStruct6 ((F.σ k).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω k) :=
        ⟨(aux_sym_1917.F (Setoid.ker fun ω => F.X.U ω k)).aux_sym_226 (F.σ k).toNNReal,
          aux_sym_10855.scale (aux_lem_15041 (h_step_7917 k).1)
            (lt_of_le_of_ne (F.σ k).toNNReal.2 (Ne.symm (by exact_mod_cast hσ))),
          E.w.W.scale _ _ hσ (aux_lem_15041 (h_step_7917 k).1)⟩
      have h_step_38190 := (aux_lem_5172 (X := E.w.W.M.F) (aux_sym_5108 F.X k)).1
      have hK : AuxNs5943 {y : E.w.W.M.F | aux_sym_6440.AuxNs5301 ((F.σ k).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω k) u' y} :=
        ⟨h_step_47642 0 h_step_1813.zero h_step_38190.zero, fun c x hx => h_step_19063.aux_sym_5039 hx c,
          fun x hx y hy => h_step_19063.aux_lem_29127 hx hy⟩
      have h_step_38497 : aux_sym_6440.AuxNs5301 ((F.σ k).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω k) u' (aux_sym_5034 F ⊞₂ F.finsetDef_305) := by
        refine hK.box _ (hK.smul _ _ (hK.aux_sym_4518 fun j _ => ?_)) _ (hK.aux_sym_4518 fun j _ => ?_)
        · by_cases hj : j = k
          · rw [hj]; exact h_step_42868 _ (h_step_47733 k)
          · exact h_step_47642 _ (h_step_14946 j) (aux_sym_34.mono (h_step_47733 j) (aux_lem_16723 F.X hj))
        · exact h_step_47642 _ (h_step_1813.smul _ _ (aux_lem_13361 (h_step_23191 j)))
            (h_step_38190.smul _ _ (aux_sym_34.mono (aux_sym_9660 (h_step_23191 j)) (aux_lem_19175 F.X k j)))
      have hTK : aux_sym_6440.AuxNs5301 ((F.σ k).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω k) u'
          ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) := by
        refine aux_mem_lem_2314 hK _ t fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact h_step_47642 _ (h_step_1813.smul _ _ (aux_lem_13361 (hLU j)))
          (h_step_38190.smul _ _ (aux_sym_34.mono (aux_sym_9660 (hLU j)) (aux_lem_16723 F.X hjk)))
      have h_step_37502 : AuxNs3846 ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        aux_mem_lem_2314 h_step_1813 _ t fun j _ => h_step_1813.smul _ _ (aux_lem_13361 (hLU j))
      have h_step_14239 : AuxNs3846 ((aux_sym_5034 F ⊞₂ F.finsetDef_305) ⊞₂
          (t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        h_step_1813.box _ h_step_14238 _ h_step_37502
      have hBK : aux_sym_6440.AuxNs5301 ((F.σ k).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω k) u' F.B :=
        h_step_47642 _ hBN (aux_sym_34.mono aux_sym_9408 (aux_lem_13724 F.X k))
      have h_step_1646 : aux_sym_4249.aux_sym_1256.Indep (aux_sym_352 F.X.aux_sym_1535 F.X.V) fun ω => F.X.U ω k :=
        h_step_21057.mono (aux_lem_22342 _) (aux_lem_18811 F.X k)
      have hip : aux_sym_6129 F.B ((F.σ k).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω k) = 0 := by
        rw [AuxNs3948.eq_of_nnreal_lem_359, (aux_eq_zero_lem_205 h_step_1646 aux_sym_9408).2, mul_zero]
      rw [aux_sym_7494 ((F.σ k).toNNReal • aux_sym_9505 E.w.W fun ω => F.X.U ω k), ← h_step_19063.aux_eq_lem_3409 h_step_38497 hTK,
        aux_sym_10207.AuxNs2966.aux_lem_12011 E.S hu hu' h_step_19063 (h_step_19063.aux_lem_29127 h_step_38497 hTK) hBK h_step_14239.aux_sym_181 hBN.aux_sym_181, hip, add_zero]
      exact ih
  exact aux_sym_10209 _ (Finset.nodup_toList _)

end MeasureGaloisNs99

theorem aux_le_lem_9849 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 ((AuxNs2213.aux_sym_5034 F ⊞₂ F.finsetDef_305) ⊞₂ AuxNs2213.finsetDef_158 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 (AuxNs2213.aux_sym_5034 F ⊞₂ F.finsetDef_305)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [MeasureGaloisNs99.aux_eq_lem_2548 F]
  have hβ := E.g.fld_2271
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have : 0 < E.Z := by linarith
    positivity
  linarith

end aux_sym_10207.AuxNs3964.AuxNs2213

end
