module

public import Proofs.ZMod.ZmodNnreal5
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.Metric.ZmodDistLog2
public import Proofs.General.LogLe70
public import Proofs.Measure.MeasureZmodDistEqZero

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodDistNs9

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

section AuxNs985
variable {σ Pl h_step_43816 : Type} (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_eq_lem_2841 (π : Pl) : e.symm (e.lo π) = Sum.inl (π, 1) := by
  simp [aux_sym_6449.lo]

theorem aux_eq_lem_5258 (π : Pl) : e.symm (e.up π) = Sum.inl (π, 0) := by
  simp [aux_sym_6449.up]

theorem aux_lem_18492 (π : Pl) : ¬ e.auxDef_6190 (e.up π) := by
  rintro ⟨π', h⟩
  have := congrArg e.symm h
  simp [aux_sym_6449.lo, aux_sym_6449.up] at this

theorem aux_eq_lem_1217 {π π' : Pl} (h : e.lo π' = e.lo π) : π' = π := by
  have := congrArg e.symm h
  simpa [aux_sym_6449.lo] using this

variable {M : σ → ℕ}

theorem aux_eq_lem_4607 (c : Pl → ℤ) (b : Box M) (π : Pl) :
    auxDef_2243 e 1 c b (e.lo π) = b (e.lo π) + ((c π : ℤ) : ZMod (M (e.lo π))) := by
  simp [auxDef_2243, aux_eq_lem_2841]

theorem aux_eq_lem_10395 (c : Pl → ℤ) (b : Box M) {α : σ} (hα : ¬ e.auxDef_6190 α) : auxDef_2243 e 1 c b α = b α := by
  unfold auxDef_2243
  rcases h : e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs with hj
    · subst hj
      exact absurd ⟨π, by rw [aux_sym_6449.lo, ← h, Equiv.apply_symm_apply]⟩ hα
    · rfl
  · rfl

theorem aux_eq_lem_8057 (c : Pl → ℤ) (b : Box M) : e.auxDef_439 (auxDef_2243 e 1 c b) = e.auxDef_439 b := by
  funext α
  unfold aux_sym_6449.auxDef_439
  split_ifs with hα
  · rfl
  · exact aux_eq_lem_10395 e c b hα

theorem aux_eq_lem_2386 (c : Pl → ℤ) (b : Box M) (π : Pl) : auxDef_2243 e 1 c b (e.up π) = b (e.up π) :=
  aux_eq_lem_10395 e c b (aux_lem_18492 e π)

theorem aux_eq_lem_6382 (b : Box M) : auxDef_2243 e 1 (0 : Pl → ℤ) b = b := by
  funext α
  unfold auxDef_2243
  rcases e.symm α with ⟨π, j⟩ | i
  · simp
  · rfl

theorem aux_eq_lem_7698 (c c' : Pl → ℤ) (b : Box M) :
    auxDef_2243 e 1 c' (auxDef_2243 e 1 c b) = auxDef_2243 e 1 (c + c') b := by
  funext α
  unfold auxDef_2243
  rcases e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs <;> simp [add_assoc]
  · rfl

end AuxNs985

section Step
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ)
  {M m : σ → ℕ}

def auxDef_2103 (π : Pl) (aux_sym_6518 : Box M × Box m → ℤ) (b : Box M) (d : Box m) : Box M :=
  auxDef_2243 e 1 (fun π' => if π' = π then aux_sym_6518 (e.auxDef_439 b, e.auxDef_439 d) else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem aux_eq_lem_12680 (π : Pl) (aux_sym_6518 : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    auxDef_2103 e π (fun c => -aux_sym_6518 c) (auxDef_2103 e π aux_sym_6518 b d) d = b := by
  unfold auxDef_2103
  rw [aux_eq_lem_8057, aux_eq_lem_7698]
  convert aux_eq_lem_6382 e b using 2
  funext π'
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

def auxDef_2565 (π : Pl) (aux_sym_6518 : Box M × Box m → ℤ) : Box M × Box m ≃ Box M × Box m where
  toFun c := (auxDef_2103 e π aux_sym_6518 c.1 c.2, c.2)
  invFun c := (auxDef_2103 e π (fun c' => -aux_sym_6518 c') c.1 c.2, c.2)
  left_inv c := by simp only [aux_eq_lem_12680]
  right_inv c := by
    have := aux_eq_lem_12680 e π (fun c' => -aux_sym_6518 c') c.1 c.2
    simp only [neg_neg] at this
    simp only [this]

theorem aux_lem_18316 [∀ α, NeZero (M α)] [∀ α, NeZero (m α)] {B : aux_sym_1797 → Box M} {X : aux_sym_1797 → Box m} (hBX : AuxNs2909 (aux_sym_352 B X)) (π : Pl)
    (aux_sym_6518 : Box M × Box m → ℤ) : AuxNs2909 (aux_sym_352 (fun o => auxDef_2103 e π aux_sym_6518 (B o) (X o)) X) :=
  AuxNs2909.comp hBX (AuxNs207.aux_lem_18682 (auxDef_2565 e π aux_sym_6518))

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem zmod_eq_lem_63 (π : Pl) (aux_sym_6518 : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    auxDef_2103 e π aux_sym_6518 b d (e.lo π) = b (e.lo π) + ((aux_sym_6518 (e.auxDef_439 b, e.auxDef_439 d) : ℤ) : ZMod (M (e.lo π))) := by
  simp [auxDef_2103, aux_eq_lem_4607]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem aux_eq_lem_10223 (π : Pl) (aux_sym_6518 : Box M × Box m → ℤ) (b : Box M) (d : Box m) {α : σ} (hα : α ≠ e.lo π) :
    auxDef_2103 e π aux_sym_6518 b d α = b α := by
  by_cases h : e.auxDef_6190 α
  · obtain ⟨π', rfl⟩ := h
    have hπ : π' ≠ π := fun h' => hα (h' ▸ rfl)
    simp [auxDef_2103, aux_eq_lem_4607, hπ]
  · exact aux_eq_lem_10395 e _ b h

end Step

section finsetSumDef_52
variable {w : aux_sym_9833.AuxNs1686} {Γ₁ h_step_18115 h_step_54067 : Type}

theorem aux_eq_lem_15109 {Z₁ : aux_sym_1797 → Γ₁} {aux_sym_924 : aux_sym_1797 → h_step_18115} {aux_sym_4833 : aux_sym_1797 → h_step_54067} (hind : Indep Z₁ (aux_sym_352 aux_sym_924 aux_sym_4833))
    (hbx : Indep aux_sym_924 aux_sym_4833) {L aux_sym_6930 aux_sym_4940 y aux_sym_4831 : w.A.M.F} (aux_sym_7517 : AuxNs3846 L) (fL : aux_sym_1256.aux_sym_34 Z₁ L) (h_step_7062 : AuxNs3846 aux_sym_6930)
    (h_step_52484 : AuxNs3846 aux_sym_4940) (h_step_21173 : AuxNs3846 (aux_sym_6930 ⊞₂ aux_sym_4940)) (h_step_35116 : aux_sym_1256.aux_sym_34 aux_sym_924 aux_sym_6930) (h_step_43357 : aux_sym_1256.aux_sym_34 aux_sym_924 aux_sym_4940)
    (aux_sym_10730 : aux_sym_1256.aux_sym_34 aux_sym_4833 y) (h_step_51970 : aux_sym_1256.aux_sym_34 aux_sym_4833 aux_sym_4831) :
    L ⊞₂ aux_sym_6930 ⊞₂ aux_sym_4940 ⊞₂ (y ⊞₂ aux_sym_4831) = L ⊞₂ (aux_sym_4940 ⊞₂ aux_sym_4831) ⊞₂ (aux_sym_6930 ⊞₂ y) := by
  have fb : ∀ {v : w.A.M.F}, aux_sym_1256.aux_sym_34 aux_sym_924 v → aux_sym_1256.aux_sym_34 (aux_sym_352 aux_sym_924 aux_sym_4833) v := fun h =>
    aux_sym_34.mono h fun _ _ hh => congrArg Prod.fst hh
  have fx : ∀ {v : w.A.M.F}, aux_sym_1256.aux_sym_34 aux_sym_4833 v → aux_sym_1256.aux_sym_34 (aux_sym_352 aux_sym_924 aux_sym_4833) v := fun h =>
    aux_sym_34.mono h fun _ _ hh => congrArg Prod.snd hh
  have aux_sym_3044 := (aux_lem_5172 (X := w.A.M.F) (aux_sym_352 aux_sym_924 aux_sym_4833)).1
  rw [← (dist_eq_lem_62 hind aux_sym_7517 fL (fb h_step_35116) (fb h_step_43357)).2,
    ← (dist_eq_lem_62 hind aux_sym_7517 fL (aux_sym_3044.box _ (fb h_step_35116) _ (fb h_step_43357)) (aux_sym_3044.box _ (fx aux_sym_10730) _ (fx h_step_51970))).2,
    ← (dist_eq_lem_155 hbx h_step_7062 h_step_52484 h_step_21173 h_step_35116 h_step_43357 aux_sym_10730 h_step_51970).2.2, aux_sym_7494 (aux_sym_6930 ⊞₂ y),
    (dist_eq_lem_62 hind aux_sym_7517 fL (aux_sym_3044.box _ (fb h_step_43357) _ (fx h_step_51970)) (aux_sym_3044.box _ (fb h_step_35116) _ (fx aux_sym_10730))).2]

end finsetSumDef_52

section h_step_51090
variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : aux_sym_6449 Pl h_step_43816 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem dist_le_of_nnreal_lem_59 {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.AuxNs3805 sc (M α) (st' α)) (y₀ : AuxStruct302 w (Box m))
    {B : aux_sym_1797 → Box M} {X : aux_sym_1797 → Box m} (hBX : AuxNs2909 (aux_sym_352 B X)) (π : Pl) (aux_sym_6518 : Box M × Box m → ℤ)
    (hκ : ∀ c, |(aux_sym_6518 c : ℝ)| ≤ 1) (hM : 4 ≤ M (e.lo π))
    (hH : H (aux_sym_352 (fun o => e.auxDef_439 (B o)) (fun o => e.auxDef_439 (X o))) ≤ sc.G) :
    dist ((nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)).Y B ⊞₂ (nnreal_aux 1 e.auxDef_439 y₀).Y X)
      ((nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)).Y (fun o => auxDef_2103 e π aux_sym_6518 (B o) (X o)) ⊞₂
        (nnreal_aux 1 e.auxDef_439 y₀).Y X) ≤
      50 * sc.e + 20 * aux_sym_2300 (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T := by
  classical
  set β := e.lo π with hβ
  set B' : aux_sym_1797 → Box M := fun o => auxDef_2103 e π aux_sym_6518 (B o) (X o) with hB'
  have hB'X : AuxNs2909 (aux_sym_352 B' X) := aux_lem_18316 e hBX π aux_sym_6518
  have hB : AuxNs2909 B := hBX.aux_decl_90
  have hX : AuxNs2909 X := hBX.snd
  have hB' : AuxNs2909 B' := hB'X.aux_decl_90
  let h_step_39856 : aux_sym_1797 → (∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m := fun o => (fun γ => B o γ, X o)
  let h_step_52565 : aux_sym_1797 → ∀ γ : {γ // γ ≠ β}, ZMod (M γ) := fun o γ => B o γ
  let sp : Box M × Box m ≃ ZMod (M β) × ((∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m) :=
    ((Equiv.piSplitAt β fun α => ZMod (M α)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have aux_sym_2720 : AuxNs2909 (aux_sym_352 (fun o => B o β) h_step_39856) := AuxNs2909.comp hBX (AuxNs207.aux_lem_18682 sp)
  have h_step_56052 : (fun o => ((fun γ : {γ // γ ≠ β} => B' o γ), X o)) = h_step_39856 := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    exact aux_eq_lem_10223 e π aux_sym_6518 (B o) (X o) γ.2
  have h_step_33386 : AuxNs2909 (aux_sym_352 (fun o => B' o β) h_step_39856) := by
    have := AuxNs2909.comp hB'X (AuxNs207.aux_lem_18682 sp)
    rw [← h_step_56052]
    exact this
  have hind : Indep (fun o => B o β) h_step_39856 := aux_sym_2720.aux_lem_150
  have h_step_5858 : Indep (fun o => B' o β) h_step_39856 := h_step_33386.aux_lem_150
  have h_step_6508 : AuxNs2909 (fun o => B o β) := aux_sym_2720.aux_decl_90
  have h_step_3096 : AuxNs2909 (fun o => B' o β) := h_step_33386.aux_decl_90
  have hBc := (aux_iff_lem_1763 (E := fun α o => B o α)).1 hB
  have h_step_19327 := (aux_iff_lem_1763 (E := fun α o => B' o α)).1 hB'
  have hbx : Indep h_step_52565 X := Indep.mono hBX.aux_lem_150 (fun ω ω' h => by simp only [h_step_52565, h]) fun _ _ h => h
  have h_step_37402 : auxDef_10189 (fun o => e.auxDef_439 (B o)) h_step_52565 := by
    intro ω ω' h
    funext α
    unfold aux_sym_6449.auxDef_439
    dsimp only
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, fun h' => hα ⟨π, h'.symm⟩⟩
  have h_step_50673 : auxDef_10189 (fun o => e.auxDef_439 (X o)) X := fun _ _ h => by simp only [h]
  have h_step_4800 : Loc (fun o => e.auxDef_439 (B o)) := hB.1.comp e.auxDef_439
  have aux_sym_575 : Loc (fun o => e.auxDef_439 (X o)) := hX.1.comp e.auxDef_439
  have h_step_45479 : Indep (fun o => e.auxDef_439 (B o)) (fun o => e.auxDef_439 (X o)) :=
    Indep.mono hBX.aux_lem_150 (fun _ _ h => by simp only [h]) h_step_50673
  have hW' : (fun o => e.auxDef_439 (B' o)) = fun o => e.auxDef_439 (B o) := funext fun o => aux_eq_lem_8057 e _ _
  have aux_sym_7253 : auxDef_10189 (aux_sym_352 (fun o => e.auxDef_439 (B o)) (fun o => e.auxDef_439 (X o))) h_step_39856 := by
    intro ω ω' h
    have h1 : h_step_52565 ω = h_step_52565 ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    exact Prod.ext (h_step_37402 ω ω' h1) (h_step_50673 ω ω' h2)
  have aux_sym_9281 : ∀ α (hα : α ≠ β), aux_sym_1256.aux_sym_34 h_step_52565 ((J' α).Y fun o => B o α) := fun α hα =>
    aux_sym_34.mono ((J' α).toAuxStruct96.fix _ (hBc.1 α)) fun _ _ h => congrFun h ⟨α, hα⟩
  have h_step_33797 : aux_sym_4518 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B' o α) =
      aux_sym_4518 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) := by
    unfold aux_sym_4518
    congr 1
    refine List.map_congr_left fun α hα => ?_
    have hαβ : α ≠ β := Finset.ne_of_mem_erase (Finset.mem_toList.1 hα)
    have : (fun o => B' o α) = fun o => B o α := funext fun o => aux_eq_lem_10223 e π aux_sym_6518 (B o) (X o) hαβ
    rw [this]
  have split : ∀ (B₀ : aux_sym_1797 → Box M), AuxNs2909 B₀ → aux_sym_4518 Finset.univ (fun α => (J' α).Y fun o => B₀ o α) =
      (J' β).Y (fun o => B₀ o β) ⊞₂ aux_sym_4518 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B₀ o α) := by
    intro B₀ hB₀
    have hc := (aux_iff_lem_1763 (E := fun α o => B₀ o α)).1 hB₀
    obtain ⟨K, hK, hxK, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hc.2
      (x := fun α => (J' α).Y fun o => B₀ o α) fun α =>
        ⟨(J' α).toAuxStruct96.aux_sym_3123 w (hc.1 α), (J' α).toAuxStruct96.fix _ (hc.1 α)⟩
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
    exact eq_of_finset_lem_289 hK (Finset.notMem_erase β _) fun i _ => hxK i
  set aux_sym_6930 := aux_sym_4518 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) with h_step_36903
  have h_step_35116 : aux_sym_1256.aux_sym_34 h_step_52565 aux_sym_6930 := (aux_lem_5172 h_step_52565).1.aux_sym_4518 fun α hα => aux_sym_9281 α (Finset.ne_of_mem_erase hα)
  have h_step_53672 : aux_sym_6440.aux_sym_181 aux_sym_6930 = 0 :=
    aux_sym_4539 _ _ fun α _ => (J' α).toAuxStruct96.mean _ (hBc.1 α)
  have h_step_52484 := aux_lem_13361 (W := w.A.toAuxStruct53) h_step_4800
  have h_step_7128 := aux_lem_13361 (W := w.A.toAuxStruct53) aux_sym_575
  have h_step_21173 : AuxNs3846 (aux_sym_6930 ⊞₂ aux_sym_9505 w.A.toAuxStruct53 fun o => e.auxDef_439 (B o)) :=
    aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, h_step_53672, h_step_52484.aux_sym_181, add_zero])
  have h_step_43357 : aux_sym_1256.aux_sym_34 h_step_52565 (aux_sym_9505 w.A.toAuxStruct53 fun o => e.auxDef_439 (B o)) := aux_sym_34.mono (aux_sym_9660 h_step_4800) h_step_37402
  have h_step_51970 : aux_sym_1256.aux_sym_34 X (aux_sym_9505 w.A.toAuxStruct53 fun o => e.auxDef_439 (X o)) := aux_sym_34.mono (aux_sym_9660 aux_sym_575) h_step_50673
  have aux_sym_10730 : aux_sym_1256.aux_sym_34 X (y₀.Y X) := y₀.fix X hX
  have aux_sym_2347 := aux_eq_lem_15109 (aux_sym_924 := h_step_52565) (aux_sym_4833 := X) hind hbx ((J' β).toAuxStruct96.aux_sym_3123 w h_step_6508)
    ((J' β).toAuxStruct96.fix _ h_step_6508) (aux_lem_17726 h_step_53672) h_step_52484 h_step_21173 h_step_35116 h_step_43357 aux_sym_10730 h_step_51970
  have aux_sym_7377 := aux_eq_lem_15109 (aux_sym_924 := h_step_52565) (aux_sym_4833 := X) h_step_5858 hbx ((J' β).toAuxStruct96.aux_sym_3123 w h_step_3096)
    ((J' β).toAuxStruct96.fix _ h_step_3096) (aux_lem_17726 h_step_53672) h_step_52484 h_step_21173 h_step_35116 h_step_43357 aux_sym_10730 h_step_51970
  rw [← (aux_sym_9780 h_step_45479).1] at aux_sym_2347 aux_sym_7377
  have hshift : (fun o => B' o β) = aux_sym_76 (fun o => B o β)
      (aux_sym_6518 ∘ aux_sym_352 (fun o => e.auxDef_439 (B o)) (fun o => e.auxDef_439 (X o))) := by
    funext o
    exact zmod_eq_lem_63 e π aux_sym_6518 (B o) (X o)
  show dist ((aux_sym_4518 Finset.univ (fun α => (J' α).Y fun o => B o α) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.auxDef_439 (B o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.auxDef_439 (X o)))
    ((aux_sym_4518 Finset.univ (fun α => (J' α).Y fun o => B' o α) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.auxDef_439 (B' o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.auxDef_439 (X o))) ≤ _
  simp only [one_smul]
  rw [split B hB, split B' hB', h_step_33797, hW', aux_sym_2347, aux_sym_7377]
  refine le_trans (dist_lem_19 _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, hshift]
  refine AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_54 w (J' β) h_step_6508 (h_step_4800.aux_sym_352 aux_sym_575)
    (Indep.mono hind (fun _ _ h => h) aux_sym_7253) hH aux_sym_6518 ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    linarith
  · intro c
    have h4 : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    have aux_sym_7333 : (0 : ℝ) < M β := by linarith
    rw [one_div, inv_mul_cancel₀ aux_sym_7333.ne']
    exact hκ c


end h_step_51090
end aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodDistNs9
