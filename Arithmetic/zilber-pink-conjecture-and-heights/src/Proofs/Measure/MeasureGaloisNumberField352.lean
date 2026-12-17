module
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Galois.GaloisNumberFieldDist22
import Proofs.Galois.GaloisNumberFieldDist28
import Proofs.Galois.GaloisNumberFieldAlgHomLe70
import Proofs.Finset.FinsetSumProd15
import Proofs.Metric.ZmodDistLog12
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureLinIndepZmodEq3
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_403 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : h.W.M.F) ∧ AuxNs3846 (0 : h.W.M.F) :=
  (aux_lem_16178 h Z).zero

theorem aux_sym_2604 (x : h.W.M.F) : aux_sym_6129 x x = aux_sym_2804 x ^ 2 := by
  unfold aux_sym_6129
  rw [dist_self]
  ring

theorem aux_eq_zero_lem_2037 (x : h.W.M.F) : aux_sym_6129 x 0 = 0 := by
  unfold aux_sym_6129 aux_sym_2804
  rw [dist_self]
  ring

theorem dist_eq_lem_54 {Γ₁ Γ₂ : Type} {Z₁ : aux_sym_1797 → Γ₁} {Z₂ : aux_sym_1797 → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : aux_sym_34 Z₁ a ∧ AuxNs3846 a) (ha' : aux_sym_34 Z₁ a' ∧ AuxNs3846 a') (hb : aux_sym_34 Z₂ b ∧ AuxNs3846 b) (hb' : aux_sym_34 Z₂ b' ∧ AuxNs3846 b') :
    dist (a ⊞₂ b) (a' ⊞₂ b') ^ 2 = dist a a' ^ 2 + dist b b' ^ 2 ∧
      (a ⊞₂ b) ⊞₂ (a' ⊞₂ b') = (a ⊞₂ a') ⊞₂ (b ⊞₂ b') := by
  have hP : AuxNs2970 fun _ : Unit => aux_sym_352 Z₁ Z₂ := by
    refine ⟨fun _ => Loc.aux_sym_352 hi.1 hi.2.1, fun c => ?_⟩
    rw [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun hω => hω default, fun hω u => by cases u; exact hω⟩
  have hS := aux_lem_31417 hP (fun _ => hi)
  have huniv : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by
    ext x
    cases x <;> simp
  have aux_sym_8036 : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  have key := dist_finset_eq_lem_6 h hS (x := Sum.elim (fun _ => a) (fun _ => b))
    (x' := Sum.elim (fun _ => a') (fun _ => b')) (fun k => by cases k; exacts [ha, hb])
    (fun k => by cases k; exacts [ha', hb'])
  rw [huniv] at key
  simp only [AuxNs2796.aux_eq_lem_14272 aux_sym_8036, Finset.sum_pair aux_sym_8036, Sum.elim_inl, Sum.elim_inr] at key
  exact key

theorem aux_eq_lem_13979 {Γ₁ Γ₂ : Type} {Z₁ : aux_sym_1797 → Γ₁} {Z₂ : aux_sym_1797 → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : aux_sym_34 Z₁ a ∧ AuxNs3846 a) (ha' : aux_sym_34 Z₁ a' ∧ AuxNs3846 a') (hb : aux_sym_34 Z₂ b ∧ AuxNs3846 b) (hb' : aux_sym_34 Z₂ b' ∧ AuxNs3846 b') :
    aux_sym_6129 (a ⊞₂ b) (a' ⊞₂ b') = aux_sym_6129 a a' + aux_sym_6129 b b' := by
  have h1 := (dist_eq_lem_54 h hi ha ha' hb hb').1
  have h2 := (dist_eq_lem_54 h hi ha (aux_lem_403 h Z₁) hb (aux_lem_403 h Z₂)).1
  have h3 := (dist_eq_lem_54 h hi ha' (aux_lem_403 h Z₁) hb' (aux_lem_403 h Z₂)).1
  simp only [aux_sym_4274] at h2 h3
  simp only [aux_sym_6129, aux_sym_2804]
  rw [h1, h2, h3]
  ring

theorem finset_sum_eq_lem_129 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k} (hX : AuxNs2970 h_step_54834)
    (a b : κ → h.W.M.F) (ha : ∀ k, aux_sym_34 (h_step_54834 k) (a k) ∧ AuxNs3846 (a k)) (hb : ∀ k, aux_sym_34 (h_step_54834 k) (b k) ∧ AuxNs3846 (b k)) :
    aux_sym_6129 (aux_sym_4518 Finset.univ a) (aux_sym_4518 Finset.univ b) = ∑ k, aux_sym_6129 (a k) (b k) := by
  have hz : aux_sym_4518 Finset.univ (fun _ : κ => (0 : h.W.M.F)) = 0 := by
    unfold aux_sym_4518
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih, aux_sym_4274]
  have h0 : ∀ k, aux_sym_34 (h_step_54834 k) (0 : h.W.M.F) ∧ AuxNs3846 (0 : h.W.M.F) := fun k => aux_lem_403 h (h_step_54834 k)
  have h1 := dist_finset_eq_lem_8 h hX a b ha hb
  have h2 := dist_finset_eq_lem_8 h hX a (fun _ => 0) ha h0
  have h3 := dist_finset_eq_lem_8 h hX b (fun _ => 0) hb h0
  rw [hz] at h2 h3
  simp only [aux_sym_6129, aux_sym_2804]
  rw [h1, h2, h3, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14

namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field aux_sym_9833

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

variable {sc : AuxStruct286} {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → ℕ} [∀ k, NeZero (M k)]
  {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ k, w.AuxNs3532 sc (M k) (a k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
  [∀ k, DecidableEq (Θ k)] (X : ∀ k, aux_sym_1797 → aux_sym_8728 w.D (M k)) (V : ∀ k, aux_sym_1797 → Θ k) {Δ : Type} (Z : aux_sym_1797 → Δ)
  (S : w.W.M.F)

theorem AuxNs1686.aux_lem_27160 (hX : ∀ k, AuxNs2909 (X k)) :
    (∀ k, aux_sym_34 (X k) (w.aux_sym_8035 (J k) (X k)) ∧ AuxNs3846 (w.aux_sym_8035 (J k) (X k))) ∧
      aux_sym_34 (fun o k => X k o) (w.algHomNnrealFinsetDef J X) ∧ AuxNs3846 (w.algHomNnrealFinsetDef J X) := by
  have hk : ∀ k, aux_sym_34 (X k) (w.aux_sym_8035 (J k) (X k)) ∧ AuxNs3846 (w.aux_sym_8035 (J k) (X k)) := fun k =>
    (aux_lem_16178 w.toAuxStruct6 (X k)).aux_sym_4518 fun τ' _ =>
      ⟨(AuxNs1686.AuxStruct96.aux_sym_2841 w (J k τ').toAuxStruct96).eqv.aux_sym_35 (hX k),
        (AuxNs1686.AuxStruct96.aux_sym_2841 w (J k τ').toAuxStruct96).aux_sym_3123 _ (hX k)⟩
  exact ⟨hk, (aux_lem_16178 w.toAuxStruct6 (fun o k => X k o)).aux_sym_4518 fun k _ =>
    ⟨(hk k).1.mono fun ω ω' hω => congrFun hω k, (hk k).2⟩⟩

theorem AuxNs1686.aux_lem_7796 (h_step_5023 : AuxNs2909 fun o k => (X k o, V k o)) :
    (aux_sym_34 (fun o k => (X k o, V k o)) (w.algHomNnrealFinsetDef J X) ∧ AuxNs3846 (w.algHomNnrealFinsetDef J X)) ∧
      (aux_sym_34 (fun o k => (X k o, V k o)) (aux_sym_9505 w.W fun o k => V k o) ∧ AuxNs3846 (aux_sym_9505 w.W fun o k => V k o)) ∧
      Indep (fun o k => X k o) (fun o k => V k o) ∧
      (aux_sym_34 (fun o k => X k o) (w.algHomNnrealFinsetDef J X) ∧ AuxNs3846 (w.algHomNnrealFinsetDef J X)) ∧
      (aux_sym_34 (fun o k => V k o) (aux_sym_9505 w.W fun o k => V k o) ∧ AuxNs3846 (aux_sym_9505 w.W fun o k => V k o)) ∧
      Loc (fun o k => V k o) := by
  obtain ⟨hU, hE⟩ := aux_iff_lem_1763.mp h_step_5023
  have h_step_6856 : ∀ k, AuxNs2909 (X k) := fun k => aux_sym_1069.aux_sym_9113 (E := X k) (E' := V k) (hU k)
  have hy := (w.aux_lem_27160 J X h_step_6856).2
  have h_step_27813 : auxDef_10189 (fun o k => X k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.fst (congrFun hω k)
  have h_step_17920 : auxDef_10189 (fun o k => V k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.snd (congrFun hω k)
  have h_step_47016 : Loc (fun o k => V k o) := Loc.aux_decl_1006 h_step_5023.1 h_step_17920
  have h_step_41594 : aux_sym_34 (fun o k => V k o) (aux_sym_9505 w.W fun o k => V k o) ∧ AuxNs3846 (aux_sym_9505 w.W fun o k => V k o) :=
    ⟨aux_sym_9660 h_step_47016, aux_lem_13361 h_step_47016⟩
  have hind : Indep (fun o k => X k o) (fun o k => V k o) :=
    aux_lem_22004 hE (A := X) (B := V) (fun k ω ω' hω => congrArg Prod.fst hω)
      (fun k ω ω' hω => congrArg Prod.snd hω) (fun k => AuxNs2909.aux_lem_150 (E := X k) (E' := V k) (hU k))
  exact ⟨⟨hy.1.mono h_step_27813, hy.2⟩, ⟨h_step_41594.1.mono h_step_17920, h_step_41594.2⟩, hind, hy, h_step_41594, h_step_47016⟩

theorem AuxNs1686.aux_eq_lem_10804 (h_step_5023 : AuxNs2909 fun o k => (X k o, V k o)) (aux_sym_5944 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : AuxNs3846 S ∧ aux_sym_34 Z S) :
    (w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o k => V k o)) ⊞₂ S = (w.algHomNnrealFinsetDef J X ⊞₂ S) ⊞₂ aux_sym_9505 w.W (fun o k => V k o) := by
  obtain ⟨hyA, h_step_11175, -⟩ := w.aux_lem_7796 J X V h_step_5023
  have key := (MeasureGaloisNs14.dist_eq_lem_54 w.toAuxStruct6 aux_sym_5944 hyA h_step_11175 ⟨hS.2, hS.1⟩ (MeasureGaloisNs14.aux_lem_403 w.toAuxStruct6 Z)).2
  simp only [aux_sym_4274] at key
  exact key.symm

theorem AuxNs1686.log_card_le_lem_105 (h_step_5023 : AuxNs2909 fun o k => (X k o, V k o)) (aux_sym_5944 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : AuxNs3846 S ∧ aux_sym_34 Z S) (N₀ : ℕ) {θ : ℝ}
    (hθ : ∀ k, aux_sym_6129 (w.aux_sym_8035 (J k) (X k)) (aux_sym_9505 w.W (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o))) ≤ θ) :
    aux_sym_6129 ((w.algHomNnrealFinsetDef J X ⊞₂ S) ⊞₂ aux_sym_9505 w.W (fun o k => V k o))
             (aux_sym_9505 w.W (fun o k => (zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o), V k o))) ≤
      ∑ k, Real.log (Fintype.card (Θ k)) + Fintype.card κ * θ := by
  rw [← w.aux_eq_lem_10804 J X V Z S h_step_5023 aux_sym_5944 hS]
  obtain ⟨hU, hE⟩ := aux_iff_lem_1763.mp h_step_5023
  have h_step_6856 : ∀ k, AuxNs2909 (X k) := fun k => aux_sym_1069.aux_sym_9113 (E := X k) (E' := V k) (hU k)
  have h_step_21418 : ∀ k, Indep (X k) (V k) := fun k => AuxNs2909.aux_lem_150 (E := X k) (E' := V k) (hU k)
  have h_step_35993 := (w.aux_lem_27160 J X h_step_6856).1
  obtain ⟨hyA, h_step_11175, -⟩ := w.aux_lem_7796 J X V h_step_5023
  have hiv : ∀ k, auxDef_10189 (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (X k) := fun k ω ω' hω => by
    simp only [AuxNs1686.algHomDef_175, hω]
  have h_step_852 : ∀ k, auxDef_10189 (aux_sym_352 (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (V k))
      (fun o => (X k o, V k o)) := fun k ω ω' hω => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
    exact Prod.ext (hiv k ω ω' h1) h2
  have h_step_33882 : ∀ k, auxDef_10189 (V k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.snd hω
  have hXE : ∀ k, auxDef_10189 (X k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.fst hω
  have hLE : ∀ k, Loc (fun o => (X k o, V k o)) := fun k => (hU k).1
  have h_step_47016 : ∀ k, Loc (V k) := fun k => Loc.aux_decl_1006 (hLE k) (h_step_33882 k)
  have h_step_48615 : ∀ k, Loc (aux_sym_352 (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (V k)) := fun k =>
    Loc.aux_decl_1006 (hLE k) (h_step_852 k)
  have h_step_53199 : ∀ k, Loc (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) := fun k => Loc.aux_decl_1006 (h_step_6856 k).1 (hiv k)
  have h_step_32887 : AuxNs2970 V := aux_lem_33519 hE h_step_33882
  have h_step_43961 : AuxNs2970 fun k => aux_sym_352 (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (V k) :=
    aux_lem_33519 hE h_step_852
  have h_step_41594 : aux_sym_9505 w.W (fun o k => V k o) = aux_sym_4518 Finset.univ fun k => aux_sym_9505 w.W (V k) :=
    (finset_eq_lem_162 w.toAuxStruct6 h_step_32887 h_step_47016).symm
  have hF' : aux_sym_9505 w.W (fun o k => (zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o), V k o)) =
      aux_sym_4518 Finset.univ fun k => aux_sym_9505 w.W (aux_sym_352 (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (V k)) :=
    (finset_eq_lem_162 w.toAuxStruct6 h_step_43961 h_step_48615).symm
  have h_step_38414 : ∀ k, aux_sym_34 (fun o => (X k o, V k o)) (w.aux_sym_8035 (J k) (X k)) ∧ AuxNs3846 (w.aux_sym_8035 (J k) (X k)) := fun k =>
    ⟨(h_step_35993 k).1.mono (hXE k), (h_step_35993 k).2⟩
  have h_step_20144 : ∀ k, aux_sym_34 (fun o => (X k o, V k o)) (aux_sym_9505 w.W (V k)) ∧ AuxNs3846 (aux_sym_9505 w.W (V k)) := fun k =>
    ⟨(aux_sym_9660 (h_step_47016 k)).mono (h_step_33882 k), aux_lem_13361 (h_step_47016 k)⟩
  have hP : w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o k => V k o) =
      aux_sym_4518 Finset.univ fun k => w.aux_sym_8035 (J k) (X k) ⊞₂ aux_sym_9505 w.W (V k) := by
    rw [h_step_41594]
    exact finset_eq_lem_91 w.toAuxStruct6 hE _ _ h_step_38414 h_step_20144
  have hPc : aux_sym_34 (fun o k => (X k o, V k o)) (w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o k => V k o)) ∧
      AuxNs3846 (w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o k => V k o)) :=
    (aux_lem_16178 w.toAuxStruct6 _).box _ hyA _ h_step_11175
  have h_step_18805 : Loc (fun o k => (zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o), V k o)) :=
    Loc.aux_decl_1006 h_step_5023.1 fun ω ω' hω => funext fun k => h_step_852 k ω ω' (congrFun hω k)
  have h_step_41371 : aux_sym_34 (fun o k => (X k o, V k o)) (aux_sym_9505 w.W (fun o k => (zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o), V k o))) ∧
      AuxNs3846 (aux_sym_9505 w.W (fun o k => (zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o), V k o))) :=
    ⟨(aux_sym_9660 h_step_18805).mono fun ω ω' hω => funext fun k => h_step_852 k ω ω' (congrFun hω k), aux_lem_13361 h_step_18805⟩
  have e1 := MeasureGaloisNs14.aux_eq_lem_13979 w.toAuxStruct6 aux_sym_5944 hPc h_step_41371 ⟨hS.2, hS.1⟩ (MeasureGaloisNs14.aux_lem_403 w.toAuxStruct6 Z)
  rw [aux_sym_4274, MeasureGaloisNs14.aux_eq_zero_lem_2037, add_zero] at e1
  rw [e1, hP, hF']
  have h_step_49614 : ∀ k, aux_sym_34 (fun o => (X k o, V k o))
      (aux_sym_9505 w.W (aux_sym_352 (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (V k))) ∧
      AuxNs3846 (aux_sym_9505 w.W (aux_sym_352 (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (V k))) := fun k =>
    ⟨(aux_sym_9660 (h_step_48615 k)).mono (h_step_852 k), aux_lem_13361 (h_step_48615 k)⟩
  rw [MeasureGaloisNs14.finset_sum_eq_lem_129 w.toAuxStruct6 hE _ _ (fun k => (aux_lem_16178 w.toAuxStruct6 _).box _ (h_step_38414 k) _ (h_step_20144 k))
    h_step_49614]
  have hk : ∀ k, aux_sym_6129 (w.aux_sym_8035 (J k) (X k) ⊞₂ aux_sym_9505 w.W (V k))
      (aux_sym_9505 w.W (aux_sym_352 (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (V k))) ≤
      θ + Real.log (Fintype.card (Θ k)) := by
    intro k
    have h_step_52978 : Indep (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 (X k) o)) (V k) :=
      (h_step_21418 k).mono (hiv k) fun _ _ h => h
    rw [(aux_sym_9780 (W := w.W) h_step_52978).1]
    rw [MeasureGaloisNs14.aux_eq_lem_13979 w.toAuxStruct6 (h_step_21418 k) (h_step_35993 k) ⟨aux_sym_9660 (h_step_53199 k) |>.mono (hiv k), aux_lem_13361 (h_step_53199 k)⟩
      ⟨aux_sym_9660 (h_step_47016 k), aux_lem_13361 (h_step_47016 k)⟩ ⟨aux_sym_9660 (h_step_47016 k), aux_lem_13361 (h_step_47016 k)⟩]
    rw [MeasureGaloisNs14.aux_sym_2604, aux_eq_lem_12804 (h_step_47016 k)]
    exact add_le_add (hθ k) (aux_sym_9833.log_card_le_lem_38 (h_step_47016 k))
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem AuxNs1686.aux_lem_13924 (h_step_5023 : AuxNs2909 fun o k => (X k o, V k o)) (aux_sym_5944 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : AuxNs3846 S ∧ aux_sym_34 Z S) :
    aux_sym_2804 ((w.algHomNnrealFinsetDef J X ⊞₂ S) ⊞₂ aux_sym_9505 w.W (fun o k => V k o)) ^ 2 =
      aux_sym_2804 (w.algHomNnrealFinsetDef J X) ^ 2 + aux_sym_2804 S ^ 2 + H (fun o k => V k o) := by
  rw [← w.aux_eq_lem_10804 J X V Z S h_step_5023 aux_sym_5944 hS]
  obtain ⟨hyA, h_step_11175, hind, h_step_44705, h_step_35299, h_step_47016⟩ := w.aux_lem_7796 J X V h_step_5023
  have hPc : aux_sym_34 (fun o k => (X k o, V k o)) (w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o k => V k o)) ∧
      AuxNs3846 (w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o k => V k o)) :=
    (aux_lem_16178 w.toAuxStruct6 _).box _ hyA _ h_step_11175
  have e1 := MeasureGaloisNs14.aux_eq_lem_13979 w.toAuxStruct6 aux_sym_5944 hPc hPc ⟨hS.2, hS.1⟩ ⟨hS.2, hS.1⟩
  have e2 := MeasureGaloisNs14.aux_eq_lem_13979 w.toAuxStruct6 hind h_step_44705 h_step_44705 h_step_35299 h_step_35299
  simp only [MeasureGaloisNs14.aux_sym_2604] at e1 e2
  rw [e1, e2, aux_eq_lem_12804 h_step_47016]
  ring

theorem AuxNs1686.aux_eq_lem_313 (h_step_5023 : AuxNs2909 fun o k => (X k o, V k o)) (aux_sym_5944 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : AuxNs3846 S ∧ aux_sym_34 Z S) :
    (w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o k => V k o)) ⊞₂ S = (w.algHomNnrealFinsetDef J X ⊞₂ S) ⊞₂ aux_sym_9505 w.W (fun o k => V k o) :=
  w.aux_eq_lem_10804 J X V Z S h_step_5023 aux_sym_5944 hS

end aux_sym_9833.Field.AuxNs305

