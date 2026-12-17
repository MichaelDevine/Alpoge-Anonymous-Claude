module

public import Proofs.Measure.MeasureIntegrableMatrixDefs
public import Proofs.General.AuxModule7
import Proofs.Matrix.MatrixEvalLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
open AuxStruct26.Sub aux_sym_223 AuxNs5586
universe u

structure AuxNs3899 (M : aux_sym_3844.{0} ℚ) (T : aux_sym_223) where
  aux_sym_2528 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.AuxNs94 (aux_sym_2528 S) ∧ T.aux_sym_332 (aux_sym_2528 S) = aux_sym_3844.aux_sym_6360 S
  aux_sym_6126 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    aux_sym_2528 (S.aux_sym_6126 S' : M.Sub (ι ⊕ κ)) = (aux_sym_2528 S).aux_sym_6126 (aux_sym_2528 S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    aux_sym_2528 (S ⊓ S'.aux_sym_254 (aux_sym_9362 ℚ t)) = aux_sym_2528 S ⊓ (aux_sym_2528 S').aux_sym_254 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (aux_sym_2528 S).map t ≤ aux_sym_2528 (S.map (aux_sym_9362 ℚ t))

theorem eq_of_matrix_lem_204 (M : aux_sym_3844.{0} ℚ) (hm : M.aux_sym_127 = 1) (T : aux_sym_223) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.AuxNs94 (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.aux_sym_332 (T.aux_decl_279 (AuxStruct26.Sub.aux_decl_369 v fun i => V (a i))) = aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => U (a i))) :
    ∃ b : AuxNs3899 M T, ∀ a, b.aux_sym_2528 (U a) = V a := by
  obtain ⟨f, atom, h_step_23095, h_step_18262, map_f⟩ := aux_eq_lem_10353 gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (h_step_18262 ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (aux_sym_9362 ℚ t))).1 := fun t S => by
    rw [map_f]
    exact aux_le_lem_2404 (T.matrix_fld_28 t _ (f _ S).2.1) (le_of_matrix_lem_27 t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.aux_sym_254 (aux_sym_9362 ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.aux_sym_254 t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.aux_eq_lem_154 (hS.aux_sym_1331 t hB) (le_inf (mono ι inf_le_left)
      (iff_of_matrix_lem_7.1 ((map_le t _).trans (mono κ (iff_of_matrix_lem_7.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := eq_of_matrix_lem_746 (hS.aux_sym_1331 t hB) t
    have h₂ := eq_of_matrix_lem_746 hS t
    have h₃ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) (S ⊓ B.aux_sym_254 (aux_sym_9362 ℚ t))
    have h₄ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S
    have h₅ : T.aux_sym_332 (T.aux_decl_279 ((f ι S).1.map t)) = aux_sym_3844.aux_sym_6360 (S.map (aux_sym_9362 ℚ t) : M.Sub κ) := by
      rw [← h_step_23095, map_f]; rfl
    have h₆ : T.aux_sym_332 (T.aux_decl_279 ((f ι S).1.map t) ⊓ (f κ B).1) = aux_sym_3844.aux_sym_6360 (S.map (aux_sym_9362 ℚ t) ⊓ B : M.Sub κ) := by
      rw [← h_step_23095, h_step_18262, map_f]; rfl
    rw [eq_of_matrix_lem_378, inf_assoc, ← AuxStruct26.Sub.eq_of_matrix_lem_9, inf_bot_eq] at h₁ h₃
    rw [aux_eq_lem_12753 (T.matrix_fld_28 t _ hS.1) (le_of_matrix_lem_27 t hS.2.1) hB.1 hB.2.1, aux_lem_24490 hB] at h₁
    rw [h_step_23095] at h₂ ⊢
    linarith
  have h_step_11610 : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.aux_eq_lem_154 aux_lem_29874.1 (f ι ⊤).2.2.1 (by rw [aux_lem_29874.2, h_step_23095, aux_sym_3844.aux_eq_lem_930, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, h_step_23095 _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.aux_sym_6126 B)).1 = (f ι S).1.aux_sym_6126 (f κ B).1
  rw [aux_eq_lem_12568, ← top_inf_eq (S.aux_sym_254 _), ← aux_sym_4279 (R := ℚ), ← aux_sym_4279 (R := ℚ), comap_f, comap_f, h_step_11610,
    inf_assoc, ← aux_eq_lem_12568, aux_eq_lem_568, inf_eq_right.2 (aux_le_lem_2000 (f ι S).2.2.1 (f κ B).2.2.1)]

namespace AuxNs3899
variable {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} (b : AuxNs3899 M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_eq_lem_9487 (hm : M.aux_sym_127 = 1) : b.aux_sym_2528 (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.aux_eq_lem_154 aux_lem_29874.1 (b.pure ⊤).1.2.1 (by rw [aux_lem_29874.2, (b.pure ⊤).2, aux_sym_3844.aux_eq_lem_930, hm, mul_one])
theorem aux_eq_lem_7196 : b.aux_sym_2528 (⊥ : M.Sub ι) = ⊥ :=
  (aux_lem_25738.1.aux_eq_lem_154 (b.pure ⊥).1 bot_le (by rw [aux_lem_25738.2, (b.pure ⊥).2, aux_sym_3844.aux_eq_zero_lem_1398])).symm
theorem aux_eq_lem_9675 (S S' : M.Sub ι) : b.aux_sym_2528 (S ⊓ S') = b.aux_sym_2528 S ⊓ b.aux_sym_2528 S' := by
  classical
  simpa only [matrix_eq_lem_242, aux_lem_27450] using b.comap 1 S S'
private theorem aux_sym_6195 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.aux_sym_2528 (S.map (aux_sym_9362 ℚ t)) = T.aux_decl_279 ((b.aux_sym_2528 S).map t) := by
  have hS := (b.pure S).1
  refine ((tendsto_nhds_le_lem_5 (T.matrix_fld_28 t _ hS.1) (le_of_matrix_lem_27 t hS.2.1)).1.aux_eq_lem_154 (b.pure _).1
    (aux_lem_10835 (T.matrix_fld_28 t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := eq_of_matrix_lem_746 hS t
  rw [← b.aux_eq_lem_7196, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S]
theorem aux_eq_lem_6338 (S S' : M.Sub ι) : b.aux_sym_2528 (S ⊔ S') = T.aux_decl_279 (b.aux_sym_2528 S ⊔ b.aux_sym_2528 S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((tendsto_nhds_le_lem_5 mem (sup_le hS.2.1 hS'.2.1)).1.aux_eq_lem_154 (b.pure _).1
    (aux_lem_10835 mem (b.pure _).1 (b.aux_sym_2528.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := aux_eq_lem_11492 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [aux_lem_24490 hS, aux_lem_24490 hS', aux_lem_24490 (hS.aux_decl_208 hS'), ← b.aux_eq_lem_9675, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [aux_sym_3844.aux_eq_lem_14465 S S']
theorem ennreal_le_lem_30 (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.aux_sym_2528 S) (T.aux_sym_3054 φ (b.aux_sym_2528 S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.ennreal_le_lem_30 (b.pure S').1 hφ).trans_eq ?_
  rw [← b.aux_eq_lem_9675, (b.pure _).2, (b.pure _).2, ← aux_sym_3844.aux_eq_lem_7888 inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (aux_sym_3844.aux_ne_lem_71 _ _), M.fld_2898]

section AuxStruct247
variable {Γ : Type} [Group Γ] (a : AuxStruct26.AuxStruct247 Γ M.toAuxStruct26) (a' : T.AuxStruct247 Γ) (g : Γ)

private theorem aux_eq_lem_14194 (hm : M.aux_sym_127 = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.aux_sym_2528 U) = b.aux_sym_2528 ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 𝒰 ι S) :
    a'.app g (b.aux_sym_2528 S) = b.aux_sym_2528 ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [AuxStruct26.Hom.aux_sym_7875, b.aux_eq_lem_7196, a'.aux_decl_417]
  | inf _ _ e e' => rw [AuxStruct26.Hom.aux_eq_lem_2067, b.aux_eq_lem_9675, b.aux_eq_lem_9675, a'.aux_decl_208 g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [AuxStruct26.Hom.aux_sym_1511, b.aux_eq_lem_6338, b.aux_eq_lem_6338,
      a'.aux_decl_279 g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := matrix_eq_lem_278 t
    rw [eq_of_matrix_lem_555 hc, AuxStruct26.Hom.aux_sym_2216, b.aux_sym_6195, b.aux_sym_6195,
      a'.aux_decl_279 g (T.matrix_fld_28 t _ hA.1) (le_of_matrix_lem_27 t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := matrix_eq_lem_278 t
    rw [eq_of_matrix_lem_911 hc, AuxStruct26.Hom.matrix_fld_24, ← top_inf_eq (B.aux_sym_254 _),
      ← top_inf_eq (((a.hom g).app _ B).aux_sym_254 _), b.comap, b.comap, b.aux_eq_lem_9487 hm,
      a'.aux_sym_1331 g t _ aux_mem_lem_2553 _ (b.pure B).1.1, a'.o, e]
end AuxStruct247

theorem aux_sym_8677 (hm : M.aux_sym_127 = 1) {Γ : Type} [Group Γ] (a : AuxStruct26.AuxStruct247 Γ M.toAuxStruct26)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) ((a.hom g).app ι S) = aux_sym_3844.aux_sym_6360 S) (a' : T.AuxStruct247 Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.aux_sym_2528 U) = b.aux_sym_2528 ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.aux_sym_2528 S) = b.aux_sym_2528 ((a.hom g).app ι S) := by
  let f : M.Sub ι → auxDef_6777 T ι := fun S => ⟨a'.app g (b.aux_sym_2528 S), (a'.aux_lem_276 g (b.pure S).1).1⟩
  let f' : M.Sub ι → auxDef_6777 T ι := fun S => ⟨b.aux_sym_2528 ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.aux_sym_85 g (b.pure A).1.1 (b.pure B).1.1).2 (b.aux_sym_2528.mono le)
  have hf' : Monotone f' := fun A B le => b.aux_sym_2528.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (AuxStruct315.aux_eq_lem_7791 (s := {B | AuxStruct26.AuxNs457 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (AuxStruct315.aux_le_lem_4863 hf fun A => (a'.aux_lem_276 g (b.pure A).1).2.trans (b.pure A).2)
    (AuxStruct315.aux_le_lem_4863 hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.aux_eq_lem_14194 a a' g hm (h g) hB)) S)
end AuxNs3899

end aux_sym_4249
