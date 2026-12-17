module
public import Proofs.Measure.MeasureIntegrableMatrixDefs2
public import Proofs.General.AuxModule7
import Proofs.Matrix.MatrixFinsetEvalLe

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

private theorem eq_of_matrix_lem_380 {ι κ : Type} [Fintype ι] [Fintype κ] {M : aux_sym_3844.{0} ℚ} {c : ℚ} (hc : IsUnit c)
    (t : Matrix κ ι ℚ) (A : M.Sub ι) (B : M.Sub κ) : A.map (c • t) = A.map t ∧ B.aux_sym_254 (c • t) = B.aux_sym_254 t :=
  ⟨Subtype.ext (by simp [eq_of_matrix_lem_88, Submodule.map_smul, hc.ne_zero]),
    Subtype.ext (by simp [eq_of_matrix_lem_88, Submodule.comap_smul, hc.ne_zero])⟩

theorem eq_of_matrix_lem_204 (M : aux_sym_3844.{0} ℚ) (hm : M.aux_sym_127 = 1) (T : aux_sym_223) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.AuxNs94 (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.aux_sym_332 (T.aux_decl_279 (AuxStruct26.Sub.aux_decl_369 v fun i => V (a i))) = aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => U (a i))) :
    ∃ b : AuxNs3899 M T, ∀ a, b.aux_sym_2528 (U a) = V a := by
  obtain ⟨f, hU, hrk, hinf, aux_sym_5060⟩ := aux_eq_lem_10353 gen pure (top.imp fun _ h => h.1) rk
  have hi : ∀ {ι : Type} [Fintype ι] (S S' : M.Sub ι), (f ι (S ⊓ S')).1 = (f ι S).1 ⊓ (f ι S').1 :=
    fun S S' => congrArg Subtype.val (hinf _ S S')
  have mono : ∀ {ι : Type} [Fintype ι] {S S' : M.Sub ι}, S ≤ S' → (f ι S).1 ≤ (f ι
      S').1 := fun h => by
    rw [← inf_eq_left.2 h, hi]; exact inf_le_right
  have hs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      T.aux_decl_279 ((f ι S).1.map t) = (f κ (S.map (aux_sym_9362 ℚ t))).1 := fun t S => by rw [aux_sym_5060]; rfl
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (aux_sym_9362 ℚ t))).1 := fun t S => hs t S ▸
    (tendsto_nhds_le_lem_5 (T.matrix_fld_28 t _ (f _ S).2.1) (le_of_matrix_lem_27 t (f _ S).2.2.1)).2.1
  have h_step_17226 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      S.map (aux_sym_9362 ℚ t) ≤ S' → (f ι S).1 ≤ (f κ S').1.aux_sym_254 t := fun t S S' h =>
    iff_of_matrix_lem_7.1 ((hle t S).trans (mono h))
  refine ⟨⟨⟨fun S => (f _ S).1, fun _ _ h => mono h⟩, fun S => ⟨(f _ S).2, hrk _ S⟩, fun S S' => ?_,
    fun t S S' => ?_, fun t S => ?_⟩, hU⟩
  · have hp := (f _ S).2.aux_sym_6126 (f _ S').2
    show (f _ _).1 = ((f _ S).1).aux_sym_6126 (f _ S').1
    refine AuxNs94.aux_eq_lem_154 (f _ _).2 hp.1 ?_ (by rw [hp.2, hrk, hrk, hrk, aux_sym_3844.aux_eq_lem_431])
    rw [aux_eq_lem_12568 (f _ S).1]
    refine le_inf (h_step_17226 _ _ _ ?_) (h_step_17226 _ _ _ ?_) <;> rw [aux_sym_4279, iff_of_matrix_lem_7, aux_eq_lem_12568]
    exacts [inf_le_left, inf_le_right]
  · have hX := (f _ S).2
    have hY := (f _ S').2
    show (f _ _).1 = (f _ S).1 ⊓ ((f _ S').1).aux_sym_254 t
    refine AuxNs94.aux_eq_lem_154 (f _ _).2 (hX.aux_sym_1331 t hY) (le_inf (mono inf_le_left) (h_step_17226 _ _ _
        (iff_of_matrix_lem_7.2 inf_le_right))) ?_
    have e1 := eq_of_matrix_lem_746 (hX.aux_sym_1331 t hY) t
    rw [inf_assoc, ← AuxStruct26.Sub.eq_of_matrix_lem_9, inf_bot_eq, eq_of_matrix_lem_378, aux_eq_lem_12753 (T.matrix_fld_28 t _ hX.1)
        (le_of_matrix_lem_27 t hX.2.1) hY.1 hY.2.1,
      aux_lem_24490 hY, hs, ← hi, hrk] at e1
    have e2 := eq_of_matrix_lem_746 hX t
    rw [hs, hrk, hrk] at e2
    have m1 := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) (S ⊓ S'.aux_sym_254 (aux_sym_9362 ℚ t))
    rw [eq_of_matrix_lem_378, inf_assoc, ← AuxStruct26.Sub.eq_of_matrix_lem_9, inf_bot_eq] at m1
    have aux_sym_1112 := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S
    rw [hrk]; linarith
  · exact hle t S

namespace AuxNs3899
variable {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} (b : AuxNs3899 M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_eq_lem_9487 (hm : M.aux_sym_127 = 1) : b.aux_sym_2528 (⊤ : M.Sub ι) = T.o.pow ι :=
  AuxNs94.aux_eq_lem_154 (b.pure ⊤).1 aux_lem_29874.1 (b.pure ⊤).1.2.1 (by rw [(b.pure ⊤).2, aux_sym_3844.aux_eq_lem_930, hm,
      mul_one, aux_lem_29874.2])
theorem aux_eq_lem_7196 : b.aux_sym_2528 (⊥ : M.Sub ι) = ⊥ :=
  (AuxNs94.aux_eq_lem_154 aux_lem_25738.1 (b.pure ⊥).1 bot_le (by rw [(b.pure ⊥).2, aux_sym_3844.aux_eq_zero_lem_1398,
      aux_lem_25738.2])).symm
theorem aux_eq_lem_9675 (S S' : M.Sub ι) : b.aux_sym_2528 (S ⊓ S') = b.aux_sym_2528 S ⊓ b.aux_sym_2528 S' := by
  classical
  simpa [matrix_eq_lem_242] using b.comap (1 : Matrix ι ι ℤ) S S'
theorem aux_eq_lem_6338 (S S' : M.Sub ι) : b.aux_sym_2528 (S ⊔ S') = T.aux_decl_279 (b.aux_sym_2528 S ⊔ b.aux_sym_2528 S') := by
  have hX := (b.pure S).1
  have hY := (b.pure S').1
  have hC := (T.C ι).sup_mem hX.1 hY.1
  have e := aux_eq_lem_11492 hX.1 hX.2.1 hY.1 hY.2.1
  rw [aux_lem_24490 hX, aux_lem_24490 hY, aux_lem_24490 (hX.aux_decl_208 hY), ← b.aux_eq_lem_9675, (b.pure (S ⊓ S')).2, (b.pure S).2,
      (b.pure S').2] at e
  refine (AuxNs94.aux_eq_lem_154 (tendsto_nhds_le_lem_5 hC (sup_le hX.2.1 hY.2.1)).1 (b.pure _).1
    (aux_lem_10835 hC (b.pure _).1 (sup_le (b.aux_sym_2528.mono le_sup_left) (b.aux_sym_2528.mono le_sup_right))) ?_).symm
  rw [(b.pure _).2]; linarith [aux_sym_3844.aux_eq_lem_14465 S S']
theorem ennreal_le_lem_30 (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.aux_sym_2528 S) (T.aux_sym_3054 φ (b.aux_sym_2528 S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  have h := (b.pure S).1.ennreal_le_lem_30 (b.pure S').1 hφ
  rw [← b.aux_eq_lem_9675, (b.pure S).2, (b.pure (S ⊓ S')).2] at h
  refine h.trans_eq ?_
  rw [aux_sym_3844.ennreal_eq_lem_27, ← ENNReal.ofReal_mul hφ]; rfl
private theorem aux_sym_6195 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.aux_sym_2528 (S.map (aux_sym_9362 ℚ t)) = T.aux_decl_279 ((b.aux_sym_2528 S).map t) := by
  have hX := (b.pure S).1
  have hC := T.matrix_fld_28 t _ hX.1
  refine (AuxNs94.aux_eq_lem_154 (tendsto_nhds_le_lem_5 hC (le_of_matrix_lem_27 t hX.2.1)).1 (b.pure _).1 (aux_lem_10835 hC (b.pure _).1
      (b.map t S)) ?_).symm
  have e := eq_of_matrix_lem_746 hX t
  have k := b.comap t S ⊥
  rw [b.aux_eq_lem_7196] at k
  rw [← k, (b.pure S).2, (b.pure _).2] at e
  have m := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S
  rw [(b.pure _).2]; linarith

section AuxStruct247
variable {Γ : Type} [Group Γ] (a : AuxStruct26.AuxStruct247 Γ M.toAuxStruct26) (a' : T.AuxStruct247 Γ) (g : Γ)
private theorem aux_eq_lem_14194 (hm : M.aux_sym_127 = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.aux_sym_2528 U) = b.aux_sym_2528 ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 𝒰 ι S) :
    a'.app g (b.aux_sym_2528 S) = b.aux_sym_2528 ((a.hom g).app ι S) := by
  have h_step_38566 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
      b.aux_sym_2528 (X.aux_sym_254 (aux_sym_9362 ℚ t)) = T.o.pow ι ⊓ (b.aux_sym_2528 X).aux_sym_254 t := fun t X => by
    have := b.comap t ⊤ X; rwa [top_inf_eq, b.aux_eq_lem_9487 hm] at this
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [b.aux_eq_lem_7196, a'.aux_decl_417, AuxStruct26.Hom.aux_sym_7875, b.aux_eq_lem_7196]
  | @inf ι _ A B _ _ h_step_34693 h_step_53008 =>
    rw [b.aux_eq_lem_9675, a'.aux_decl_208 g (b.pure A).1.1 (b.pure B).1.1, h_step_34693, h_step_53008, AuxStruct26.Hom.aux_eq_lem_2067, b.aux_eq_lem_9675]
  | @sup ι _ A B _ _ h_step_34693 h_step_53008 =>
    have hX := (b.pure A).1
    have hY := (b.pure B).1
    rw [b.aux_eq_lem_6338, a'.aux_decl_279 g ((T.C ι).sup_mem hX.1 hY.1) (sup_le hX.2.1 hY.2.1), a'.sup g _
        hX.1 _ hY.1, h_step_34693, h_step_53008,
      AuxStruct26.Hom.aux_sym_1511, b.aux_eq_lem_6338]
  | @map ι κ _ _ t A _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_eq_lem_278 t
    have hX := (b.pure A).1
    rw [(a.hom g).aux_sym_2216, (eq_of_matrix_lem_380 hc _ _ ⊥).1, (eq_of_matrix_lem_380 hc _ _ ⊥).1, b.aux_sym_6195, b.aux_sym_6195,
      a'.aux_decl_279 g (T.matrix_fld_28 _ _ hX.1) (le_of_matrix_lem_27 _ hX.2.1), a'.map g _ _ hX.1, ih]
  | @comap ι κ _ _ t B _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_eq_lem_278 t
    rw [(a.hom g).matrix_fld_24, (eq_of_matrix_lem_380 hc _ ⊥ _).2, (eq_of_matrix_lem_380 hc _ ⊥ _).2, h_step_38566, h_step_38566,
      a'.aux_sym_1331 g _ _ aux_mem_lem_2553 _ (b.pure B).1.1, a'.o, ih]
end AuxStruct247

theorem aux_sym_8677 (hm : M.aux_sym_127 = 1) {Γ : Type} [Group Γ] (a : AuxStruct26.AuxStruct247 Γ M.toAuxStruct26)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) ((a.hom g).app ι S) = aux_sym_3844.aux_sym_6360 S) (a' : T.AuxStruct247 Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.aux_sym_2528 U) = b.aux_sym_2528 ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.aux_sym_2528 S) = b.aux_sym_2528 ((a.hom g).app ι S) := by
  let P := fun F : M.Sub ι → T.Sub ι => (∀ S, F S ∈ T.C ι) ∧
    ∀ S S' (φ : ℕ), T.rel (F S) (T.aux_sym_3054 φ (F S')) ≤ ENNReal.ofReal φ * M.rel S S'
  have key : ∀ F G, P F → P G → (∀ B, AuxStruct26.AuxNs457 𝒰 ι B → F B = G B) → ∀ S, F S ≤ G S := by
    rintro F G ⟨hF, lF⟩ ⟨hG, aux_sym_6553⟩ e S
    refine aux_le_lem_7928 (hF S) (hG S) fun φ => T.strict (le_antisymm (ENNReal.le_of_forall_pos_le_add
        fun ε hε _ => ?_) bot_le)
    obtain ⟨δ, aux_sym_6035, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ φ * δ ≤ ε := ⟨ε / (φ + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [ε.coe_nonneg]⟩
    obtain ⟨B, hB, hd⟩ := (gen ι ▸ Set.mem_univ S : S ∈ M.aux_sym_995 𝒰 ι) δ aux_sym_6035
    have w : T.rel (T.aux_sym_3054 φ (G B)) (T.aux_sym_3054 φ (G S)) ≤ T.rel (G B) (T.aux_sym_3054 φ (G S)) := by
      simpa [aux_sym_223.aux_sym_3054, sup_assoc] using AuxStruct318.aux_le_lem_7067 _ (G B) (T.aux_sym_3054 φ (G S)) (T.aux_sym_9569 φ
          (T.o.pow ι))
    calc T.rel (F S) (T.aux_sym_3054 φ (G S)) ≤ T.rel (F S) (T.aux_sym_3054 φ (G B)) + T.rel (T.aux_sym_3054 φ (G B)) (T.aux_sym_3054 φ
        (G S)) :=
          AuxStruct318.aux_le_lem_7259 _ _ _ _
      _ ≤ ENNReal.ofReal φ * M.rel S B + ENNReal.ofReal φ * M.rel B S :=
          add_le_add (e B hB ▸ lF S B φ) (w.trans (aux_sym_6553 B S φ))
      _ ≤ 0 + ε := by
          rw [← mul_add, aux_sym_3844.ennreal_eq_lem_27, aux_sym_3844.ennreal_eq_lem_27, ← ENNReal.ofReal_add
            (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _), ← AuxStruct315.aux_eq_lem_3486,
            ← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hδ)
  have aux_sym_6514 : P fun S => a'.app g (b.aux_sym_2528 S) := ⟨fun S => a'.mem g _ (b.pure S).1.1, fun S S' φ => by
    dsimp only
    have hw := (T.C ι).sup_mem (b.pure S').1.1 (T.aux_sym_7336 φ _ aux_mem_lem_2553)
    rw [aux_sym_223.aux_sym_3054, ← a'.aux_eq_lem_2090 g φ, ← a'.sup g _ (b.pure S').1.1 _ (T.aux_sym_7336 _ _ aux_mem_lem_2553), a'.rel g
        _ (b.pure S).1.1 _ hw]
    exact b.ennreal_le_lem_30 S S' (Nat.cast_nonneg φ)⟩
  have aux_sym_1208 : P fun S => b.aux_sym_2528 ((a.hom g).app ι S) := ⟨fun S => (b.pure _).1.1, fun S S' φ =>
    (b.ennreal_le_lem_30 _ _ (Nat.cast_nonneg φ)).trans_eq (by rw [aux_sym_3844.AuxNs2400.rel (ha g)])⟩
  have e := fun B (hB : AuxStruct26.AuxNs457 𝒰 ι B) => aux_eq_lem_14194 b a a' g hm (h g) hB
  exact le_antisymm (key _ _ aux_sym_6514 aux_sym_1208 e S) (key _ _ aux_sym_1208 aux_sym_6514 (fun B hB => (e B hB).symm) S)
end AuxNs3899

end aux_sym_4249
