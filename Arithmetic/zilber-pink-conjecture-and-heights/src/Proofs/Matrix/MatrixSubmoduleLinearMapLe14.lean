import Proofs.Matrix.MatrixSubmoduleLinearMap109
import Proofs.General.Subgroup6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279
open AuxNs383.aux_sym_5238 (aux_subset_lem_65)
variable {D D' E : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {𝓕 : Set (aux_sym_3583 D.n ℝ → ℂ)} (v : aux_sym_6649)
include v

theorem AuxNs34.aux_lem_13846 (h : AuxNs34 D Γ 𝓕) {γ p} (g : γ ∈ Γ) (u : p ∈ D.X) : D.sd (aux_sym_47 γ p) ≤ D.sd p :=
  have k := h.aux_sym_4565 _ p (L.aux_lem_4423 (L.aux_lem_32166 u))
  (h.aux_lem_26632 v (h.aux_sym_218 v u).1.1 (h.aux_decl_130 k.1.1 g (h.aux_sym_218 v u).1.2)).trans k.2.le
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : aux_sym_3583 D.n ℝ} (h : auxDef_688 e) (u : x ∈ D.X)
include h u
theorem aux_lem_6584 {K y z} (k : D'.aux_sym_5787 K y) (m : z ∈ D'.aux_sym_179 K y) : E.sd (aux_sym_5035 e x z) ≤ E.sd (aux_sym_5035 e x y) + D'.aux_sym_5355 K y := by
  have r : aux_sym_4713 (K.map ((linearMapDef_122 ℚ e).comp (LinearMap.inr ℚ _ _))) = (aux_sym_4713 K).map ((linearMapDef_122 ℝ e).comp (LinearMap.inr ℝ _ _)) := by
    simp only [aux_sym_4713, Submodule.map_span, Submodule.map_coe, image_image]
    exact congrArg _ (image_congr fun a _ => (aux_eq_lem_13913 0 a).trans (congrArg (aux_sym_5035 e · _) (funext fun _ => Rat.cast_zero)))
  have n : E.aux_sym_5787 (K.map ((linearMapDef_122 ℚ e).comp (LinearMap.inr ℚ _ _))) (aux_sym_5035 e x y) := ⟨(aux_iff_lem_1557 h x y).2 ⟨u, k.1⟩, by
    rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact ⟨_, k.2.1 a i b j, ((aux_eq_lem_15649 h 0 0 a b).trans (congrArg (aux_sym_5035 e · _) (mulVec_zero _))).symm⟩, fun a i => by
    obtain ⟨b, j, o⟩ := r.le (L.aux_sym_7515 i)
    exact r.ge ⟨_, L.aux_sym_10238 k.2.2 b j, o ▸ ((aux_eq_lem_15649 h x 0 y b).trans (congrArg (aux_sym_5035 e · _) (mulVec_zero _))).symm⟩⟩
  obtain ⟨a, b⟩ := (v.aux_sym_9088 E _ _).2 n
  have w : aux_sym_5035 e x z ∈ E.aux_sym_179 _ (aux_sym_5035 e x y) := ⟨(aux_iff_lem_1557 h x z).2 ⟨u, m.1⟩, L.aux_sym_2070.2 (le_sup_left (b := E.aux_decl_364 (aux_sym_5035 e x y)))
    (r.ge ⟨_, m.2, ((aux_eq_lem_2964 _ _ _ _).trans (congrArg (aux_sym_5035 e · _) (sub_self x))).symm⟩)⟩
  have c := (aux_le_lem_9829 (aux_le_lem_7911 (((v.aux_sym_9088 E _ _).1 a).1 _ w))).trans ((v.aux_sym_5791 E _ _ (L.aux_lem_4423 a)).1 _ w).2.le
  have d : E.aux_sym_5355 (K.map ((linearMapDef_122 ℚ e).comp (LinearMap.inr ℚ _ _))) (aux_sym_5035 e x y) ≤ D'.aux_sym_5355 K y := by
    refine Nat.div_le_div_right (le_trans (Submodule.finrank_mono fun t s => ?_)
      (Submodule.finrank_map_le ((linearMapDef_122 ℝ e).comp (LinearMap.inr ℝ _ _)) (aux_sym_4713 K ⊓ D'.pp y)))
    obtain ⟨p, i, rfl⟩ := r.le s.1
    exact ⟨p, ⟨i, ((aux_iff_lem_599 h (a := 0)).1 s.2).2⟩, rfl⟩
  change E.sd _ ≤ _ at c
  omega
theorem aux_sym_2024 (zp : auxDef_11364) {Γ' Δ 𝓕' 𝓖} (g : subgroupDef_35 e Γ Γ' Δ) (a : AuxNs34 D Γ 𝓕) (a' : AuxNs34 D' Γ' 𝓕') (b : AuxNs34 E Δ 𝓖) {V S}
    (w : aux_sym_9078.F.auxDef_14139 D'.X 𝓕' V) (l : ∀ U y, D'.aux_sym_5787 U y → V ⊆ aux_sym_1032 Γ' (D'.aux_sym_179 U y) → S ⊆ aux_sym_1032 Γ' (D'.aux_sym_179 U y)) :
    ∃ W, aux_sym_9078.F.aux_sym_223 D'.X 𝓕' W ∧ ¬ V ⊆ W ∧ ∀ T, (∃ U y, D'.aux_sym_5787 U y ∧ T = aux_sym_1032 Γ' (D'.aux_sym_179 U y)) →
      (T ∩ submoduleDef_128 D'.L D.L x).Nonempty → aux_sym_9078.F.dim D'.X 𝓕' V + aux_sym_9078.F.dim D'.X 𝓕' T < aux_sym_9078.F.dim D'.X 𝓕' S → V ∩ T ⊆ W := by
  obtain ⟨s, s1, s2⟩ := aux_le_lem_4387 v h g a a' b u w
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := b.aux_sym_90 v zp s
  refine ⟨_, aux_lem_25102 h v g a' b aux_sym_7014 u, fun l => aux_sym_619 (s2 Z aux_sym_7014 l), ?_⟩
  rintro _ ⟨K, y, k, rfl⟩ ⟨_, ⟨β, i, p, j, rfl⟩, f⟩ d _ ⟨y2, γ, i', q, j', rfl⟩
  by_contra h_step_28263
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, aux_sym_5035 e x y ∈ aux_sym_3409 e (aux_sym_1032 Γ {x}) V := fun y m => aux_sym_3611.2 ⟨subset_of_subgroup_lem_4 _ _ rfl, m⟩
  have aux_sym_5270 := aux_sym_2634 _ (o _ y2) h_step_28263
  rw [aux_lem_29336 v.n1 b.n t] at aux_sym_5270
  obtain ⟨G, m, rfl, c⟩ := aux_sym_110 h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.aux_sym_4565 _ _ (L.aux_lem_4423 m)).2, aux_eq_lem_15062 h m] at aux_sym_5270
  rw [(a'.aux_sym_4565 _ _ k).2] at d
  have aux_sym_5336 : D.sd x ≤ _ := aux_le_lem_9829 (aux_le_lem_7911 (aux_lem_18702 h m))
  have aux_sym_5555 := (aux_lem_33095 v.n1 a'.n (l _ _ (aux_eq_lem_11792 h m).1 c)).trans (a'.aux_sym_4565 _ _ (aux_eq_lem_11792 h m).1).2.le
  have mv : ∀ γ ∈ Γ', ∀ y ∈ D'.X, E.sd (aux_sym_5035 e x (aux_sym_47 γ y)) ≤ E.sd (aux_sym_5035 e x y) := fun γ i y j => by
    have := b.aux_lem_13846 v ((g _).2 ⟨1, one_mem _, γ, i, rfl⟩) ((aux_iff_lem_1557 h x y).2 ⟨u, j⟩)
    rwa [aux_eq_lem_1239, aux_sym_324] at this
  have aux_sym_3657 := mv γ i' q j'.1
  have aux_sym_9236 := mv _ (inv_mem i) _ (aux_sym_9938 v.lv (a'.g1 i) j.1)
  have aux_sym_4183 := aux_le_lem_1606 h u (aux_sym_9938 v.lv (a'.g1 i) j.1) f
  obtain ⟨n, aux_sym_7150⟩ := (v.aux_sym_5791 D' K y k).1 p j
  have aux_sym_9378 := aux_lem_6584 v h u n (z := q) ⟨j'.1, by simpa using sub_mem j'.2 j.2⟩
  rw [aux_sym_3653] at aux_sym_9236
  omega
omit h u in
theorem aux_lem_22843 (zp : auxDef_11364) (h : AuxNs34 D Γ 𝓕) : auxDef_12944 D.L D.y₀ Γ := fun m L' P p V S w s => by
  obtain ⟨E, e, aux_sym_9551⟩ := aux_decl_266 ⟨m, L', P, p⟩ D
  have a := aux_sym_4329 v.lv ((v.aux_sym_9982 ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := aux_exists_lem_158 aux_sym_9551 v a h.ar
  unfold auxDef_14139 at w
  unfold auxDef_9182 at s ⊢
  unfold dim aux_decl_20 auxDef_14139
  rw [h.e] at w ⊢
  rw [aux_eq_lem_1285] at s ⊢
  exact aux_sym_2024 v aux_sym_9551 (aux_sym_363 _) zp g (aux_sym_5190 v a) h (aux_sym_5190 v b) w fun U y k l => s.2 ⟨⟨U, y, k, rfl⟩, l⟩

end aux_sym_6671.AuxNs165
