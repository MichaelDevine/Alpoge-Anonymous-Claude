import Proofs.Matrix.MatrixFinrankSubmodule54
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_subset_lem_65)
variable {D D' E : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {𝓕 : Set (aux_sym_3583 D.n ℝ → ℂ)} (v : aux_sym_6649) (zp : auxDef_11364)
include v

include zp in
theorem aux_lem_8055 (h : AuxNs34 D Γ 𝓕) : auxDef_10363 D.L D.y₀ Γ ∧ auxDef_7562 D.L D.y₀ Γ := by
  have k : ∀ V S, aux_sym_9078.F.auxDef_14139 D.X 𝓕 V → IsLeast {S | AuxNs5216 D.L D.y₀ Γ S ∧ V ⊆ S} S → ∃ W, aux_sym_9078.F.aux_sym_223 D.X 𝓕 W ∧
      ¬ V ⊆ W ∧ ∀ T, AuxNs5216 D.L D.y₀ Γ T → aux_sym_9078.F.dim D.X 𝓕 V + aux_sym_9078.F.dim D.X 𝓕 T < aux_sym_9078.F.dim D.X 𝓕 S → V ∩ T ⊆ W :=
    fun V S w s => (h.aux_sym_90 v zp w).imp fun W a => ⟨a.1, a.2.1, fun T t d p u => by_contra fun z => by
      have b := a.2.2 p u.1 z
      have := h.aux_lem_26632 v t u.2
      rw [aux_lem_29336 v.n1 h.n s] at b
      omega⟩
  have c : ∀ V S, aux_sym_9078.F.auxDef_14139 D.X 𝓕 V → aux_sym_9078.F.dim D.X 𝓕 V = 1 → IsLeast {S | AuxNs5216 D.L D.y₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (aux_sym_3583 D.n ℝ), F.Finite ∧ ∀ T, AuxNs5216 D.L D.y₀ Γ T → T ⊆ S → aux_sym_9078.F.dim D.X 𝓕 T + 2 ≤ aux_sym_9078.F.dim D.X 𝓕 S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, aux_sym_47 γ J ∈ F := fun V S w d s => by
    obtain ⟨W, a, b, c⟩ := k V S w s
    obtain ⟨i, cp, -, -, st⟩ := v.n1 _ _ _ h.n
    obtain ⟨f, u⟩ := cp _ (i V W w.1 a)
    refine ⟨_, f.image fun Y => Classical.epsilon (· ∈ Y), fun T t _ l J j => ?_⟩
    obtain ⟨Y, y, m⟩ := u.le ⟨j.1, c T t (by omega) j⟩
    have := (st Y y.1.1).2 V w ⟨y.1.2.trans inter_subset_left, fun z => b (z.trans (y.1.2.trans inter_subset_right))⟩
    obtain ⟨γ, g, _, rfl, z⟩ := (aux_sym_3261 v.n1 h.n (h.aux_sym_283 (aux_subset_lem_65 w.1 j.1)).1 y.1.1
      (h.aux_subset_lem_149 y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
    exact ⟨γ, g, Y, y, z⟩
  unfold auxDef_10363 auxDef_7562 dim aux_decl_20 auxDef_14139
  rw [h.e]
  exact ⟨fun V S w s => (k V S w s).imp fun _ a => ⟨a.1, a.2.1, fun T t _ => a.2.2 T t⟩, c⟩

section
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : aux_sym_3583 D.n ℝ} (h : auxDef_688 e) {Γ' : Subgroup (aux_sym_5527 D'.n)} {Δ : Subgroup (aux_sym_5527 E.n)}
  {𝓕' : Set (aux_sym_3583 D'.n ℝ → ℂ)} {𝓖 : Set (aux_sym_3583 E.n ℝ → ℂ)} (g : subgroupDef_35 e Γ Γ' Δ) (a : AuxNs34 D Γ 𝓕) (a' : AuxNs34 D' Γ' 𝓕') (b : AuxNs34 E Δ 𝓖)
  {V : Set (aux_sym_3583 D'.n ℝ)} (u : x ∈ D.X) (w : aux_sym_9078.F.auxDef_14139 D'.X 𝓕' V)
include h g a a' b u w
theorem aux_le_lem_4387 : aux_sym_9078.F.auxDef_14139 E.X 𝓖 (aux_sym_3409 e (aux_sym_1032 Γ {x}) V) ∧ aux_sym_9078.F.dim E.X 𝓖 (aux_sym_3409 e (aux_sym_1032 Γ {x}) V) ≤ aux_sym_9078.F.dim D'.X 𝓕' V ∧
    ∀ W, aux_sym_9078.F.aux_sym_223 E.X 𝓖 W → V ⊆ aux_sym_120 e x W → aux_sym_3409 e (aux_sym_1032 Γ {x}) V ⊆ W := by
  have mv : ∀ W, aux_sym_9078.F.aux_sym_223 E.X 𝓖 W → ∀ γ ∈ Γ, ∀ s t, aux_sym_5035 e s t ∈ W → aux_sym_5035 e (aux_sym_47 γ s) t ∈ W := fun W c γ m s t k => by
    have := b.aux_decl_130 c ((g _).2 ⟨γ, m, 1, one_mem _, rfl⟩) k
    rwa [aux_eq_lem_1239, aux_sym_324] at this
  have le : ∀ Y W, aux_sym_9078.F.aux_sym_223 E.X 𝓖 W → Y ⊆ aux_sym_120 e x W → aux_sym_3409 e (aux_sym_1032 Γ {x}) Y ⊆ W := by
    rintro Y W c l _ ⟨_, ⟨γ, m, _, rfl, rfl⟩, y, t, rfl⟩
    exact mv W c γ m _ y (l t)
  have ge : ∀ W, aux_sym_9078.F.aux_sym_223 E.X 𝓖 W → W ⊆ aux_sym_3409 e (aux_sym_1032 Γ {x}) V → W ⊆ aux_sym_3409 e (aux_sym_1032 Γ {x}) (aux_sym_120 e x W) := fun W c l z t => by
    obtain ⟨_, ⟨γ, m, s, rfl, rfl⟩, y, -, rfl⟩ := l t
    have := mv W c _ (inv_mem m) _ y t
    rw [aux_sym_3653] at this
    exact aux_sym_3611.2 ⟨⟨γ, m, _, rfl, rfl⟩, this⟩
  have o : x ∈ aux_sym_1032 Γ {x} := subset_of_subgroup_lem_4 _ _ rfl
  have cl := fun Y => aux_lem_17405 h v g a a' b (V := Y) (a.aux_sym_283 u).1.1
  have s : aux_sym_9078.F.auxDef_14139 E.X 𝓖 (aux_sym_3409 e (aux_sym_1032 Γ {x}) V) := ⟨cl V w.1, w.2.1.elim fun y t => ⟨_, aux_sym_3611.2 ⟨o, t⟩⟩,
    fun A B p q l => (w.2.2 _ _ (aux_lem_25102 h v g a' b p u) (aux_lem_25102 h v g a' b q u) fun y t => l (aux_sym_3611.2 ⟨o, t⟩)).imp
      (le V A p) (le V B q)⟩
  obtain ⟨c, c1, c2⟩ := ((v.n1 _ _ _ b.n).2.2.2.2 _ s).1.1
  refine ⟨s, ((v.n1 _ _ _ a'.n).2.2.2.2 _ w).1.2 ⟨fun i => aux_sym_120 e x (c i), fun i j l => lt_of_le_not_ge (fun _ t => (c1 l).le t)
    fun t => (c1 l).not_ge ((ge _ (c2 j).1.1 (c2 j).2).trans (le _ _ (c2 i).1.1 t)), fun i => ⟨⟨aux_lem_25102 h v g a' b (c2 i).1.1 u,
      (c2 i).1.2.1.elim fun _ t => let ⟨_, _, y, t, _⟩ := ge _ (c2 i).1.1 (c2 i).2 t; ⟨y, t⟩, fun A B p q l => ?_⟩,
      fun y t => (aux_sym_3611.1 ((c2 i).2 t)).2⟩⟩, le V⟩
  exact ((c2 i).1.2.2 _ _ (cl A p) (cl B q) fun z t => let ⟨s, m, y, t, k⟩ := ge _ (c2 i).1.1 (c2 i).2 t
    (l t).imp (fun t => ⟨s, m, y, t, k⟩) fun t => ⟨s, m, y, t, k⟩).imp (fun l y t => (aux_sym_3611.1 (l t)).2) fun l y t => (aux_sym_3611.1 (l t)).2
include zp
theorem aux_sym_10650 (d : ∀ W, aux_sym_9078.F.aux_sym_223 D'.X 𝓕' W → {y | E.sd (aux_sym_5035 e x y) ≤ D.sd x} ∩ V ⊆ W → V ⊆ W) :
    ∃ U y, D'.aux_sym_5787 U y ∧ V = aux_sym_1032 Γ' (D'.aux_sym_179 U y) := by
  obtain ⟨s, s1, s2⟩ := aux_le_lem_4387 v h g a a' b u w
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := b.aux_sym_90 v zp s
  obtain ⟨y, ⟨aux_sym_2778, y2⟩, h_step_28263⟩ := not_subset.1 fun l => aux_sym_619 (s2 Z aux_sym_7014 (d _ (aux_lem_25102 h v g a' b aux_sym_7014 u) l))
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, aux_sym_5035 e x y ∈ aux_sym_3409 e (aux_sym_1032 Γ {x}) V := fun y m => aux_sym_3611.2 ⟨subset_of_subgroup_lem_4 _ _ rfl, m⟩
  have k := aux_sym_2634 _ (o y y2) h_step_28263
  rw [aux_lem_29336 v.n1 b.n t] at k
  obtain ⟨G, m, rfl, l⟩ := aux_sym_110 h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.aux_sym_4565 _ _ (L.aux_lem_4423 m)).2, aux_eq_lem_15062 h m] at k
  have : D.sd x ≤ _ := aux_le_lem_9829 (aux_le_lem_7911 (aux_lem_18702 h m))
  have aux_sym_2778 : E.sd (aux_sym_5035 e x y) ≤ D.sd x := aux_sym_2778
  obtain ⟨f1, f2⟩ := a'.aux_sym_4565 _ _ (aux_eq_lem_11792 h m).1
  exact ⟨_, y, (aux_eq_lem_11792 h m).1, aux_sym_3261 v.n1 a'.n w f1 l (by omega)⟩
end

omit v in
theorem aux_subset_lem_119 {n m : ℕ} (L : MatrixSumStruct n) (L' : MatrixSumStruct m) (P) : aux_sym_6318 L L' P ⊆ submoduleDef_128 L L' P := by
  rintro _ ⟨U, φ, ⟨a, b⟩, c, rfl⟩
  refine ⟨U.map (LinearMap.id.prod φ.mulVecLin), ?_, ?_, fun t ⟨s, _, k⟩ => ?_⟩
  · rintro _ ⟨s, u, rfl⟩ _ ⟨t, w, rfl⟩
    exact ⟨_, a s u t w, Prod.ext rfl (c s u t w)⟩
  · refine (aux_sym_6671.L.aux_lem_31391 (W := (Submodule.span ℝ _).comap (LinearMap.id.prod (aux_sym_4062 φ).mulVecLin))).2
      (fun s u => Submodule.subset_span ?_) b
    exact ⟨_, ⟨s, u, rfl⟩, Prod.ext rfl (aux_sym_6671.L.eq_of_matrix_lem_481 φ s)⟩
  · obtain rfl : s = 0 := congrArg Prod.fst k
    obtain rfl : t = 0 := (congrArg Prod.snd k).symm.trans (mulVec_zero φ)
    exact (congrArg _ (funext fun _ => Rat.cast_zero)).trans (mulVec_zero _)
omit v in
theorem aux_le_lem_1606 {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : auxDef_688 e) {x y} (u : x ∈ D.X) (w : y ∈ D'.X) (a : y ∈ submoduleDef_128 D'.L D.L x) :
    E.sd (aux_sym_5035 e x y) ≤ D.sd x := by
  obtain ⟨G, a, b, c⟩ := a
  refine (aux_le_lem_6047 h (G := G.map (linearMapDef_122 ℚ e)) ⟨(aux_iff_lem_1557 h x y).2 ⟨u, w⟩, ?_, (Submodule.span_le (p := (aux_sym_4713 _).comap (linearMapDef_122 ℝ e))).2 ?_ b⟩).trans
    (add_le_of_nonpos_right ((aux_le_lem_9829 inf_le_left).trans ?_))
  · rintro _ ⟨p, s, rfl⟩ _ ⟨q, t, rfl⟩
    exact ⟨_, a p s q t, (aux_eq_lem_15649 h _ _ _ _).symm⟩
  · rintro _ ⟨p, s, rfl⟩
    exact (congrArg (· ∈ aux_sym_4713 _) (aux_eq_lem_13913 p.1 p.2)).mp (L.aux_sym_7515 ⟨p, s, rfl⟩)
  · suffices k : aux_sym_4713 (aux_sym_6806 e (G.map (linearMapDef_122 ℚ e))) ⊓ D'.pp y = ⊥ from le_of_eq (by rw [AuxStruct54.aux_sym_5355, k, finrank_bot]; rfl)
    refine eq_bot_iff.2 fun t s => ?_
    have : ad D'.L ℝ y *ᵥ t = 0 := L.aux_sym_10238 (W := ⊥) (U := aux_sym_6806 e (G.map (linearMapDef_122 ℚ e))) (fun r ⟨p, i, j⟩ => c r (by
      obtain ⟨aux_sym_7167, aux_sym_4350⟩ : p.1 = 0 ∧ p.2 = r := (aux_iff_lem_1301 _ _ _ _).1 j
      rw [← aux_sym_7167, ← aux_sym_4350]
      exact i)) t s.1
    exact neg_eq_zero.1 ((L.aux_eq_lem_12914 w s.2).symm.trans (by rw [this, mulVec_zero]))
include zp in
theorem aux_lem_25422 (h : AuxNs34 D Γ 𝓕) : auxDef_8333 D.L D.y₀ Γ := fun m L' P p V w => by
  suffices k : auxDef_7163 D.L D.y₀ Γ (submoduleDef_128 D.L L' P) V → auxDef_9182 D.L D.y₀ Γ V from
    ⟨fun d => k fun W c l => d W c ((inter_subset_inter_left _ (aux_subset_lem_119 _ _ P)).trans l), k⟩
  obtain ⟨E, e, aux_sym_9551⟩ := aux_decl_266 ⟨m, L', P, p⟩ D
  have a := aux_sym_4329 v.lv ((v.aux_sym_9982 ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := aux_exists_lem_158 aux_sym_9551 v a h.ar
  unfold auxDef_14139 at w
  unfold auxDef_7163 auxDef_9182
  rw [h.e] at w ⊢
  rw [aux_eq_lem_1285]
  exact fun d => aux_sym_10650 v zp aux_sym_9551 g (aux_sym_5190 v a) h (aux_sym_5190 v b) (aux_sym_363 _) w fun W c l => d W c fun y t =>
    l ⟨aux_le_lem_1606 aux_sym_9551 (aux_sym_363 _) (aux_subset_lem_65 w.1 t.2) t.1, t.2⟩

end aux_sym_6671.AuxNs165
