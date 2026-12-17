module

public import Proofs.Measure.MeasureLinIndepLinearMap3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (le_of_dist_nnreal_lem aux_eq_lem_5545 aux_eq_lem_7479)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_lem_32935)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (eq_of_nnreal_lem_38 eq_of_nnreal_lem_503 aux_eq_lem_10587 aux_iff_lem_2107 aux_eq_lem_2134 aux_eq_lem_10563)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ} {D : AuxNs413 W} {G : aux_sym_6687 W j}

theorem aux_lem_28708 {Γ : Type} [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') :
    ∃ g : auxDef_4947, aux_decl_574 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem aux_lem_18783 (g : auxDef_4947) {Ξ x y : W.M.F} (h : aux_sym_7087 Ξ x y) : aux_sym_7087 (g • Ξ) (g • x) (g • y) := by
  unfold aux_sym_7087 distNnrealIInfDef at h ⊢
  simpa only [← smul_comm g _ Ξ, ← aux_sym_5795, _root_.dist_smul] using h
variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {u Φ : W.M.F}
include h hG
theorem AuxNs6770.aux_decl_98 (hΦ : AuxNs6770 O u Φ) : Φ ⊞₂ aux_sym_5292 η l • G.up (j + 1) (aux_sym_7866 p j 2) =
    aux_sym_7793 _ aux_sym_5913 (aux_sym_6844 p j 1 2) • Φ ⊞₂ aux_sym_5292 η l • G.up (j + 1) (aux_sym_7866 p j 1) := by
  have ub := (aux_lem_18337 h hG (1 : aux_sym_2902 p j)).1
  have U : ∀ i, G.up (j + 1) (aux_sym_7866 p j i) ∈ auxDef_14229 G 1 := aux_mem_lem_437 h hG O 1
  have R := fun i => ub.smul (aux_sym_5292 η l) _ (U i)
  have mv := hΦ.move h hG (aux_sym_6844 p j 1 2)
  have s₀ : aux_sym_53 (aux_sym_6844 p j 1 2) 0 = aux_sym_253 0 := aux_eq_lem_14409 1 2 0
  have s₁ : aux_sym_53 (aux_sym_6844 p j 1 2) 1 = aux_sym_253 2 := aux_eq_lem_14409 1 2 1
  have sU := aux_sym_7765.aux_mem_lem_920 (aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F := fun i => (aux_lem_8198 h hG).eqv.aux_sym_35 (aux_lem_10079 i).aux_sym_4795
  have c := fun {a b : W.M.F} (ha : aux_sym_34 (aux_sym_9334 p j 1 2) a) (hb : aux_sym_34 (aux_sym_9334 p j 1 2) b) =>
    (dist_eq_lem_62 ((aux_lem_10079 0).aux_lem_150 (aux_lem_31127 (by norm_num)) (by simp [aux_sym_1563, aux_iff_lem_757]))
      ((aux_lem_8198 h hG).aux_sym_3123 _ (aux_lem_10079 0).aux_sym_4795) (F 0) ha hb).2
  refine dist_eq_zero.1 ((dist_eq_lem_82 h hG O.T (ub.box _ (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) _ (R 2))
    (ub.box _ sU _ (R 1))).1.symm.trans
    (dist_eq_zero.2 ?_))
  have k := fun a => O.Z.aux_lem_11811.cone.smul (aux_sym_5292 η l) _
    (O.aux_lem_7941 h hG (aux_ne_zero_lem_203 (j := j) a))
  have aux_sym_9048 := fun a b => O.Z.aux_lem_11811.cone.smul (aux_sym_5292 η l) _
    (aux_lem_3968 O h hG (aux_ne_zero_lem_203 (j := j) a) (aux_ne_zero_lem_203 (j := j) b))
  rw [(dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) (R 2)).2.1, (dist_eq_lem_82 h hG O.T sU (R 1)).2.1,
    aux_sym_3844.AuxStruct334.eq_of_nnreal_lem_300, aux_sym_3844.AuxStruct334.eq_of_nnreal_lem_300]
  change O.aux_sym_8744 Φ ⊞₂ _ = O.aux_sym_8744 (_ • Φ) ⊞₂ _
  rw [hΦ.aux_sym_8744, mv.2.1, s₀, s₁, auxDef_8028, auxDef_8028, aux_eq_lem_6120 (aux_lem_4157 η l) (aux_sym_9048 0 1) (k 2) (aux_ne_zero_lem_203 0),
    aux_eq_lem_6120 (aux_lem_4157 η l) (aux_sym_9048 0 2) (k 1) (aux_ne_zero_lem_203 0), ← aux_sym_7451, ← aux_sym_7451]
  simp only [AuxNs5555.G', AuxNs5555.aux_sym_8744]
  rw [← (dist_eq_lem_82 h hG O.T (U 0) (U 1)).2.1, ← (dist_eq_lem_82 h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (dist_eq_lem_82 h hG O.T (U 0) (U 2)).2.1, ← (dist_eq_lem_82 h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (aux_sym_10186 _ _)) ((F 2).mono (aux_sym_2975 _ _)), aux_sym_7494 (G.up _ (aux_sym_7866 p j 1)),
    c ((F 2).mono (aux_sym_2975 _ _)) ((F 1).mono (aux_sym_10186 _ _))]
theorem AuxNs6770.split (hΦ : AuxNs6770 O u Φ) : Φ = aux_sym_5292 η l • G.up (j + 1) (aux_sym_7866 p j 1) ⊞₂ aux_decl_921 (aux_sym_7866 p j 0) Φ := by
  set g := aux_sym_7793 _ aux_sym_5913 (aux_sym_6844 p j 1 2)
  have n := of_nnreal_lem_113 (aux_lem_8198 h hG) (aux_sym_5292 η l)
  have A := fun i => n.aux_sym_3123 _ (aux_lem_10079 i).aux_sym_4795
  have B := fun i => n.eqv.aux_sym_35 (aux_lem_10079 i).aux_sym_4795
  have e₀ : aux_decl_574 g (aux_sym_7866 p j 0) = aux_sym_7866 p j 0 := by rw [aux_eq_lem_9780]; exact congrArg aux_sym_9634 (aux_eq_lem_14409 1 2 0)
  have e₂ : aux_decl_574 g (aux_sym_7866 p j 1) = aux_sym_7866 p j 2 := by rw [aux_eq_lem_9780]; exact congrArg aux_sym_9634 (aux_eq_lem_14409 1 2 1)
  have aux_sym_5059 : aux_sym_34 (aux_sym_9334 p j 0 2) (g • Φ) := by
    have := (hΦ.aux_sym_35 h hG).smul g
    rwa [show aux_decl_574 g (aux_sym_9334 p j 0 1) = aux_sym_352 (aux_decl_574 g (aux_sym_7866 p j 0)) (aux_decl_574 g (aux_sym_7866 p j 1)) from rfl, e₀, e₂]
      at this
  have h_step_33610 : aux_sym_34 (aux_sym_9334 p j 1 0) Φ :=
    (hΦ.aux_sym_35 h hG).mono fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = aux_decl_921 (aux_sym_9334 p j 1 0) (aux_sym_5292 η l • G.up (j + 1) (aux_sym_7866 p j 2) ⊞₂ Φ) := by
        rw [aux_eq_lem_2134 ((aux_lem_10079 2).aux_lem_150 (aux_lem_31127 one_ne_zero) (by simp [aux_sym_1563, aux_iff_lem_757]))
          (fun _ _ e => e)
          (A 2) (B 2) h_step_33610, aux_decl_921, aux_eq_lem_16652 ((aux_lem_5172 _).1.aux_sym_571 (aux_lem_5172 _).2) h_step_33610]
    _ = aux_decl_921 (aux_sym_9334 p j 1 0) (aux_sym_5292 η l • G.up (j + 1) (aux_sym_7866 p j 1) ⊞₂ g • Φ) := by
        rw [aux_sym_7494, hΦ.aux_decl_98 h hG, aux_sym_7494]
    _ = _ := by
        rw [aux_eq_lem_11515 ((aux_lem_10079 1).aux_lem_150 (aux_lem_31127 (by norm_num)) (by simp [aux_sym_1563, aux_iff_lem_757]))
          (aux_sym_10186 _ _) (A 1) (B 1) aux_sym_5059, ← e₀, ← aux_eq_lem_10587, e₀,
          (show aux_sym_34 (aux_sym_7866 p j 0) (aux_decl_921 (aux_sym_7866 p j 0) Φ) from
            (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 Φ).1) g e₀]
theorem AuxNs6770.lift (hΦ : AuxNs6770 O u Φ) {a a' : ℝ → ℝ≥0} (hu : AuxStruct209 O (aux_sym_162 p l) a a' u) :
    O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) (auxDef_13770 (aux_sym_7866 p j 0) (aux_decl_921 (aux_sym_7866 p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := aux_decl_921 (aux_sym_7866 p j 0) Φ
  have hψ := aux_lem_4157 (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := aux_sym_3104.1 (aux_lem_31127 (p := p) (j := j) zero_ne_one).aux_sym_4795
  have aux_sym_10730 : aux_sym_34 (aux_sym_7866 p j 0) y := (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 Φ).1
  obtain ⟨eqv, h_step_41531⟩ := aux_eq_lem_10563 u₀ aux_sym_10730
  set q := auxDef_13770 (aux_sym_7866 p j 0) y
  have h_step_2443 := of_nnreal_lem_113 (aux_lem_8198 h hG) (aux_sym_5292 η l)
  have a₁ := h_step_2443.aux_sym_3123 _ u₁
  have b₁ := h_step_2443.eqv.aux_sym_35 u₁
  have h_step_37178 := (aux_lem_8198 h hG).eqv
  have cf := fun {Γ : Type} (Z : aux_sym_1797 → Γ) => (aux_lem_5172 (X := W.M.F) Z).1
  have ny : AuxNs3846 y := by
    rw [aux_iff_lem_2107, ← (aux_eq_lem_716 ind.symm a₁ b₁ aux_sym_10730).1, ← sp, ← aux_iff_lem_2107]
    exact hΦ.aux_sym_3123
  have aux_sym_2841 : AuxStruct273 q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := aux_lem_28708 u₀ hL
    rw [← eqv g _ u₀, h_step_41531]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (aux_sym_7866 p j i) ∈ auxDef_14229 G 1 := aux_mem_lem_437 h hG O 1
  have h_step_7263 := fun a => O.Z.aux_lem_11811.cone.smul (aux_sym_5292 η l) _
    (O.aux_lem_7941 h hG (aux_ne_zero_lem_203 (j := j) a))
  have h_step_6504 : ∀ L, AuxNs2909 L → aux_sym_6129 (q L) (G.up (j + 1) L) = aux_sym_5292 η l * (j * aux_sym_197 η) := fun L hL => by
    obtain ⟨g, rfl⟩ := aux_lem_28708 u₀ hL
    rw [← eqv g _ u₀, ← h_step_37178 g _ u₀, aux_sym_5245, h_step_41531,
      ← aux_eq_lem_7479 ind.symm a₁ b₁ aux_sym_10730 (h_step_37178.aux_sym_35 u₀), ← sp,
      ← (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) (U 0)).2.2]
    have aux_sym_2786 := O.Z.aux_sym_2786 hψ (finsupp_lem_57 0) (d := zmodDef_53 (aux_sym_253 0 : aux_sym_7019 p j)) (by simp [finsupp_eq_lem_118])
    have k := O.aux_lem_7941 h hG (aux_ne_zero_lem_203 (p := p) (j := j) 0)
    change aux_sym_6129 (O.aux_sym_8744 Φ) (O.G' (aux_sym_253 0)) = _
    rw [hΦ.aux_sym_8744, auxDef_8028, aux_sym_876, aux_sym_10020.aux_sym_5591.aux_lem_27896 aux_sym_2786 (finsupp_lem_22 hψ (O.Z.aux_lem_11811.cone.smul _ _
        (aux_lem_3968 O h hG (aux_ne_zero_lem_203 0) (aux_ne_zero_lem_203 1))) (by simp [finsupp_eq_lem_118]))
        (finsupp_lem_22 hψ k (by simp [finsupp_eq_lem_118])), (k.aux_sym_8338 hψ).1 _ (aux_ne_zero_lem_203 0), eq_of_nnreal_lem_359,
      aux_sym_7494,
      aux_eq_lem_5545, aux_sym_9635, aux_eq_lem_3187 h hG u₀,
      show aux_sym_6129 (O.G' (aux_sym_253 0)) (O.G' (aux_sym_253 1)) = _ from (dist_eq_lem_82 h hG O.T (U 0) (U 1)).2.2]
    simp [show aux_sym_6129 (G.up (j + 1) (aux_sym_7866 p j 0)) (G.up (j + 1) (aux_sym_7866 p j 1)) = 0 from
      eq_zero_of_zmod_lem_38 h hG (aux_lem_31127 zero_ne_one).aux_sym_4795]
  have le : Le q fun E => aux_sym_5292 η l • aux_sym_9505 W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, aux_sym_2424, i₂⟩ := aux_sym_3104.1 (aux_lem_641 (p := p) (j := j))
    have pl : AuxNs3134 (aux_sym_162 p l • aux_sym_9505 W (aux_sym_7866 p j 2) ⊞₂ u) :=
      aux_sym_34.aux_lem_32935 (Z := aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_7866 p j 2)) ((cf _).box _
        (((cf _).smul _ _ (aux_sym_9660 aux_sym_2424.1)).mono (aux_sym_2975 _ _)) _ (hu.fix.mono (aux_sym_10186 _ _)))
      aux_lem_641.1
    have e := eq_of_nnreal_lem_503 τ pl (aux_sym_153 η l)
    rw [fixed, eq_of_nnreal_lem_38 aux_sym_2424 i₂.symm hu.fix (aux_sym_7628 h ▸ le_add_self), aux_sym_7628 h,
      add_tsub_cancel_right, hΦ.cut (hΦ.aux_sym_35 h hG), sp, ← h_step_41531, aux_sym_5795, aux_sym_5795, smul_comm, smul_comm τ,
      aux_sym_7913 τ aux_sym_2424.1, eqv τ _ u₀,
      h_step_37178 τ _ u₁, t₀, t₁, t₂, aux_sym_7494, aux_sym_7494 (_ • aux_sym_9505 W _)] at e
    have u₃ : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_7866 p j 1) fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j 2 ω) (aux_sym_7866 p j 2)) :=
      aux_lem_29502 aux_lem_641 (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have aux_sym_1952 := (aux_sym_3104.1 (aux_sym_3104.1 u₃).1).2.1
    obtain ⟨-, h_step_27872, i₁⟩ := aux_sym_3104.1 (aux_lem_6219 (aux_lem_641 (p := p) (j := j)))
    have c := fun {a b : W.M.F} (ha : aux_sym_34 (aux_sym_9334 p j 0 2) a) (hb : aux_sym_34 (aux_sym_9334 p j 0 2) b) =>
      dist_eq_lem_62 i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (aux_sym_5292 η l) _ (aux_sym_9660 aux_sym_2424.1)).mono (aux_sym_2975 (aux_sym_7866 p j 0) _)
    have f₀ := (eqv.aux_sym_35 u₀).mono (aux_sym_10186 _ (aux_sym_7866 p j 2))
    have f₁ := (eqv.aux_sym_35 aux_sym_1952).mono (aux_lem_24822 (aux_sym_9334 p j 0 2) fun x => x.1 + x.2)
    have base : (q fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j 2 ω) ⊞₂ aux_sym_5292 η l • aux_sym_9505 W (aux_sym_7866 p j 2) =
        q (aux_sym_7866 p j 0) ⊞₂ aux_sym_5292 η l • aux_sym_9505 W (aux_sym_7866 p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, aux_sym_7494 _ (q _), aux_sym_7494 _ (q _)]
      exact (eq_of_nnreal_lem_101 h_step_2443.eqv ((hG.zmod_lt_lem_8 h j.le_succ).2.2.1.smul (aux_sym_5292 η l)) u₃ (aux_sym_2841.aux_sym_3123 _ aux_sym_1952)
        (eqv.aux_sym_35 aux_sym_1952)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := aux_lem_28708 h_step_27872 hE
    obtain rfl : aux_decl_574 g (aux_sym_7866 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : aux_decl_574 g (aux_sym_7866 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [aux_sym_5795] at this
    rwa [eqv g _ aux_sym_1952, eqv g _ u₀, smul_comm, aux_sym_7913 g aux_sym_2424.1] at this
  refine ⟨hψ, aux_sym_2841, le, h_step_6504, ?_, fun L hL => ?_⟩
  · have e : O.aux_sym_8744 Φ = aux_sym_5292 η l • O.G' (aux_sym_253 1) ⊞₂ O.aux_sym_8744 y := by
      rw [← O.T.eq_of_nnreal_lem_456, sp]
      exact (dist_eq_lem_82 h hG O.T ((aux_lem_18337 h hG 1).1.smul _ _ (U 1))
        (h_step_41531 ▸ aux_mem_lem_1884 (finsupp_of_nnreal_lem_3 h hG 1 0 eqv le h_step_6504))).2.1
    obtain ⟨aux_sym_2786, aux_sym_10934⟩ := O.aux_lem_9093 h hG 1 1
    have off : ∀ {x : W.M.F}, aux_sym_34 (aux_sym_7866 p j 0) x → (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) 1).aux_sym_10349 W x := fun hx => by
      rw [auxDef_9214, map_one]
      exact iff_of_finset_lem_50.2 (((aux_lem_10079 0).aux_sym_7447 hx).aux_sym_90 (by simp [aux_iff_lem_757]))
    have par := fun {x} hx => (aux_lem_2137 (x := x) aux_sym_2786 hx).aux_lem_238 (aux_sym_5292 η l)
    rw [hΦ.aux_sym_8744, auxDef_8028, aux_sym_7451, ← aux_eq_lem_6120 hψ (h_step_7263 0) (h_step_7263 1) (aux_ne_zero_lem_203 0), aux_sym_7494 _ (O.aux_sym_8744 y)] at e
    rw [h_step_41531, ← finsupp_eq_lem_118 (j := j), ← dist_eq_zero, ← aux_sym_10020.aux_sym_5591.dist_lem_19 (aux_lem_20007 aux_sym_2786 (aux_sym_5292 η l))
      (par (aux_sym_10934 _ (off aux_sym_10730)).1) (par ((aux_lem_18574 aux_sym_2786).box _
        ((aux_lem_18574 aux_sym_2786).smul _ _ (aux_sym_10934 _ (off (h_step_37178.aux_sym_35 u₀))).1) _
        (O.aux_eq_zero_lem_2129 h hG hψ 1 1 (aux_ne_zero_lem_203 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := aux_lem_28708 u₀ hL
    have p₁ := of_nnreal_lem_153 (D := D) (j := j + 1)
      (aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η l) hψ)
    have p₂ := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η l) (aux_sym_5666.const (p := p) 0)
    rw [← eqv g _ u₀, ← aux_lem_3171 _ g _ u₀, aux_sym_92, ← p₁.eqv g _ u₀, h_step_41531]
    refine aux_lem_18783 g (le_antisymm (le_trans (le_of_dist_nnreal_lem fun t => ?_) hΦ.aux_sym_3679.le) (aux_le_lem_8617 _ _ _))
    have hp : 3 ≤ p := by linarith [h.aux_sym_9678]
    have x₀ := (cf _).smul t _ (of_zmod_lem_156 (W := W) u₀).2
    have x₁ := (cf _).smul t _ (of_zmod_lem_156 (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, AuxNs3846 a → aux_sym_34 (aux_sym_7866 p j 1) a → AuxNs3846 (a ⊞₂ t • aux_sym_6141 W (j + 1) (aux_sym_7866 p j 1)) →
        aux_sym_34 (aux_sym_7866 p j 0) b →
          aux_decl_921 (aux_sym_7866 p j 0) ((a ⊞₂ b) ⊞₂ t • auxDef_1815 W j) = b ⊞₂ t • aux_sym_6141 W (j + 1) (aux_sym_7866 p j 0) :=
      fun aux_sym_2268 fa na' fb => by
        have h_step_31102 := (cf _).box _ fb _ x₀
        rw [auxDef_1815, aux_sym_7494 (aux_sym_6141 W _ _), aux_sym_7451,
          (dist_eq_lem_155 ind.symm aux_sym_2268 ((of_zmod_lem_156 u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          aux_eq_lem_2134 ind.symm (fun _ _ e => e) na' ((cf _).box _ fa _ x₁) h_step_31102, aux_decl_921,
          aux_eq_lem_16652 ((cf _).aux_sym_571 (aux_lem_5172 _).2) h_step_31102]
    rw [← pr a₁ b₁ (((((O.aux_lem_27726 h hG).smul h hG (aux_sym_5292 η l)).aux_sym_3679 _ u₁).aux_sym_1611 u₁ hp
        (aux_sym_10382 ((aux_sym_5666.const 0).smul _))).1 t) aux_sym_10730,
      ← pr ((of_nnreal_lem_153 p₂).aux_sym_3123 _ u₁) ((of_nnreal_lem_153 (D := D) p₂).eqv.aux_sym_35 u₁)
        (((aux_lem_9468 _ _).aux_sym_1611 u₁ hp p₂).1 t) (p₁.eqv.aux_sym_35 u₀), ← sp,
      aux_sym_7494 (nnreal_aux_3 D _ _ (aux_sym_7866 p j 1))]
    exact ((aux_lem_19695 ((cf _).aux_sym_571 (aux_lem_5172 _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
