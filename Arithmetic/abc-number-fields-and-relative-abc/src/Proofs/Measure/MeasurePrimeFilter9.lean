import Proofs.Measure.MeasurableMeasureIntegralDefs9

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906.AuxNs200
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_1256.AuxNs2796
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l η' l' : ℝ} {D : AuxNs413 W} {G : aux_sym_6687 W j}
variable [K : MeasurableClass]

variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
  {u Φ : W.M.F}
include h hG
theorem AuxNs6770.aux_decl_98 (hΦ : AuxNs6770 O η' l' u Φ) : Φ ⊞₂ aux_sym_5292 η' l' • G.up (j + 1) (aux_sym_7866 p j 2) =
    aux_sym_7793 _ aux_sym_5913 (aux_sym_6844 p j 1 2) • Φ ⊞₂ aux_sym_5292 η' l' • G.up (j + 1) (aux_sym_7866 p j 1) := by
  have s₀ : aux_sym_53 (aux_sym_6844 p j 1 2) 0 = aux_sym_253 0 := aux_eq_lem_14409 1 2 0
  have s₁ : aux_sym_53 (aux_sym_6844 p j 1 2) 1 = aux_sym_253 2 := aux_eq_lem_14409 1 2 1
  obtain ⟨m, aux_sym_8744, -⟩ := hΦ.move h hG (aux_sym_6844 p j 1 2)
  have m' := aux_sym_7765.aux_mem_lem_920 (aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (g' := 1) s₀ s₁) m)
  have cone := (aux_lem_18337 h hG (1 : aux_sym_2902 p j)).1
  have mG := fun a => cone.smul (aux_sym_5292 η' l') _ (aux_mem_lem_437 h hG O 1 a)
  have h_step_7263 := fun a => O.Z.aux_lem_11811.cone.smul (aux_sym_5292 η' l') _ (O.aux_lem_7941 h hG (aux_ne_zero_lem_203 a))
  have aux_sym_9048 := fun a b => O.Z.aux_lem_11811.cone.smul (aux_sym_5292 η' l') _
      (aux_lem_3968 O h hG (aux_ne_zero_lem_203 a) (aux_ne_zero_lem_203 b))
  have V : ∀ a b c, (O.G' (aux_sym_253 a) ⊞₂ O.G' (aux_sym_253 b)) ⊞₂ O.G' (aux_sym_253 c) =
      O.aux_sym_8744 ((G.up (j + 1) (aux_sym_7866 p j a) ⊞₂ G.up (j + 1) (aux_sym_7866 p j b)) ⊞₂ G.up (j + 1) (aux_sym_7866 p j c)) :=
          fun a b c => by
    have mem := aux_mem_lem_437 h hG O 1
    exact ((dist_eq_lem_82 h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (dist_eq_lem_82 h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := aux_sym_3104.1
      (aux_lem_641.comp (aux_lem_18682 (Equiv.prodAssoc _ _ _)) :
    AuxNs2909 (aux_sym_352 (aux_sym_7866 p j 0) (aux_sym_9334 p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (dist_eq_lem_62 ind (y := y) (y' := y') ((aux_lem_8198 h hG).aux_sym_3123 _ u₀)
        ((aux_lem_8198 h hG).eqv.aux_sym_35 u₀) hy hy').2
  have f₁ := ((aux_lem_8198 h hG).eqv.aux_sym_35 (aux_lem_10079 1).aux_sym_4795).mono (aux_sym_10186 _ (aux_sym_7866 p j 2))
  have f₂ := ((aux_lem_8198 h hG).eqv.aux_sym_35 (aux_lem_10079 2).aux_sym_4795).mono (aux_sym_2975 (aux_sym_7866 p j 1) _)
  refine dist_eq_zero.1 ((dist_eq_lem_82 h hG O.T (cone.box _ (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) (mG 2)).2.1, (dist_eq_lem_82 h hG O.T m' (mG 1)).2.1, O.T.eq_of_nnreal_lem_456,
      O.T.eq_of_nnreal_lem_456,
    dist_eq_zero]
  change O.aux_sym_8744 _ ⊞₂ _ • O.G' (aux_sym_253 2) = O.aux_sym_8744 _ ⊞₂ _ • O.G' (aux_sym_253 1)
  rw [hΦ.aux_sym_8744, aux_sym_8744, s₀, s₁, auxDef_8028, auxDef_8028, aux_eq_lem_6120 (aux_lem_4157 η' l') (aux_sym_9048 0 1) (h_step_7263 2) (aux_ne_zero_lem_203 0),
    aux_eq_lem_6120 (aux_lem_4157 η' l') (aux_sym_9048 0 2) (h_step_7263 1) (aux_ne_zero_lem_203 0), ← aux_sym_7451, ← aux_sym_7451, V, V,
        ← assoc f₁ f₂,
    ← assoc f₂ f₁, aux_sym_7494 (G.up _ (aux_sym_7866 p j 1))]

theorem AuxNs6770.split (hΦ : AuxNs6770 O η' l' u Φ) : Φ =
    aux_sym_5292 η' l' • G.up (j + 1) (aux_sym_7866 p j 1) ⊞₂ aux_decl_921 (aux_sym_7866 p j 0) Φ := by
  have fix := hΦ.aux_sym_35 h hG
  have h_step_2443 := of_nnreal_lem_113 (aux_lem_8198 h hG) (aux_sym_5292 η' l')
  have t₀ : aux_decl_574 (aux_sym_7793 _ aux_sym_5913 (aux_sym_6844 p j 1 2)) (aux_sym_7866 p j 0) = aux_sym_7866 p j 0 :=
      (aux_eq_lem_9780 _ _).trans (congrArg aux_sym_9634 (aux_eq_lem_14409 1 2 0))
  have t₁ : aux_decl_574 (aux_sym_7793 _ aux_sym_5913 (aux_sym_6844 p j 1 2)) (aux_sym_7866 p j 1) = aux_sym_7866 p j 2 :=
      (aux_eq_lem_9780 _ _).trans (congrArg aux_sym_9634 (aux_eq_lem_14409 1 2 1))
  have fix' : aux_sym_34 (aux_sym_9334 p j 0 2) (aux_sym_7793 _ aux_sym_5913 (aux_sym_6844 p j 1 2) • Φ) := by
    rw [aux_sym_9334, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (aux_decl_921 (aux_sym_9334 p j 0 1)) (hΦ.aux_decl_98 h hG)
  have cone := aux_lem_5172 (X := W.M.F) (aux_sym_9334 p j 0 1)
  rw [aux_sym_7494, aux_sym_7494 (_ • Φ), aux_eq_lem_2134 (aux_sym_3104.1 aux_lem_641).2.2.symm
      (fun _ _ e => e)
      (h_step_2443.aux_sym_3123 _ (aux_lem_10079 2).aux_sym_4795) (h_step_2443.eqv.aux_sym_35 (aux_lem_10079 2).aux_sym_4795) fix, aux_decl_921,
          aux_eq_lem_16652 (cone.1.aux_sym_571 cone.2) fix,
    aux_eq_lem_9214 (Z := aux_sym_9334 p j 0 1) (Z' := aux_sym_9334 p j 1 0) (aux_lem_24822 _ Prod.swap)
        (aux_lem_24822 _ Prod.swap),
    aux_eq_lem_11515 (aux_sym_3104.1 (aux_lem_6219 aux_lem_641)).2.2 (aux_sym_10186 _ _)
        (h_step_2443.aux_sym_3123 _ (aux_lem_10079 1).aux_sym_4795)
      (h_step_2443.eqv.aux_sym_35 (aux_lem_10079 1).aux_sym_4795) fix'] at e
  have keep := aux_eq_lem_10587 (aux_sym_7793 _ aux_sym_5913 (aux_sym_6844 p j 1 2)) (aux_sym_7866 p j 0) Φ
  have f₀ : aux_sym_34 (aux_sym_7866 p j 0) (aux_decl_921 (aux_sym_7866 p j 0) Φ) := (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e

theorem AuxNs6770.lift (hΦ : AuxNs6770 O η' l' u Φ) (h' : aux_sym_1256.aux_sym_5591 p η' l') {a a' : ℝ → ℝ≥0}
    (hu : AuxStruct209 O (aux_sym_162 p l') a a' u) :
    O.Lift (aux_sym_5292 η' l') (aux_sym_18 η' l') (auxDef_13770 (aux_sym_7866 p j 0) (aux_decl_921 (aux_sym_7866 p j 0) Φ)) := by
  have split := hΦ.split h hG
  set q₀ := aux_decl_921 (aux_sym_7866 p j 0) Φ
  have hψ := aux_lem_4157 (p := p) η' l'
  have g₀ := aux_lem_31127 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := aux_sym_3104.1 g₀.aux_sym_4795
  have f₀ : aux_sym_34 (aux_sym_7866 p j 0) q₀ := (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 Φ).1
  obtain ⟨eqv, h_step_41531⟩ := aux_eq_lem_10563 u₀ f₀
  set q := auxDef_13770 (aux_sym_7866 p j 0) q₀
  have h_step_2443 := of_nnreal_lem_113 (aux_lem_8198 h hG) (aux_sym_5292 η' l')
  have n₀ : AuxNs3846 q₀ := by
    rw [aux_iff_lem_2107, ← (aux_eq_lem_716 ind.symm (h_step_2443.aux_sym_3123 _ u₁) (h_step_2443.eqv.aux_sym_35 u₁) f₀).1, ← split, ← aux_iff_lem_2107]
    exact hΦ.aux_sym_3123
  have aux_sym_2841 : AuxStruct273 q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := aux_sym_1256.AuxNs2796.aux_lem_28708 u₀ hL
    rw [← eqv g _ u₀, h_step_41531]
    exact n₀.g g⟩
  have aux_sym_4773 := O.aux_lem_7941 h hG (aux_ne_zero_lem_203 (p := p) (j := j) 0)
  have h_step_6504 : ∀ L, AuxNs2909 L → aux_sym_6129 (q L) (G.up (j + 1) L) = aux_sym_5292 η' l' * (j * aux_sym_197 η) := fun L hL => by
    obtain ⟨g, rfl⟩ := aux_sym_1256.AuxNs2796.aux_lem_28708 u₀ hL
    rw [← eqv g _ u₀, ← (aux_lem_8198 h hG).eqv g _ u₀, aux_sym_5245, h_step_41531,
      ← aux_eq_lem_7479 ind.symm (h_step_2443.aux_sym_3123 _ u₁) (h_step_2443.eqv.aux_sym_35 u₁) f₀ ((aux_lem_8198 h hG).eqv.aux_sym_35 u₀), ← split]
    refine (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) (aux_mem_lem_437 h hG O 1 0)).2.2.symm.trans ?_
    have aux_sym_2786 := O.Z.aux_sym_2786 hψ (finsupp_lem_57 0) (d := zmodDef_53 (aux_sym_253 0 : aux_sym_7019 p j)) (by simp [finsupp_eq_lem_118])
    change aux_sym_6129 (O.aux_sym_8744 Φ) (O.G' (aux_sym_253 0)) = _
    rw [hΦ.aux_sym_8744, auxDef_8028, aux_sym_876, aux_sym_10020.aux_sym_5591.aux_lem_27896 aux_sym_2786
        (finsupp_lem_22 hψ (O.Z.aux_lem_11811.cone.smul _ _
            (aux_lem_3968 O h hG (aux_ne_zero_lem_203 0) (aux_ne_zero_lem_203 1)))
          (by simp [finsupp_eq_lem_118])) (finsupp_lem_22 hψ aux_sym_4773 (by simp [finsupp_eq_lem_118])),
              (aux_sym_4773.aux_sym_8338 hψ).1 _ (aux_ne_zero_lem_203 0),
      eq_of_nnreal_lem_359, aux_sym_7494, aux_eq_lem_5545, aux_sym_9635, aux_eq_lem_3187 h hG u₀,
      show aux_sym_6129 (O.G' (aux_sym_253 0)) (O.G' (aux_sym_253 1)) = _ from
          (dist_eq_lem_82 h hG O.T (aux_mem_lem_437 h hG O 1 0) (aux_mem_lem_437 h hG O 1 1)).2.2]
    simp [show aux_sym_6129 (G.up (j + 1) (aux_sym_9634 (aux_sym_53 1 0))) (G.up (j + 1) (aux_sym_9634 (aux_sym_53 1 1))) =
        0 from eq_zero_of_zmod_lem_38 h hG g₀.aux_sym_4795]
  have le : Le q fun E => aux_sym_5292 η' l' • aux_sym_9505 W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, aux_sym_2424, i₂⟩ := aux_sym_3104.1 (aux_lem_641 (p := p) (j := j))
    have plus : AuxNs3134 (aux_sym_162 p l' • aux_sym_9505 W (aux_sym_7866 p j 2) ⊞₂ u) :=
        aux_sym_34.aux_lem_32935 (Z := aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_7866 p j 2))
      ((aux_lem_5172 _).1.box _ (((aux_lem_5172 _).1.smul _ _ (aux_sym_9660 aux_sym_2424.1)).mono (aux_sym_2975 _ _)) _
        (hu.fix.mono (aux_sym_10186 _ _))) aux_lem_641.1
    have e := eq_of_nnreal_lem_503 τ plus (aux_sym_153 η' l')
    rw [fixed, eq_of_nnreal_lem_38 aux_sym_2424 i₂.symm hu.fix (aux_sym_7628 h' ▸ le_add_self), aux_sym_7628 h',
        add_tsub_cancel_right,
      hΦ.cut (hΦ.aux_sym_35 h hG), split, ← h_step_41531, aux_sym_5795, aux_sym_5795, smul_comm, smul_comm τ, aux_sym_7913 τ aux_sym_2424.1,
          eqv τ _ u₀,
      (aux_lem_8198 h hG).eqv τ _ u₁, t₀, t₁, t₂, aux_sym_7494, aux_sym_7494 (_ • aux_sym_9505 W _)] at e
    have u₃ : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_7866 p j 1) fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j 2 ω) (aux_sym_7866 p j 2)) :=
      aux_lem_29502 aux_lem_641 (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
          (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have aux_sym_1952 := (aux_sym_3104.1 (aux_sym_3104.1 u₃).1).2.1
    have sh := eq_of_nnreal_lem_101 h_step_2443.eqv ((hG.zmod_lt_lem_8 h j.le_succ).2.2.1.smul (aux_sym_5292 η' l')) u₃
        (aux_sym_2841.aux_sym_3123 _ aux_sym_1952) (eqv.aux_sym_35 aux_sym_1952)
    obtain ⟨-, h_step_27872, i₁⟩ := aux_sym_3104.1 (aux_lem_6219 (aux_lem_641 (p := p) (j := j)))
    have aux_sym_5389 : aux_sym_34 (aux_sym_9334 p j 0 2) (aux_sym_5292 η' l' • aux_sym_9505 W (aux_sym_7866 p j 2)) :=
      ((aux_lem_5172 _).1.smul _ _ (aux_sym_9660 aux_sym_2424.1)).mono (aux_sym_2975 _ _)
    have aux_sym_8277 : aux_sym_34 (aux_sym_9334 p j 0 2) (q (aux_sym_7866 p j 0)) := (eqv.aux_sym_35 u₀).mono (aux_sym_10186 _ _)
    have h_step_26159 : aux_sym_34 (aux_sym_9334 p j 0 2) (q fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j 2 ω) :=
      (eqv.aux_sym_35 aux_sym_1952).mono (aux_lem_24822 (aux_sym_9334 p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
        dist_eq_lem_62 i₁ (y := y) (y' := y') (h_step_2443.aux_sym_3123 _ u₁) (h_step_2443.eqv.aux_sym_35 u₁) hy hy'
    have base : (q fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j 2 ω) ⊞₂ aux_sym_5292 η' l' • aux_sym_9505 W (aux_sym_7866 p j 2) =
        q (aux_sym_7866 p j 0) ⊞₂ aux_sym_5292 η' l' • aux_sym_9505 W (aux_sym_7866 p j 2) := by
      rw [← dist_eq_zero, ← (cancel ((aux_lem_5172 _).1.box _ h_step_26159 _ aux_sym_5389)
          ((aux_lem_5172 _).1.box _ aux_sym_8277 _ aux_sym_5389)).1,
        (cancel h_step_26159 aux_sym_5389).2, (cancel aux_sym_8277 aux_sym_5389).2, ← e, dist_eq_zero, aux_sym_7494 _ (q _), aux_sym_7494 _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := aux_sym_1256.AuxNs2796.aux_lem_28708 h_step_27872 hE
    obtain rfl : aux_decl_574 g (aux_sym_7866 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : aux_decl_574 g (aux_sym_7866 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [aux_sym_5795] at this
    rwa [eqv g _ aux_sym_1952, eqv g _ u₀, smul_comm, aux_sym_7913 g aux_sym_2424.1] at this
  refine ⟨hψ, aux_sym_2841, le, h_step_6504, ?_, fun L hL => ?_⟩
  · have aux_sym_3042 : q₀ ∈ auxDef_14229 G 1 := h_step_41531 ▸ aux_mem_lem_1884 (finsupp_of_nnreal_lem_3 h hG 1 0 eqv le h_step_6504)
    have mG := (aux_lem_18337 h hG (1 : aux_sym_2902 p j)).1.smul (aux_sym_5292 η' l') _ (aux_mem_lem_437 h hG O 1 1)
    have e : O.aux_sym_8744 Φ = aux_sym_5292 η' l' • O.G' (aux_sym_253 1) ⊞₂ O.aux_sym_8744 q₀ := by
      rw [← O.T.eq_of_nnreal_lem_456, split]
      exact (dist_eq_lem_82 h hG O.T mG aux_sym_3042).2.1
    obtain ⟨aux_sym_2786, aux_sym_10934⟩ := O.aux_lem_9093 h hG 1 1
    have off : ∀ {y : W.M.F}, aux_sym_34 (aux_sym_7866 p j 0) y → (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) 1).aux_sym_10349 W y := fun hy => by
      rw [auxDef_9214, map_one]
      exact iff_of_finset_lem_50.2 (((aux_lem_10079 0).aux_sym_7447 hy).aux_sym_90 (by simp [aux_iff_lem_757]))
    have par := fun {y} hy => (aux_lem_2137 (x := y) aux_sym_2786 hy).aux_lem_238 (aux_sym_5292 η' l')
    have k₀ := (aux_lem_18574 aux_sym_2786).smul (aux_sym_5292 η' l') _ (aux_sym_10934 _ (off ((aux_lem_8198 h hG).eqv.aux_sym_35 u₀))).1
    have k₁ := (O.aux_eq_zero_lem_2129 h hG hψ 1 1 (aux_ne_zero_lem_203 (j := j) 0)).1
    have h_step_7263 := fun a => O.Z.aux_lem_11811.cone.smul (aux_sym_5292 η' l') _ (O.aux_lem_7941 h hG (aux_ne_zero_lem_203 a))
    rw [hΦ.aux_sym_8744, auxDef_8028, aux_sym_7451, ← aux_eq_lem_6120 hψ (h_step_7263 0) (h_step_7263 1) (aux_ne_zero_lem_203 0),
        aux_sym_7494 _ (O.aux_sym_8744 q₀)] at e
    rw [h_step_41531, ← finsupp_eq_lem_118 (j := j), ← dist_eq_zero, ← aux_sym_10020.aux_sym_5591.dist_lem_19 (aux_lem_20007 aux_sym_2786 (aux_sym_5292 η' l'))
      (par (aux_sym_10934 _ (off f₀)).1) (par ((aux_lem_18574 aux_sym_2786).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := aux_sym_1256.AuxNs2796.aux_lem_28708 u₀ hL
    have p₁ := of_nnreal_lem_153 (D := D) (j := j + 1)
        (aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η' l') hψ)
    have p₂ := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η' l') (aux_sym_5666.const (p := p) 0)
    rw [← eqv g _ u₀, ← aux_lem_3171 _ g _ u₀, aux_sym_92, ← p₁.eqv g _ u₀, h_step_41531]
    refine aux_lem_18783 g (le_antisymm (le_trans (le_of_dist_nnreal_lem fun t => ?_) hΦ.aux_sym_3679.le) (aux_le_lem_8617 _ _ _))
    have hp : 3 ≤ p := by linarith [h.aux_sym_9678]
    have x₀ := (aux_lem_5172 _).1.smul t _ (of_zmod_lem_156 (W := W) u₀).2
    have x₁ := (aux_lem_5172 _).1.smul t _ (of_zmod_lem_156 (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, AuxNs3846 x → aux_sym_34 (aux_sym_7866 p j 1) x → AuxNs3846 (x ⊞₂ t • aux_sym_6141 W (j + 1) (aux_sym_7866 p j 1)) →
        aux_sym_34 (aux_sym_7866 p j 0) y →
        aux_decl_921 (aux_sym_7866 p j 0) ((x ⊞₂ y) ⊞₂ t • auxDef_1815 W j) = y ⊞₂ t • aux_sym_6141 W (j + 1) (aux_sym_7866 p j 0) :=
                fun aux_sym_8270 fx h_step_49106 aux_sym_10730 => by
      have h_step_11047 := (aux_lem_5172 _).1.box _ aux_sym_10730 _ x₀
      rw [auxDef_1815, aux_sym_7494 (aux_sym_6141 W _ _), aux_sym_7451,
        (dist_eq_lem_155 ind.symm aux_sym_8270 ((of_zmod_lem_156 u₁).1.smul t) h_step_49106 fx x₁ aux_sym_10730 x₀).2.2,
        aux_eq_lem_2134 ind.symm (fun _ _ e => e) h_step_49106 ((aux_lem_5172 _).1.box _ fx _ x₁) h_step_11047, aux_decl_921,
        aux_eq_lem_16652 ((aux_lem_5172 _).1.aux_sym_571 (aux_lem_5172 _).2) h_step_11047]
    have aux_sym_6553 := ((O.aux_lem_27726 h hG).smul h hG (aux_sym_5292 η' l')).aux_sym_3679 _ u₁
    rw [← pr (h_step_2443.aux_sym_3123 _ u₁) (h_step_2443.eqv.aux_sym_35 u₁)
        ((aux_sym_6553.aux_sym_1611 u₁ hp (aux_sym_10382 ((aux_sym_5666.const 0).smul _))).1 t) f₀,
      ← pr ((of_nnreal_lem_153 p₂).aux_sym_3123 _ u₁) ((of_nnreal_lem_153 (D := D) p₂).eqv.aux_sym_35 u₁)
        (((aux_lem_9468 _ _).aux_sym_1611 u₁ hp p₂).1 t) (p₁.eqv.aux_sym_35 u₀), ← split,
            aux_sym_7494 (nnreal_aux_3 D _ _ (aux_sym_7866 p j 1))]
    exact ((aux_lem_19695 ((aux_lem_5172 (aux_sym_7866 p j 0)).1.aux_sym_571 (aux_lem_5172 _).2)).dist_le_mul _ _).trans_eq
        (one_mul _)

end aux_sym_5167.E.AuxNs6906.AuxNs200
