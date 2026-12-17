module

public import Proofs.Matrix.MatrixTendstoEventually15
public import Proofs.Topology.TendstoEventuallyFilter5
public import Proofs.Measure.MeasurableMeasureFilterEq9

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs113

variable {F F' : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {r : aux_sym_9784 (auxDef_200 I) (auxDef_200 I)}

theorem AuxNs1118.aux_decl_353 {r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h : AuxNs1118 F F' I r)
    (h₀ : AuxNs2945 F r₀) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505))
    (a : ι → Tag (aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, AuxNs2717 I (b k).c) (ha : ∀ i, AuxNs2717 I (a i).c) :
    r.N (Tag.map (auxDef_13900 I) ∘ b) (Tag.map (auxDef_13900 I) ∘ a) m = r₀.N b a m := by
  apply NNReal.coe_injective
  refine tendsto_nhds_unique (h _ _ m) ?_
  refine ((h₀ I b a m hb ha).comp tendsto_lem_6).congr fun z =>
    eq_of_matrix_lem_440 one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, aux_eq_lem_4673 (hb k), one_mul]
    exact aux_lem_25646 _
  · simp only [Function.comp, Tag.map, one_mul]
    exact aux_lem_10157 (aux_lem_5075 (aux_lem_11760 (ha i) z)) _

theorem AuxNs1118.aux_sym_9202 (hF : F.AuxNs5223) (h : AuxNs1118 F F' I r) (p : finsetDef_399 I) :
    r.AuxNs1667 (.inr p) (auxDef_13900 I aux_sym_1917.aux_sym_256) :=
  AuxNs1708.aux_sym_9202 F one_pos @h filter_lem_24 (.of_forall fun z => (aux_lem_33198 z).2) (eventually_filter_le_lem_33 hF p)

theorem AuxNs1118.tendsto_nhds_lem_114 (h : AuxNs1118 F F' I r) (p : finsetDef_399 I) (hx : AuxNs2717 I x) :
    Tendsto (fun z : ℕ × AuxNs29 => (aux_sym_352 1 (aux_sym_425 F I (.inr p) z) (aux_sym_10296 I z.2.2.2 x)).ex F 1)
      aux_sym_6262 (𝓝 (r.aux_sym_62 ⟨.inr p, 0⟩ ⟨auxDef_13900 I x, 0⟩)) :=
  (AuxNs1708.aux_sym_62 F @h _ _).congr fun z => aux_eq_lem_4100 one_pos (aux_lem_25646 _) (aux_lem_11760 hx z)

theorem eventually_filter_lt_lem_6 {ϑ p : ℝ} (hp : p < ϑ) :
    ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have e : Tendsto (fun n : ℕ => ϑ ^ (1 + (1 / (n + 1) : ℝ))) atTop
      (𝓝 (ϑ ^ (1 : ℝ))) := by
    refine tendsto_const_nhds.rpow ?_ (Or.inr one_pos)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  exact (Real.rpow_one ϑ ▸ e).eventually_const_lt hp

theorem AuxNs1118.target (hF : F.AuxNs5223) (h : AuxNs1118 F F' I r) (hx : AuxNs2717 I x)
    (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x) (b : ℝ) :
    ExpStruct3 r (auxDef_13900 I aux_sym_1917.aux_sym_256) (fun y => auxDef_13900 I (aux_decl_870 x y)) (aux_sym_9948 I x) b
      (finsetDef_108 I x b) := by
  rw [aux_eq_lem_15993 hx hσ]
  constructor
  · exact AuxNs1118.aux_sym_9202 hF @h _
  · intro y hy
    refine le_of_forall_gt_imp_ge_of_dense fun q hq => le_of_tendsto
      (AuxNs1118.tendsto_nhds_lem_114 @h _ (hx.aux_decl_870 y)) (eventually_filter_lem_5 fun m => .of_forall fun n => ?_)
    exact eventually_filter_le_of_exp_lem hF hx hσ aux_sym_6589 (aux_mem_lem_2198 n).1 (aux_mem_lem_2198 m) hy hq
  · refine le_of_forall_lt_imp_le_of_dense fun q hq => ?_
    rw [aux_eq_lem_15105]
    refine ge_of_tendsto (AuxNs1118.tendsto_nhds_lem_114 @h _ (of_finset_lem_146 I))
      (eventually_filter_lem_5 fun m => (eventually_filter_lt_lem_6 hq).mono fun n hn => ?_)
    filter_upwards [eventually_filter_le_lem_71 hF hx hσ aux_sym_6589 (aux_mem_lem_2198 n).1 (aux_mem_lem_2198 m) hn]
      with Ξ h_step_53136
    filter_upwards [h_step_53136] with j hj
    exact hj.trans_eq (aux_eq_lem_4100 one_pos (aux_lem_25646 _) (aux_lem_5075 aux_lem_11482))

theorem aux_lem_11110 {C R : Type} {r : aux_sym_9784 C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ}
    (hσ : 0 < σ) (h : ExpStruct3 r.aux_sym_159 c₀ pr σ (-b) u) : ExpStruct r c₀ pr σ b u :=
  ⟨AuxNs1445.AuxNs1667.aux_lem_29622 h.below,
    fun y hy => by simpa only [aux_eq_lem_6814, mul_neg] using h.kill y hy,
    (aux_le_lem_4168 hσ b).trans (h.mass.trans_eq (aux_eq_lem_6814 r _ _))⟩

def finsetOptionDef_11 (F : Flat) (I : Finset auxDef_9505) : Option (finsetDef_399 I) → ∀ σ : AuxNs29, aux_sym_340 (aux_sym_8238 I σ.2.2)
  | none, _ => aux_sym_340.aux_decl_189 _
  | some p, σ => (finsetDef_26 F I p σ).aux_sym_159

def finsetOptionDef_14 (I : Finset auxDef_9505) (o : Option (finsetDef_399 I)) : auxDef_200 I := o.elim (auxDef_13900 I aux_sym_1917.aux_sym_256) .inr

theorem eventually_filter_nonempty_of_finset_lem (I : Finset auxDef_9505) :
    ∀ᶠ σ in (aux_decl_300 : Filter AuxNs29), Nonempty (aux_sym_8238 I σ.2.2) :=
  (tendsto_filter_lem_6.eventually_ge_atTop #I).mono fun _ => aux_sym_8238.aux_nonempty_lem

theorem filter_lem_9 : AuxNs2510 (aux_decl_300 : Filter AuxNs29) (finsetOptionDef_11 F I)
  | none => ⟨0, .of_forall fun _ => by simp [finsetOptionDef_11, aux_sym_340.aux_sym_6549, aux_sym_340.aux_decl_189]⟩
  | some p => by simpa only [finsetOptionDef_11, aux_sym_340.aux_eq_lem_6050] using filter_lem_11 p

theorem filter_lem_16 (hm : AuxNs563 F F') (hF' : F'.AuxNs5223) :
    AuxNs6276 F (aux_decl_300 : Filter AuxNs29) (finsetOptionDef_11 F' I)
      fun (_ : Unit) σ => aux_sym_340.aux_decl_189 (aux_sym_8238 I σ.2.2) := by
  intro c _
  refine ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_filter_lem_6.eventually_ge_atTop #I] with σ hσ
  have := aux_sym_8238.aux_nonempty_lem hσ
  cases c with
  | none =>
    exact (aux_eq_lem_4100 one_pos (aux_sym_340.aux_lem_32437 η) (aux_sym_340.aux_lem_32437 η)).trans_le
      (aux_eq_lem_7942 F zero_le_one 1).le
  | some p =>
    rw [finsetOptionDef_11, ← aux_eq_lem_2470, aux_eq_lem_9128 hm]
    refine (aux_le_lem_6809 one_pos (aux_eq_zero_lem_296 hF' hη.1.le _ hσ).le _).trans ?_
    exact (aux_eq_lem_4100 one_pos (aux_lem_25646 _) (aux_lem_8492 (aux_sym_340.aux_lem_32437 η))).trans_le
      (aux_eq_lem_7942 F' zero_le_one 1).le

theorem of_option_lem_9 (c : Option (finsetDef_399 I)) (z : ℕ × AuxNs29) :
    (finsetDef_212 F I (finsetOptionDef_14 I c) z).Eqv (aux_sym_9348 (finsetOptionDef_11 F I) c z) := by
  cases c with
  | none => exact aux_lem_4045 (aux_lem_1361 z) (aux_lem_5075 (aux_sym_340.aux_lem_32437 _))
  | some p => rw [aux_sym_9348, finsetOptionDef_11, ← aux_eq_lem_2470]; exact aux_lem_25646 _

private theorem AuxNs1118.aux_sym_4042 (hm : AuxNs563 F F') (hF' : F'.AuxNs5223) (h : AuxNs1118 F F' I r)
    (p : finsetDef_399 I) : r.matrixOptionDef_3 (.inr p) (auxDef_13900 I aux_sym_1917.aux_sym_256) :=
  AuxNs1445.AuxNs1667.aux_lem_29622 (AuxNs1118.aux_sym_9202 hF' (AuxNs1118.aux_sym_159 hm @h) p)

theorem AuxNs1118.aux_sym_1332 (hm : AuxNs563 F F') (hF : F.AuxNs5223) (hF' : F'.AuxNs5223)
    (h : AuxNs1118 F F' I r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → auxDef_200 I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, ∃ o, finsetOptionDef_14 I o = a i) :
    (r.N (fun _ : ρ => ⟨auxDef_13900 I aux_sym_1917.aux_sym_256, 0⟩)
        (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨auxDef_13900 I aux_sym_1917.aux_sym_256, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨auxDef_13900 I aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨a i, 0⟩) v
        + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => finsetOptionDef_14 I (o i) := funext fun i => (ho i).symm
  let r' : aux_sym_9784 (Option (finsetDef_399 I)) Unit :=
    r.pull (Tag.aux_decl_402 (finsetOptionDef_14 I)) (Tag.aux_decl_402 fun _ => auxDef_13900 I aux_sym_1917.aux_sym_256)
  have hrk : AuxNs1708 F (A := fun z : ℕ × AuxNs29 => aux_sym_8238 I z.2.2.2) aux_sym_6262 1
      (aux_sym_9348 (finsetOptionDef_11 F' I)) (fun _ _ => aux_sym_340.aux_decl_189 _) r' :=
    AuxNs1708.congr F one_pos (AuxNs1708.pull F @h (finsetOptionDef_14 I) fun _ : Unit => auxDef_13900 I aux_sym_1917.aux_sym_256)
      (fun c => .of_forall (of_option_lem_9 c)) fun _ => .of_forall aux_lem_33198
  have below : ∀ c, r'.matrixOptionDef_3 c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.aux_decl_402 (finsetOptionDef_14 I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨finsetOptionDef_14 I c, t⟩ (Tag.map (finsetOptionDef_14 I) ∘ a) := by
        intro c; funext o; cases o <;> rfl
      simp only [r', AuxNs1445.pull, e]
      exact AuxNs1118.aux_sym_4042 hm hF' @h p _ _ m t
  have pure := matrix_exp_of_eventually_lem hF (eventually_filter_nonempty_of_finset_lem I) filter_lem_9 (filter_lem_16 hm hF')
    (c₀ := none) (.of_forall fun _ => aux_lem_25646 _) @hrk below o v hc
  simp only [r', AuxNs1445.pull, Sum.comp_elim] at pure
  exact pure

theorem matrix_exp_lem {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : aux_sym_9784 C R}
    {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.aux_sym_159.N (fun _ : ρ => ⟨c₀, 0⟩)
        (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.aux_sym_159.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose
        + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v
        + Fintype.card ρ := by
  rw [r.matrix_eq_lem_252, r.matrix_eq_lem_252, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.aux_sym_191, neg_zero] using h

theorem aux_eq_lem_11805 {c : auxDef_200 I} {g : ℝ → ℝ}
    (h : c = auxDef_13900 I aux_sym_1917.aux_sym_256 ∨ ∃ x b, AuxNs2717 I x ∧ 0 < aux_sym_9948 I x ∧ c = finsetDef_108 I x (g b)) :
    ∃ o, finsetOptionDef_14 I o = c := by
  obtain rfl | ⟨x, b, hx, hσ, rfl⟩ := h
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (aux_eq_lem_15993 hx hσ _).symm⟩

structure AuxStruct10 (F F' : Flat) (r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)) : Prop where
  mirror : AuxNs563 F F'
  aux_sym_5556 : F.AuxNs5223
  fld_2743 : F'.AuxNs5223
  fld_1168 : AuxNs2945 F r₀
  aux_sym_697 : AuxNs2687 r₀

variable {r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (S : AuxStruct10 F F' r₀) (h : AuxNs1118 F F' I r)
include S h

theorem AuxStruct10.aux_decl_205 (x : aux_sym_1917 auxDef_9505) (b : ℝ) (hx : AuxNs2717 I x) (hσ : 0 < aux_sym_9948 I x) :
    ExpStruct r (auxDef_13900 I aux_sym_1917.aux_sym_256) (fun y => auxDef_13900 I (aux_decl_870 x y)) (aux_sym_9948 I x) b
      (finsetDef_108 I x (-b)) :=
  aux_lem_11110 hσ <| AuxNs1118.target S.fld_2743 (AuxNs1118.aux_sym_159 S.mirror @h) hx hσ
    (aux_lem_20191 S.mirror S.fld_1168 S.aux_sym_697 hx) (-b)

theorem AuxStruct10.target (x : aux_sym_1917 auxDef_9505) (b : ℝ) (hx : AuxNs2717 I x) (hσ : 0 < aux_sym_9948 I x) :
    ExpStruct3 r (auxDef_13900 I aux_sym_1917.aux_sym_256) (fun y => auxDef_13900 I (aux_decl_870 x y)) (aux_sym_9948 I x) b (finsetDef_108 I x b) :=
  AuxNs1118.target S.aux_sym_5556 @h hx hσ (aux_lem_32738 S.fld_1168 S.aux_sym_697 hx) b

omit S h in
def AuxStruct10.aux_sym_37 (S : AuxStruct10 F F' r₀) (h : AuxNs1118 F F' I r) (hs : r.AuxNs4561) :
    MatrixExpFinsetStruct r₀ I where
  C := auxDef_200 I
  R := auxDef_200 I
  r := r
  pc := auxDef_13900 I
  pr := auxDef_13900 I
  aux_sym_6786 x b := finsetDef_108 I x (-b)
  sτ := finsetDef_108 I
  aux_sym_595 := hs
  agree := AuxNs1118.aux_decl_353 @h S.fld_1168
  source := S.aux_decl_205 @h
  target := S.target @h
  aux_sym_1332 a v _ hc ha :=
    AuxNs1118.aux_sym_1332 S.mirror S.aux_sym_5556 S.fld_2743 @h a v hc fun i => aux_eq_lem_11805 (ha i)
  aux_sym_2391 b v _ hc hb := matrix_exp_lem (AuxNs1118.aux_sym_1332 S.mirror.symm S.fld_2743 S.aux_sym_5556
    (AuxNs1118.aux_sym_159 S.mirror @h) b v.transpose hc fun k => aux_eq_lem_11805 (g := id) (hb k))

end aux_sym_4249.AuxNs65.AuxNs113
