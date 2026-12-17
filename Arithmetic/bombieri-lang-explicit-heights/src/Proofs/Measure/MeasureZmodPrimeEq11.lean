module

public import Proofs.General.AuxModule22
public import Proofs.Measure.MeasureIntegrableIntegralEq
public import Proofs.Measure.MeasureSubmoduleLinIndepLe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1557
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

theorem aux_eq_lem_14272 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u : ℕ → X) :
    aux_sym_4518 ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [aux_sym_4518, e, aux_sym_7494]
abbrev nnrealFinsuppDef (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem finset_eq_of_nnreal_lem_11 (ϱ : ℝ≥0) (i : ℕ) : nnrealFinsuppDef ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev aux_decl_102 (g : aux_sym_2902 p j) (s : OnePoint (ZMod p)) : auxDef_270 p := zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) s
abbrev zmodDef_68 (q y : aux_sym_6687 W (j + 1)) (g : aux_sym_2902 p j) : OnePoint (ZMod p) → W.M.F := aux_sym_5829 q y (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))
theorem aux_ne_zero_lem_724 (g : aux_sym_2902 p j) (s) : aux_decl_102 g s ≠ 0 := aux_ne_zero_lem_46 (aux_lem_21082 g) s
theorem AuxNs1563.aux_mem_lem_920 {g : aux_sym_2902 p j} {β} {u : W.M.F} (hu : AuxNs1563 G g β u) : u ∈ auxDef_14229 G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
abbrev V' (g : aux_sym_2902 p j) : O.T.N.F := O.G' (aux_sym_53 g 0) ⊞₂ O.G' (aux_sym_53 g 1)
abbrev aux_sym_5188 (g : aux_sym_2902 p j) : O.T.N.F → Prop := AuxNs4553 (O.G' (aux_sym_53 g 0)) (O.finsetDef_103 g 0) (O.G' (aux_sym_53 g 1)) (O.finsetDef_103 g 1)
include h hG
theorem aux_lem_1014 : Eqv (G.up (j + 1)) := (hG.zmod_lt_lem_8 h j.le_succ).1.eqv
theorem aux_sym_105 (g : aux_sym_2902 p j) : AuxNs21 (O.G' (aux_sym_53 g 0)) (O.finsetDef_103 g 0) (O.G' (aux_sym_53 g 1)) (O.finsetDef_103 g 1) :=
  ⟨(O.aux_lem_9093 h hG g 0).1, (O.aux_lem_9093 h hG g 1).1,
    ((O.aux_lem_9093 h hG g 0).1.aux_sym_6701 _).1 ((O.aux_lem_9093 h hG g 0).2 _ (aux_lem_28234 (aux_lem_1014 h hG) g)).1⟩
theorem aux_lem_31246 (g : aux_sym_2902 p j) {γ} (hγ : aux_sym_5666 p γ) {d : auxDef_270 p} (hd : d ≠ 0) : aux_sym_5188 O g (O.Z.F γ d) :=
  ⟨((O.aux_lem_9093 h hG g 0).1.aux_sym_6701 _).1 (O.aux_eq_zero_lem_2129 h hG hγ g 0 hd).1,
    ((O.aux_lem_9093 h hG g 1).1.aux_sym_6701 _).1 (O.aux_eq_zero_lem_2129 h hG hγ g 1 hd).1⟩
theorem aux_lem_24048 {y : W.M.F} (hy : AuxNs4587 p j y) : aux_sym_5188 O 1 (O.aux_sym_8744 y) :=
  ⟨((O.aux_lem_9093 h hG 1 0).1.aux_sym_6701 _).1 ((O.aux_lem_9093 h hG 1 0).2 _ (AuxNs4587.aux_sym_90 hy 0)).1,
    ((O.aux_lem_9093 h hG 1 1).1.aux_sym_6701 _).1 ((O.aux_lem_9093 h hG 1 1).2 _ (AuxNs4587.aux_sym_90 hy 1)).1⟩
theorem of_nnreal_lem_43 (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.aux_lem_27726 h hG).smul h hG ϱ
private theorem aux_eq_lem_6087 (g : aux_sym_2902 p j) : V' O g = O.aux_sym_8744 (aux_sym_2010 G g {0, 1}) := by
  rw [aux_sym_2010, aux_eq_lem_14272]
  exact (dist_eq_lem_82 h hG O.T (AuxNs1563.aux_mem_lem_920 ((O.aux_lem_27726 h hG).aux_sym_4902 h hG g 0))
    (AuxNs1563.aux_mem_lem_920 ((O.aux_lem_27726 h hG).aux_sym_4902 h hG g 1))).2.1.symm
theorem aux_eq_lem_9906 (g : aux_sym_2902 p j) : aux_sym_2804 (V' O g) ^ 2 = 2 * (j * aux_sym_197 η) := by
  have one : ∀ i, aux_sym_2804 (O.G' (aux_sym_53 g i)) ^ 2 = j * aux_sym_197 η := fun i => by
    have mem := AuxNs1563.aux_mem_lem_920 ((O.aux_lem_27726 h hG).aux_sym_4902 h hG g i)
    rw [← aux_sym_2604, (dist_eq_lem_82 h hG O.T mem mem).2.2, (O.aux_lem_27726 h hG).fld_1682 _ (aux_lem_12405 g i), NNReal.coe_one, one_mul]
  rw [aux_eq_lem_15214, one, one, ((O.aux_lem_9093 h hG g 0).2 _ (aux_lem_28234 (aux_lem_1014 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : aux_sym_6687 W (j + 1)}
theorem aux_eq_lem_14942 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : aux_sym_2902 p j) (s) : AuxNs1563 G g (nnrealFinsuppDef ϱ) (zmodDef_68 q q' g s) ∧
    O.aux_sym_8744 (zmodDef_68 q q' g s) = O.Z.F γ (aux_decl_102 g s) ⊞₂ O.Z.F γ' (aux_decl_102 g (zmod_aux s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := aux_lem_7841 g s
  have m := hq.aux_sym_4902 h hG g' 0
  have m' := hq'.aux_sym_4902 h hG g' 1
  have ind := aux_lem_21082 g'
  rw [zmodDef_68, aux_sym_5829, ← f.line, ← f.fld_680]
  refine ⟨(m.box h hG m').congr h hG (eq_of_submodule_zmod_lem_3 h hG g' g _ _ f.span ϱ _ _ (finset_eq_of_nnreal_lem_11 ϱ) (finset_eq_of_nnreal_lem_11 ϱ)), ?_⟩
  rw [AuxNs5555.aux_sym_8744, (dist_eq_lem_82 h hG O.T (AuxNs1563.aux_mem_lem_920 m) (AuxNs1563.aux_mem_lem_920 m')).2.1]
  refine (congrArg₂ _ (hq.aux_eq_lem_10386 h hG (ind.ne_zero 0)) (hq'.aux_eq_lem_10386 h hG (ind.ne_zero 1))).trans ?_
  refine ((aux_sym_105 O h hG g').aux_eq_lem_11881 (aux_lem_31246 O h hG g' hq.aux_sym_8338 (ind.ne_zero 0))
    (aux_lem_31246 O h hG g' hq'.aux_sym_8338 (ind.ne_zero 1)) ϱ).trans ?_
  rw [aux_eq_lem_6087 O h hG, ← eq_of_submodule_zmod_lem h hG g' g _ _ f.span, ← aux_eq_lem_6087 O h hG, aux_decl_102, aux_decl_102, ← f.fld_2594, ← f.fld_2517]
  rfl
theorem aux_eq_lem_14045 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (s) :
    AuxNs1563 G g (nnrealFinsuppDef ϱ) (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.aux_sym_8744 (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (aux_decl_102 g s) ⊞₂ ϱ • V' O g := by
  simpa only [aux_sym_7334 _ (aux_ne_zero_lem_724 g _), aux_sym_4274] using aux_eq_lem_14942 h hG hq (of_nnreal_lem_43 O h hG ϱ) g s
abbrev aux_sym_4076 (O : AuxNs5555 D η l G) (γ : ℝ → ℝ≥0) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := aux_sym_312 p C fun v => O.Z.F γ (aux_decl_102 g v)
theorem aux_lem_1096 (hγ : aux_sym_5666 p γ) (g : aux_sym_2902 p j) (C) (s) : aux_sym_5188 O g (aux_sym_4076 O γ g C s) :=
  (aux_sym_105 O h hG g).of_zmod_finset_lem_22 (fun v _ => aux_lem_31246 O h hG g hγ (aux_ne_zero_lem_724 g v)) s
theorem nnreal_card_mem_of_zmod_lem (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ auxDef_14229 G g ∧
    O.aux_sym_8744 (aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      aux_sym_4076 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (aux_eq_lem_14045 h hG hq g v).1
  refine ⟨AuxNs1563.aux_mem_lem_920 (AuxNs1563.aux_sym_347 h hG C mem s), (of_zmod_finset_lem_17 h hG O.T C mem s).trans ?_⟩
  rw [aux_eq_lem_16612 C s fun v _ => (aux_eq_lem_14045 h hG hq g v).2]
  exact (aux_sym_105 O h hG g).nnreal_card_eq_of_zmod_lem_4 (fun v _ => aux_lem_31246 O h hG g hq.aux_sym_8338 (aux_ne_zero_lem_724 g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, AuxNs4587 p j (y v)) (s) :
    aux_sym_312 p C (fun v => zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ aux_sym_312 p C y s := by
  have T := aux_sym_105 O h hG 1
  have aux_sym_4537 := fun v => (aux_eq_lem_14045 h hG hq 1 v).1
  have my := fun v aux_sym_6589 => aux_lem_4319 h hG 1 (hy v aux_sym_6589)
  have h_step_28306 := fun v aux_sym_6589 => (aux_sym_4537 v).box h hG (my v aux_sym_6589)
  have h_step_28570 := fun v => aux_lem_31246 O h hG 1 hq.aux_sym_8338 (aux_ne_zero_lem_724 (1 : aux_sym_2902 p j) v)
  have aux_sym_10871 := fun v aux_sym_6589 => aux_lem_24048 O h hG (hy v aux_sym_6589)
  obtain ⟨mem, aux_sym_5632⟩ := nnreal_card_mem_of_zmod_lem h hG hq 1 C s
  have mem' := AuxNs1563.aux_mem_lem_920 (AuxNs1563.aux_sym_347 h hG C my s)
  have label : ∀ v ∈ C, O.aux_sym_8744 (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (aux_decl_102 (1 : aux_sym_2902 p j) v) ⊞₂ O.aux_sym_8744 (y v) ⊞₂ ϱ • V' O 1 := fun v aux_sym_6589 => by
    rw [AuxNs5555.aux_sym_8744, (dist_eq_lem_82 h hG O.T (AuxNs1563.aux_mem_lem_920 (aux_sym_4537 v)) (AuxNs1563.aux_mem_lem_920 (my v aux_sym_6589))).2.1, aux_sym_7494,
      aux_sym_7494 (O.Z.F γ _), T.aux_lem_58 (aux_sym_10871 v aux_sym_6589) (h_step_28570 v)]
    exact congrArg _ (aux_eq_lem_14045 h hG hq 1 v).2
  refine dist_eq_zero.1 ((dist_eq_lem_82 h hG O.T (AuxNs1563.aux_mem_lem_920 (AuxNs1563.aux_sym_347 h hG C h_step_28306 s))
    ((aux_lem_18337 h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [of_zmod_finset_lem_17 h hG O.T C h_step_28306 s, aux_eq_lem_16612 C s label, T.nnreal_card_eq_of_zmod_lem_4 (fun v aux_sym_6589 => T.aux_lem_12636 (h_step_28570 v) (aux_sym_10871 v aux_sym_6589)),
    (O.Z.of_zmod_finset_lem_4 (aux_lem_21082 1) hq.aux_sym_8338 C _ (fun v aux_sym_6589 => O.aux_lem_24970 h hG (hy v aux_sym_6589)) s).1,
    (dist_eq_lem_82 h hG O.T mem mem').2.1, of_zmod_finset_lem_17 h hG O.T C my s, aux_sym_7494 (O.T.aux_sym_8744.aux_sym_4638 (aux_sym_312 p C _ s)),
    aux_sym_7494 (aux_sym_312 p C _ s),
    T.aux_lem_58 (T.of_zmod_finset_lem_22 aux_sym_10871 s) (aux_lem_1096 h hG hq.aux_sym_8338 1 C s)]
  exact congrArg _ aux_sym_5632.symm
private theorem eq_of_nnreal_lem_337 {g : aux_sym_2902 p j} {u : W.M.F} (mem : u ∈ auxDef_14229 G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.aux_sym_8744 u = x ⊞₂ c • V' O g) (hx : aux_sym_5188 O g x) (aux_sym_8686 : ∀ i, zmodDef_53 (aux_sym_53 g i) ≠ 0 → aux_sym_6129 x (O.G' (aux_sym_53 g i)) = 0) :
    aux_sym_2804 u ^ 2 = 2 * c ^ 2 * (j * aux_sym_197 η) + aux_sym_2804 x ^ 2 := by
  rw [← aux_sym_2604, ← (dist_eq_lem_82 h hG O.T mem mem).2.2, aux_sym_2604, ← AuxNs5555.aux_sym_8744, e, aux_eq_lem_15214, eq_of_nnreal_lem_359,
    (aux_sym_105 O h hG g).aux_lem_18995 hx.1, aux_sym_8686 0 ((aux_lem_21082 g).ne_zero 0), aux_sym_8686 1 ((aux_lem_21082 g).ne_zero 1), aux_eq_lem_14871, mul_pow,
    aux_eq_lem_9906 O h hG]
  ring
private theorem aux_eq_zero_lem_75 (hγ : aux_sym_5666 p γ) {d : auxDef_270 p} (hd : d ≠ 0) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    aux_sym_6129 (O.Z.F γ d) (O.G' a) = 0 := (aux_sym_876 _ _).trans (((O.aux_lem_7941 h hG ha).aux_sym_8338 hγ).1 _ hd)
theorem aux_lem_27662 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (s) :
    aux_sym_2804 (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * aux_sym_197 η) + aux_sym_2804 (O.Z.F γ (aux_decl_102 g s)) ^ 2 :=
  eq_of_nnreal_lem_337 h hG (AuxNs1563.aux_mem_lem_920 (aux_eq_lem_14045 h hG hq g s).1) (aux_eq_lem_14045 h hG hq g s).2
    (aux_lem_31246 O h hG g hq.aux_sym_8338 (aux_ne_zero_lem_724 g s)) fun _ => aux_eq_zero_lem_75 h hG hq.aux_sym_8338 (aux_ne_zero_lem_724 g s)
theorem aux_lem_17049 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_2804 (aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + aux_sym_2804 (aux_sym_4076 O γ g C s) ^ 2 := by
  obtain ⟨mem, aux_sym_5632⟩ := nnreal_card_mem_of_zmod_lem h hG hq g C s
  exact_mod_cast eq_of_nnreal_lem_337 h hG mem aux_sym_5632 (aux_lem_1096 h hG hq.aux_sym_8338 g C s) fun i hi =>
    eq_zero_of_zmod_finset_lem_3 (O.aux_lem_9093 h hG g i).1 (fun v _ => ⟨aux_eq_zero_lem_75 h hG hq.aux_sym_8338 (aux_ne_zero_lem_724 g v) hi,
      (aux_sym_876 _ _).trans (O.aux_eq_zero_lem_2129 h hG hq.aux_sym_8338 g i (aux_ne_zero_lem_724 g v)).2⟩) s
theorem dist_nnreal_of_zmod_lem (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (aux_sym_4076 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (aux_decl_102 g s)) := by
  obtain ⟨mem, aux_sym_5632⟩ := nnreal_card_mem_of_zmod_lem h hG hq g C s
  obtain ⟨mem', label⟩ := aux_eq_lem_14045 h hG hq g s
  rw [← (dist_eq_lem_82 h hG O.T mem (AuxNs1563.aux_mem_lem_920 (mem'.smul h hG _))).1, O.T.eq_of_nnreal_lem_456, ← AuxNs5555.aux_sym_8744, ← AuxNs5555.aux_sym_8744, aux_sym_5632, label,
    aux_sym_7451 _ (O.Z.F γ _), smul_smul, ← O.Z.aux_sym_3689 hq.aux_sym_8338 _ (aux_ne_zero_lem_724 g s)]
  exact (aux_sym_105 O h hG g).dist_lem_19 (aux_lem_1096 h hG hq.aux_sym_8338 g C s)
    (aux_lem_31246 O h hG g (hq.aux_sym_8338.smul _) (aux_ne_zero_lem_724 g s)) _

end aux_sym_4249.aux_sym_1256.AuxNs1557
