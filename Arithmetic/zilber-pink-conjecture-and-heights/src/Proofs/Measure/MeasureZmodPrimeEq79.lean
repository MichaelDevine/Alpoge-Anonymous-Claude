module

public import Proofs.General.AuxModule158
public import Proofs.Measure.MeasureIntegrableIntegralEq79
public import Proofs.Measure.MeasureSubmoduleLinIndepEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

theorem aux_eq_lem_14272 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u : ℕ → X) :
    aux_sym_4518 ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  rw [show aux_sym_4518 ({0, 1} : Finset ℕ) u =
      aux_sym_4518 {0, 1} fun i => if i ∈ ({0, 1} : Finset ℕ) then u i else 0 by
    unfold aux_sym_4518; congr 1; exact List.map_congr_left fun i hi => by simp [Finset.mem_toList.1 hi],
    AuxNs3348.eq_of_finset_lem_130 (by decide) subset_rfl fun i hi => by simp [hi]]
  simp

abbrev nnrealFinsuppDef (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev aux_decl_102 (g : aux_sym_2902 p j) (s : OnePoint (ZMod p)) : auxDef_270 p := zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) s

abbrev zmodDef_68 (q y : aux_sym_6687 W (j + 1)) (g : aux_sym_2902 p j) : OnePoint (ZMod p) → W.M.F :=
  aux_sym_5829 q y (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))

theorem aux_ne_zero_lem_724 (g : aux_sym_2902 p j) (s) : aux_decl_102 g s ≠ 0 := aux_ne_zero_lem_46 (aux_lem_21082 g) s

theorem AuxNs1563.aux_mem_lem_920 {g : aux_sym_2902 p j} {β} {u : W.M.F} (hu : AuxNs1563 G g β u) : u ∈ auxDef_14229 G g :=
  aux_sym_4249.aux_sym_1256.AuxNs1563.aux_sym_208 hu

variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)

abbrev V' (g : aux_sym_2902 p j) : O.T.N.F := O.G' (aux_sym_53 g 0) ⊞₂ O.G' (aux_sym_53 g 1)

abbrev aux_sym_5188 (g : aux_sym_2902 p j) : O.T.N.F → Prop :=
  AuxNs4553 (O.G' (aux_sym_53 g 0)) (O.finsetDef_103 g 0) (O.G' (aux_sym_53 g 1)) (O.finsetDef_103 g 1)

include h hG

theorem aux_lem_1014 : Eqv (G.up (j + 1)) := (aux_sym_8606.zmod_lt_lem_8 h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem aux_sym_105 (g : aux_sym_2902 p j) : AuxNs21 (O.G' (aux_sym_53 g 0)) (O.finsetDef_103 g 0) (O.G' (aux_sym_53 g 1)) (O.finsetDef_103 g 1) :=
  ⟨O.aux_lem_1990 h hG g 0, O.aux_lem_1990 h hG g 1,
    (O.aux_lem_1990 h hG g 0).aux_iff_lem_232.1 ((O.aux_lem_9093 h hG g 0).2 _ (aux_lem_28234 (aux_lem_1014 h hG) g)).1⟩

theorem aux_lem_31246 (g : aux_sym_2902 p j) {γ} (hγ : aux_sym_5666 p γ) {d : auxDef_270 p} (hd : d ≠ 0) :
    aux_sym_5188 O g (O.Z.F γ d) :=
  ⟨(O.aux_lem_1990 h hG g 0).aux_iff_lem_232.1 (O.aux_eq_zero_lem_2129 h hG hγ g 0 hd).1,
    (O.aux_lem_1990 h hG g 1).aux_iff_lem_232.1 (O.aux_eq_zero_lem_2129 h hG hγ g 1 hd).1⟩

theorem aux_lem_24048 {y : W.M.F} (hy : AuxNs4587 p j y) : aux_sym_5188 O 1 (O.aux_sym_8744 y) :=
  ⟨(O.aux_lem_1990 h hG 1 0).aux_iff_lem_232.1 ((O.aux_lem_9093 h hG 1 0).2 y (AuxNs4587.aux_sym_90 hy 0)).1,
    (O.aux_lem_1990 h hG 1 1).aux_iff_lem_232.1 ((O.aux_lem_9093 h hG 1 1).2 y (AuxNs4587.aux_sym_90 hy 1)).1⟩

theorem of_nnreal_lem_43 (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := O.of_nnreal_lem_43 h hG ϱ

theorem aux_eq_lem_9906 (g : aux_sym_2902 p j) : aux_sym_2804 (V' O g) ^ 2 = 2 * (j * aux_sym_197 η) := by
  rw [V', aux_sym_10020.aux_eq_lem_15214, ← aux_sym_10020.aux_sym_2604, ← aux_sym_10020.aux_sym_2604, O.aux_eq_lem_3194 h hG g 0, O.aux_eq_lem_3194 h hG g 1]
  change _ + 2 * aux_sym_6129 (O.G' (aux_sym_53 g 0)) (O.aux_sym_8744 _) = _
  rw [((O.aux_lem_9093 h hG g 0).2 _ (aux_lem_28234 (aux_lem_1014 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : aux_sym_6687 W (j + 1)}

abbrev aux_sym_4076 (O : AuxNs5555 D η l G) (γ : ℝ → ℝ≥0) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := aux_sym_312 p C fun v => O.Z.F γ (aux_decl_102 g v)

theorem aux_lem_1096 (hγ : aux_sym_5666 p γ) (g : aux_sym_2902 p j) (C) (s) : aux_sym_5188 O g (aux_sym_4076 O γ g C s) :=
  (aux_sym_105 O h hG g).of_zmod_finset_lem_22 (fun v _ => aux_lem_31246 O h hG g hγ (aux_ne_zero_lem_724 g v)) s

private theorem eq_of_nnreal_lem_83 (g : aux_sym_2902 p j) {x : O.T.N.F} (hx : aux_sym_5188 O g x)
    (hi : ∀ i, aux_sym_6129 x (O.G' (aux_sym_53 g i)) = 0) (c : ℝ≥0) :
    aux_sym_2804 (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * aux_sym_197 η) + aux_sym_2804 x ^ 2 := by
  rw [aux_sym_10020.aux_eq_lem_15214, aux_eq_lem_14871, mul_pow, aux_eq_lem_9906 O h hG g, eq_of_nnreal_lem_359,
    (aux_sym_105 O h hG g).aux_lem_18995 hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem aux_eq_zero_lem_327 (g : aux_sym_2902 p j) (i : ℕ) (s) : aux_sym_6129 (O.Z.F γ (aux_decl_102 g s)) (O.G' (aux_sym_53 g i)) = 0 := by
  have k := O.aux_eq_zero_lem_2129 h hG hq.aux_sym_8338 g i (aux_ne_zero_lem_724 g s)
  have e : aux_sym_6129 _ (O.G' (aux_sym_53 g i)) + aux_sym_6129 _ (O.finsetDef_103 g i) = 0 := (O.aux_lem_1990 h hG g i).aux_iff_lem_232.1 k.1
  rw [aux_sym_876 _ (O.finsetDef_103 g i), k.2] at e; linarith

theorem aux_eq_lem_14942 (hq' : O.Lift ϱ γ' q') (g : aux_sym_2902 p j) (s) :
    AuxNs1563 G g (nnrealFinsuppDef ϱ) (zmodDef_68 q q' g s) ∧
    O.aux_sym_8744 (zmodDef_68 q q' g s) = O.Z.F γ (aux_decl_102 g s) ⊞₂ O.Z.F γ' (aux_decl_102 g (zmod_aux s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hg'⟩ := aux_lem_7841 g s
  have aux_sym_9320 : zmodDef_68 q q' g s = q (aux_sym_9634 (aux_sym_53 g' 0)) ⊞₂ q' (aux_sym_9634 (aux_sym_53 g' 1)) := by
    simp only [zmodDef_68, aux_sym_5829, hg'.line, hg'.fld_680]
  have hd₀ : zmodDef_53 (aux_sym_53 g' 0) ≠ 0 := hg'.fld_2594 ▸ aux_ne_zero_lem_724 g s
  have hd₁ : zmodDef_53 (aux_sym_53 g' 1) ≠ 0 := hg'.fld_2517 ▸ aux_ne_zero_lem_724 g (zmod_aux s)
  have h_step_22970 := hq.aux_sym_4902 h hG g' 0
  have hu₁ := hq'.aux_sym_4902 h hG g' 1
  have hw : ∀ i, nnrealFinsuppDef ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  refine ⟨aux_sym_9320 ▸ aux_sym_4249.aux_sym_1256.AuxNs1563.congr h hG (aux_sym_4249.aux_sym_1256.AuxNs1563.box h hG h_step_22970 hu₁)
    (eq_of_submodule_zmod_lem_3 h hG g' g {0, 1} {0, 1} hg'.span ϱ _ _ hw hw), ?_⟩
  rw [aux_sym_9320, O.aux_eq_lem_8526 h hG h_step_22970.aux_sym_208 hu₁.aux_sym_208, hq.aux_eq_lem_10386 h hG hd₀, hq'.aux_eq_lem_10386 h hG hd₁,
    (aux_sym_105 O h hG g').aux_eq_lem_11881 (aux_lem_31246 O h hG g' hq.aux_sym_8338 hd₀) (aux_lem_31246 O h hG g' hq'.aux_sym_8338 hd₁),
    hg'.fld_2594, hg'.fld_2517]
  congr 2
  simp only [V']
  rw [← O.aux_eq_lem_8526 h hG (AuxNs5555.nnreal_finsupp_lem h hG g' 0).aux_sym_208 (AuxNs5555.nnreal_finsupp_lem h hG g' 1).aux_sym_208,
    ← O.aux_eq_lem_8526 h hG (AuxNs5555.nnreal_finsupp_lem h hG g 0).aux_sym_208 (AuxNs5555.nnreal_finsupp_lem h hG g 1).aux_sym_208,
    hg'.line, hg'.fld_680]
  have key := Le.aux_lem_143 (aux_lem_1014 h hG) (aux_lem_1014 h hG)
    (aux_sym_8606.zmod_lt_lem_8 h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [aux_sym_4010, aux_sym_8286]; rw [aux_sym_7494]
  | coe s =>
    simp only [aux_sym_4010, aux_sym_8286]
    simpa only [nsmul_eq_mul] using congrArg O.aux_sym_8744 (key s.val (aux_lem_18254 g))

theorem aux_eq_lem_14045 (g : aux_sym_2902 p j) (s) :
    AuxNs1563 G g (nnrealFinsuppDef ϱ) (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.aux_sym_8744 (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (aux_decl_102 g s) ⊞₂ ϱ • V' O g := by
  have key := aux_eq_lem_14942 h hG hq (O.of_nnreal_lem_43 h hG ϱ) g s
  rwa [aux_sym_7334 O.Z (aux_ne_zero_lem_724 g _), aux_sym_4274] at key

theorem nnreal_card_mem_of_zmod_lem (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ auxDef_14229 G g ∧
    O.aux_sym_8744 (aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      aux_sym_4076 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (aux_eq_lem_14045 h hG hq g v).1
  refine ⟨(aux_sym_4249.aux_sym_1256.AuxNs1563.aux_sym_347 h hG C mem s).aux_sym_208, ?_⟩
  show O.T.aux_sym_8744.aux_sym_4638 (aux_sym_312 p C _ s) = _
  rw [of_zmod_finset_lem_17 h hG O.T C mem s, aux_eq_lem_16612 C s (fun v _ => (aux_eq_lem_14045 h hG hq g v).2)]
  exact (aux_sym_105 O h hG g).nnreal_card_eq_of_zmod_lem_4 (fun v _ => aux_lem_31246 O h hG g hq.aux_sym_8338 (aux_ne_zero_lem_724 g v)) _ s

theorem split (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, AuxNs4587 p j (y v)) (s) :
    aux_sym_312 p C (fun v => zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ aux_sym_312 p C y s := by
  have T := aux_sym_105 O h hG 1
  have h_step_28570 := fun v => aux_lem_31246 O h hG 1 hq.aux_sym_8338 (aux_ne_zero_lem_724 (1 : aux_sym_2902 p j) v)
  have aux_sym_10871 := fun v aux_sym_6589 => aux_lem_24048 O h hG (hy v aux_sym_6589)
  have aux_sym_4537 := fun v (_ : v ∈ C) => (aux_eq_lem_14045 h hG hq 1 v).1
  have my := fun v aux_sym_6589 => aux_lem_4319 h hG 1 (hy v aux_sym_6589)
  have h_step_28306 := fun v aux_sym_6589 => AuxNs1563.box h hG (aux_sym_4537 v aux_sym_6589) (my v aux_sym_6589)
  have e : ∀ v ∈ C, O.aux_sym_8744 (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      (O.Z.F γ (aux_decl_102 1 v) ⊞₂ O.aux_sym_8744 (y v)) ⊞₂ ϱ • V' O 1 := fun v aux_sym_6589 => by
    rw [O.aux_eq_lem_8526 h hG (aux_sym_4537 v aux_sym_6589).aux_sym_208 (my v aux_sym_6589).aux_sym_208, (aux_eq_lem_14045 h hG hq 1 v).2,
      aux_sym_7494 _ (O.aux_sym_8744 (y v)), ← T.aux_lem_58 (aux_sym_10871 v aux_sym_6589) (h_step_28570 v), aux_sym_7494 (O.aux_sym_8744 (y v))]
  have fx := AuxNs1563.aux_sym_347 h hG C aux_sym_4537 s
  have aux_sym_10730 := AuxNs1563.aux_sym_347 h hG C my s
  refine O.aux_eq_lem_3793 h hG (AuxNs1563.aux_sym_347 h hG C h_step_28306 s).aux_sym_208 (AuxNs1563.box h hG fx aux_sym_10730).aux_sym_208 ?_
  rw [O.aux_eq_lem_8526 h hG fx.aux_sym_208 aux_sym_10730.aux_sym_208, (nnreal_card_mem_of_zmod_lem h hG hq 1 C s).2]
  change O.T.aux_sym_8744.aux_sym_4638 _ = _ ⊞₂ O.T.aux_sym_8744.aux_sym_4638 _
  rw [of_zmod_finset_lem_17 h hG O.T C h_step_28306 s, of_zmod_finset_lem_17 h hG O.T C my s, aux_eq_lem_16612 C s e]
  show _ = _ ⊞₂ aux_sym_312 p C (fun v => O.aux_sym_8744 (y v)) s
  rw [T.nnreal_card_eq_of_zmod_lem_4 (z := fun v => O.Z.F γ (aux_decl_102 1 v) ⊞₂ O.aux_sym_8744 (y v))
      (fun v aux_sym_6589 => T.aux_lem_12636 (h_step_28570 v) (aux_sym_10871 v aux_sym_6589)),
    (O.Z.of_zmod_finset_lem_4 (aux_lem_21082 1) hq.aux_sym_8338 C _ (fun v aux_sym_6589 => O.aux_lem_24970 h hG (hy v aux_sym_6589)) s).1]
  exact ((congrArg (· ⊞₂ _) (aux_sym_7494 _ _)).trans
    (T.aux_lem_58 (T.of_zmod_finset_lem_22 aux_sym_10871 s) (aux_lem_1096 h hG hq.aux_sym_8338 1 C s) _)).trans (aux_sym_7494 _ _)

theorem aux_lem_27662 (g : aux_sym_2902 p j) (s) :
    aux_sym_2804 (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * aux_sym_197 η) + aux_sym_2804 (O.Z.F γ (aux_decl_102 g s)) ^ 2 := by
  rw [← O.aux_sym_9635, (aux_eq_lem_14045 h hG hq g s).2]
  exact eq_of_nnreal_lem_83 h hG g (aux_lem_31246 O h hG g hq.aux_sym_8338 (aux_ne_zero_lem_724 g s))
    (aux_eq_zero_lem_327 h hG hq g · s) ϱ

theorem aux_lem_17049 (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_2804 (aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + aux_sym_2804 (aux_sym_4076 O γ g C s) ^ 2 := by
  rw [← O.aux_sym_9635, (nnreal_card_mem_of_zmod_lem h hG hq g C s).2, eq_of_nnreal_lem_83 h hG g (aux_lem_1096 h hG hq.aux_sym_8338 g C s) fun i =>
    eq_zero_of_zmod_finset_lem_3 (O.aux_lem_1990 h hG g i) (fun v _ =>
      ⟨aux_eq_zero_lem_327 h hG hq g i v, (aux_sym_876 _ _).trans (O.aux_eq_zero_lem_2129 h hG hq.aux_sym_8338 g i (aux_ne_zero_lem_724 g v)).2⟩) s]
  push_cast; ring

theorem dist_nnreal_of_zmod_lem (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (aux_sym_312 p C (zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (aux_sym_4076 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (aux_decl_102 g s)) := by
  rw [← O.dist_eq_lem_31 h hG (nnreal_card_mem_of_zmod_lem h hG hq g C s).1
      ((aux_lem_18337 h hG g).1.smul _ _ (aux_eq_lem_14045 h hG hq g s).1.aux_sym_208), (nnreal_card_mem_of_zmod_lem h hG hq g C s).2,
    O.eq_of_nnreal_lem_456, (aux_eq_lem_14045 h hG hq g s).2, aux_sym_7451 (C.card : ℝ≥0), smul_smul,
    ← O.Z.aux_sym_3689 hq.aux_sym_8338 _ (aux_ne_zero_lem_724 g s)]
  exact (aux_sym_105 O h hG g).dist_lem_19 ((aux_sym_105 O h hG g).of_zmod_finset_lem_22 (fun v _ =>
    aux_lem_31246 O h hG g hq.aux_sym_8338 (aux_ne_zero_lem_724 g v)) s)
    (aux_lem_31246 O h hG g (hq.smul h hG (C.card : ℝ≥0)).aux_sym_8338 (aux_ne_zero_lem_724 g s)) _

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
