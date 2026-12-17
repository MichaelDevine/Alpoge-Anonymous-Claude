module

public import Proofs.Measure.MeasureZmodPrimeLe17
public import Proofs.Measure.MeasureZmodPrimeDefs
import Proofs.Measure.MeasureZmodPrime12
import Proofs.Measure.MeasureZmodPrimeEqZero
import Proofs.Measure.MeasureZmodPrimeEq
import Proofs.Measure.MeasurePrimeFilterLe3
import Proofs.Measure.MeasureZmodPrimeEq10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112
namespace AuxNs2746
variable (σ : AuxNs2746 K p)
def AuxNs1570 (G : AuxNs112 σ.S.src.a) : Prop := ∃ (γ : aux_sym_4209 (p := p)) (C : ℝ≥0), σ.AuxNs346 G γ ∧ Le G (C • σ.X)
theorem aux_lem_22190 : σ.AuxNs1570 σ.X :=
  ⟨.const 1, 1, by simpa only [AuxNs112.nnreal_eq_lem] using σ.aux_lem_27231 1, by rw [AuxNs112.nnreal_eq_lem]; exact Le.aux_sym_169 _⟩
theorem AuxNs1570.push {σ : AuxNs2746 K p} {G} (h : σ.AuxNs1570 G) {T} (E : Ext σ.S T) : (σ.push E).AuxNs1570 (G.aux_decl_668 E.i) :=
  let ⟨γ, C, aux_sym_10975, le⟩ := h
  ⟨γ, C, aux_sym_10975.push E, eq_of_nnreal_lem_521 E.i C σ.X ▸ le.aux_decl_668 E.i⟩
theorem AuxNs1570.aux_decl_343 {σ : AuxNs2746 K p} {G} (h : σ.AuxNs1570 G) : σ.aux_decl_343.AuxNs1570 G.aux_decl_343 :=
  let ⟨γ, C, aux_sym_10975, le⟩ := h
  ⟨γ, C, aux_sym_10975.aux_decl_343, eq_of_nnreal_lem_296 C σ.X ▸ le.aux_decl_343⟩
omit [IsAlgClosed K] in
private theorem AuxNs1570.aux_sym_258 {σ : AuxNs2746 K p} {G} (h : σ.AuxNs1570 G) : AuxNs415 σ.X G :=
  let ⟨_, _, aux_sym_10975, _⟩ := h
  aux_sym_10975.compat
private theorem eq_of_nnreal_lem_402 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (Φ : AuxNs473 (l • σ.X.aux_decl_668 E.i) 0), Φ.aux_sym_8606 E.i ∧
      T.d.aux_sym_4638 Φ.aux_sym_3452 = (σ.push E).B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0 ∧
      ∀ G, σ.AuxNs1570 G → Φ.AuxNs5286 (G.aux_decl_668 E.i) 0 := by
  obtain ⟨T, E, Φ, good, aux_sym_5807⟩ := σ.eq_of_nnreal_lem_323 hl
  refine ⟨T, E, ?_⟩
  rw [← eq_of_nnreal_lem_521]
  exact ⟨Φ, good, aux_sym_5807, fun G ⟨_, _, aux_sym_10975, le⟩ => σ.of_nnreal_lem_38 hl aux_sym_10975 le E.i Φ good⟩
theorem ne_zero_of_nnreal_lem_6 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.aux_sym_4638 u = (σ.push E).B.aux_sym_5807 (aux_sym_4209.const l).auxDef_13334 (aux_sym_4209.const l).primeDef_69 0 ∧
      (∀ g, T.src.a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) u = u) ∧ (σ.X.aux_decl_668 E.i).auxDef_9106 0 u ∧
      (∀ G, σ.AuxNs1570 G → (G.aux_decl_668 E.i).auxDef_9106 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, finsuppDef_53 p 2 v = 0 → AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs6352 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, aux_sym_5807, aux_sym_4773⟩ := σ.aux_decl_343.eq_of_nnreal_lem_402 (l := l) (by rwa [AuxNs6157.aux_eq_lem_10602])
  have f_eq : ∀ (G : AuxNs112 σ.S.src.a) i, (G.aux_decl_343.aux_decl_668 E.i).f i = (G.aux_decl_668 E.auxDef_141.i).h i :=
    fun G i => congrArg E.i.aux_sym_4638 (G.aux_eq_lem_2885 i)
  have h_eq : ∀ (G : AuxNs112 σ.S.src.a) i, (G.aux_decl_343.aux_decl_668 E.i).h i = (G.aux_decl_668 E.auxDef_141.i).f i :=
    fun G i => congrArg E.i.aux_sym_4638 (G.aux_eq_lem_13608 i)
  refine ⟨T.aux_sym_81 (aux_sym_358 p), E.auxDef_141, Φ.aux_sym_3452, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine aux_sym_5807.trans ((aux_sym_7494 _ _).trans ?_)
    simp only [AuxNs6157.aux_sym_5807, AuxNs6157.aux_eq_lem_7663, AuxNs6157.aux_eq_lem_13704]
    exact congrArg₂ _ (congrArg E.i'.aux_sym_4638 (aux_eq_lem_13608 _ 0)) (congrArg E.i'.aux_sym_4638 (aux_eq_lem_2885 _ 0))
  · exact (congrArg (T.src.a.aux_sym_4638 · Φ.aux_sym_3452) (aux_eq_lem_12387 auxDef_5722 g)).trans (Φ.aux_eq_lem_13446 _)
  · have o := AuxNs5822.aux_lem_22008 (σ.X.aux_decl_343.aux_decl_668 E.i) 0
    have h := o.aux_lem_29127 (AuxNs473.AuxNs5286.aux_ne_zero_lem_36 Φ (aux_sym_4773 _ σ.aux_lem_22190.aux_decl_343)).1
      (o.aux_sym_5039 (o.aux_sym_5039 o.aux_lem_6816 l) (((p : ℝ≥0) + 1) / 2))
    rw [auxDef_9106, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : AuxNs415 (l • σ.X.aux_decl_343.aux_decl_668 E.i) (G.aux_decl_343.aux_decl_668 E.i) := by
      simpa only [AuxNs112.nnreal_eq_lem] using ((aux_iff_lem_1316 E.i).2 hG.aux_decl_343.aux_sym_258).smul l 1
    rw [auxDef_9106, ← f_eq, ← h_eq]
    exact (Φ.aux_lem_28757 hc (aux_sym_4773 _ hG.aux_decl_343 2 le_rfl) 0).2.symm
  · have h := AuxNs1594.aux_le_lem_2453 Φ good (z := aux_sym_6440.aux_sym_294 A) ?_ fun v aux_sym_6589 h₂ => ?_
    · rwa [AuxNs651.aux_sym_4638, aux_eq_lem_13055] at h
    · rw [AuxNs112.h, eq_of_nnreal_lem_58, eq_of_nnreal_lem_359, aux_eq_lem_13074, AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, aux_eq_lem_5471, ← AuxNs112.h, aux_eq_lem_13608,
        (AuxNs1594.aux_eq_zero_lem_113 σ.X hA (aux_ne_zero_lem_5 0) (by simp)).1, mul_zero]
    · rw [eq_of_nnreal_lem_293, eq_of_nnreal_lem_359, aux_eq_lem_16360, AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, aux_eq_lem_5471, aux_eq_lem_14142, (AuxNs1594.aux_eq_zero_lem_113 σ.X hA aux_sym_6589 h₂).2,
        mul_zero]
theorem aux_lem_7597 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (Q : AuxNs6656 T.src.a),
      (∀ v ≠ 0, T.d.aux_sym_4638 (Q.F v) = ((σ.push E).B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).F v) ∧
      (p ^ 2 + 1) * aux_sym_2804 (Q.F (e p 0)) ^ 2 ≤ aux_sym_10836 (fun s => Q.F (zmodDef_275 s)) ^ 2 ∧
      (∀ G, σ.AuxNs1570 G → Q.AuxNs5286 (G.aux_decl_668 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, finsuppDef_53 p 1 v = 0 → AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs6352 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := aux_lem_3381 auxDef_5722 σ.S
  obtain ⟨T₁, E₁, u, aux_sym_9084, fixed, kX, h_step_7263, pos⟩ := (σ.push sh.E).ne_zero_of_nnreal_lem_6 (l := l) (by rwa [AuxNs6157.aux_eq_lem_11968])
  obtain ⟨T₂, E₂, Φ, good, aux_sym_3452, aux_sym_4773⟩ := ((σ.push sh.E).push E₁).eq_of_nnreal_lem_402 (l := l)
    (by rwa [AuxNs6157.aux_eq_lem_11968, AuxNs6157.aux_eq_lem_11968])
  have link : AuxNs1594.aux_sym_5838 (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.aux_sym_4638 u) := by
    refine ⟨by rwa [AuxNs6157.aux_eq_lem_11968, AuxNs6157.aux_eq_lem_11968, AuxNs6157.aux_eq_lem_11968], aux_sym_3452, ?_, fun g => ?_,
      (aux_lem_13510 _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ aux_sym_9084).trans ((aux_sym_1736 _ _ _ _).trans ?_))
      simp only [AuxNs6157.aux_sym_5807, AuxNs6157.aux_eq_lem_7663]
      rfl
    · exact (E₂.i.aux_eq_lem_14431 _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.aux_lem_7597
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).aux_sym_81 _)).trans E₃, Q, fun v aux_sym_6589 => ?_, star, fun G aux_sym_2623 => ?_,
    fun A hA => ?_⟩
  · rw [line v aux_sym_6589]
    simp only [AuxNs6157.aux_eq_lem_7663]
    exact congrArg (fun x => E₃.i'.aux_sym_4638 (E₂.i'.aux_sym_4638 (E₁.i'.aux_sym_4638 x))) ((sh.aux_lem_4862 _).F aux_sym_6589).symm
  · have h_step_11973 := (aux_sym_2623.push sh.E).push E₁
    have h := hG _ (h_step_11973.push E₂).aux_sym_258 (aux_sym_4773 _ h_step_11973) ((aux_lem_13510 _ _).2 (h_step_7263 _ (aux_sym_2623.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.aux_sym_4638 (E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 x))
    have move (z) : aux_sym_6440.AuxNs5301 (j ((G.aux_decl_668 sh.E'.i).f 0)) (j ((G.aux_decl_668 sh.E'.i).h 0)) z =
        aux_sym_6440.AuxNs5301 (j (((G.aux_decl_668 sh.E.i).aux_sym_81 auxDef_5722).f 0)) (j (((G.aux_decl_668 sh.E.i).aux_sym_81 auxDef_5722).h 0)) z := by
      rw [(sh.aux_decl_23 G).1, (sh.aux_decl_23 G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.aux_sym_7104 σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v aux_sym_6589 h₂ => AuxNs1594.aux_eq_zero_lem_113 (σ.X.aux_decl_668 sh.E.i) hA₀ (v := v) aux_sym_6589 h₂
    have hF : ∀ v ≠ 0, finsuppDef_53 p 2 v = 0 → aux_sym_6129 (E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 (aux_sym_6440.aux_sym_294 A₀)))
        ((l • ((σ.X.aux_decl_668 sh.E.i).aux_decl_668 E₁.i).aux_decl_668 E₂.i).F v) = 0 := fun v aux_sym_6589 h₂ => by
      rw [eq_of_nnreal_lem_293, eq_of_nnreal_lem_359, aux_eq_lem_16360, aux_eq_lem_16360]
      simp only [AuxNs651.aux_sym_4638, aux_eq_lem_5471]
      rw [(zero v aux_sym_6589 h₂).1, mul_zero]
    have hH : aux_sym_6129 (E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 (aux_sym_6440.aux_sym_294 A₀))) ((l • ((σ.X.aux_decl_668 sh.E.i).aux_decl_668 E₁.i).aux_decl_668 E₂.i).h 0) = 0 := by
      rw [AuxNs112.h, eq_of_nnreal_lem_58, eq_of_nnreal_lem_359, aux_eq_lem_13074, aux_eq_lem_13074]
      simp only [AuxNs651.aux_sym_4638, aux_eq_lem_5471]
      rw [← aux_eq_lem_14017, (zero _ (aux_ne_zero_lem_5 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (aux_ne_zero_lem_5 0) (by simp)) hH (AuxNs1594.aux_le_lem_4654 Φ good hH hF zero_ne_one) (AuxNs1594.aux_le_lem_2453 Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((aux_eq_lem_5471 _ _ _ _).trans (congrArg (aux_sym_6129 · u) (aux_eq_lem_13055 _ _ A₀))).symm)
    simp only [AuxNs651.aux_sym_4638, aux_eq_lem_13055] at h
    exact h
theorem exists_of_nnreal_lem {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (P : AuxNs112 T.src.a), (σ.push E).AuxNs346 P (aux_sym_4209.const l).aux_sym_145 ∧
      AuxNs6722 (l • σ.X.aux_decl_668 E.i) P ∧ ∀ G, σ.AuxNs1570 G → AuxNs415 (G.aux_decl_668 E.i) P := by
  set c : aux_sym_4209 (p := p) := (aux_sym_4209.const l).aux_sym_145
  obtain ⟨T₁, E₁, R, h_step_28027, -, h_step_8483, -⟩ := σ.aux_decl_343.aux_lem_7597 (l := l) (by rwa [AuxNs6157.aux_eq_lem_10602])
  obtain ⟨T, E₂, Q, h_step_3800, star, h_step_28571, pos⟩ := (σ.push E₁.auxDef_141).aux_lem_7597 (l := l) (by rwa [AuxNs6157.aux_eq_lem_11968])
  obtain ⟨Q', hQ'⟩ := AuxNs1594.aux_eq_lem_5701 R E₂.i.auxDef_141
  set τ := σ.push (E₁.auxDef_141.trans E₂)
  have aux_sym_8338 : τ.B.aux_sym_8338 c = ((σ.B.aux_sym_8338 c).aux_decl_668 E₁.auxDef_141.i').aux_decl_668 E₂.i' := (AuxNs1594.aux_lem_27043 σ _).aux_sym_8338 c
  have h_step_3721 : T.d.aux_sym_4638 (Q.F (e p 0)) = (τ.B.aux_sym_8338 c).f 0 := by
    rw [h_step_3800 _ (aux_ne_zero_lem_5 0), aux_sym_8338]
    simp only [AuxNs6157.aux_eq_lem_7663]
    rfl
  have h_step_18369 : ∀ i, T.d.aux_sym_4638 (Q'.F (e p i)) = (τ.B.aux_sym_8338 c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (h_step_28027 _ (aux_ne_zero_lem_5 i))).trans ?_))
    simp only [aux_sym_8338, AuxNs6157.aux_eq_lem_7663, AuxNs6157.aux_eq_lem_13704]
    exact congrArg (fun x => E₂.i'.aux_sym_4638 (E₁.i'.aux_sym_4638 x)) (aux_eq_lem_2885 _ i)
  have h_step_20070 : ∀ G, σ.AuxNs1570 G → ∀ i ≤ 1, (G.aux_decl_668 E₁.auxDef_141.i).auxDef_9106 0 (R.F (e p i)) := fun G hG i hi => by
    have h := h_step_8483 _ hG.aux_decl_343
    rw [AuxNs6656.AuxNs5286, auxDef_9106, auxDef_9106, f, AuxNs112.h, aux_eq_lem_16360, aux_eq_lem_13074, ← f, ← AuxNs112.h, aux_eq_lem_2885, aux_eq_lem_13608] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (Q.F (e p 0)) (Q'.F (e p 0)) :=
    aux_lem_12181 T.d.toAuxStruct334 (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ aux_sym_6440.aux_sym_9799 h_step_3721 (h_step_18369 0)).mpr (τ.B.aux_sym_8338 c).aux_sym_2786)
  have aux_sym_8686 : aux_sym_6129 (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((aux_le_lem_5466 T.d.toAuxStruct334 _ _).trans_eq ?_) ?_
    · exact (congrArg₂ aux_sym_6129 h_step_3721 (h_step_18369 1)).trans (τ.B.aux_sym_8338 c).fld_2261
    · rw [aux_sym_876, hQ']
      exact AuxNs1594.aux_le_lem_880 Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ aux_sym_6589 hψ h =>
        AuxNs1594.aux_lem_21892 _ (AuxNs1594.aux_eq_lem_9163 R) (h_step_20070 _ σ.aux_lem_22190 1 le_rfl) aux_sym_6589 hψ h t
  obtain ⟨P, hF, hH⟩ := aux_eq_lem_8771 Q Q' aux_sym_2786 aux_sym_8686
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [AuxNs112.h, hH _ (aux_lem_23404 i), aux_eq_lem_10245]
  have compat : ∀ G, σ.AuxNs1570 G → AuxNs415 (G.aux_decl_668 (E₁.auxDef_141.trans E₂).i) P := fun G hG => by
    refine (aux_lem_33328 (fun i => hF _) hh (h_step_28571 _ (hG.push E₁.auxDef_141)) ?_).symm
    rw [AuxNs6656.AuxNs5286, auxDef_9106, auxDef_9106, aux_eq_lem_2885, aux_eq_lem_13608, hQ', hQ']
    exact ⟨((aux_lem_13510 _ _).2 (h_step_20070 G hG 0 zero_le_one)).symm, ((aux_lem_13510 _ _).2 (h_step_20070 G hG 1 le_rfl)).symm⟩
  have aux_sym_10975 : τ.AuxNs346 P c := ⟨compat _ σ.aux_lem_22190, by rw [← h_step_3721, f, hF], by rw [← h_step_18369, hh]⟩
  refine ⟨T, E₁.auxDef_141.trans E₂, P, aux_sym_10975, AuxNs1594.aux_lem_23739 (τ.aux_lem_27231 l) aux_sym_10975 ?_ ?_ (τ.B.aux_lem_21982 T.tgt.one _), compat⟩
  · simpa only [AuxNs112.nnreal_eq_lem] using aux_sym_10975.compat.smul l 1
  · refine aux_lem_15477 T.src.one ?_
    simpa only [aux_sym_153, auxDef_10489, f, hF, aux_sym_10836] using star
omit [IsAlgClosed K] in
private theorem AuxNs1570.over {σ τ : AuxNs2746 K p} {E : Ext σ.S τ.S} (o : AuxNs1594.Over σ τ E) {G} (h : σ.AuxNs1570 G) :
    τ.AuxNs1570 (G.aux_decl_668 E.i) :=
  let ⟨γ, C, aux_sym_10975, le⟩ := h
  ⟨γ, C, o.aux_sym_10975 aux_sym_10975, o.X ▸ eq_of_nnreal_lem_521 E.i C σ.X ▸ le.aux_decl_668 E.i⟩
private theorem eq_of_nnreal_lem_162 (l : ℕ → ℝ≥0) (hl : ∀ n, measureNnrealDef p σ.B.m (l n)) :
    ∃ (s : ℕ → AuxNs2746 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, AuxNs112 (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, AuxNs1594.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).AuxNs346 (P n) (aux_sym_4209.const (l n)).aux_sym_145 ∧
        AuxNs6722 (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).AuxNs1570 G → AuxNs415 (G.aux_decl_668 (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : AuxNs2746 K p // τ.B.m = σ.B.m}) => τ.1.exists_of_nnreal_lem (τ.2 ▸ hl n)
  let s : ℕ → {τ : AuxNs2746 K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.aux_eq_lem_11968 τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨AuxNs1594.aux_lem_27043 _ _, hP n (s n)⟩⟩
private theorem exists_of_nnreal_lem_4 (l : ℕ → ℝ≥0) (hl : ∀ n, measureNnrealDef p σ.B.m (l n)) :
    ∃ (Ω : AuxNs2746 K p) (E : Ext σ.S Ω.S) (P : ℕ → AuxNs112 Ω.S.src.a), AuxNs1594.Over σ Ω E ∧
      (∀ n, Ω.AuxNs346 (P n) (aux_sym_4209.const (l n)).aux_sym_145 ∧ AuxNs6722 (l n • Ω.X) (P n)) ∧ ∀ m n, AuxNs415 (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.eq_of_nnreal_lem_162 l hl
  obtain ⟨Ω, L, lim, comm⟩ := AuxNs1594.aux_eq_lem_11031 s E fun n => (h n).1
  have aux_sym_2623 : ∀ m n, m + 1 ≤ n → ∃ G, (s n).AuxNs1570 G ∧ G.aux_decl_668 (L n).i = (P m).aux_decl_668 (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        AuxNs112.eq_of_nnreal_lem_3 p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have aux_sym_8281 : ∀ m n, m < n → AuxNs415 ((P m).aux_decl_668 (L (m + 1)).i) ((P n).aux_decl_668 (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := aux_sym_2623 m n hn
    rw [← e, ← comm]
    exact (aux_iff_lem_1316 _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).aux_decl_668 (L (n + 1)).i, lim 0, fun n => ⟨(lim _).aux_sym_10975 (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← eq_of_nnreal_lem_521]
    exact (h n).2.2.1.aux_sym_7052 (s (n + 1)).S.src.one (aux_lem_1547 _ _) (aux_lem_1547 _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [aux_sym_8281 m n hn, aux_sym_9629 _, (aux_sym_8281 n m hn).symm]
theorem aux_exists_lem_372 : ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T), Nonempty (AuxNs1858 (σ.X.aux_decl_668 E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := AuxNs1594.nnreal_exists_of_measure_lem (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.exists_of_nnreal_lem_4 l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (AuxNs1594.aux_lem_23739 (h _).1 (h _).1 (compat _ _) (h _).2.aux_sym_4357 ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.of_nnreal_lem_172 Ω.S.tgt.one h₀ h₁ h₂
end AuxNs2746

end aux_sym_4249.aux_sym_1256
