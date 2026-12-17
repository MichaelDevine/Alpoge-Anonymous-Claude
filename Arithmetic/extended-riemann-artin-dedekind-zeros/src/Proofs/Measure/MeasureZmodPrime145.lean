module

public import Proofs.Measure.MeasureZmodPrime127
public import Proofs.Measure.MeasureZmodPrimeDefs13
import Proofs.Measure.MeasureLinIndepZmod
import Proofs.Measure.MeasureLinearMapZmodEqZero2
import Proofs.Measure.MeasureZmodPrimeEq23
import Proofs.Measure.MeasurePrimeFilterLe9
import Proofs.Measure.MeasureZmodPrimeEq38

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112
namespace AuxNs2746
variable (σ : AuxNs2746 K p)
def AuxNs1570 (G : AuxNs112 σ.S.src.a) : Prop :=
  ∃ (γ : aux_sym_4209 (p := p)) (C : ℝ≥0), σ.AuxNs346 G γ ∧ Le G (C • σ.X)
theorem aux_lem_22190 : σ.AuxNs1570 σ.X := by
  have h := σ.aux_lem_27231 1
  rw [AuxNs112.nnreal_eq_lem] at h
  exact ⟨_, 1, h, by rw [AuxNs112.nnreal_eq_lem]; exact Le.aux_sym_169 _⟩
theorem AuxNs1570.push {σ : AuxNs2746 K p} {G} (h : σ.AuxNs1570 G) {T} (E : Ext σ.S T) :
    (σ.push E).AuxNs1570 (G.aux_decl_668 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.push E, eq_of_nnreal_lem_521 E.i C σ.X ▸ hC.aux_decl_668 E.i⟩
theorem AuxNs1570.aux_decl_343 {σ : AuxNs2746 K p} {G} (h : σ.AuxNs1570 G) : σ.aux_decl_343.AuxNs1570 G.aux_decl_343 := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.aux_decl_343, eq_of_nnreal_lem_296 C σ.X ▸ hC.aux_decl_343⟩
omit [IsAlgClosed K] in
private theorem AuxNs1570.aux_sym_258 {σ : AuxNs2746 K p} {G} (h : σ.AuxNs1570 G) : AuxNs415 σ.X G := by
  let ⟨_, _, hG, _⟩ := h
  exact hG.compat
private theorem eq_of_nnreal_lem_402 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (Φ : AuxNs473 (l • σ.X.aux_decl_668 E.i) 0), Φ.aux_sym_8606 E.i ∧
      T.d.aux_sym_4638 Φ.aux_sym_3452 = (σ.push E).B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0 ∧
      ∀ G, σ.AuxNs1570 G → Φ.AuxNs5286 (G.aux_decl_668 E.i) 0 := by
  obtain ⟨T, E, Φ, good, aux_sym_5807⟩ := σ.eq_of_nnreal_lem_323 hl
  have aux_sym_4773 : ∀ G, σ.AuxNs1570 G → Φ.AuxNs5286 (G.aux_decl_668 E.i) 0 := fun G ⟨_, _, hG, hC⟩ =>
    σ.of_nnreal_lem_38 hl hG hC E.i Φ good
  refine ⟨T, E, ?_⟩
  revert Φ
  rw [eq_of_nnreal_lem_521]
  exact fun Φ good aux_sym_5807 aux_sym_4773 => ⟨Φ, good, aux_sym_5807, aux_sym_4773⟩
private theorem aux_eq_lem_1536 {O O' : AuxNs12 K (AuxNs6406 p)} (i : AuxNs651 O.a O'.a) (x y : O.M.F) :
    aux_sym_6129 (i.aux_sym_4638 x) (i.aux_sym_4638 y) = aux_sym_6129 x y :=
  aux_eq_lem_5471 _ _ x y
private theorem aux_lem_16023 {O O' : AuxNs12 K (AuxNs6406 p)} (G : AuxNs112 O.a)
    (i : AuxNs651 (O.a.comp (aux_sym_358 p)) O'.a) (j : ℕ) {z : O'.M.F} (h : (G.aux_decl_343.aux_decl_668 i).auxDef_9106 j z) :
    (G.aux_decl_668 i.auxDef_141).auxDef_9106 j z :=
  ((congrArg₂ (aux_sym_6440.AuxNs5301 · · z) (congrArg i.aux_sym_4638 (aux_eq_lem_2885 G j))
    (congrArg i.aux_sym_4638 (aux_eq_lem_13608 G j))).mp h).symm
theorem ne_zero_of_nnreal_lem_6 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.aux_sym_4638 u = (σ.push E).B.aux_sym_5807 (aux_sym_4209.const l).auxDef_13334 (aux_sym_4209.const l).primeDef_69 0 ∧
      (∀ g, T.src.a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) u = u) ∧ (σ.X.aux_decl_668 E.i).auxDef_9106 0 u ∧
      (∀ G, σ.AuxNs1570 G → (G.aux_decl_668 E.i).auxDef_9106 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, finsuppDef_53 p 2 v = 0 → AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs6352 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (E.i.hom.app Unit A)) u := by
  have hl' : measureNnrealDef p σ.aux_decl_343.B.m l := by simpa using hl
  obtain ⟨T, E, Φ, good, aux_sym_5807⟩ := σ.aux_decl_343.eq_of_nnreal_lem_323 hl'
  have key : ∀ G, σ.AuxNs1570 G → (G.aux_decl_343.aux_decl_668 E.i).auxDef_9106 0 Φ.aux_sym_3452 ∧ (G.aux_decl_343.aux_decl_668 E.i).auxDef_9106 1 Φ.aux_sym_3452 :=
    fun G hG => by
      obtain ⟨γ, C, hG, hC⟩ := hG.aux_decl_343
      have hc : AuxNs415 ((l • σ.aux_decl_343.X).aux_decl_668 E.i) (G.aux_decl_343.aux_decl_668 E.i) :=
        (aux_iff_lem_1316 E.i).2 (by simpa only [AuxNs112.nnreal_eq_lem] using hG.compat.smul l 1)
      have hk := σ.aux_decl_343.of_nnreal_lem_38 hl' hG hC E.i Φ good
      exact ⟨(AuxNs5822.aux_lem_22008 _ 0).aux_lem_29127 (AuxNs473.AuxNs5286.aux_ne_zero_lem_36 Φ hk).1
        ((AuxNs5822.aux_lem_22008 _ 0).aux_sym_5039 hc.2.1 _), (Φ.aux_lem_28757 hc (hk 2 le_rfl) 0).2⟩
  refine ⟨T.aux_sym_81 (aux_sym_358 p), E.auxDef_141, Φ.aux_sym_3452, ?_, fun g => ?_,
    aux_lem_16023 σ.X E.i 0 (key _ σ.aux_lem_22190).1,
    fun G hG => aux_lem_16023 G E.i 1 (key G hG).2, fun A hA => ?_⟩
  · refine aux_sym_5807.trans ?_
    simp only [AuxNs6157.aux_sym_5807, AuxNs6157.aux_eq_lem_7663, AuxNs6157.aux_eq_lem_13704]
    rw [aux_sym_7494]
    exact congrArg₂ (· ⊞₂ ·) (congrArg E.i'.aux_sym_4638 (aux_eq_lem_13608 _ 0)) (congrArg E.i'.aux_sym_4638 (aux_eq_lem_2885 _ 0))
  · change T.src.a.aux_sym_4638 (aux_sym_358 p (aux_sym_1669 p auxDef_5722 g)) Φ.aux_sym_3452 = Φ.aux_sym_3452
    rw [aux_eq_lem_12387]
    exact Φ.aux_eq_lem_13446 _
  · have h := AuxNs1594.aux_le_lem_2453 Φ good (z := aux_sym_6440.aux_sym_294 A) (by
      show aux_sym_6129 _ (E.i.aux_sym_4638 (l • σ.X.aux_decl_343.h 0)) = 0
      rw [aux_eq_lem_1536, eq_of_nnreal_lem_359, aux_eq_lem_13608]
      exact mul_eq_zero_of_right _ (AuxNs1594.aux_eq_zero_lem_113 σ.X hA (aux_ne_zero_lem_5 0) (by simp)).1)
      fun v aux_sym_6589 h₂ => by
        show aux_sym_6129 _ (E.i.aux_sym_4638 (l • σ.X.aux_decl_343.F v)) = 0
        rw [aux_eq_lem_1536, eq_of_nnreal_lem_359]
        exact mul_eq_zero_of_right _ (AuxNs1594.aux_eq_zero_lem_113 σ.X hA aux_sym_6589 h₂).2
    rwa [AuxNs651.aux_sym_4638, aux_eq_lem_13055] at h
private theorem aux_lem_7289 {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {Q : AuxNs6656 a} {G G' : AuxNs112 a}
    (h : Q.AuxNs5286 G) (e : G'.Eqv G) : Q.AuxNs5286 G' := by
  obtain ⟨e₁, e₂⟩ := e
  show aux_sym_6440.AuxNs5301 (G'.f 0) (G'.h 0) _ ∧ aux_sym_6440.AuxNs5301 (G'.f 0) (G'.h 0) _
  rw [e₁, e₂]
  exact h
theorem aux_lem_7597 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (Q : AuxNs6656 T.src.a),
      (∀ v ≠ 0, T.d.aux_sym_4638 (Q.F v) = ((σ.push E).B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).F v) ∧
      (p ^ 2 + 1) * aux_sym_2804 (Q.F (e p 0)) ^ 2 ≤ aux_sym_10836 (fun s => Q.F (zmodDef_275 s)) ^ 2 ∧
      (∀ G, σ.AuxNs1570 G → Q.AuxNs5286 (G.aux_decl_668 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, finsuppDef_53 p 1 v = 0 → AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs6352 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨AuxStruct242⟩⟩ := aux_lem_3381 auxDef_5722 σ.S
  obtain ⟨T₁, E₁, u, hbq, hfix, hku, h_step_1651, hpu⟩ := (σ.push AuxStruct242.E).ne_zero_of_nnreal_lem_6 (by simpa using hl)
  obtain ⟨T₂, E₂, Φ, good, hbl, h_step_43830⟩ := ((σ.push AuxStruct242.E).push E₁).eq_of_nnreal_lem_402 (by simpa using hl)
  have link : AuxNs1594.aux_sym_5838 (((σ.push AuxStruct242.E).push E₁).push E₂) l Φ (E₂.i.aux_sym_4638 u) :=
    { fld_805 := by simpa using hl
      aux_sym_3452 := hbl
      aux_sym_9084 := by
        refine (E₂.comm u).trans ?_
        rw [hbq]
        simp only [AuxNs6157.aux_sym_5807, AuxNs6157.aux_eq_lem_7663]
        exact aux_sym_1736 _ _ _ _
      fixed := fun g => by rw [← AuxNs651.aux_eq_lem_14431, hfix]
      aux_sym_4773 := (aux_lem_13510 _ _).2 hku }
  obtain ⟨T, E, Q, hF, h_step_2664, hK, hpos⟩ := link.aux_lem_7597
  refine ⟨T, AuxStruct242.E'.trans ((E₁.aux_sym_81 (aux_sym_1669 p auxDef_5722)).trans ((E₂.aux_sym_81 (aux_sym_1669 p auxDef_5722)).trans E)), Q,
    fun v aux_sym_6589 => ?_, h_step_2664, fun G hG => ?_, fun A hA => ?_⟩
  · rw [hF v aux_sym_6589]
    simp only [AuxNs6157.aux_eq_lem_7663]
    exact congrArg (fun x => E.i'.aux_sym_4638 (E₂.i'.aux_sym_4638 (E₁.i'.aux_sym_4638 x))) ((AuxStruct242.aux_lem_4862 _).F aux_sym_6589).symm
  · have hG₁ := (hG.push AuxStruct242.E).push E₁
    exact aux_lem_7289 (hK _ ((aux_iff_lem_1316 E₂.i).2 hG₁.aux_sym_258) (h_step_43830 _ hG₁)
      ((aux_lem_13510 _ _).2 (h_step_1651 _ (hG.push AuxStruct242.E))))
      ⟨congrArg (fun x => E.i.aux_sym_4638 (E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 x))) (AuxStruct242.aux_decl_23 G).1,
        congrArg (fun x => E.i.aux_sym_4638 (E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 x))) (AuxStruct242.aux_decl_23 G).2⟩
  · have hA₀ := AuxStruct242.aux_sym_7104 σ.X 1 A hA
    have z₀ := (σ.X.aux_decl_668 AuxStruct242.E.i).aux_eq_zero_lem_1982 (.inr (aux_lem_23404 2)) hA₀ (v := e p 0)
      (ψ := finsuppDef_53 p 0) (by simp) (aux_lem_23404 0) (by simp)
    have h₀ : aux_sym_6129 (E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 (aux_sym_6440.aux_sym_294 (AuxStruct242.E'.i.hom.app Unit A))))
        (l • E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 ((σ.X.aux_decl_668 AuxStruct242.E.i).H (finsuppDef_53 p 0)))) = 0 := by
      rw [eq_of_nnreal_lem_359, aux_eq_lem_1536, aux_eq_lem_1536, z₀.2, mul_zero]
    have hz : ∀ v ≠ 0, finsuppDef_53 p 2 v = 0 → aux_sym_6129 (E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 (aux_sym_6440.aux_sym_294 (AuxStruct242.E'.i.hom.app Unit A))))
        (l • E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 ((σ.X.aux_decl_668 AuxStruct242.E.i).F v))) = 0 := fun v aux_sym_6589 h₂ => by
      rw [eq_of_nnreal_lem_359, aux_eq_lem_1536, aux_eq_lem_1536, (AuxNs1594.aux_eq_zero_lem_113 _ hA₀ aux_sym_6589 h₂).1, mul_zero]
    have h := hpos _ (hz _ (aux_ne_zero_lem_5 0) (by simp)) h₀ (AuxNs1594.aux_le_lem_4654 Φ good h₀ hz zero_ne_one)
      (AuxNs1594.aux_le_lem_2453 Φ good h₀ hz)
      (by rw [aux_eq_lem_1536]; simpa only [AuxNs651.aux_sym_4638, aux_eq_lem_13055] using hpu _ hA₀)
    simp only [AuxNs651.aux_sym_4638, aux_eq_lem_13055] at h
    exact h
theorem exists_of_nnreal_lem {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (P : AuxNs112 T.src.a),
      (σ.push E).AuxNs346 P (aux_sym_4209.const l).aux_sym_145 ∧
      AuxNs6722 (l • σ.X.aux_decl_668 E.i) P ∧ ∀ G, σ.AuxNs1570 G → AuxNs415 (G.aux_decl_668 E.i) P := by
  obtain ⟨T₁, E₁, Q', hF', -, hK', -⟩ := σ.aux_decl_343.aux_lem_7597 (by simpa using hl)
  obtain ⟨T₂, E₂, Q, hF, h_step_2664, hK, hpos⟩ := (σ.push E₁.auxDef_141).aux_lem_7597 (by simpa using hl)
  obtain ⟨Q'', h_step_16455⟩ := AuxNs1594.aux_eq_lem_5701 Q' E₂.i.auxDef_141
  have down : ∀ v ≠ 0, T₂.d.aux_sym_4638 (Q''.F v) =
      E₂.i'.aux_sym_4638 (E₁.i'.aux_sym_4638 ((σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).aux_decl_343.F v)) := fun v aux_sym_6589 => by
    rw [h_step_16455]
    refine (E₂.comm _).trans (congrArg E₂.i'.aux_sym_4638 ((hF' v aux_sym_6589).trans ?_))
    simp only [AuxNs6157.aux_eq_lem_7663, AuxNs6157.aux_eq_lem_13704]
    rfl
  have up : T₂.d.aux_sym_4638 (Q.F (e p 0)) =
      E₂.i'.aux_sym_4638 (E₁.i'.aux_sym_4638 ((σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).F (e p 0))) := by
    rw [hF _ (aux_ne_zero_lem_5 0)]
    simp only [AuxNs6157.aux_eq_lem_7663]
    rfl
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (Q.F (e p 0)) (Q''.F (e p 0)) := by
    refine aux_lem_12181 T₂.d.toAuxStruct334 ?_
    show aux_sym_6440.aux_sym_9799 (T₂.d.aux_sym_4638 _) (T₂.d.aux_sym_4638 _)
    rw [up, down _ (aux_ne_zero_lem_5 0)]
    have o := AuxNs5822.aux_lem_22008 (σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145) 0
    rw [← aux_eq_lem_2885] at o
    exact (aux_lem_8935 _ _).2 ((aux_lem_8935 E₁.i'.hom (E₁.i'.aux_sym_6360 Unit)).2 o)
  have aux_sym_8686 : aux_sym_6129 (Q.F (e p 0)) (Q''.F (e p 1)) = 0 := by
    refine le_antisymm ((aux_le_lem_5466 T₂.d.toAuxStruct334 _ _).trans (le_of_eq ?_)) ?_
    · show aux_sym_6129 (T₂.d.aux_sym_4638 _) (T₂.d.aux_sym_4638 _) = 0
      rw [up, down _ (aux_ne_zero_lem_5 1),
        show (σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).aux_decl_343.F (e p 1) = _ from aux_eq_lem_2885 _ 1, aux_eq_lem_1536, aux_eq_lem_1536]
      exact (σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).fld_2261
    · rw [aux_sym_876]
      refine AuxNs1594.aux_le_lem_880 Q.mean fun t => ?_
      have hk := aux_lem_16023 σ.X E₁.i 0 (hK' _ σ.aux_decl_343.aux_lem_22190).2
      rw [h_step_16455, AuxNs651.aux_sym_4638, aux_sym_3844.aux_eq_lem_13902]
      exact hpos _ fun v ψ aux_sym_6589 hψ h' =>
        AuxNs1594.aux_lem_21892 _ (fun g hg => AuxNs1594.aux_eq_lem_9163 Q' g hg) hk aux_sym_6589 hψ h' t
  obtain ⟨P, h_step_50015, h_step_31056⟩ := aux_eq_lem_8771 Q Q'' aux_sym_2786 aux_sym_8686
  have h_step_35345 : ∀ i, P.h i = Q''.F (e p i) := fun i => by
    rw [AuxNs112.h, h_step_31056 _ (aux_lem_23404 i), aux_eq_lem_10245]
  have compat : ∀ G, σ.AuxNs1570 G → AuxNs415 (G.aux_decl_668 (E₁.auxDef_141.trans E₂).i) P := fun G hG =>
    ((AuxNs112.aux_lem_33328 (Q' := Q'') (fun i => h_step_50015 _) h_step_35345 (hK _ (hG.push E₁.auxDef_141))
      (aux_lem_7289 (show Q''.AuxNs5286 ((G.aux_decl_343.aux_decl_668 E₁.i).aux_decl_668 E₂.i.auxDef_141) by
          obtain ⟨k₀, k₁⟩ := hK' _ hG.aux_decl_343
          show _ ∧ _
          rw [h_step_16455, h_step_16455]
          exact ⟨(aux_lem_13510 _ _).2 k₀, (aux_lem_13510 _ _).2 k₁⟩)
        ⟨rfl, (aux_eq_lem_13608 ((G.aux_decl_668 E₁.auxDef_141.i).aux_decl_668 E₂.i) 0).trans
          (congrArg (fun x => E₂.i.aux_sym_4638 (E₁.i.aux_sym_4638 x)) (aux_eq_lem_13608 G 0)).symm⟩)).symm.congr
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  have X₀ := compat σ.X σ.aux_lem_22190
  have aux_sym_1814 : T₂.d.aux_sym_9908 P ((σ.push (E₁.auxDef_141.trans E₂)).B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145) := by
    show _ ∧ _
    rw [AuxNs6157.aux_eq_lem_7663]
    refine ⟨?_, ?_⟩
    · exact ((congrArg T₂.d.aux_sym_4638 (h_step_50015 _)).trans up).symm
    · show _ = T₂.d.aux_sym_4638 (P.H (finsuppDef_53 p 0))
      rw [h_step_31056 _ (aux_lem_23404 0), aux_eq_lem_10245, down _ (aux_ne_zero_lem_5 0)]
      exact congrArg (fun x => E₂.i'.aux_sym_4638 (E₁.i'.aux_sym_4638 x)) (aux_eq_lem_2885 _ 0).symm
  exact ⟨T₂, _, P, ⟨X₀, aux_sym_1814⟩, AuxNs1594.aux_lem_23739 ((σ.push _).aux_lem_27231 l) ⟨X₀, aux_sym_1814⟩
    (by simpa only [AuxNs112.nnreal_eq_lem] using X₀.smul l 1) (AuxNs112.aux_lem_15477 T₂.src.one (by
      show (p ^ 2 + 1) * aux_sym_2804 (P.F (e p 0)) ^ 2 ≤ aux_sym_10836 (fun s => P.F (zmodDef_275 s)) ^ 2
      simp only [h_step_50015]
      exact h_step_2664))
    ((σ.push _).B.aux_lem_21982 T₂.tgt.one _), compat⟩
omit [IsAlgClosed K] in
private theorem AuxNs1570.over {σ τ : AuxNs2746 K p} {E : Ext σ.S τ.S} (o : AuxNs1594.Over σ τ E) {G}
    (h : σ.AuxNs1570 G) : τ.AuxNs1570 (G.aux_decl_668 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  refine ⟨γ, C, o.aux_sym_10975 hG, ?_⟩
  rw [o.X]
  exact eq_of_nnreal_lem_521 E.i C σ.X ▸ hC.aux_decl_668 E.i
theorem aux_exists_lem_372 :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T), Nonempty (AuxNs1858 (σ.X.aux_decl_668 E.i)) := by
  haveI := σ.B.fin
  obtain ⟨l, hd, hl⟩ := AuxNs1594.nnreal_exists_of_measure_lem (p := p) σ.B.m
  choose T E P hP using fun (τ : AuxNs2746 K p) n (h : measureNnrealDef p τ.B.m (l n)) => τ.exists_of_nnreal_lem h
  let s : ℕ → {τ : AuxNs2746 K p // τ.B.m = σ.B.m} := fun n =>
    Nat.rec (motive := fun _ => {τ : AuxNs2746 K p // τ.B.m = σ.B.m}) ⟨σ, rfl⟩
      (fun k τ => ⟨τ.1.push (E τ.1 k (by rw [τ.2]; exact hl k)),
        (AuxNs6157.aux_eq_lem_11968 _ τ.1.S.tgt.one _).trans τ.2⟩) n
  have hs : ∀ n, measureNnrealDef p (s n).1.B.m (l n) := fun n => by rw [(s n).2]; exact hl n
  obtain ⟨Ω, L, hL, aux_sym_5060⟩ := AuxNs1594.aux_eq_lem_11031 (fun n => (s n).1) (fun n => E _ n (hs n))
    fun n => AuxNs1594.aux_lem_27043 _ _
  let Q : ℕ → AuxNs112 Ω.S.src.a := fun n => (P _ n (hs n)).aux_decl_668 (L (n + 1)).i
  have key : ∀ m n, m + 1 ≤ n → ∃ Y : AuxNs112 (s n).1.S.src.a, (s n).1.AuxNs1570 Y ∧
      Y.aux_decl_668 (L n).i = Q m := fun m n h => by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨hH, hI, -⟩ := hP _ m (hs m)
      exact ⟨_, ⟨_, p * l m, hH,
        by simpa only [AuxNs112.eq_of_nnreal_lem_3] using (hI.le (T _ _ _).src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨Y, hY, e⟩ := ih
      exact ⟨Y.aux_decl_668 (E _ n (hs n)).i, AuxNs1570.over (AuxNs1594.aux_lem_27043 _ _) hY, (aux_sym_5060 n Y).trans e⟩
  have all : ∀ m n, AuxNs415 (Q m) (Q n) := by
    suffices lt : ∀ m n, m + 1 ≤ n → AuxNs415 (Q m) (Q n) from fun m n => by
      rcases lt_trichotomy m n with h | rfl | h
      exacts [lt m n h, aux_sym_9629 _, (lt n m h).symm]
    intro m n h
    obtain ⟨Y, hY, e⟩ := key m n h
    have c := (aux_iff_lem_1316 (L (n + 1)).i).2 ((hP _ n (hs n)).2.2 _ hY)
    rwa [aux_sym_5060, e] at c
  have pick : ∀ t ∈ Set.range l, Ω.AuxNs346 (Q (Function.invFun l t)) (aux_sym_4209.const t).aux_sym_145 ∧
      AuxNs6722 (t • Ω.X) (Q (Function.invFun l t)) := fun t ht => by
    have e := Function.invFun_eq ht
    generalize Function.invFun l t = k at e ⊢
    subst e
    have h := (hP _ k (hs k)).2.1.aux_sym_7052 (T _ _ _).src.one (aux_lem_1547 (L (k + 1)).i _)
      (aux_lem_1547 (L (k + 1)).i _)
    erw [eq_of_nnreal_lem_521, ← (hL (k + 1)).X] at h
    exact ⟨(hL _).aux_sym_10975 (hP _ k (hs k)).1, h⟩
  refine ⟨Ω.S, L 0, ?_⟩
  erw [← (hL 0).X]
  exact ⟨⟨Set.range l, hd, fun t => Q (Function.invFun l t), fun t ht => (pick t ht).2,
    fun t ht => (pick t ht).1.compat, fun _ _ _ _ => all _ _,
    fun t ht t' ht' h₀ h₁ h₂ => (AuxNs1594.aux_lem_23739 (pick t ht).1 (pick t' ht').1 (all _ _)
      (pick t' ht').2.aux_sym_4357 (Ω.B.of_nnreal_lem_172 Ω.S.tgt.one h₀ h₁ h₂)).le Ω.S.src.one⟩⟩
end AuxNs2746

end aux_sym_4249.aux_sym_1256
