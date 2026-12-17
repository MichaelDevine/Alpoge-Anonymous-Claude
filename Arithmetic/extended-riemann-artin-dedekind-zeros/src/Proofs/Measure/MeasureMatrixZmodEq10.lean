module

public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Measure.MeasurableMeasureZmod32
public import Proofs.Measure.MeasurableMeasureIntegrable73

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881.MeasureMatrixNs18
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs829

section AuxNs6255
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K} [DecidableEq K]

theorem aux_eq_lem_14624 (γ : GL (Fin 2) K) (z : M.F) : (AuxNs4528.aux_sym_2745 Λ z).aux_sym_1354 γ = AuxNs4528.aux_sym_2745 Λ z := by
  apply aux_sym_6440.ext
  funext a
  simp only [AuxNs4528.aux_sym_1354, AuxNs4528.aux_sym_2745, aux_sym_6440.aux_sym_824]
  exact aux_sym_8690.ext fun s => rfl

theorem aux_eq_lem_16550 (γ : GL (Fin 2) K) (z : M.F) (ξ : AuxNs4528 Λ M) :
    aux_sym_6129 (AuxNs4528.aux_sym_2745 Λ z) (ξ.aux_sym_1354 γ) = aux_sym_6129 (AuxNs4528.aux_sym_2745 Λ z) ξ := by
  have h := (AuxNs4528.aux_eq_lem_14563 (AuxNs4528.aux_sym_2745 Λ z) ξ OnePoint.infty z γ).1
  rwa [aux_eq_lem_14624] at h

theorem aux_eq_lem_13838 (γ : GL (Fin 2) K) (ξ : AuxNs4528 Λ M) : aux_sym_2804 (ξ.aux_sym_1354 γ) ^ 2 = aux_sym_2804 ξ ^ 2 := by
  rw [← aux_sym_10020.aux_sym_2604, ← aux_sym_10020.aux_sym_2604]
  exact (AuxNs4528.aux_eq_lem_14563 ξ ξ OnePoint.infty 0 γ).1

theorem aux_eq_lem_12918 (γ : GL (Fin 2) K) (ξ : AuxNs4528 Λ M) : (ξ.aux_sym_1354 γ).aux_sym_235 = ξ.aux_sym_235 :=
  (AuxNs4528.aux_eq_lem_14563 ξ ξ OnePoint.infty 0 γ).2.1

theorem aux_eq_lem_5754 (γ : GL (Fin 2) K) (ξ : AuxNs4528 Λ M) (s : OnePoint K) (z : M.F) :
    AuxNs4528.aux_sym_281 s z (ξ.aux_sym_1354 γ) = AuxNs4528.aux_sym_281 (γ • s) z ξ :=
  (AuxNs4528.aux_eq_lem_14563 ξ ξ s z γ).2.2

end AuxNs6255

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

theorem aux_eq_lem_16602 (w : ℤ) : AuxNs269.aux_sym_283 p (some w) = ((w : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  simp [AuxNs269.aux_sym_283, AuxNs269.aux_sym_205, aux_sym_138]

theorem aux_eq_lem_3397 : AuxNs269.aux_sym_283 p none = (OnePoint.infty : OnePoint (aux_sym_7932 p)) := by
  simp [AuxNs269.aux_sym_283, AuxNs269.aux_sym_205, aux_sym_138]

theorem matrix_eq_lem_302 (v : aux_sym_7932 p) :
    ((matrixDef_34 v : GL (Fin 2) (aux_sym_7932 p)) : Matrix (Fin 2) (Fin 2) (aux_sym_7932 p)) = !![1, v; 0, 1] := rfl

open Classical in
theorem aux_eq_lem_6630 (v : aux_sym_7932 p) : matrixDef_34 v • (OnePoint.infty : OnePoint (aux_sym_7932 p)) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff, matrix_eq_lem_302]
  simp

open Classical in
theorem aux_eq_lem_3213 (v₀ w : ℤ) :
    matrixDef_34 (-(v₀ : aux_sym_7932 p)) • AuxNs269.aux_sym_283 p (some w) = AuxNs269.aux_sym_283 p (some (w - v₀)) := by
  rw [aux_eq_lem_16602, aux_eq_lem_16602, OnePoint.smul_some_eq_ite, matrix_eq_lem_302]
  simp [sub_eq_add_neg]

open Classical in
theorem aux_eq_lem_3126 (v₀ : ℤ) (v : AuxNs269) :
    matrixDef_34 (-(v₀ : aux_sym_7932 p)) • AuxNs269.aux_sym_283 p v = AuxNs269.aux_sym_283 p (v.map (· - v₀)) := by
  cases v with
  | none => simp only [Option.map_none]; rw [aux_eq_lem_3397]; exact aux_eq_lem_6630 _
  | some w => exact aux_eq_lem_3213 v₀ w

theorem zmod_eq_lem_135 (a : aux_decl_584 r) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (v₀ w : ℤ) :
    zmodDef_34 S n a (fun ω => aux_sym_8814 (v₀ : ZMod (p ^ n)) (Z ω)) (w - v₀) = zmodDef_34 S n a Z w := by
  unfold zmodDef_34
  congr 1
  funext ω
  simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843]
  congr 2
  push_cast
  ring

theorem eq_of_zmod_lem_386 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_8343 : AuxNs3837 p a) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (s : ZMod (p ^ n)) : zmodDef_173 S n a (fun ω => aux_sym_8814 s (Z ω)) = zmodDef_173 S n a Z := by
  unfold zmodDef_173
  exact eq_of_matrix_zmod_lem_78 S (fun i => ha (Fin.rev i)) (AuxNs1417.aux_lem_6454 aux_sym_8343) (aux_eq_lem_12580 r s).1
    (fun i => by rw [(aux_eq_lem_12580 r s).2 i]; exact isUnit_one) aux_sym_5944

theorem zmod_eq_lem_136 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_8343 : AuxNs3837 p a) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (v₀ : ℤ) (v : AuxNs269) :
    zmodDef_159 S n a Z v = zmodDef_159 S n a (fun ω => aux_sym_8814 (v₀ : ZMod (p ^ n)) (Z ω)) (v.map (· - v₀)) := by
  cases v with
  | none => exact (eq_of_zmod_lem_386 S ha aux_sym_8343 aux_sym_5944 _).symm
  | some w => exact (zmod_eq_lem_135 S a Z v₀ w).symm

omit [Fact p.Prime] [W.IsDense] in
theorem of_nnreal_lem_437 {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (k : ℕ) : aux_sym_9833.AuxNs5949 n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

theorem aux_lem_3949 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) :
    auxDef_3059 n (auxDef_280 r n (aux_sym_9676 U)) := fun _ =>
  of_nnreal_lem_437 (aux_sym_9833.Cone.AuxNs2527.of_measurable_lem_19 hW hUo.measurableSet hUI le_rfl) _

omit [Fact p.Prime] [W.IsDense] in
theorem of_nnreal_lem_348 (γ : ℝ → ℝ≥0) : AuxNs3837 p (auxDef_280 r n γ) := by
  intro i j μ _
  simp only [auxDef_280, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

end aux_sym_10207.AuxNs829.AuxNs2881.MeasureMatrixNs18

namespace aux_sym_10207.AuxNs829.AuxNs2881
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

open Classical in
theorem of_zmod_nnreal_lem_23 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 n c)
    {η : aux_sym_3096 p W.M} (hη : ZmodNnrealStruct2 S n U (fun ω => aux_sym_8814 (v₀ : ZMod (p ^ n)) (Z ω)) 0 c η) :
    ZmodNnrealStruct2 S n U Z v₀ c (AuxNs4528.aux_sym_1354 (matrixDef_34 (-(v₀ : aux_sym_7932 p))) η) := by
  have h_step_14040 : ∀ y : Fin (r + 1) → ℕ → ℝ≥0, nnrealDef_51 n y → auxDef_3059 n (aux_sym_10075 y U) := fun y hy => AuxNs6437.of_measurable_nnreal_lem_25 hy hU.measurableSet hUI
  have hUT : auxDef_3059 n (auxDef_280 r n (aux_sym_9676 U)) := MeasureMatrixNs18.aux_lem_3949 hW hU hUI
  refine
    { aux_sym_4288 := ?_, fix := ?_, pos := ?_, neg := ?_, aux_sym_9005 := ?_, con := ?_, fib := ?_, dg := ?_,
      nnreal_fld_6 := ?_, fld_543 := ?_, gen := ?_, fld_2704 := ?_, fld_1273 := ?_ }
  · unfold AuxNs4528.AuxNs1207
    rw [MeasureMatrixNs18.aux_eq_lem_12918]
    exact hη.aux_sym_4288
  · intro s g hg
    rw [AuxNs4528.aux_eq_lem_2935]
    refine hη.fix _ g ?_
    change (fun ω => aux_sym_8814 (v₀ : ZMod (p ^ n)) (aux_decl_574 g Z ω)) = _
    rw [hg]
  · intro u hu
    rw [MeasureMatrixNs18.aux_eq_lem_16550]
    exact hη.pos u hu
  · intro B
    rw [MeasureMatrixNs18.aux_eq_lem_16550]
    exact hη.neg B
  · rw [MeasureMatrixNs18.aux_eq_lem_13838]
    exact hη.aux_sym_9005
  · intro y hy hg
    rw [MeasureMatrixNs18.aux_eq_lem_5754, MeasureMatrixNs18.aux_eq_lem_3213, ← MeasureMatrixNs18.zmod_eq_lem_135 S (aux_sym_10075 y U) Z v₀ v₀, sub_self]
    exact hη.con y hy hg
  · intro hg
    rw [AuxNs4528.aux_eq_lem_2935, MeasureMatrixNs18.aux_eq_lem_3213, ← MeasureMatrixNs18.zmod_eq_lem_135 S (aux_sym_10075 c U) Z v₀ v₀, sub_self]
    exact hη.fib hg
  · intro hf
    unfold AuxNs4528.aux_sym_92
    rw [MeasureMatrixNs18.aux_eq_lem_12918]
    exact hη.dg hf
  · intro hf x hx
    rw [MeasureMatrixNs18.aux_eq_lem_5754, MeasureMatrixNs18.aux_eq_lem_6630,
      ← MeasureMatrixNs18.eq_of_zmod_lem_386 S hUT (MeasureMatrixNs18.of_nnreal_lem_348 _) aux_sym_5944 (v₀ : ZMod (p ^ n))]
    exact hη.nnreal_fld_6 hf x hx
  · intro hf y hy hfy hg
    rw [MeasureMatrixNs18.aux_eq_lem_5754, MeasureMatrixNs18.aux_eq_lem_6630,
      ← MeasureMatrixNs18.eq_of_zmod_lem_386 S (h_step_14040 y hy) hfy aux_sym_5944 (v₀ : ZMod (p ^ n))]
    exact hη.fld_543 hf y hy hfy hg
  · intro hf y hy hfy v
    rw [MeasureMatrixNs18.aux_eq_lem_16550, MeasureMatrixNs18.zmod_eq_lem_136 S (h_step_14040 y hy) hfy aux_sym_5944 v₀ v]
    exact hη.gen hf y hy hfy _
  · intro hi v
    rw [AuxNs4528.aux_eq_lem_2935, MeasureMatrixNs18.aux_eq_lem_3126, MeasureMatrixNs18.zmod_eq_lem_136 S (h_step_14040 c hc) hi.1 aux_sym_5944 v₀ v]
    exact hη.fld_2704 hi _
  · intro hi w y hy hg
    rw [MeasureMatrixNs18.aux_eq_lem_5754, MeasureMatrixNs18.aux_eq_lem_3213, ← MeasureMatrixNs18.zmod_eq_lem_135 S (aux_sym_10075 y U) Z v₀ w]
    exact hη.fld_1273 hi _ y hy hg

end aux_sym_10207.AuxNs829.AuxNs2881

