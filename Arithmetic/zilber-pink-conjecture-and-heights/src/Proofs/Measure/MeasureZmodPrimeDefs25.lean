module
public import Proofs.Metric.ZmodPrimeDistLe24
import Proofs.Measure.MeasureZmodPrime152

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157
@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs4085
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n j j' : ℕ}
structure AuxNs24 (D : AuxNs413 W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, aux_sym_6687 W j
  aux_sym_9678 : 7 ≤ p
  aux_sym_8338 : aux_sym_5666 p γ
  aux_sym_425 : ∀ k, AuxStruct302 D (δ k) (X k)
  lim : Tendsto (fun k => aux_decl_804 p γ (δ k)) atTop (𝓝 0)
variable {D : AuxNs413 W} {γ γ' : ℝ → ℝ≥0}
def AuxNs24.Z (A : AuxNs24 D γ) (j : ℕ) : aux_sym_6687 W j := fun E => limUnder atTop fun k => A.X k j E
theorem of_tendsto_nhds_lem_23 {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, aux_sym_7087 Ξ (x k) (y k)) : aux_sym_7087 Ξ a b := by
  have lim : Tendsto (fun k => dist a (x k) + dist (y k) b) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))
  simp only [aux_sym_7087] at h ⊢
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (aux_le_lem_8617 _ _ _)
  linarith [h k, aux_le_lem_4739 Ξ a (x k) b, aux_le_lem_4739 Ξ (x k) (y k) b, dist_le_lem_277 Ξ a (x k),
    dist_le_lem_277 Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {a b : Y} {x y : ℕ → Y}
omit [AuxNs355 Y] in
theorem tendsto_nhds_lem_260 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => aux_sym_6129 (x k) (y k)) atTop (𝓝 (aux_sym_6129 a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem tendsto_nhds_lem_123 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_lem_19 _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem aux_nonempty_lem_114 (hp : 7 ≤ p) (h : aux_sym_8188 p γ) : Nonempty (AuxNs24 D γ) := by
  choose δ X F lt using fun k : ℕ => aux_lt_lem_405 D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem dist_eq_lem_27 (hp : 7 ≤ p) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (h : aux_sym_5666 p γ)
    (h' : aux_sym_5666 p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * aux_decl_804 p γ γ' := by
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, aux_lem_11699 hp hE h h hj, aux_lem_11699 hp hE h' h' hj,
    aux_lem_11699 hp hE h h' hj, aux_eq_lem_16321 h h', min_self]
  ring
namespace AuxNs24
variable (A : AuxNs24 D γ) {E : aux_sym_1797 → ZMod (p ^ n)}
theorem tendsto_nhds_lem_210 (hj : j ≤ n) (hE : AuxNs2909 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * aux_decl_804 p γ (A.δ k)) :=
    fun k => by
      rw [dist_comm, ← dist_eq_lem_27 (D := D) A.aux_sym_9678 hE A.aux_sym_8338 (A.aux_sym_425 k).aux_sym_8338 hj, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem tendsto_nhds_of_zmod_lem_4 {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) :
    Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d : ∀ k k', dist (A.X k j E) (A.X k' j E) =
      dist (low D j (A.δ k) j E) (low D j (A.δ k') j E) := fun k k' => by
    have e := (A.aux_sym_425 k).aux_lem_575 A.aux_sym_9678 (A.aux_sym_425 k') le_rfl hE
    rwa [aux_eq_lem_15313, aux_eq_lem_15313] at e
  have c := (A.tendsto_nhds_lem_210 le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simpa only [d] using c
theorem tendsto_nhds_lem_110 (hj : j ≤ n) (hE : AuxNs2909 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.tendsto_nhds_of_zmod_lem_4 (hE.comp (zmod_lem_146 hj))
theorem aux_lem_20880 (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_7087 (aux_sym_6141 W n E) ((A.Z j).up n E) (low D n γ j E) :=
  of_tendsto_nhds_lem_23 (A.tendsto_nhds_lem_110 hj hE) (A.tendsto_nhds_lem_210 hj hE) fun k => (A.aux_sym_425 k).aux_sym_3679 A.aux_sym_9678 hj hE
theorem aux_sym_3679 {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) :
    aux_sym_7087 (aux_sym_6141 W j E) (A.Z j E) (nnreal_aux_3 D j (fun _ => γ) E) := by
  have h := A.aux_lem_20880 le_rfl hE
  rwa [aux_eq_lem_15313, low,
    AuxNs4970.aux_eq_lem_1282 (γ' := fun _ => γ) (fun i hi => by simp [aux_sym_853, hi]) E] at h
theorem aux_decl_156 (A' : AuxNs24 D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * integralPrimeNnrealDef p γ γ' := by
  rw [← aux_lem_11699 (D := D) A.aux_sym_9678 hE A.aux_sym_8338 A'.aux_sym_8338 hj]
  exact tendsto_nhds_unique (tendsto_nhds_lem_260 (A.tendsto_nhds_lem_110 hj hE) (A'.tendsto_nhds_lem_110 hj' hE)) <|
    (tendsto_nhds_lem_260 (A.tendsto_nhds_lem_210 hj hE) (A'.tendsto_nhds_lem_210 hj' hE)).congr fun k =>
    ((A.aux_sym_425 k).aux_sym_4277 A.aux_sym_9678 (A'.aux_sym_425 k) hj hj' hE).symm
theorem aux_sym_127 {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_9505 W E) (A.Z j E) = j * integralPrimeNnrealDef_3 p γ := by
  rw [← aux_eq_lem_12615 (D := D) A.aux_sym_9678 hE A.aux_sym_8338 le_rfl]
  refine tendsto_nhds_unique (tendsto_nhds_lem_260 tendsto_const_nhds (A.tendsto_nhds_of_zmod_lem_4 hE)) ?_
  refine (tendsto_nhds_lem_260 tendsto_const_nhds (A.tendsto_nhds_lem_210 le_rfl hE)).congr fun k => ?_
  have e := (A.aux_sym_425 k).aux_sym_127 A.aux_sym_9678 le_rfl hE
  rw [aux_eq_lem_15313] at e
  exact e.symm
theorem aux_sym_256 {E : aux_sym_1797 → ZMod (p ^ 0)} (hE : AuxNs2909 E) : A.Z 0 E = 0 := by
  have h := A.aux_decl_156 A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [aux_eq_lem_15313, aux_sym_2604] at h
  simpa [aux_sym_2804] using h
theorem aux_sym_2841 (j : ℕ) : AuxStruct273 (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.tendsto_nhds_of_zmod_lem_4 hE))
    ((A.tendsto_nhds_of_zmod_lem_4 (hE.aux_decl_574 g)).congr fun k => ((A.aux_sym_425 k).eqv j g E hE).symm)
  aux_sym_3123 _ hE := of_nnreal_lem_274 A.aux_sym_9678 hE (fun _ => A.aux_sym_8338) (A.aux_sym_3679 hE)
omit [W.IsDense] in
theorem aux_sym_303 (β : (ZMod (p ^ j))ˣ) {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) :
    A.Z j (fun ω => β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k => (A.aux_sym_425 k).unit j β E hE)
theorem aux_sym_76 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hE
  have h₃ := (aux_sym_3104.1 (AuxNs4970.of_zmod_lem_22 hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1
  exact tendsto_nhds_unique (tendsto_nhds_lem_123 (A.tendsto_nhds_lem_110 hj h₃) (A.tendsto_nhds_lem_110 hj' h₂))
    ((tendsto_nhds_lem_123 (A.tendsto_nhds_lem_110 hj h₁) (A.tendsto_nhds_lem_110 hj' h₂)).congr fun k =>
      ((A.aux_sym_425 k).sh n j j' i hj hj' hi E E' hE).symm)
theorem eq_of_zmod_lem_353 {X : ∀ j, aux_sym_6687 W j} (F : AuxStruct302 D γ X) {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.tendsto_nhds_of_zmod_lem_4 hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.tendsto_nhds_lem_210 le_rfl hE)).congr fun k => ?_
  have e := (A.aux_sym_425 k).aux_lem_575 A.aux_sym_9678 F le_rfl hE
  rw [aux_eq_lem_15313, aux_eq_lem_15313] at e
  exact e.symm
end AuxNs24
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs4085
