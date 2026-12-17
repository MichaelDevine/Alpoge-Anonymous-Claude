module
public import Proofs.Metric.ZmodPrimeDistLe6
import Proofs.Measure.MeasureZmodPrime45

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs4085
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

theorem of_tendsto_nhds_lem_23 {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, aux_sym_7087 Ξ (x k) (y k)) : aux_sym_7087 Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (aux_le_lem_8617 _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := aux_le_lem_4739 Ξ a (x k) b
    rw [(h k).aux_eq_lem_4816] at h₁
    linarith [dist_le_lem_277 Ξ a (x k), dist_le_lem_277 Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {a b : Y} {x y : ℕ → Y}
omit [AuxNs355 Y] in
theorem tendsto_nhds_lem_260 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => aux_sym_6129 (x k) (y k)) atTop (𝓝 (aux_sym_6129 a b)) := by
  have := ((aux_sym_10020.continuous_lem_125 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem tendsto_nhds_lem_123 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((aux_sym_10020.continuous_lem_69 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem aux_nonempty_lem_114 (hp : 7 ≤ p) (h : aux_sym_8188 p γ) : Nonempty (AuxNs24 D γ) := by
  choose δ X F lt using fun k : ℕ => aux_lt_lem_405 D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem dist_eq_lem_27 (hp : 7 ≤ p) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * aux_decl_804 p γ γ' := by
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, aux_lem_11699 hp hE h h hj, aux_lem_11699 hp hE h' h' hj, aux_lem_11699 hp hE h h' hj,
    aux_eq_lem_16321 h h', min_self]
  ring

namespace AuxNs24
variable (A : AuxNs24 D γ) {E : aux_sym_1797 → ZMod (p ^ n)}

theorem tendsto_nhds_lem_210 (hj : j ≤ n) (hE : AuxNs2909 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← dist_eq_lem_27 (D := D) A.aux_sym_9678 hE A.aux_sym_8338 (A.aux_sym_425 _).aux_sym_8338 hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem tendsto_nhds_of_zmod_lem_4 {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.tendsto_nhds_lem_210 (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.aux_sym_425 a).aux_lem_575 A.aux_sym_9678 (A.aux_sym_425 b) le_rfl hE
  rw [aux_eq_lem_15313, aux_eq_lem_15313] at this
  exact this.trans_lt (hN a ha b hb)
theorem tendsto_nhds_lem_110 (hj : j ≤ n) (hE : AuxNs2909 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.tendsto_nhds_of_zmod_lem_4 (AuxNs4037.aux_lem_6633 hj hE)

theorem aux_lem_20880 (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_7087 (aux_sym_6141 W n E) ((A.Z j).up n E) (low D n γ j E) :=
  of_tendsto_nhds_lem_23 (A.tendsto_nhds_lem_110 hj hE) (A.tendsto_nhds_lem_210 hj hE) fun k => (A.aux_sym_425 k).aux_sym_3679 A.aux_sym_9678 hj hE
theorem aux_sym_3679 {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_sym_7087 (aux_sym_6141 W j E) (A.Z j E) (nnreal_aux_3 D j (fun _ => γ) E) := by
  have := A.aux_lem_20880 le_rfl hE
  rwa [aux_eq_lem_15313, low, AuxNs4970.aux_eq_lem_1282 (γ' := fun _ => γ) fun i hi => by simp [aux_sym_853, hi]] at this

theorem aux_decl_156 (A' : AuxNs24 D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * integralPrimeNnrealDef p γ γ' := by
  rw [← aux_lem_11699 (D := D) A.aux_sym_9678 hE A.aux_sym_8338 A'.aux_sym_8338 hj]
  refine tendsto_nhds_unique (tendsto_nhds_lem_260 (A.tendsto_nhds_lem_110 hj hE) (A'.tendsto_nhds_lem_110 hj' hE)) ?_
  simp only [fun k => (A.aux_sym_425 k).aux_sym_4277 A.aux_sym_9678 (A'.aux_sym_425 k) hj hj' hE]
  exact tendsto_nhds_lem_260 (A.tendsto_nhds_lem_210 hj hE) (A'.tendsto_nhds_lem_210 hj' hE)

theorem aux_sym_127 {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_9505 W E) (A.Z j E) = j * integralPrimeNnrealDef_3 p γ := by
  rw [← aux_eq_lem_12615 (D := D) A.aux_sym_9678 hE A.aux_sym_8338 le_rfl, ← aux_eq_lem_15313 (A.Z j)]
  refine tendsto_nhds_unique (tendsto_nhds_lem_260 tendsto_const_nhds (A.tendsto_nhds_lem_110 le_rfl hE)) ?_
  simp only [fun k => (A.aux_sym_425 k).aux_sym_127 A.aux_sym_9678 le_rfl hE]
  exact tendsto_nhds_lem_260 tendsto_const_nhds (A.tendsto_nhds_lem_210 le_rfl hE)

theorem aux_sym_256 {E : aux_sym_1797 → ZMod (p ^ 0)} (hE : AuxNs2909 E) : A.Z 0 E = 0 := by
  have := A.aux_decl_156 A le_rfl le_rfl hE
  rw [aux_eq_lem_15313, aux_sym_2604, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem aux_sym_2841 (j : ℕ) : AuxStruct273 (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.tendsto_nhds_of_zmod_lem_4 hE).const_smul g) ?_
    simp only [fun k => (A.aux_sym_425 k).eqv j g E hE]
    exact A.tendsto_nhds_of_zmod_lem_4 (hE.aux_decl_574 g)
  aux_sym_3123 E hE := of_nnreal_lem_274 A.aux_sym_9678 hE (fun _ => A.aux_sym_8338) (A.aux_sym_3679 hE)

omit [W.IsDense] in
theorem aux_sym_303 (β : (ZMod (p ^ j))ˣ) {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.aux_sym_425 k).unit j β E hE]

theorem aux_sym_76 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hE
  refine tendsto_nhds_unique (tendsto_nhds_lem_123 (A.tendsto_nhds_lem_110 hj (aux_sym_3104.1 (AuxNs4970.of_zmod_lem_22 hE _)).1)
    (A.tendsto_nhds_lem_110 hj' h₂)) ?_
  simp only [fun k => (A.aux_sym_425 k).sh n j j' i hj hj' hi E E' hE]
  exact tendsto_nhds_lem_123 (A.tendsto_nhds_lem_110 hj h₁) (A.tendsto_nhds_lem_110 hj' h₂)

theorem eq_of_zmod_lem_353 {X : ∀ j, aux_sym_6687 W j} (F : AuxStruct302 D γ X) {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : A.Z j E = X j E := by
  rw [← aux_eq_lem_15313 (A.Z j), ← aux_eq_lem_15313 (X j)]
  refine tendsto_nhds_unique (A.tendsto_nhds_lem_110 le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.aux_sym_425 k).aux_lem_575 A.aux_sym_9678 F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.tendsto_nhds_lem_210 le_rfl hE)

end AuxNs24

end aux_sym_4249.AuxNs4096.AuxNs4085
