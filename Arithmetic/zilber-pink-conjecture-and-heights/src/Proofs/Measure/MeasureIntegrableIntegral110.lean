module

public import Proofs.Measure.MeasurePrimeFilterNonempty4

public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857 (X aux_sym_2786)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_1467 aux_lem_23404)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355 AuxNs1518 AuxNs3348

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

section h_step_22411

variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)

include hm

omit [Fact p.Prime] in
theorem aux_sym_5666.integrable_lem (hγ : aux_sym_5666 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C
    ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm).mono fun μ hμ => by simpa using hC ⟨μ, hμ, rfl⟩)

theorem aux_sym_5666.integral_lem_12 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have i : ∀ {δ δ' : ℝ → ℝ≥0}, aux_sym_5666 p δ → aux_sym_5666 p δ' →
      Integrable (fun μ => (δ μ : ℝ) * δ' μ) m := fun h h' => by
    simpa using aux_sym_5666.integrable_lem hm (h.mul h')
  rw [← integral_add (i hγ hγ) (i hγ' hγ'), ← integral_const_mul, ← integral_sub]
  · congr 1 with μ; ring
  · exact (i hγ hγ).add (i hγ' hγ')
  · exact (i hγ hγ').const_mul 2

end h_step_22411

namespace AuxNs857
open _root_.aux_sym_4249.aux_sym_1256.AuxNs857

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
  (hγ' : aux_sym_5666 p γ')

theorem aux_sym_7334 {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa [aux_sym_10020.nnreal_eq_zero_lem_2] using B.aux_sym_3689 (aux_sym_5666.const 1) 0 hd

include hγ hγ'

theorem integral_dist_eq_lem_4 {d} (hd : d ≠ 0) :
    dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, B.aux_eq_lem_7142 hγ hγ hd, B.aux_eq_lem_7142 hγ' hγ' hd, B.aux_eq_lem_7142 hγ hγ' hd,
    aux_sym_5666.integral_lem_12 B.aux_eq_zero_lem_292 hγ hγ']

end AuxNs857

theorem AuxNs3348.lin_indep_zmod_lem_12 (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : auxDef_270 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun f => f 0) hst; have h1 := congrArg (fun f => f 1) hst
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

theorem AuxNs857.aux_lem_8200 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
    (hγ' : aux_sym_5666 p γ') (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  set a : auxDef_270 p := Finsupp.single 0 1
  set b : auxDef_270 p := Finsupp.single 1 1
  have e1 : b ≠ 0 := by simp [b]
  have hδ := hγ'.aux_sym_60 hγ.1
  have eq : B.F γ' b = B.F γ b ⊞₂ B.F (γ' - γ) b := by
    rw [← B.aux_sym_8892 hγ hδ e1]
    exact B.aux_eq_lem_8159 hγ' (hγ.add hδ) ((show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico 1 (p : ℝ) from B.aux_eq_zero_lem_292).mono
      fun μ hμ => by simp [add_tsub_cancel_of_le (le μ hμ)]) e1
  have fin : AuxNs5229 p (finsuppDef_53 p 1 - finsuppDef_53 p 0) :=
    ⟨fun h0 => by simpa [e, finsuppDef_53] using LinearMap.congr_fun h0 (e p 1),
      (eventually_gt_atTop 1).mono fun m hm => by simp [show 1 ≠ m by omega, show 0 ≠ m by omega]⟩
  obtain ⟨K, f, k, -⟩ := B.aux_lem_3432 ![a + b, b]
    ![finsuppDef_53 p 0, finsuppDef_53 p 1 - finsuppDef_53 p 0] (fun α => by fin_cases α <;> simp [aux_lem_23404, fin])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [finsuppDef_53, a, b]
  obtain ⟨K', f', k', -⟩ := B.aux_lem_3432 ![a, b]
    ![finsuppDef_53 p 0, finsuppDef_53 p 1] (fun α => by fin_cases α <;> simp [aux_lem_23404])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [finsuppDef_53, a, b]
  rw [eq, ← f.aux_lem_58 (show B.F γ (a + b) ∈ K from (k γ 0 hγ).1)
    (show B.F γ b ∈ K from (k γ 1 hγ).1)
    (show B.F (γ' - γ) b ∈ K from (k _ 1 hδ).1),
    B.aux_sym_4246 hγ (by simpa [a, b] using lin_indep_zmod_lem_12 (p := p) 1),
    f'.aux_lem_58 (show B.F γ a ∈ K' from (k' γ 0 hγ).1)
      (show B.F γ b ∈ K' from (k' γ 1 hγ).1)
      (show B.F (γ' - γ) b ∈ K' from (k' _ 1 hδ).1)]

private theorem aux_sym_215 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : aux_sym_10020.aux_sym_5591 n n' x) (hy : aux_sym_10020.aux_sym_5591 n n' y) (hx0 : aux_sym_6129 n x = 0)
    (hy0 : aux_sym_6129 n y = 0) (a b : ℝ≥0) :
    aux_sym_6129 (a • n ⊞₂ x) (b • n ⊞₂ y) = a * b * aux_sym_6129 n n + aux_sym_6129 x y ∧
      (a • n ⊞₂ x) ⊞₂ (b • n ⊞₂ y) = (a + b) • n ⊞₂ (x ⊞₂ y) := by
  have hn := aux_lem_7677 h
  have aux_sym_10612 := ((hn.smul a).box h hx).aux_lem_238 b
  refine ⟨?_, ?_⟩
  · rw [aux_sym_7494 (b • n), aux_sym_5591.aux_lem_27896 (aux_lem_20007 h b) (hy.aux_lem_238 b) aux_sym_10612, aux_sym_876 _ y,
      aux_sym_876 _ (b • n), aux_sym_7494 (a • n),
      aux_sym_5591.aux_lem_27896 (aux_lem_20007 h a) (hx.aux_lem_238 a) (hy.aux_lem_238 a),
      aux_sym_5591.aux_lem_27896 (aux_lem_20007 h a) (hx.aux_lem_238 a) ((hn.smul b).aux_lem_238 a)]
    simp only [aux_sym_1725, eq_of_nnreal_lem_359]
    rw [aux_sym_876 y n, hy0, hx0, aux_sym_876 y x]
    ring
  · rw [aux_sym_7494 (b • n) y, ← aux_sym_5591.aux_lem_58 (aux_lem_20007 h b) aux_sym_10612 (hy.aux_lem_238 b), aux_sym_7494 (a • n) x,
      aux_sym_7494 (x ⊞₂ a • n) y, ← aux_sym_5591.aux_lem_58 (aux_lem_20007 h a) (hy.aux_lem_238 a) (hx.aux_lem_238 a),
      (aux_sym_5591.eq_of_nnreal_lem_505 h (hy.box h hx) a b).1, aux_sym_7494 (y ⊞₂ x), aux_sym_7494 y x]

private theorem eq_of_nnreal_lem_270 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : aux_sym_10020.aux_sym_5591 n n' x) (hy : aux_sym_10020.aux_sym_5591 n n' y) (hx0 : aux_sym_6129 n x = 0)
    (hy0 : aux_sym_6129 n y = 0) (a : ℝ≥0) : (a • n ⊞₂ x) ⊞₂ y = a • n ⊞₂ (x ⊞₂ y) := by
  simpa [aux_sym_10020.nnreal_eq_zero_lem_2] using (aux_sym_215 h hx hy hx0 hy0 a 0).2

namespace AuxNs5555

variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {g : aux_sym_2902 p j}

def AuxNs2332 (g : aux_sym_2902 p j) (y : O.T.N.F) : Prop :=
  ∀ i, aux_sym_10020.aux_sym_5591 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) y ∧ aux_sym_6129 (O.G' (aux_sym_53 g i)) y = 0

omit [W.IsDense] in
theorem eq_of_nnreal_lem_456 (c : ℝ≥0) (u : W.M.F) : O.aux_sym_8744 (c • u) = c • O.aux_sym_8744 u := O.T.eq_of_nnreal_lem_456 c u

include h hG

section auxDef_14229

variable {u u' : W.M.F} (hu : u ∈ auxDef_14229 G g) (hu' : u' ∈ auxDef_14229 G g)

include hu hu'

theorem aux_eq_lem_8526 : O.aux_sym_8744 (u ⊞₂ u') = O.aux_sym_8744 u ⊞₂ O.aux_sym_8744 u' := (dist_eq_lem_82 h hG O.T hu hu').2.1

theorem aux_eq_lem_15780 : aux_sym_6129 (O.aux_sym_8744 u) (O.aux_sym_8744 u') = aux_sym_6129 u u' := (dist_eq_lem_82 h hG O.T hu hu').2.2

theorem dist_eq_lem_31 : dist (O.aux_sym_8744 u) (O.aux_sym_8744 u') = dist u u' := (dist_eq_lem_82 h hG O.T hu hu').1

theorem aux_eq_lem_3793 (e : O.aux_sym_8744 u = O.aux_sym_8744 u') : u = u' := by
  rw [← dist_eq_zero, ← O.dist_eq_lem_31 h hG hu hu', e, dist_self]

end auxDef_14229

omit O in
theorem eq_of_zmod_lem_354 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_6129 (G.up (j + 1) L) (G.up (j + 1) L) = j * aux_sym_197 η := by
  rw [aux_sym_2604, aux_sym_6687.up, hG.aux_sym_9005 h (hL.comp (zmod_lem_146 j.le_succ))]

omit O in
theorem nnreal_finsupp_lem (g : aux_sym_2902 p j) (i : ℕ) :
    AuxNs1563 G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) := by
  simpa using (finsupp_of_nnreal_lem h hG g i 1).2

omit O in
theorem finsupp_lem_52 (g : aux_sym_2902 p j) (i : ℕ) :
    AuxNs1563 G g (Finsupp.single i (1 : ℝ≥0)) (aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i))) := by
  simpa [aux_sym_318, aux_eq_lem_1467, (aux_lem_1318 g i).top, aux_sym_5807, Real.toNNReal_of_nonpos, aux_sym_10020.nnreal_eq_zero_lem_2]
    using aux_lem_17804 h hG g (Finsupp.single i 1)

theorem aux_eq_lem_3194 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_6129 (O.G' (aux_sym_53 g i)) (O.G' (aux_sym_53 g i)) = j * aux_sym_197 η := by
  rw [aux_sym_2604, O.aux_sym_9635, ← aux_sym_2604, eq_of_zmod_lem_354 h hG (aux_lem_28827 g i)]

private theorem aux_eq_zero_lem_1964 {g : aux_sym_2902 p j} {k i : ℕ} (hk : k ≠ i) :
    aux_sym_10020.aux_sym_5591 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) (O.G' (aux_sym_53 g k)) ∧
      aux_sym_6129 (O.G' (aux_sym_53 g i)) (O.G' (aux_sym_53 g k)) = 0 := by
  obtain ⟨aux_sym_2786, off⟩ := O.aux_lem_9093 h hG g i
  obtain ⟨aux_sym_4428, e⟩ := off _ ((hG.zmod_lt_lem_8 h j.le_succ).1.eqv.aux_lem_21450 g hk.symm)
  exact ⟨(aux_sym_2786.aux_sym_6701 _).1 aux_sym_4428, e⟩

theorem aux_lem_24441 (g : aux_sym_2902 p j) {γ} (hγ : aux_sym_5666 p γ) {d} (hd : d ≠ 0) : O.AuxNs2332 g (O.Z.F γ d) := by
  intro i
  obtain ⟨aux_sym_2786, -⟩ := O.aux_lem_9093 h hG g i
  obtain ⟨k, e⟩ := O.aux_eq_zero_lem_2129 h hG hγ g i hd
  have par : aux_sym_10020.aux_sym_5591 _ _ _ := (aux_sym_2786.aux_sym_6701 _).1 k
  exact ⟨par, by rw [aux_sym_10020.aux_sym_5591, aux_sym_876 _ (O.finsetDef_103 g i), e, add_zero] at par; rwa [aux_sym_876]⟩

theorem aux_lem_25009 (g : aux_sym_2902 p j) : AuxNs5943 {y | O.AuxNs2332 g y} := by
  have aux_sym_2786 := O.aux_lem_1990 h hG g
  exact ⟨fun i => ⟨aux_lem_28813 _ _, aux_eq_zero_lem_235 _⟩,
    fun c y hy i => ⟨(hy i).1.smul c, by rw [eq_of_nnreal_lem_359, (hy i).2, mul_zero]⟩,
    fun y hy y' hy' i => ⟨(hy i).1.box (aux_sym_2786 i) (hy' i).1, by
      rw [aux_sym_5591.aux_eq_lem_12972 (aux_sym_2786 i) (hy i).1 (hy' i).1, (hy i).2, (hy' i).2, add_zero]⟩⟩

theorem of_nnreal_lem_283 {y y' : O.T.N.F} (hy : O.AuxNs2332 g y) (hy' : O.AuxNs2332 g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (aux_sym_53 g 0) ⊞₂ b • O.G' (aux_sym_53 g 1)
    let x' := a' • O.G' (aux_sym_53 g 0) ⊞₂ b' • O.G' (aux_sym_53 g 1)
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  dsimp only
  have h_step_41578 : O.G' (aux_sym_53 g 0) ⊞₂ O.finsetDef_103 g 0 = 0 := O.aux_lem_1990 h hG g 0
  have q := O.aux_eq_zero_lem_1964 h hG (g := g) one_ne_zero
  have z : ∀ c : ℝ≥0, aux_sym_6129 (O.G' (aux_sym_53 g 0)) (c • O.G' (aux_sym_53 g 1)) = 0 := fun c => by
    rw [eq_of_nnreal_lem_359, q.2, mul_zero]
  have P : ∀ c {w}, aux_sym_10020.aux_sym_5591 (O.G' (aux_sym_53 g 0)) (O.finsetDef_103 g 0) w → aux_sym_6129 (O.G' (aux_sym_53 g 0)) w = 0 →
      aux_sym_10020.aux_sym_5591 (O.G' (aux_sym_53 g 0)) (O.finsetDef_103 g 0) (c • O.G' (aux_sym_53 g 1) ⊞₂ w) ∧
        aux_sym_6129 (O.G' (aux_sym_53 g 0)) (c • O.G' (aux_sym_53 g 1) ⊞₂ w) = 0 := fun c w hw hw0 =>
    ⟨(q.1.smul c).box h_step_41578 hw, by rw [aux_sym_5591.aux_eq_lem_12972 h_step_41578 (q.1.smul c) hw, z, hw0, add_zero]⟩
  have Y := P b (hy 0).1 (hy 0).2
  have Y' := P b' (hy' 0).1 (hy' 0).2
  have l₀ := aux_sym_215 h_step_41578 Y.1 Y'.1 Y.2 Y'.2 a a'
  have l₁ := aux_sym_215 (O.aux_lem_1990 h hG g 1) (hy 1).1 (hy' 1).1 (hy 1).2 (hy' 1).2 b b'
  have lx := aux_sym_215 h_step_41578 (q.1.smul b) (q.1.smul b') (z b) (z b') a a'
  rw [eq_of_nnreal_lem_270 h_step_41578 (q.1.smul b) (hy 0).1 (z b) (hy 0).2,
    eq_of_nnreal_lem_270 h_step_41578 (q.1.smul b') (hy' 0).1 (z b') (hy' 0).2]
  refine ⟨by rw [l₀.1, l₁.1, lx.1, aux_sym_1725, eq_of_nnreal_lem_359]; ring, ?_⟩
  rw [l₀.2, l₁.2, lx.2, aux_sym_2792, eq_of_nnreal_lem_270 h_step_41578 (q.1.smul _) ((hy 0).1.box h_step_41578 (hy' 0).1) (z _)
    (by rw [aux_sym_5591.aux_eq_lem_12972 h_step_41578 (hy 0).1 (hy' 0).1, (hy 0).2, (hy' 0).2, add_zero])]

theorem eq_of_nnreal_lem_550 {y y' : O.T.N.F} (hy : O.AuxNs2332 g y) (hy' : O.AuxNs2332 g y') (a a' : ℝ≥0) :
    aux_sym_6129 (a • O.G' (aux_sym_53 g 0) ⊞₂ y) (a' • O.G' (aux_sym_53 g 0) ⊞₂ y') = a * a' * (j * aux_sym_197 η) + aux_sym_6129 y y' ∧
    (a • O.G' (aux_sym_53 g 0) ⊞₂ y) ⊞₂ (a' • O.G' (aux_sym_53 g 0) ⊞₂ y') =
      (a + a') • O.G' (aux_sym_53 g 0) ⊞₂ (y ⊞₂ y') := by
  obtain ⟨e₁, e₂⟩ := O.of_nnreal_lem_283 h hG hy hy' a 0 a' 0
  simp only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274, aux_sym_1725, eq_of_nnreal_lem_359, aux_sym_2792,
    O.aux_eq_lem_3194 h hG] at e₁ e₂
  exact ⟨by rw [e₁]; ring, e₂⟩

theorem of_nnreal_lem_205 {y y' : O.T.N.F} (hy : O.AuxNs2332 g y) (hy' : O.AuxNs2332 g y') (a b : ℝ≥0) :
    (a • O.G' (aux_sym_53 g 0) ⊞₂ y) ⊞₂ (b • O.G' (aux_sym_53 g 1) ⊞₂ y') =
      (a • O.G' (aux_sym_53 g 0) ⊞₂ b • O.G' (aux_sym_53 g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa [aux_sym_10020.nnreal_eq_zero_lem_2] using (O.of_nnreal_lem_283 h hG hy hy' a 0 0 b).2

end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
