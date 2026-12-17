module

public import Proofs.Measure.MeasurePrimeFilterNonempty
public import Proofs.Measure.MeasureLinIndepZmodEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs1518 AuxNs3348
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

section h_step_22411
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem aux_sym_5666.integrable_lem (hγ : aux_sym_5666 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem aux_sym_5666.integral_lem_12 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, aux_sym_5666 p a → aux_sym_5666 p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).integrable_lem hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end h_step_22411

namespace AuxNs857
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
theorem aux_sym_7334 {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.aux_sym_3689 (aux_sym_5666.const 0) 0 hd
include hγ hγ'
theorem integral_dist_eq_lem_4 {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.integral_lem_12 B.aux_eq_zero_lem_292 hγ', dist_lem, ← aux_sym_2604, ← aux_sym_2604, B.aux_eq_lem_7142 hγ hγ hd, B.aux_eq_lem_7142 hγ' hγ' hd,
    B.aux_eq_lem_7142 hγ hγ' hd]
private theorem eq_of_lin_indep_zmod_lem_7 {d d' : auxDef_270 p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : AuxNs5229 p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.aux_sym_8892 hγ hγ' ne']
  refine (aux_sym_10020.aux_sym_5591.aux_lem_58 (B.aux_sym_2786 hγ' hφ h₁) ?_ ?_).symm
  · rw [aux_sym_10020.aux_sym_5591, B.aux_sym_2729 hγ hγ' hd, B.aux_eq_zero_lem_1381 hγ hγ' hφ ne h₀, add_zero]
  · rw [aux_sym_10020.aux_sym_5591, B.aux_eq_lem_7142 hγ hγ' ne', B.aux_lem_32212 hγ hγ' hφ h₁, add_neg_cancel]
end AuxNs857

theorem AuxNs3348.lin_indep_zmod_lem_12 (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : auxDef_270 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem AuxNs857.aux_lem_8200 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.aux_sym_60 hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : auxDef_270 p), Finsupp.single 1 1] := lin_indep_zmod_lem_8 zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : auxDef_270 p), Finsupp.single 1 1] := by
    simpa using lin_indep_zmod_lem_12 (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.aux_eq_zero_lem_292] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, AuxNs5229 p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.aux_eq_lem_8159 hγ' (hγ.add hδ) split (by simp), B.eq_of_lin_indep_zmod_lem_7 hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.eq_of_lin_indep_zmod_lem_7 hγ hδ i₀ (fin 0) (by simp) (by simp), B.aux_sym_4246 hγ i₀]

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
  rw [aux_sym_2604, hG.aux_sym_9005 h (hL.comp (zmod_lem_146 j.le_succ))]
omit O in
theorem nnreal_finsupp_lem (g : aux_sym_2902 p j) (i : ℕ) : AuxNs1563 G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) :=
  have up := hG.zmod_lt_lem_8 h j.le_succ
  finsupp_of_nnreal_lem_3 h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using eq_of_zmod_lem_354 h hG hL
omit O in
theorem finsupp_lem_52 (g : aux_sym_2902 p j) (i : ℕ) : AuxNs1563 G g (Finsupp.single i (1 : ℝ≥0)) (aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i))) :=
  finsupp_of_nnreal_lem_3 h hG g i aux_lem_13833 (by simpa using aux_lem_10197) fun L hL => by
    simpa using (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1 L hL
theorem aux_eq_lem_3194 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_6129 (O.G' (aux_sym_53 g i)) (O.G' (aux_sym_53 g i)) = j * aux_sym_197 η := by
  rw [O.aux_eq_lem_15780 h hG (nnreal_finsupp_lem h hG g i).aux_sym_208 (nnreal_finsupp_lem h hG g i).aux_sym_208, eq_of_zmod_lem_354 h hG (aux_lem_28827 g i)]

theorem aux_lem_24441 (g : aux_sym_2902 p j) {γ} (hγ : aux_sym_5666 p γ) {d} (hd : d ≠ 0) : O.AuxNs2332 g (O.Z.F γ d) := fun i =>
  ⟨((O.aux_lem_9093 h hG g i).1.aux_sym_6701 _).1 (O.aux_eq_zero_lem_2129 h hG hγ g i hd).1,
    ((O.aux_lem_7941 h hG (aux_ne_zero_lem_581 g i)).aux_sym_8338 hγ).1 d hd⟩
theorem aux_lem_25009 (g : aux_sym_2902 p j) : AuxNs5943 {y | O.AuxNs2332 g y} where
  zero i := ⟨aux_lem_28813 _ _, aux_eq_zero_lem_235 _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [eq_of_nnreal_lem_359, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨aux_sym_10020.aux_sym_5591.box (O.aux_lem_9093 h hG g i).1 (hx i).1 (hy i).1, by
    rw [aux_sym_10020.aux_sym_5591.aux_eq_lem_12972 (O.aux_lem_9093 h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem of_nnreal_lem_283 {y y' : O.T.N.F} (hy : O.AuxNs2332 g y) (hy' : O.AuxNs2332 g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (aux_sym_53 g 0) ⊞₂ b • O.G' (aux_sym_53 g 1)
    let x' := a' • O.G' (aux_sym_53 g 0) ⊞₂ b' • O.G' (aux_sym_53 g 1)
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (dist_eq_lem_35 (nnreal_eq_lem_69 _ _).aux_lem_24856 (O.aux_lem_25009 h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨aux_sym_2786, off⟩ := O.aux_lem_9093 h hG g 1
  have aux_sym_4773 := (aux_sym_2786.aux_sym_6701 _).1 (off _ ((hG.zmod_lt_lem_8 h j.le_succ).1.eqv.aux_lem_21450 g one_ne_zero)).1
  rw [aux_sym_876, aux_sym_10020.aux_sym_5591.aux_lem_27896 (aux_lem_20007 aux_sym_2786 b) ((aux_sym_10020.aux_sym_5591.smul aux_sym_4773 a).aux_lem_238 b) ((hy 1).1.aux_lem_238 b),
    eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_876 y, aux_sym_876 y, (hy 0).2, (hy 1).2]
  simp
theorem eq_of_nnreal_lem_550 {y y' : O.T.N.F} (hy : O.AuxNs2332 g y) (hy' : O.AuxNs2332 g y') (a a' : ℝ≥0) :
    aux_sym_6129 (a • O.G' (aux_sym_53 g 0) ⊞₂ y) (a' • O.G' (aux_sym_53 g 0) ⊞₂ y') = a * a' * (j * aux_sym_197 η) + aux_sym_6129 y y' ∧
    (a • O.G' (aux_sym_53 g 0) ⊞₂ y) ⊞₂ (a' • O.G' (aux_sym_53 g 0) ⊞₂ y') = (a + a') • O.G' (aux_sym_53 g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [aux_sym_3973, O.aux_eq_lem_3194 h hG, aux_sym_2792] using O.of_nnreal_lem_283 h hG hy hy' a 0 a' 0
theorem of_nnreal_lem_205 {y y' : O.T.N.F} (hy : O.AuxNs2332 g y) (hy' : O.AuxNs2332 g y') (a b : ℝ≥0) :
    (a • O.G' (aux_sym_53 g 0) ⊞₂ y) ⊞₂ (b • O.G' (aux_sym_53 g 1) ⊞₂ y') =
      (a • O.G' (aux_sym_53 g 0) ⊞₂ b • O.G' (aux_sym_53 g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.of_nnreal_lem_283 h hG hy hy' a 0 0 b).2
end AuxNs5555

end aux_sym_4249.aux_sym_1256
