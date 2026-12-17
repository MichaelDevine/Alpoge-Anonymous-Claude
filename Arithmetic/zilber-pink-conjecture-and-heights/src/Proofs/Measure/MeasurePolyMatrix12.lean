module

public import Proofs.Measure.MeasurePolyMatrix15
public import Proofs.Measure.MeasurePolyZmodDefs2
public import Proofs.Measure.MeasurePolyPrimeLe3
import Proofs.Polynomial.PolyZmodPrimeLe2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem AuxNs2888.aux_lem_13570 (S : AuxNs2888 M) {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m)
    (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → aux_sym_6424 M) (hy : ∀ v ∈ C, ∀ a, S.AuxNs99 ((y (aux_sym_138 p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (aux_sym_138 p v) = ω v)
    (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s) =
      aux_sym_3839 C ω • S.aux_sym_1808 (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s) :=
  AuxNs560.aux_lem_13570 p hS C hy hw s

theorem AuxNs2888.aux_lem_4977 (S : AuxNs2888 M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → aux_sym_6424 M) (hy : ∀ v ∈ C, ∀ a, S.AuxNs99 ((y (aux_sym_138 p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (aux_sym_138 p v) = ω v)
    (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s) =
      aux_sym_3839 C ω • S.aux_sym_1808 (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s) := by
  set N : Finset (OnePoint K) := C.map (aux_sym_138 p) with hN
  set D := aux_sym_3839 C ω • S.aux_sym_1808 (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) with hD
  set X := aux_sym_10283 p N (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s)
  set H := aux_sym_10283 p N y (aux_sym_138 p s)
  choose O n aux_sym_472 short aux_sym_1561 hlt using fun k : ℕ => S.aux_lem_7111 (Nat.one_div_pos_of_nat (n := k))
  choose S' bdd h_step_3731 st' using fun k => S.aux_lem_10713 (aux_sym_472 k) (aux_sym_1561 k) (hlt k)
  have lim : Tendsto (fun k => aux_sym_3844.aux_sym_6360 (O k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => aux_sym_3844.aux_le_lem_9167 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  have ev : ∀ {P : AuxNs420 M → Prop}, (∃ δ > 0, ∀ O, aux_sym_3844.aux_sym_6360 O ≤ δ → P O) → ∀ᶠ k in atTop, P (O k) :=
    fun ⟨δ, hδ, h⟩ => (lim.eventually (Iic_mem_nhds hδ)).mono fun k hk => h _ hk
  have key : ∀ η > 0, dist X (D ⊞₂ H) ≤ (N.card + 4) * η := by
    intro η hη
    obtain ⟨k, h₁, h₂, h₃, h₄, h₅⟩ := (ev (dist_le_lem_176 X (D ⊞₂ H) hη) |>.and <|
      ev (dist_le_lem_289 p N (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s) hη) |>.and <|
      ev (dist_le_lem_289 p N y (aux_sym_138 p s) hη) |>.and <| ev (dist_le_lem_206 D H hη) |>.and <|
      N.eventually_all.2 fun v _ => ev (dist_le_lem_206 (w v • S.aux_sym_1808 v) (y v) hη)).exists
    have exact := (S' k).aux_lem_13570 p (bdd k) C (fun v => aux_decl_647 ⊤ (O k) le_top (y v))
      (fun v aux_sym_6589 a => st' k _ (hy v aux_sym_6589 a)) ω w hw s
    simp only [h_step_3731, ← eq_of_nnreal_lem_348, ← hN, ← hD] at exact
    have h₆ := (dist_sum_le_lem_6 p N (fun v => aux_decl_647 ⊤ (O k) le_top (w v • S.aux_sym_1808 v ⊞₂ y v)) _ (aux_sym_138 p s)).trans
      (Finset.sum_le_card_nsmul N _ _ h₅)
    rw [exact, nsmul_eq_mul] at h₆
    have h₇ := (AuxNs560.dist_lem_17 (aux_decl_647 ⊤ (O k) le_top D) _ _).trans h₃
    rw [dist_comm] at h₂ h₄
    linarith [(dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₂ h₆)
      ((dist_triangle _ _ _).trans (add_le_add h₇ h₄)))]
  have h4 : (0 : ℝ) < N.card + 4 := by positivity
  exact eq_of_forall_dist_le fun ε hε => (key _ (div_pos hε h4)).trans_eq (mul_div_cancel₀ ε h4.ne')

end aux_sym_4249.aux_sym_1256
