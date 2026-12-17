module

public import Proofs.Measure.MeasurePolyMatrixEq13
public import Proofs.Measure.MeasurePolyZmodDefs
public import Proofs.Measure.MeasurePolyPrimeLe2
import Proofs.Polynomial.PolyZmodPrimeLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem AuxNs2888.aux_lem_13570 (S : AuxNs2888 M) {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → aux_sym_6424 M) (hy : ∀ v ∈ C, ∀ a, S.AuxNs99 ((y (aux_sym_138 p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (aux_sym_138 p v) = ω v) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s) =
      aux_sym_3839 C ω • S.aux_sym_1808 (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s) :=
  AuxNs560.aux_lem_13570 p hS C hy hw s

omit [IsAlgClosed K] in
private theorem tendsto_nhds_lem_120 {O : ℕ → AuxNs420 M} (hO : Tendsto (fun n => aux_sym_3844.aux_sym_6360 (O n)) atTop (𝓝 0)) {F : AuxNs420 M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, aux_sym_3844.aux_sym_6360 O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem AuxNs2888.aux_lem_4977 (S : AuxNs2888 M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → aux_sym_6424 M) (hy : ∀ v ∈ C, ∀ a, S.AuxNs99 ((y (aux_sym_138 p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (aux_sym_138 p v) = ω v) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s) =
      aux_sym_3839 C ω • S.aux_sym_1808 (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s) := by
  choose O m aux_sym_940 short h₁ h₂ using fun n : ℕ => S.aux_lem_7111 (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => aux_sym_3844.aux_sym_6360 (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_9167 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = aux_sym_3839 C ω • S.aux_sym_1808 (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, aux_sym_10283 p (C.map (aux_sym_138 p))
      (fun v => aux_decl_647 ⊤ (O n) le_top (w v • S.aux_sym_1808 v) ⊞₂ aux_decl_647 ⊤ (O n) le_top (y v)) (aux_sym_138 p s) =
      aux_decl_647 ⊤ (O n) le_top x ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => aux_decl_647 ⊤ (O n) le_top (y v)) (aux_sym_138 p s) := fun n => by
    obtain ⟨S', bdd, aux_sym_1808, keep⟩ := S.aux_lem_10713 (aux_sym_940 n) (h₁ n) (h₂ n)
    simp only [hx, eq_of_nnreal_lem_348, ← aux_sym_1808]
    exact S'.aux_lem_13570 p bdd C _ (fun v aux_sym_6589 a => keep _ (hy v aux_sym_6589 a)) ω w hw s
  rw [← hx]
  generalize C.map (aux_sym_138 (K := K) p) = N, aux_sym_138 (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.aux_sym_1808 v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := tendsto_nhds_lem_120 hO (F := fun O => dist (aux_sym_10283 p N z t) (x ⊞₂ aux_sym_10283 p N y t) -
    dist (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N z t)) (aux_decl_647 ⊤ O le_top (x ⊞₂ aux_sym_10283 p N y t)))
    (fun O => sub_nonneg.2 (dist_le_lem_251 _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using dist_le_lem_176 _ _ hε
  have e₁ := tendsto_nhds_lem_120 hO (fun _ => dist_nonneg) (dist_le_lem_289 p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    tendsto_nhds_lem_120 hO (fun _ => dist_nonneg) (dist_le_lem_206 (w v • S.aux_sym_1808 v) (y v))
  have e₃ := tendsto_nhds_lem_120 hO (fun _ => dist_nonneg) (dist_le_lem_289 p N y t)
  have e₄ := tendsto_nhds_lem_120 hO (fun _ => dist_nonneg) (dist_le_lem_206 x (aux_sym_10283 p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have aux_sym_10973 := dist_sum_le_lem_6 p N (fun v => aux_decl_647 ⊤ (O n) le_top (z v))
    (fun v => aux_decl_647 ⊤ (O n) le_top (w v • S.aux_sym_1808 v) ⊞₂ aux_decl_647 ⊤ (O n) le_top (y v)) t
  have box := AuxNs560.dist_lem_17 (aux_decl_647 ⊤ (O n) le_top x) (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ (O n) le_top (y v)) t)
    (aux_decl_647 ⊤ (O n) le_top (aux_sym_10283 p N y t))
  rw [quot] at aux_sym_10973
  have t₁ := dist_triangle_left (aux_decl_647 ⊤ (O n) le_top (aux_sym_10283 p N z t)) (aux_decl_647 ⊤ (O n) le_top (x ⊞₂ aux_sym_10283 p N y t))
    (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ (O n) le_top (z v)) t)
    (aux_decl_647 ⊤ (O n) le_top (x ⊞₂ aux_sym_10283 p N y t)) (aux_decl_647 ⊤ (O n) le_top x ⊞₂ aux_decl_647 ⊤ (O n) le_top (aux_sym_10283 p N y t))
  have t₃ := dist_triangle (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ (O n) le_top (z v)) t)
    (aux_decl_647 ⊤ (O n) le_top x ⊞₂ aux_sym_10283 p N (fun v => aux_decl_647 ⊤ (O n) le_top (y v)) t)
    (aux_decl_647 ⊤ (O n) le_top x ⊞₂ aux_decl_647 ⊤ (O n) le_top (aux_sym_10283 p N y t))
  subst hz
  linarith
end aux_sym_4249.aux_sym_1256
