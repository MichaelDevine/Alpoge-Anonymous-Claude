module

public import Proofs.Topology.DetTendstoEventuallyEq
import Proofs.General.AuxLeLemmas25
import Proofs.Measure.MeasurableMeasureIntegrable43

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs2858
open AuxStruct315 aux_sym_8690 aux_sym_10020
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

theorem aux_le_lem_2953 {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (aux_sym_9805 : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (aux_sym_6589 : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j - ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [aux_sym_6589 j i, aux_sym_9805 (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [aux_sym_6589 j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, aux_sym_9805 x y (g i)]

theorem aux_le_lem_6714 {L : Type*} [Lattice L] [AuxStruct315 L] (x y w : L) : √(aux_decl_247 x w) ≤ √(aux_decl_247 x y) + √(aux_decl_247 y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (aux_le_lem_7107 x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (aux_le_lem_7355 x y), Real.sq_sqrt (aux_le_lem_7355 y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (aux_decl_247 x y))) (Real.sqrt_nonneg (aux_decl_247 y w))]

variable [Infinite K]

theorem aux_le_lem_3693 {f g : ℕ} {𝔞 𝔟 : AuxNs4727 M} (ha : 𝔞.AuxNs586) (hb : 𝔟.AuxNs586) (s : OnePoint K) (z : M.F) :
    𝔞.auxDef_6051 Λ f s z - 𝔟.auxDef_6051 Λ g s z ≤ aux_sym_2804 z * √(aux_decl_247 (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨h_step_20713, ha', aux_sym_10896, -, aux_sym_741⟩ := aux_lem_477 (Λ := Λ) ha (le_max_left f g)
  obtain ⟨h_step_20252, hb', aux_sym_8738, -, aux_sym_3044⟩ := aux_lem_477 (Λ := Λ) hb (le_max_right f g)
  rw [← aux_sym_10896, ← aux_sym_8738, ← aux_sym_741, ← aux_sym_3044, aux_eq_lem_1684, ← aux_eq_lem_1029, aux_eq_lem_5225, aux_eq_lem_5225, aux_eq_lem_5225, AuxNs4727.auxDef_6051, AuxNs4727.auxDef_6051, ← sub_div,
    div_le_iff₀' (aux_lt_lem_595 Λ _), ← mul_assoc, ← aux_eq_lem_14871]
  exact AuxNs4727.aux_le_lem_2807 (det_ne_zero_lem _) _ _ ha' hb' _

def AuxNs2247 (s : OnePoint K) (z : M.F) (c : aux_sym_8690 Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.auxDef_6051 Λ f s z) ∧ ∀ x y, c x - c y ≤ aux_sym_2804 z * √(aux_decl_247 x y)

theorem aux_exists_lem_168 (s : OnePoint K) (z : M.F) : ∃ c : aux_sym_8690 Λ M → ℝ, AuxNs2247 s z c := by
  have : Nonempty (ℕ × {𝔟 : AuxNs4727 M // 𝔟.AuxNs586}) := ⟨0, _, (AuxNs4727.aux_eq_zero_lem_212 ⊥).1⟩
  obtain ⟨c, ext, aux_sym_10973⟩ := aux_le_lem_2953 (ρ := fun x y : aux_sym_8690 Λ M => aux_sym_2804 z * √(aux_decl_247 x y))
    (fun x => by rw [aux_sym_5233, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (aux_le_lem_6714 x y w) (aux_sym_6881 z)).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : AuxNs4727 M // 𝔟.AuxNs586} => gen Λ i.1 i.2.1 i.2.2) (v := fun i => i.2.1.auxDef_6051 Λ i.1 s z)
    fun i j => aux_le_lem_3693 i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), aux_sym_10973⟩

theorem tendsto_nhds_lem_213 {L : Type*} [Lattice L] [AuxStruct315 L] {c : L → ℝ} {C : ℝ}
    (aux_sym_10973 : ∀ x y, c x - c y ≤ C * √(aux_decl_247 x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => aux_decl_247 x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨aux_eq_lem_10867 x (u n) ▸ aux_sym_10973 _ _, aux_sym_10973 _ _⟩

theorem tendsto_nhds_lem_153 {L : Type*} [Lattice L] [AuxStruct315 L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => aux_decl_247 x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (aux_le_lem_3476 _ _).trans_eq (aux_eq_lem_10867 _ x)) h)

theorem tendsto_nhds_le_lem_20 {x y : aux_sym_8690 Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → AuxNs4727 M) (ha : ∀ n, (𝔞 n).AuxNs586)
    (hb : ∀ n, (𝔟 n).AuxNs586), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => aux_decl_247 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => aux_decl_247 y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb aux_sym_8270 ny using fun n : ℕ => aux_le_lem_6252 x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).aux_decl_208 (𝔟 n), ha, fun n => (ha n).aux_decl_208 (hb n), fun n => AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => aux_le_lem_7355 _ _) aux_sym_8270 lim,
    squeeze_zero (fun _ => aux_le_lem_7355 _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (aux_le_lem_9983 (aux_sym_8270 n) (ny n)).2

theorem aux_lem_15894 (x : aux_sym_8690 Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → AuxNs4727 M) (ha : ∀ n, (𝔞 n).AuxNs586),
    Tendsto (fun n => aux_decl_247 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := tendsto_nhds_le_lem_20 (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K)

theorem aux_eq_lem_13842 (z : M.F) : 𝔟.auxDef_6051 Λ 0 s z = 𝔟.aux_sym_281 (aux_sym_439 s) z := by
  simp [AuxNs4727.auxDef_6051, AuxNs1460.Q]

theorem aux_eq_lem_5163 (z : M.F) : 𝔟.auxDef_6051 (AuxNs1460.aux_sym_62 K) f s z = 𝔟.aux_sym_281 (aux_sym_439 s) z := by
  simp [AuxNs4727.auxDef_6051]

theorem aux_eq_zero_lem_809 : 𝔟.auxDef_6051 Λ f s 0 = 0 := by
  rw [AuxNs4727.auxDef_6051, aux_sym_10020.eq_zero_of_nnreal_lem, AuxNs4727.aux_lem_6402 (det_ne_zero_lem _), zero_div]

theorem aux_eq_lem_16565 (z : M.F) (a : ℝ) : 𝔟.auxDef_6051 Λ f s (z.aux_sym_366 a) = 𝔟.auxDef_6051 Λ f s z + a * 𝔟.aux_sym_332 := by
  have hQ := (aux_lt_lem_595 Λ f).ne'
  have e : Λ.Q f • z.aux_sym_366 a = (Λ.Q f • z).aux_sym_366 (Λ.Q f * a) := aux_sym_6440.ext (funext fun b => by
    rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 (Λ.aux_lt_lem_1298 f).ne', aux_sym_6440.aux_sym_10291 (Λ.aux_lt_lem_1298 f).ne', aux_sym_6440.aux_sym_3903, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [AuxNs4727.auxDef_6051, AuxNs4727.auxDef_6051, e, AuxNs4727.aux_eq_lem_2751 (det_ne_zero_lem _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem aux_le_lem_4618 {h_step_20252 : AuxNs4727 M} (h : h_step_20252 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.auxDef_6051 Λ f s z - h_step_20252.auxDef_6051 Λ f s z ≤ 𝔟.auxDef_6051 Λ f s z' - h_step_20252.auxDef_6051 Λ f s z' := by
  simp only [AuxNs4727.auxDef_6051, ← sub_div]
  refine div_le_div_of_nonneg_right (AuxNs4727.aux_le_lem_5452 (det_ne_zero_lem _) _ _ h fun a => ?_) (aux_lt_lem_595 Λ f).le
  rw [aux_sym_6440.aux_sym_10291 (Λ.aux_lt_lem_1298 f).ne', aux_sym_6440.aux_sym_10291 (Λ.aux_lt_lem_1298 f).ne']
  exact hz _

theorem aux_eq_lem_2473 : 𝔟.aux_sym_347 (aux_sym_1536 (aux_sym_439 s)) = 𝔟.aux_sym_347 (aux_sym_283 s) := by
  rcases aux_sym_6708 s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, AuxNs4727.aux_eq_lem_6979 _ _ (neg_ne_zero.2 one_ne_zero)]

theorem aux_eq_lem_328 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.auxDef_6051 (AuxNs1460.aux_sym_62 K) f s z = aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.at (AuxNs1460.aux_sym_62 K) f s)) z := by
  rw [aux_eq_lem_5163, AuxNs4727.aux_eq_lem_7861 (det_ne_zero_lem _) _ h₀ h₁, aux_eq_lem_2473, AuxNs4727.at, AuxNs1460.aux_eq_lem_8916]
end Level

namespace AuxNs2247
variable {s : OnePoint K} {z z' : M.F} {c c' : aux_sym_8690 Λ M → ℝ}

theorem tendsto_nhds_lem_8 (h : AuxNs2247 s z c) {x : aux_sym_8690 Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → AuxNs4727 M} {ha : ∀ n, (𝔞 n).AuxNs586}
    (lim : Tendsto (fun n => aux_decl_247 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).auxDef_6051 Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using tendsto_nhds_lem_213 h.2 lim

theorem aux_sym_2745 (h : AuxNs2247 s z c) (S : M.Sub Unit) : c (aux_sym_2745 Λ S) = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z := by
  rw [aux_eq_lem_1703, h.1, aux_eq_lem_13842, AuxNs4727.aux_eq_lem_1293 (det_ne_zero_lem _)]

theorem aux_sym_256 (h : AuxNs2247 s 0 c) (x : aux_sym_8690 Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := aux_lem_15894 x
  exact tendsto_nhds_unique (by simpa only [aux_eq_zero_lem_809] using h.tendsto_nhds_lem_8 lim) tendsto_const_nhds

theorem aux_sym_366 {a : ℝ} (h : AuxNs2247 s z c) (h' : AuxNs2247 s (z.aux_sym_366 a) c') (x : aux_sym_8690 Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := aux_lem_15894 x
  refine tendsto_nhds_unique (h'.tendsto_nhds_lem_8 lim) ?_
  simpa only [aux_eq_lem_16565, aux_eq_lem_5225] using (h.tendsto_nhds_lem_8 lim).add ((tendsto_nhds_lem_153 lim).const_mul a)

theorem aux_lem_30095 (h : AuxNs2247 s z c) (h' : AuxNs2247 s z' c') {x y : aux_sym_8690 Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := tendsto_nhds_le_lem_20 hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto_nhds_lem_8 lx).sub (h.tendsto_nhds_lem_8 ly)) ((h'.tendsto_nhds_lem_8 lx).sub (h'.tendsto_nhds_lem_8 ly))
    fun n => aux_le_lem_4618 _ _ _ (le n) hz

theorem aux_decl_97 {c : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M → ℝ} (h : AuxNs2247 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) : c x = aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := aux_lem_15894 x
  have aux_sym_10973 : ∀ S T : M.Sub Unit, aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z - aux_sym_6129 (aux_sym_6440.aux_sym_294 T) z ≤ aux_sym_2804 z * √(aux_decl_247 S T) := fun S T => by
    rw [aux_sym_876 _ z, aux_sym_876 _ z, ← aux_sym_6440.dist_eq_lem_60, Real.sqrt_sq dist_nonneg]
    exact dist_le_lem_5 ..
  have fib : Tendsto (fun n => aux_decl_247 (x.1 s) ((𝔞 n).at (AuxNs1460.aux_sym_62 K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => aux_le_lem_7355 _ _) (fun n => (aux_iff_lem_1894 x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendsto_nhds_lem_8 lim) ?_
  simpa only [aux_eq_lem_328 _ _ _ h₀ h₁] using tendsto_nhds_lem_213 (c := fun S => aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z) aux_sym_10973 fib
end AuxNs2247

end AuxNs2858
end aux_sym_10033
end aux_sym_4249
