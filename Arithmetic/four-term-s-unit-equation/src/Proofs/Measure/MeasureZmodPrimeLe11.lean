module

public import Proofs.Measure.MeasurePolyMatrixLe
public import Proofs.Measure.MeasurePolyZmodEq3
public import Proofs.Measure.MeasureMatrixFilterDefs3
import Proofs.Matrix.MatrixDetZmodEq5
import Proofs.Matrix.MatrixZmodPrime3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

section h_step_8455
open aux_sym_4249.aux_sym_1256 aux_sym_10020
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem dist_sum_le_of_nnreal_lem_2 (hM : M.aux_sym_127 = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → aux_sym_6424 M) (h0 : ∀ v, (a v).aux_sym_181 = 0 ∧ (r v).aux_sym_181 = 0 ∧ (q v).aux_sym_181 = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (aux_sym_10020.aux_sym_2804 (aux_sym_10283 p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • aux_sym_10283 p N' q v) * aux_sym_10020.aux_sym_2804 (aux_sym_10283 p N' q s) +
        ∑ t ∈ N', aux_sym_10020.aux_sym_6129 (q t) (r v)) -
      aux_sym_10020.aux_sym_2804 (aux_sym_10283 p N' q s) * (∑ t ∈ N', aux_sym_10020.aux_sym_2804 (q t) - aux_sym_10020.aux_sym_2804 (aux_sym_10283 p N' q s)) ≤
    aux_sym_10020.aux_sym_6129 (aux_sym_10283 p N (fun v => a v ⊞₂ r v) s) (aux_sym_10283 p N' q s) := by
  have hg := aux_lem_17755 p N' q
  have hh := aux_lem_17755 p N fun v => a v ⊞₂ r v
  have h_step_54981 : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have h_step_12211 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := aux_sym_10033.AuxNs4528.aux_le_lem_412 (aux_sym_48 p N' q) (aux_sym_48 p N fun v => a v ⊞₂ r v) s
  rw [aux_eq_lem_14502, aux_eq_lem_14502] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [aux_sym_10020 X] (x y : X), aux_sym_10020.aux_sym_6129 x y = aux_sym_10020.aux_sym_6129 y x := fun x y => by
    unfold aux_sym_10020.aux_sym_6129; rw [dist_comm]; ring
  have self : ∀ x : aux_sym_3096 p M, aux_sym_10020.aux_sym_6129 x x = aux_sym_10020.aux_sym_2804 x ^ 2 := fun x => by unfold aux_sym_10020.aux_sym_6129; simp
  rw [← aux_eq_lem_12179]
  have aux_sym_4448 : (aux_sym_48 p N' q).aux_sym_92 ≤ aux_sym_10020.aux_sym_2804 (aux_sym_48 p N' q) * (∑ t ∈ N', aux_sym_10020.aux_sym_2804 (q t) - aux_sym_10020.aux_sym_2804 (aux_sym_48 p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', aux_sym_10033.AuxNs4528.aux_sym_281 t (q t) (aux_sym_48 p N' q) ≤ ∑ t ∈ N', aux_sym_10020.aux_sym_2804 (aux_sym_48 p N' q) * aux_sym_10020.aux_sym_2804 (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := aux_sym_10033.AuxNs4528.dist_le_lem_345 (aux_sym_48 p N' q) t (q t) 0
        rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_1836] at this
        unfold aux_sym_10020.aux_sym_2804 at *
        linarith
    unfold aux_sym_10033.AuxNs4528.AuxNs6552 at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have aux_sym_6589 : ∀ v ∈ N, aux_sym_10020.aux_sym_2804 (aux_sym_48 p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • aux_sym_10283 p N' q v) * aux_sym_10020.aux_sym_2804 (aux_sym_48 p N' q) +
      ∑ t ∈ N', aux_sym_10020.aux_sym_6129 (q t) (r v) ≤ aux_sym_10033.AuxNs4528.aux_sym_281 v (a v ⊞₂ r v) (aux_sym_48 p N' q) := fun v aux_sym_6589 => by
    have c₁ := le_of_nnreal_card_lem p N' q (by omega) (Finset.disjoint_left.1 hd aux_sym_6589) ξ hξ h_step_12211 (aux_sym_48 p N' q)
    have c₂ := aux_sym_10033.AuxNs4528.dist_le_lem_345 (aux_sym_48 p N' q) v (ξ⁻¹ • aux_sym_10283 p N' q v) (a v)
    have c₃ := aux_sym_10033.AuxNs4528.aux_le_lem_10053 (aux_sym_48 p N' q) v (a v) (r v)
    have c₄ := hg.le (aux_sym_10033.AuxNs4528.aux_sym_2745 _ (r v)) (by unfold aux_sym_10033.AuxNs4528.AuxNs1207; rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_167]; simp)
    rw [aux_sym_10033.AuxNs4528.sum_eq_lem_863] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum aux_sym_6589
  unfold aux_sym_10033.AuxNs4528.AuxNs6552 at h₁
  rw [comm (aux_sym_10283 p N _ s)]
  linarith

open Classical in
theorem aux_le_lem_6351 (hM : M.aux_sym_127 = 1) (s t u : OnePoint K) (hst : s ≠ t) (aux_sym_10045 : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → aux_sym_6424 M) : aux_sym_10020.aux_sym_2804 (aux_sym_10283 p {s, t, u} z s) ^ 2 ≤
      aux_sym_10020.aux_sym_6129 (z s) (aux_sym_10283 p {s, t, u} z s) + aux_sym_10020.aux_sym_6129 (z t ⊞₂ z u) (aux_sym_10283 p {s, t, u} z s) := by
  have hh := aux_lem_17755 p {s, t, u} z
  have e := hh.eq
  unfold aux_sym_10033.AuxNs4528.AuxNs6552 at e
  rw [Finset.sum_insert (by simp [hst, aux_sym_10045]), Finset.sum_pair htu] at e
  have h₁ := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_48 p {s, t, u} z) s (z s)
  have h₂ := aux_sym_1955 p htu (z t) (z u) hh.fin
  have h₃ := aux_sym_10033.AuxNs4528.aux_le_lem_412 (aux_sym_48 p {s, t, u} z) (aux_sym_10033.AuxNs4528.aux_sym_2745 _ (z t ⊞₂ z u)) s
  rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, aux_eq_lem_14502] at h₃
  rw [aux_eq_lem_14502] at h₁
  have comm : aux_sym_10020.aux_sym_6129 (aux_sym_10283 p {s, t, u} z s) (z t ⊞₂ z u) = aux_sym_10020.aux_sym_6129 (z t ⊞₂ z u) (aux_sym_10283 p {s, t, u} z s) := by
    unfold aux_sym_10020.aux_sym_6129; rw [dist_comm]; ring
  rw [← aux_eq_lem_12179]
  linarith

open Classical in
noncomputable def aux_sym_9805 (x y z : aux_sym_6424 M) : aux_sym_6424 M :=
  aux_sym_10283 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem aux_eq_lem_2521 (x y z : aux_sym_6424 M) : aux_sym_10020.aux_sym_2804 (aux_sym_9805 p x y z) = aux_sym_10020.aux_sym_2804 (aux_sym_9805 p y x z) :=
  AuxNs968.aux_eq_lem_6521 (by simp) (by simp) (by simp) _
theorem aux_eq_lem_756 (x y z : aux_sym_6424 M) : aux_sym_10020.aux_sym_2804 (aux_sym_9805 p x y z) = aux_sym_10020.aux_sym_2804 (aux_sym_9805 p x z y) :=
  AuxNs968.aux_eq_lem_8797 (by simp) (by simp) (by simp) _
end h_step_8455

open aux_sym_4249.aux_sym_1256 aux_sym_10020 in
theorem aux_le_lem_9006 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : aux_sym_3844.{0} K} (hM : M.aux_sym_127 = 1)
    (z : Fin 4 → Fin 4 → aux_sym_6424 M) (hz : ∀ i j, z i j = z j i) :
    aux_sym_10020.aux_sym_2804 (aux_sym_9805 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + aux_sym_10020.aux_sym_2804 (aux_sym_9805 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      aux_sym_10020.aux_sym_2804 (aux_sym_9805 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + aux_sym_10020.aux_sym_2804 (aux_sym_9805 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (aux_sym_10020.aux_sym_2804 (z 0 1 ⊞₂ z 2 3) ^ 2 + aux_sym_10020.aux_sym_2804 (z 0 2 ⊞₂ z 1 3) ^ 2 + aux_sym_10020.aux_sym_2804 (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (aux_sym_10020.aux_sym_2804 (z 0 1) ^ 2 + aux_sym_10020.aux_sym_2804 (z 0 2) ^ 2 + aux_sym_10020.aux_sym_2804 (z 0 3) ^ 2 + aux_sym_10020.aux_sym_2804 (z 1 2) ^ 2 +
        aux_sym_10020.aux_sym_2804 (z 1 3) ^ 2 + aux_sym_10020.aux_sym_2804 (z 2 3) ^ 2) ≤
    aux_sym_10020.aux_sym_2804 (aux_sym_9805 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → aux_sym_6424 M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := AuxNs968.zmod_sum_le_lem_8 (aux_sym_9805 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [AuxNs968.zmod_sum_eq_lem_6, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, aux_eq_lem_756 2 (z 0 1) (z 1 2), aux_eq_lem_756 2 (z 0 2),
    aux_eq_lem_2521 2 (z 0 2) (z 2 3), aux_eq_lem_2521 2 (z 0 3), aux_eq_lem_756 2 (z 1 3), aux_eq_lem_2521 2 (z 1 3)]
  linarith

end aux_sym_4249.AuxNs1028
