module

public import Proofs.Measure.MeasurePolyFilterLe3
public import Proofs.Measure.MeasurePolyPrimeLe
import Proofs.Measure.MeasurePolyTendsto2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev aux_sym_3096 (M : aux_sym_3844.{0} K) := AuxNs4528 (AuxNs1460.aux_decl_111 K p) M
def aux_sym_48 (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) : aux_sym_3096 p M :=
  haveI : Nonempty (aux_sym_3096 p M) := ⟨0⟩
  limUnder atTop fun f => ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • (auxDef_3380 (AuxNs1460.aux_decl_111 K p) N z f).aux_sym_228.auxDef_782 (AuxNs1460.aux_decl_111 K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → aux_sym_6424 M)
omit [Infinite K] in
private theorem tendsto_nhds_lem_99 (v : OnePoint K) : Tendsto (AuxNs2833.aux_sym_5829 (AuxNs1460.aux_decl_111 K p) · (z v)) atTop (𝓝 (z v)) :=
  AuxNs2833.tendsto_nhds_lem_99 _ (Fact.out : p.Prime).one_lt _
theorem tendsto_nhds_lem_91 : Tendsto (fun f => ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ •
    (auxDef_3380 (AuxNs1460.aux_decl_111 K p) N z f).aux_sym_228.auxDef_782 (AuxNs1460.aux_decl_111 K p) f) atTop (𝓝 (aux_sym_48 p N z)) :=
  haveI := aux_sym_6440.aux_lem_277 (L := aux_sym_8690 (AuxNs1460.aux_decl_111 K p) M)
  haveI : Nonempty (aux_sym_3096 p M) := ⟨0⟩
  (aux_sym_10033.AuxNs2833.of_tendsto_nhds_lem_8 (AuxNs2833.aux_lem_16205 _ N z) fun v _ => tendsto_nhds_lem_99 p z v).tendsto_limUnder
theorem aux_eq_lem_14502 (s : OnePoint K) : (aux_sym_48 p N z).aux_sym_347 s = aux_sym_10283 p N z s := by
  have aux_sym_10973 := aux_sym_6440.aux_lem_22837 (aux_sym_8690.ev (Λ := AuxNs1460.aux_decl_111 K p) (M := M) s) (aux_sym_8690.aux_sym_4922 s) (aux_sym_8690.aux_eq_lem_975 s)
  exact tendsto_nhds_unique (((aux_sym_10973.continuous.tendsto _).comp (tendsto_nhds_lem_91 p N z)).congr fun f =>
    AuxNs2833.aux_eq_lem_13192 _ N z f s) (tendsto_nhds_lem_93 p N z s)
theorem aux_lem_17755 : AuxNs4528.AuxNs3240 N z (aux_sym_48 p N z) :=
  aux_sym_10033.AuxNs2833.of_tendsto_nhds_lem_15 (AuxNs2833.aux_lem_16205 _ N z) (fun v _ => tendsto_nhds_lem_99 p z v) (tendsto_nhds_lem_91 p N z)
theorem aux_eq_lem_12179 (s : OnePoint K) : aux_sym_2804 (aux_sym_48 p N z) = aux_sym_2804 (aux_sym_10283 p N z s) := by rw [← aux_eq_lem_14502, AuxNs4528.aux_eq_lem_8989]
theorem aux_eq_lem_16667 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    aux_sym_48 p {a, b} z = AuxNs4528.aux_sym_2745 _ (z a ⊞₂ z b) :=
  AuxNs4528.aux_eq_lem_763 _ _ fun s => by rw [aux_eq_lem_14502, aux_eq_lem_6162 p z s h, AuxNs4528.aux_eq_lem_12057]
theorem aux_sym_1955 {a b : OnePoint K} (h : a ≠ b) (x y : aux_sym_6424 M) {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) :
    AuxNs4528.aux_sym_281 a x ξ + AuxNs4528.aux_sym_281 b y ξ - ξ.aux_sym_92 ≤ aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 _ (x ⊞₂ y)) := by
  classical
  have := (aux_lem_17755 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [aux_eq_lem_16667 p _ h, AuxNs4528.AuxNs6552, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem aux_eq_lem_4104 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    aux_sym_48 p N (fun v => aux_sym_3844.aux_decl_926 φ hφ (z v)) = (aux_sym_48 p N z).hom φ hφ :=
  AuxNs4528.aux_eq_lem_763 _ _ fun s => by rw [aux_eq_lem_14502, aux_eq_lem_12801, AuxNs4528.aux_eq_lem_14799, aux_eq_lem_14502]
theorem sum_eq_of_nnreal_lem_7 {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    aux_sym_48 p N (fun v => z v ⊞₂ a v • n) = aux_sym_48 p N z ⊞₂ AuxNs4528.aux_sym_2745 _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', aux_sym_6129 (aux_sym_10283 p N z s) m = aux_sym_6129 (aux_sym_10283 p N z s') m := fun s s' => by
    have sum := aux_eq_lem_14450 p N (fun v => z v ⊞₂ a v • n) s s'
    rw [sum_eq_of_nnreal_lem_13 p N z s hn hk, sum_eq_of_nnreal_lem_13 p N z s' hn hk] at sum
    have := aux_eq_lem_15214 (aux_sym_10283 p N z s) m
    rw [sum, aux_eq_lem_15214, aux_eq_lem_14450 p N z s s'] at this
    linarith
  refine AuxNs4528.aux_eq_lem_763 _ _ fun s => ?_
  have aux_sym_7162 := (aux_sym_48 p N z).tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 _ m)
  simp only [aux_eq_lem_14502, AuxNs4528.aux_eq_lem_12057, const _ s] at aux_sym_7162
  rw [AuxNs4528.aux_eq_lem_11007, aux_eq_lem_14502, aux_eq_lem_14502, AuxNs4528.aux_eq_lem_12057, sum_eq_of_nnreal_lem_13 p N z s hn hk]
  rw [aux_eq_lem_14502, AuxNs4528.aux_eq_lem_12057]
  exact (tendsto_nhds_unique tendsto_const_nhds aux_sym_7162).le

theorem le_of_nnreal_card_lem (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : aux_sym_3096 p M) : aux_sym_6129 (aux_sym_48 p N z) η / ξ ≤ AuxNs4528.aux_sym_281 s (ξ⁻¹ • aux_sym_10283 p N z s) η :=
  AuxNs2833.le_of_tendsto_nhds_lem_22 _ N z (tendsto_nhds_lem_91 p N z) h2 hs (tendsto_nhds_lem_93 p N z s) hξ h0 η
private theorem nnreal_card_le_lem_4 (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : aux_sym_3096 p M) :
    aux_sym_6129 (aux_sym_48 p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ AuxNs4528.aux_sym_281 s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • aux_sym_10283 p N z s) η :=
  le_of_nnreal_card_lem p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem dist_le_lem_178 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') :
    dist ((aux_sym_48 p N z).aux_sym_10573 d) (aux_sym_48 p N fun v => d.aux_sym_4638 (z v)) ^ 2 ≤
      aux_sym_2804 (aux_sym_48 p N fun v => d.aux_sym_4638 (z v)) ^ 2 - aux_sym_2804 (aux_sym_48 p N z) ^ 2 := by
  have H := aux_lem_17755 p N z
  obtain ⟨fin, deg⟩ := AuxNs4528.aux_le_lem_5020 N z d H.fin
  have aux_sym_9212 := (aux_lem_17755 p N fun v => d.aux_sym_4638 (z v)).aux_sym_9212 fin
  rw [(AuxNs4528.aux_le_lem_4075 _ (aux_sym_48 p N z) d).2] at aux_sym_9212
  linarith [H.eq]
private theorem card_le_lem_348 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : aux_sym_2804 (aux_sym_48 p N z) ^ 2 - (N.card - 2) * (aux_sym_2804 (aux_sym_48 p N z) *
      (aux_sym_2804 (aux_sym_48 p N fun v => d.aux_sym_4638 (z v)) - aux_sym_2804 (aux_sym_48 p N z))) ≤
        aux_sym_6129 (d.aux_sym_4638 (aux_sym_10283 p N z s)) (((aux_sym_48 p N z).aux_sym_10573 d).aux_sym_347 s) := by
  classical
  have H := aux_lem_17755 p N z
  have aux_sym_1771 := nnreal_card_le_lem_4 p N z h3 hs (aux_sym_48 p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := AuxNs4528.aux_le_lem_5020 (insert s N) (Function.update z s (κ⁻¹ • aux_sym_10283 p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • aux_sym_10283 p N z s) v = z v := fun v aux_sym_6589 =>
    Function.update_of_ne (ne_of_mem_of_not_mem aux_sym_6589 hs) _ _
  rw [aux_sym_10033.AuxNs2833.aux_eq_lem_1580 hs off, aux_sym_10033.AuxNs2833.aux_eq_lem_1580 hs fun v aux_sym_6589 => congrArg d.aux_sym_4638 (off v aux_sym_6589), Function.update_self,
    H.eq] at deg
  have le := ((aux_lem_17755 p N fun v => d.aux_sym_4638 (z v)).le _ fin).trans ((le_abs_self _).trans (aux_le_lem_2748 ..))
  have fib := ((aux_sym_48 p N z).aux_sym_10573 d).aux_le_lem_9326 s (d.aux_sym_4638 (κ⁻¹ • aux_sym_10283 p N z s))
  rw [(AuxNs4528.aux_le_lem_4075 _ (aux_sym_48 p N z) d).2] at le
  rw [d.eq_of_nnreal_lem_300, aux_sym_1725, NNReal.coe_inv, ← div_eq_inv_mul, ← d.eq_of_nnreal_lem_300] at fib
  rw [aux_sym_2604] at aux_sym_1771
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem of_card_lem_61 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := aux_sym_2804 (aux_sym_10283 p N z s)
    let S' := aux_sym_2804 (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s)
    dist (d.aux_sym_4638 (aux_sym_10283 p N z s)) (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := card_le_lem_348 p N z d h3 hs
  have aux_sym_5632 := dist_le_lem_178 p N z d
  rw [aux_eq_lem_12179 p N z s, aux_eq_lem_12179 p N _ s] at key aux_sym_5632
  refine (dist_triangle _ (((aux_sym_48 p N z).aux_sym_10573 d).aux_sym_347 s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [dist_lem, d.aux_eq_lem_13179, AuxNs4528.aux_eq_lem_8989, (AuxNs4528.aux_le_lem_4075 _ (aux_sym_48 p N z) d).2, aux_eq_lem_12179 p N z s]
    linarith
  · rw [← aux_eq_lem_14502]
    exact (pow_le_pow_left₀ dist_nonneg (AuxNs4528.dist_le_lem_139 ..) 2).trans aux_sym_5632
theorem eq_of_card_lem_13 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : aux_sym_2804 (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s) ≤ aux_sym_2804 (aux_sym_10283 p N z s)) :
    d.aux_sym_4638 (aux_sym_10283 p N z s) = aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s := by
  have h₁ := of_card_lem_61 p N z d h3 hs
  have h₂ := le_antisymm h (aux_le_lem_10288 p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end aux_sym_4249.aux_sym_1256
