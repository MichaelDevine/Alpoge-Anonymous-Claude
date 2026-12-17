module
public import Proofs.Measure.MeasurePolyFilterLe7
public import Proofs.Measure.MeasurePolyPrimeLt
import Proofs.Measure.MeasurePolyTendsto5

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
theorem tendsto_nhds_lem_91 : Tendsto (fun f => ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ •
    (auxDef_3380 (AuxNs1460.aux_decl_111 K p) N z f).aux_sym_228.auxDef_782 (AuxNs1460.aux_decl_111 K p) f) atTop (𝓝 (aux_sym_48 p N z)) :=
  (aux_sym_4249.aux_sym_10033.AuxNs2833.of_tendsto_nhds_lem_8 (fun f => AuxNs2833.aux_lem_16205 _ N z f)
    fun v _ => AuxNs2833.tendsto_nhds_lem_99 _ (Fact.out : p.Prime).one_lt (z v)).tendsto_limUnder
theorem aux_eq_lem_14502 (s : OnePoint K) : (aux_sym_48 p N z).aux_sym_347 s = aux_sym_10283 p N z s := by
  have hf : LipschitzWith 1 (fun ξ : aux_sym_3096 p M => ξ.aux_sym_347 s) := LipschitzWith.mk_one fun ξ η => AuxNs4528.dist_le_lem_139 ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (tendsto_nhds_lem_91 p N z)).congr
    fun f => AuxNs2833.aux_eq_lem_13192 _ N z f s) (tendsto_nhds_lem_93 p N z s)
theorem aux_lem_17755 : AuxNs4528.AuxNs3240 N z (aux_sym_48 p N z) :=
  aux_sym_4249.aux_sym_10033.AuxNs2833.of_tendsto_nhds_lem_15 (fun f => AuxNs2833.aux_lem_16205 _ N z f)
    (fun v _ => AuxNs2833.tendsto_nhds_lem_99 _ (Fact.out : p.Prime).one_lt (z v)) (tendsto_nhds_lem_91 p N z)
theorem aux_eq_lem_12179 (s : OnePoint K) : aux_sym_2804 (aux_sym_48 p N z) = aux_sym_2804 (aux_sym_10283 p N z s) := by
  rw [← aux_eq_lem_14502 p N z s, AuxNs4528.aux_eq_lem_8989]
theorem aux_eq_lem_16667 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    aux_sym_48 p {a, b} z = AuxNs4528.aux_sym_2745 _ (z a ⊞₂ z b) :=
  AuxNs4528.aux_eq_lem_763 _ _ fun s => by rw [aux_eq_lem_14502, aux_eq_lem_6162 p z s h, AuxNs4528.aux_eq_lem_12057]
theorem aux_sym_1955 {a b : OnePoint K} (h : a ≠ b) (x y : aux_sym_6424 M) {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) :
    AuxNs4528.aux_sym_281 a x ξ + AuxNs4528.aux_sym_281 b y ξ - ξ.aux_sym_92 ≤ aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 _ (x ⊞₂ y)) := by
  classical
  have H := (aux_lem_17755 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [aux_eq_lem_16667 p _ h] at H
  simpa [AuxNs4528.AuxNs6552, Finset.sum_pair h, h.symm] using H
theorem aux_eq_lem_4104 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    aux_sym_48 p N (fun v => aux_sym_3844.aux_decl_926 φ hφ (z v)) = (aux_sym_48 p N z).hom φ hφ :=
  AuxNs4528.aux_eq_lem_763 _ _ fun s => by rw [aux_eq_lem_14502, aux_eq_lem_12801, AuxNs4528.aux_eq_lem_14799, aux_eq_lem_14502]
theorem sum_eq_of_nnreal_lem_7 {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    aux_sym_48 p N (fun v => z v ⊞₂ a v • n) = aux_sym_48 p N z ⊞₂ AuxNs4528.aux_sym_2745 _ ((∑ v ∈ N, a v) • n) := by
  have aux_sym_10764 : ∑ v ∈ N, aux_sym_6129 (z v) n ≤ aux_sym_6129 (aux_sym_48 p N z) (AuxNs4528.aux_sym_2745 _ n) := by
    rw [aux_sym_876, ← AuxNs4528.sum_eq_lem_863]; exact (aux_lem_17755 p N z).le _ (by simp [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167])
  refine AuxNs4528.aux_eq_lem_763 _ _ fun s => ?_
  rw [AuxNs4528.aux_eq_lem_11007 _ _ s ?_, aux_eq_lem_14502, aux_eq_lem_14502, AuxNs4528.aux_eq_lem_12057, sum_eq_of_nnreal_lem_13 p N z s hn hk a]
  rw [AuxNs4528.aux_eq_lem_12057, aux_eq_lem_14502, AuxNs4528.eq_of_nnreal_lem_331, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ aux_sym_10764) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v aux_sym_6589 => (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 hn).1 (hk v aux_sym_6589))
  linarith [sum_le_lem_121 p N z s n', aux_sym_6440.aux_sym_9799.aux_le_lem_6218 hn (aux_sym_10283 p N z s)]

theorem le_of_nnreal_card_lem (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : aux_sym_3096 p M) : aux_sym_6129 (aux_sym_48 p N z) η / ξ ≤ AuxNs4528.aux_sym_281 s (ξ⁻¹ • aux_sym_10283 p N z s) η :=
  AuxNs2833.le_of_tendsto_nhds_lem_22 _ N z (tendsto_nhds_lem_91 p N z) h2 hs (tendsto_nhds_lem_93 p N z s) hξ h0 η
theorem dist_le_lem_178 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') :
    dist ((aux_sym_48 p N z).aux_sym_10573 d) (aux_sym_48 p N fun v => d.aux_sym_4638 (z v)) ^ 2 ≤
      aux_sym_2804 (aux_sym_48 p N fun v => d.aux_sym_4638 (z v)) ^ 2 - aux_sym_2804 (aux_sym_48 p N z) ^ 2 := by
  have H := aux_lem_17755 p N z
  obtain ⟨hfin, aux_sym_8921⟩ := AuxNs4528.aux_le_lem_5020 N z d H.fin
  have hs := (aux_lem_17755 p N fun v => d.aux_sym_4638 (z v)).aux_sym_9212 hfin
  rw [(AuxNs4528.aux_le_lem_4075 (aux_sym_48 p N z) (aux_sym_48 p N z) d).2] at hs
  linarith [H.eq]
private theorem card_le_lem_409 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : aux_sym_2804 (aux_sym_48 p N z) ^ 2 - (N.card - 2) * (aux_sym_2804 (aux_sym_48 p N z) *
      (aux_sym_2804 (aux_sym_48 p N fun v => d.aux_sym_4638 (z v)) - aux_sym_2804 (aux_sym_48 p N z))) ≤
        aux_sym_6129 (d.aux_sym_4638 (aux_sym_10283 p N z s)) (((aux_sym_48 p N z).aux_sym_10573 d).aux_sym_347 s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have aux_sym_1771 := le_of_nnreal_card_lem p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (aux_sym_48 p N z)
  rw [aux_sym_2604, div_le_iff₀ hcpos] at aux_sym_1771
  have e : ∀ v ∈ N, Function.update z s (c⁻¹ • aux_sym_10283 p N z s) v = z v := fun v aux_sym_6589 =>
    Function.update_of_ne (by rintro rfl; exact hs aux_sym_6589) _ _
  have H := aux_lem_17755 p N z
  have D1 := aux_sym_4249.aux_sym_10033.AuxNs2833.aux_eq_lem_1580 hs e (aux_sym_48 p N z)
  obtain ⟨hfin, aux_sym_8921⟩ := AuxNs4528.aux_le_lem_5020 (insert s N) (Function.update z s (c⁻¹ • aux_sym_10283 p N z s)) d H.fin
  have D2 := aux_sym_4249.aux_sym_10033.AuxNs2833.aux_eq_lem_1580 hs (fun v aux_sym_6589 => congrArg d.aux_sym_4638 (e v aux_sym_6589)) ((aux_sym_48 p N z).aux_sym_10573 d)
  simp only [Function.update_self] at D1 D2
  have cf := AuxNs4528.aux_le_lem_9326 (ξ := (aux_sym_48 p N z).aux_sym_10573 d) (s := s) (z := d.aux_sym_4638 (c⁻¹ • aux_sym_10283 p N z s))
  rw [d.eq_of_nnreal_lem_300, aux_sym_1725, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (aux_lem_17755 p N fun v => d.aux_sym_4638 (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (aux_le_lem_2748 ((aux_sym_48 p N z).aux_sym_10573 d) (aux_sym_48 p N fun v => d.aux_sym_4638 (z v)))
  rw [(AuxNs4528.aux_le_lem_4075 (aux_sym_48 p N z) (aux_sym_48 p N z) d).2] at hcs
  rw [d.eq_of_nnreal_lem_300] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
theorem of_card_lem_61 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := aux_sym_2804 (aux_sym_10283 p N z s)
    let S' := aux_sym_2804 (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s)
    dist (d.aux_sym_4638 (aux_sym_10283 p N z s)) (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have hip := card_le_lem_409 p N z d h3 hs
  have h2 := dist_le_lem_178 p N z d
  rw [aux_eq_lem_12179 p N z s, aux_eq_lem_12179 p N _ s] at hip h2
  have h1 : dist (d.aux_sym_4638 (aux_sym_10283 p N z s)) (((aux_sym_48 p N z).aux_sym_10573 d).aux_sym_347 s) ^ 2 ≤ 2 * (N.card - 2) * (S * (S' - S)) := by
    rw [dist_lem, d.aux_eq_lem_13179, AuxNs4528.aux_eq_lem_8989, (AuxNs4528.aux_le_lem_4075 (aux_sym_48 p N z) (aux_sym_48 p N z) d).2, aux_eq_lem_12179 p N z s]
    linarith
  refine (dist_triangle _ _ _).trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt h1)) ?_)
  rw [← aux_eq_lem_14502]
  exact (AuxNs4528.dist_le_lem_139 _ _ s).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
theorem eq_of_card_lem_13 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : aux_sym_2804 (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s) ≤ aux_sym_2804 (aux_sym_10283 p N z s)) :
    d.aux_sym_4638 (aux_sym_10283 p N z s) = aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s := by
  have he : aux_sym_2804 (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s) = aux_sym_2804 (aux_sym_10283 p N z s) := le_antisymm h (aux_le_lem_10288 p N z s d s)
  simpa [he] using of_card_lem_61 p N z d h3 hs
end aux_sym_4249.aux_sym_1256
