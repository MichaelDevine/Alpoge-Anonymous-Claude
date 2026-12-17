module
public import Proofs.Matrix.MatrixSubmoduleEnnrealIff5
public import Proofs.Measure.MeasurePolyPrimeLt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3785
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (s : OnePoint K)

omit [Infinite K] in
private theorem le_of_nnreal_lem_90 {M' : aux_sym_3844.{0} K} (π : AuxNs368 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (t : ℝ≥0) (a : ℝ) :
    π.app Unit ((t • x).step a) ≤ (t • y).step a := by
  rw [aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_lem_33349, aux_sym_6440.aux_lem_33349]
  split_ifs <;> simp [aux_sym_6440.aux_sym_7735, h]
  split_ifs <;> simp [π.aux_sym_7875]

omit [Infinite K] in
theorem aux_le_lem_2511 {M' : aux_sym_3844.{0} K} (π : AuxNs368 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((aux_decl_664 R x).step a) ≤ (aux_decl_664 R y).step a := by
  simp only [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs <;> simp [h, π.aux_sym_7875]

theorem aux_le_lem_6644 {M' : aux_sym_3844.{0} K} (π : AuxNs368 M M') (Λ : AuxNs1460 K) (z' : OnePoint K → aux_sym_6424 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((aux_sym_4697 Λ N z s f).step a) ≤ (aux_sym_4697 Λ N z' s f).step a := by
  refine le_of_nnreal_lem_90 π (fun b => π.aux_sym_10062 _ _ rfl (fun v c => ?_) (aux_ne_zero_lem_515 _) b) _ a
  classical
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.aux_sym_196 f)).equivFin.symm v).2
  refine aux_le_lem_2511 π (le_of_nnreal_lem_90 π (hz _ ?_) _) _ c
  rwa [← hwv, AuxNs1460.aux_eq_lem_7907]

theorem lax {M' : aux_sym_3844.{0} K} (π : AuxNs368 M M') (z' : OnePoint K → aux_sym_6424 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((aux_sym_10283 p N z s).step a) ≤ (aux_sym_10283 p N z' s).step a :=
  aux_sym_6440.le_of_tendsto_nhds_lem_23 (π.app Unit).monotone (fun _ _ h => π.aux_sym_10973 h) (tendsto_nhds_lem_93 p N z s)
    (tendsto_nhds_lem_93 p N z' s) (fun f b => aux_le_lem_6644 N z s π _ z' hz f b) a

theorem sum_le_lem_50 (V : aux_sym_6424 M) : ∑ v ∈ N, aux_sym_6129 V (z v) ≤ aux_sym_6129 V (aux_sym_10283 p N z s) := by
  have h := sum_le_lem_121 p N z s V
  rwa [aux_sym_876 (aux_sym_10283 p N z s), Finset.sum_congr rfl fun v _ => aux_sym_876 (z v) V] at h

theorem eq_of_sum_lem_21 (A : AuxNs420 M) (hA : aux_sym_6129 (aux_sym_6440.aux_sym_294 A) (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 A) (z v)) :
    aux_sym_10283 p N (fun v => aux_decl_647 A ⊥ bot_le (z v)) s = aux_decl_647 A ⊥ bot_le (aux_sym_10283 p N z s) := by
  refine aux_sym_6440.aux_eq_lem_3528 (fun a => ?_)
    (by simpa only [sum_eq_lem_879, aux_eq_lem_10599, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, sub_zero] using hA)
  obtain ⟨π, hπ⟩ := aux_eq_lem_4378 A
  have e : ∀ T, aux_sym_81 A ⊥ bot_le Unit (π.app Unit T) = T := fun T => by
    obtain ⟨S, rfl⟩ := aux_surjective_lem_26 A ⊥ bot_le Unit T; rw [hπ Unit, aux_eq_lem_13057, aux_eq_lem_11287]
  rw [aux_eq_lem_6425, ← e ((aux_sym_10283 p N _ s).step a)]
  exact (aux_sym_81 A ⊥ bot_le Unit).monotone
    (lax p N _ s π z (fun v _ b => by rw [aux_eq_lem_6425, hπ Unit]; exact inf_le_left) a)

theorem le_of_sum_lem_34 {M' : aux_sym_3844.{0} K} {J : Type} (A : J → AuxNs420 M) (ρ : ∀ j, AuxNs368 (aux_sym_273 (A j) ⊥ bot_le) M')
    (aux_sym_8744 : AuxNs420 M → AuxNs420 M') (hgr : ∀ S H, aux_sym_8744 S ≤ H ↔ ∀ j, (ρ j).app Unit (aux_sym_81 (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, aux_sym_6129 (aux_sym_6440.aux_sym_294 (A j)) (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 (A j)) (z v))
    (z' : OnePoint K → aux_sym_6424 M') (hz : ∀ v a, (z' v).step a = aux_sym_8744 ((z v).step a)) (a : ℝ) :
    aux_sym_8744 ((aux_sym_10283 p N z s).step a) ≤ (aux_sym_10283 p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← aux_eq_lem_6425, ← eq_of_sum_lem_21 p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => by rw [hz, aux_eq_lem_6425]; exact (hgr _ _).1 le_rfl j) a

theorem card_lem_114 {R : ℝ} (hz : ∀ v ∈ N, (z v).AuxNs381 R) : (aux_sym_10283 p N z s).AuxNs381 (N.card * R) := by
  have hc : ∀ c : ℝ, aux_sym_10283 p N (fun _ => (aux_sym_6440.const c : aux_sym_6424 M)) s = aux_sym_6440.const (N.card * c) := fun c => by
    simpa only [aux_sym_6440.aux_eq_lem_13215, aux_eq_zero_lem_1539, Finset.sum_const, nsmul_eq_mul]
      using sum_eq_lem_288 p N (fun _ => (0 : aux_sym_6424 M)) s fun _ => c
  refine aux_sym_6440.aux_iff_lem_219.2 ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [hc, mul_neg] using aux_le_lem_2728 p N _ z s (fun v aux_sym_6589 => (aux_sym_6440.aux_iff_lem_219.1 (hz v aux_sym_6589)).1) a
  · simpa only [hc] using aux_le_lem_2728 p N z _ s (fun v aux_sym_6589 => (aux_sym_6440.aux_iff_lem_219.1 (hz v aux_sym_6589)).2) a

theorem dist_card_le_lem_2 {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).AuxNs381 R) (O : AuxNs420 M) :
    dist (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N z s)) (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, aux_sym_2804 (z v)) * √(aux_sym_3844.aux_sym_6360 O) := by
  obtain ⟨π, hπ⟩ := aux_eq_lem_5797 O
  have hd := aux_sym_6440.dist_le_lem_222 (aux_lem_14780 ⊤ O le_top (card_lem_114 p N z s hz))
    (card_lem_114 p N _ s fun v aux_sym_6589 => aux_lem_14780 ⊤ O le_top (hz v aux_sym_6589)) fun a => by
      rw [aux_eq_lem_6425, ← hπ Unit]
      exact lax p N z s π _ (fun v _ b => by rw [hπ Unit, aux_eq_lem_6425]) a
  simp only [sum_eq_lem_879, aux_eq_lem_10599, aux_sym_6440.aux_eq_lem_4633, Finset.sum_sub_distrib] at hd
  have h₂ : -∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 O) (z v) ≤ aux_sym_2804 (aux_sym_6440.aux_sym_294 O) * ∑ v ∈ N, aux_sym_2804 (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (aux_le_lem_2748 _ _)
  have hD : ∑ v ∈ N, (z v).aux_sym_181 - ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 O) (z v) - (∑ v ∈ N, (z v).aux_sym_181 -
      aux_sym_6129 (aux_sym_6440.aux_sym_294 O) (aux_sym_10283 p N z s)) ≤ (2 * ∑ v ∈ N, aux_sym_2804 (z v)) * aux_sym_2804 (aux_sym_6440.aux_sym_294 O) := by
    linarith [(le_abs_self _).trans (aux_le_lem_2748 (aux_sym_6440.aux_sym_294 O) (aux_sym_10283 p N z s)),
      mul_le_mul_of_nonneg_left (sum_le_lem_265 p N z s) (aux_sym_6881 (aux_sym_6440.aux_sym_294 O))]
  have hO : aux_sym_2804 (aux_sym_6440.aux_sym_294 O) = √(aux_sym_3844.aux_sym_6360 O) := by
    rw [← Real.sqrt_sq (aux_sym_6881 (aux_sym_6440.aux_sym_294 O)), aux_sym_6440.aux_eq_lem_10643]; rfl
  rw [← hO]
  exact hd.trans ((mul_le_mul_of_nonneg_left hD
    (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR))).trans_eq (by ring))

omit [Infinite K] in
theorem aux_lem_29105 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).aux_decl_133 A) < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_finsetSum N fun v _ => aux_sym_6440.tendsto_nhds_lem_263 (z v)).eventually
    (gt_mem_nhds (by rwa [Finset.sum_const_zero]))).exists
  exact ⟨n, hn⟩

end aux_sym_4249.aux_sym_1256.AuxNs3785
