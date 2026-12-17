module

public import Proofs.Matrix.MatrixSubmoduleEnnrealIff2
public import Proofs.Measure.MeasurePolyPrimeLe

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
theorem aux_le_lem_2511 {M' : aux_sym_3844.{0} K} (π : AuxNs368 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((aux_decl_664 R x).step a) ≤ (aux_decl_664 R y).step a := by
  simp only [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs
  exacts [le_top, h _, (π.aux_sym_7875 Unit).le]

theorem aux_le_lem_6644 {M' : aux_sym_3844.{0} K} (π : AuxNs368 M M') (Λ : AuxNs1460 K) (z' : OnePoint K → aux_sym_6424 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((aux_sym_4697 Λ N z s f).step a) ≤ (aux_sym_4697 Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.aux_lt_lem_1298 f).ne'
  rw [aux_sym_4697, aux_sym_4697, aux_sym_6440.aux_sym_10291 (inv_ne_zero hQ), aux_sym_6440.aux_sym_10291 (inv_ne_zero hQ)]
  refine π.aux_sym_10062 (auxDef_3380 Λ N z f) (auxDef_3380 Λ N z' f) rfl (fun v b => ?_) (aux_ne_zero_lem_515 _) _
  refine aux_le_lem_2511 π (fun c => ?_) _ b
  rw [aux_sym_6440.aux_sym_10291 hQ, aux_sym_6440.aux_sym_10291 hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, AuxNs1460.aux_eq_lem_7907]

theorem lax {M' : aux_sym_3844.{0} K} (π : AuxNs368 M M') (z' : OnePoint K → aux_sym_6424 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((aux_sym_10283 p N z s).step a) ≤ (aux_sym_10283 p N z' s).step a :=
  aux_sym_6440.le_of_tendsto_nhds_lem_23 (π.app Unit).mono (fun _ _ h => π.aux_sym_10973 h) (tendsto_nhds_lem_93 p N z s) (tendsto_nhds_lem_93 p N z' s)
    (aux_le_lem_6644 N z s π _ z' hz) a

theorem sum_le_lem_50 (V : aux_sym_6424 M) : ∑ v ∈ N, aux_sym_6129 V (z v) ≤ aux_sym_6129 V (aux_sym_10283 p N z s) := by
  simpa only [aux_sym_876 V] using sum_le_lem_121 p N z s V

theorem eq_of_sum_lem_21 (A : AuxNs420 M) (hA : aux_sym_6129 (aux_sym_6440.aux_sym_294 A) (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 A) (z v)) :
    aux_sym_10283 p N (fun v => aux_decl_647 A ⊥ bot_le (z v)) s = aux_decl_647 A ⊥ bot_le (aux_sym_10283 p N z s) := by
  obtain ⟨π, hπ⟩ := aux_eq_lem_4378 A
  refine aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) ?_
  · have := lax p N (fun v => aux_decl_647 A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [aux_eq_lem_6425, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := aux_surjective_lem_26 A ⊥ bot_le Unit ((aux_sym_10283 p N (fun v => aux_decl_647 A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, aux_eq_lem_13057] at this
    rw [← hT, ← aux_eq_lem_11287]
    exact (aux_sym_81 A ⊥ bot_le Unit).mono this
  · simpa only [sum_eq_lem_879, aux_eq_lem_10599, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, sub_zero] using hA

theorem le_of_sum_lem_34 {M' : aux_sym_3844.{0} K} {J : Type} (A : J → AuxNs420 M) (ρ : ∀ j, AuxNs368 (aux_sym_273 (A j) ⊥ bot_le) M')
    (aux_sym_8744 : AuxNs420 M → AuxNs420 M') (hgr : ∀ S H, aux_sym_8744 S ≤ H ↔ ∀ j, (ρ j).app Unit (aux_sym_81 (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, aux_sym_6129 (aux_sym_6440.aux_sym_294 (A j)) (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 (A j)) (z v))
    (z' : OnePoint K → aux_sym_6424 M') (hz : ∀ v a, (z' v).step a = aux_sym_8744 ((z v).step a)) (a : ℝ) :
    aux_sym_8744 ((aux_sym_10283 p N z s).step a) ≤ (aux_sym_10283 p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← aux_eq_lem_6425, ← eq_of_sum_lem_21 p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem card_lem_114 {R : ℝ} (hz : ∀ v ∈ N, (z v).AuxNs381 R) : (aux_sym_10283 p N z s).AuxNs381 (N.card * R) := by
  have const : ∀ c : ℝ, aux_sym_10283 p N (fun _ => (aux_sym_6440.const c : aux_sym_6424 M)) s = aux_sym_6440.const (N.card * c) := fun c => by
    have := sum_eq_lem_288 p N (fun _ => (0 : aux_sym_6424 M)) s fun _ => c
    simpa only [aux_eq_zero_lem_1539, aux_sym_6440.aux_eq_lem_13215, Finset.sum_const, nsmul_eq_mul] using this
  refine aux_sym_6440.aux_iff_lem_219.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact aux_le_lem_2728 p N _ _ s (fun v aux_sym_6589 => (aux_sym_6440.aux_iff_lem_219.1 (hz v aux_sym_6589)).1) a
  · rw [← const]
    exact aux_le_lem_2728 p N _ _ s (fun v aux_sym_6589 => (aux_sym_6440.aux_iff_lem_219.1 (hz v aux_sym_6589)).2) a

theorem dist_card_le_lem_2 {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).AuxNs381 R) (O : AuxNs420 M) :
    dist (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N z s)) (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, aux_sym_2804 (z v)) * √(aux_sym_3844.aux_sym_6360 O) := by
  obtain ⟨π, hπ⟩ := aux_eq_lem_5797 O
  have le := lax p N z s π (fun v => aux_decl_647 ⊤ O le_top (z v)) fun v _ a => by rw [hπ, aux_eq_lem_6425]
  rw [hπ] at le
  refine (aux_sym_6440.dist_le_lem_222 (aux_lem_14780 _ _ _ (card_lem_114 p N z s hz))
    (card_lem_114 p N _ s fun v aux_sym_6589 => aux_lem_14780 _ _ _ (hz v aux_sym_6589)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_step_47800 : aux_sym_2804 (aux_sym_6440.aux_sym_294 O) = √(aux_sym_3844.aux_sym_6360 O) := by
    rw [← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_6440.aux_eq_lem_10643, Real.sqrt_sq (aux_sym_6881 _)]
  have h₁ : aux_sym_6129 (aux_sym_6440.aux_sym_294 O) (aux_sym_10283 p N z s) ≤ √(aux_sym_3844.aux_sym_6360 O) * ∑ v ∈ N, aux_sym_2804 (z v) :=
    (le_abs_self _).trans ((aux_le_lem_2748 _ _).trans
      (h_step_47800 ▸ mul_le_mul_of_nonneg_left (sum_le_lem_265 p N z s) (aux_sym_6881 _)))
  have h₂ : -∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 O) (z v) ≤ √(aux_sym_3844.aux_sym_6360 O) * ∑ v ∈ N, aux_sym_2804 (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (h_step_47800 ▸ aux_le_lem_2748 _ _)
  simp only [sum_eq_lem_879, aux_eq_lem_10599, aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem aux_lem_29105 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).aux_decl_133 A) < ε := by
  have := tendsto_finsetSum N fun v _ => aux_sym_6440.tendsto_nhds_lem_263 (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end aux_sym_4249.aux_sym_1256.AuxNs3785
