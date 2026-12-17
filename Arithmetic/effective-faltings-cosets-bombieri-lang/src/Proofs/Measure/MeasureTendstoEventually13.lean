module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero5
import Proofs.Measure.MeasureIntegrableIntegralLe15
import Proofs.Measure.MeasureIntegrableIntegralEq9
import Proofs.Measure.MeasureIntegralTendsto

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs5654
open AuxNs423 AuxNs3889 AuxStruct315
variable {L : Type*} [Lattice L] [AuxNs3889 L]

private theorem tendsto_nhds_lem_270 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => aux_decl_247 (J n) M) atTop (𝓝 0) := by
  have h_step_54762 : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => aux_le_lem_9282 ..) (fun _ => aux_le_lem_717 ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', h_step_13213, val'⟩ := aux_lem_298 supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact aux_sym_5520 (lub.1 hx)⟩
  obtain rfl := lub.unique h_step_13213
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (aux_le_lem_7355 ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, aux_sym_3679, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(h_step_54762 hx).eventually_lt_const (half_pos hε)] with n hn
  rw [aux_eq_lem_3923 (le n)]
  linarith [aux_eq_lem_9494 x (J n), aux_le_lem_9282 (J n) x]

variable (F G : AuxNs423 L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem aux_lem_32668 : ∃ M : AuxNs423 L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.aux_decl_213 G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.aux_mono_lem_124 (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [aux_lem_18303] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.aux_mono_lem_124 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [aux_lem_18303] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := aux_lem_298 (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.aux_decl_213 G).pt, by rintro _ ⟨x, hx, rfl⟩; exact aux_sym_5520 (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := integrable_lem_84 (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((AuxNs3889.shift r).monotone (lub.1 (mem_range_self s)))

private theorem dist_le_lem_376 {M : AuxNs423 L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : AuxNs423 L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have aux_sym_7269 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos aux_sym_5647 start stop sum using fun n : ℕ =>
    aux_lem_18866 (continuous_dist_lem_2 F G H τ) (continuous_lem_60 F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => aux_decl_247 (aux_sym_3831 F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_nhds_lem_270 (range_nonempty _) hM (fun n => aux_le_lem_1352 F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => aux_le_lem_9282 ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [aux_sym_7269.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n aux_sym_3399 one
    obtain ⟨j, hj, aux_sym_3679⟩ := aux_le_lem_263 (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (aux_le_lem_9646 _ (aux_le_lem_2522 F G τ _ _ hj)).trans ((aux_le_lem_3504 F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (aux_sym_3679.trans (aux_sym_5647 n)) aux_le_lem_7854
  have bound := ((tendsto_nhds_lem_279 F G H τ).comp aux_sym_7269).add small
  refine le_of_forall_pos_le_add fun ε hε => dist_le_of_tendsto_eventually_lem lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (dist_finset_le_lem_16 F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem dist_le_lem_226 : ∃ M : AuxNs423 L,
    IsLUB (range fun s => AuxNs3889.shift (τ * s) F.pt ⊓ AuxNs3889.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (aux_lem_32668 F G hτ).imp fun _ hM => ⟨hM, dist_le_lem_376 F G hτ hM⟩

end aux_sym_4249.AuxNs5654
