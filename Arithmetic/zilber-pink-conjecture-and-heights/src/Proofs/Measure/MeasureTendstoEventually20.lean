module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero9
import Proofs.Measure.MeasurableMeasureIntegrableLe55
import Proofs.Measure.MeasureIntegrableIntegralEq56
import Proofs.Measure.MeasureIntegralTendsto5

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs5654
open AuxNs423 AuxNs3889 AuxStruct315
variable {L : Type*} [Lattice L] [AuxNs3889 L]

private theorem tendsto_nhds_lem_270 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M)
    {J : ℕ → L} (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => aux_decl_247 (J n) M) atTop (𝓝 0) := by
  let T : Set L := {y | y ≤ M ∧ Tendsto (fun n => rel y (J n)) atTop (𝓝 0)}
  have hST : S ⊆ T := fun x hx => ⟨hM.1 hx, h x hx⟩
  have hsup : SupClosed T := fun y hy z hz => ⟨sup_le hy.1 hz.1,
    squeeze_zero (fun _ => aux_le_lem_9282 _ _) (fun _ => aux_le_lem_717 _ _ _)
      (by simpa using hy.2.add hz.2)⟩
  obtain ⟨b, hb, hvb⟩ := aux_lem_298 hsup.directedOn (ne.mono hST)
    ⟨val M, by rintro _ ⟨y, hy, rfl⟩; exact aux_sym_5520 hy.1⟩
  obtain rfl : b = M := hb.unique ⟨fun y hy => hy.1, fun z hz => hM.2 fun x hx => hz (hST hx)⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy', -⟩ := hvb.exists_between (sub_lt_self (val b) (half_pos hε))
  refine (Metric.tendsto_atTop.1 hy.2 _ (half_pos hε)).imp fun N hN n hn => ?_
  have h1 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (aux_le_lem_9282 _ _), AuxStruct315.rel] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (aux_le_lem_7355 _ _), aux_eq_lem_3923 (le n)]
  linarith [aux_sym_5520 (inf_le_right : y ⊓ J n ≤ J n)]

variable (F G : AuxNs423 L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem aux_lem_32668 : ∃ M : AuxNs423 L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  set R := range fun s => (term F G τ s).pt
  have aux_sym_10764 : F.pt ⊔ G.pt ∈ upperBounds R := by
    rintro _ ⟨s, rfl⟩
    simp only [term, aux_lem_6050]
    rcases le_total 0 s with hs | hs
    · refine le_sup_of_le_right (inf_le_right.trans ?_)
      simpa [aux_lem_18303] using G.aux_mono_lem_124 (show -(1 - τ) * s ≤ 0 by nlinarith [hτ.2])
    · refine le_sup_of_le_left (inf_le_left.trans ?_)
      simpa [aux_lem_18303] using F.aux_mono_lem_124 (show τ * s ≤ 0 by nlinarith [hτ.1])
  have h0 : (term F G τ 0).pt ∈ R := ⟨0, rfl⟩
  obtain ⟨b, hb, -⟩ := aux_lem_298 (s := lowerBounds (upperBounds R))
    (SupClosed.directedOn fun y hy z hz u hu => sup_le (hy hu) (hz hu)) ⟨_, fun u hu => hu h0⟩
    ⟨val (F.pt ⊔ G.pt), by rintro _ ⟨y, hy, rfl⟩; exact aux_sym_5520 (hy aux_sym_10764)⟩
  have h_step_25814 : IsLUB R b :=
    ⟨fun x hx => hb.1 fun u hu => hu hx, fun u hu => hb.2 fun y hy => hy hu⟩
  have hlo : (F.aux_decl_208 G).pt ≤ b := by simpa [term, aux_lem_6050, AuxNs3889.aux_lem_18303] using h_step_25814.1 h0
  have hhi : b ≤ (F.aux_decl_213 G).pt := by simpa using h_step_25814.2 aux_sym_10764
  obtain ⟨f₁, f₂⟩ := AuxNs423.integrable_lem_84 hlo hhi
  refine ⟨⟨b, fun s hs => h_step_25814.2 ?_, f₁, f₂⟩, h_step_25814⟩
  rintro _ ⟨t, rfl⟩
  exact ((term F G τ t).chain s hs).trans ((AuxNs3889.shift s).monotone (h_step_25814.1 ⟨t, rfl⟩))

private theorem dist_le_lem_376 {M : AuxNs423 L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt)
    (H : AuxNs423 L) : dist H M ^ 2 ≤
      (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  choose a δ k hδ h_step_25730 ha hb hsum using fun n : ℕ =>
    aux_lem_18866 (a := -((n:ℝ) + 1)) (b := (n:ℝ) + 1) (ε := 1 / ((n:ℝ) + 1))
      (continuous_dist_lem_2 F G H τ) (continuous_lem_60 F G H τ) (by linarith) hτ (by positivity)
  have hlim : Tendsto (fun n => aux_decl_247 (aux_sym_3831 F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_nhds_lem_270 (range_nonempty _) hM
      (fun n => aux_le_lem_1352 F G fun j _ => hM.1 ⟨_, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => aux_le_lem_9282 _ _) ?_
      (by simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (rank L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have e1 : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    obtain ⟨j, hj, hj'⟩ := aux_le_lem_263 (a := a n) (t := s) (k := k n) (hδ n)
      (by linarith [ha n, neg_abs_le s]) (by linarith [hb n, le_abs_self s])
    refine (aux_le_lem_7259 _ (term F G τ (a n + j * δ n)).pt _).trans ?_
    rw [aux_sym_7315 (aux_le_lem_2522 F G τ (a n) (δ n) hj), add_zero]
    exact (aux_le_lem_3504 F G hτ _ _).trans
      (mul_le_mul_of_nonneg_right (hj'.trans (h_step_25730 n)) aux_le_lem_7854)
  have hc := ((tendsto_nhds_lem_279 F G H τ).comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_pos_le_add fun η hη => dist_le_of_tendsto_eventually_lem hlim H ?_
  filter_upwards [hc.eventually (gt_mem_nhds (add_lt_add_right hη _))] with n hn
  exact ((dist_finset_le_lem_16 F G H hτ (a n) (hδ n).le (k n)).trans (hsum n)).trans hn.le

theorem dist_le_lem_226 : ∃ M : AuxNs423 L,
    IsLUB (range fun s => AuxNs3889.shift (τ * s) F.pt ⊓ AuxNs3889.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  obtain ⟨M, hM⟩ := aux_lem_32668 F G hτ
  exact ⟨M, by simpa only [term, aux_lem_6050] using hM, dist_le_lem_376 F G hτ hM⟩

end aux_sym_4249.AuxNs5654
