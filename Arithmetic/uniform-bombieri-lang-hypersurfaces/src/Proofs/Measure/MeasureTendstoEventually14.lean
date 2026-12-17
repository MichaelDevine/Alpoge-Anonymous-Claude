module

public import Proofs.Measure.MeasureTendstoNhdsEq
import Proofs.Topology.TendstoEventuallyNhds8
import Proofs.Metric.PrimeDistLog
import Proofs.Topology.TendstoEventuallyNhds2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020 AuxNs472
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

section aux_sym_5838
variable (u : ℕ → ℕ)
private abbrev aux_sym_7389 (i : ℕ) : AuxNs3481 S.A := aux_sym_8607 S.A (u i)

variable {S u}
private def AuxNs985 (q : ∀ i, AuxNs3124 S.A (u i)) (n : S.aux_sym_7939) : Prop := ∀ i ℓ, (q i).aux_sym_271 ℓ = n i ℓ.1

private theorem AuxNs985.dist_eq_lem_112 {q q' : ∀ i, AuxNs3124 S.A (u i)} {n n' : S.aux_sym_7939} (h : AuxNs985 q n) (h' : AuxNs985 q' n')
    (i : ℕ) : S.distLogSumDef u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [AuxNs2793.aux_eq_lem_4088, div_pow, AuxNs3124.aux_sym_4449, distLogSumDef, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', aux_sym_631]
  ring

private theorem AuxNs985.aux_lem_23084 {q : ∀ i, AuxNs3124 S.A (u i)} {n : S.aux_sym_7939} (h : AuxNs985 q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      AuxNs3124.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [AuxNs3124.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, aux_sym_631]
  ring

private theorem aux_lem_5293 : AuxNs985 (S := S) (u := u) (fun _ => .aux_sym_363) fun _ _ => AuxNs423.o := fun _ _ => rfl

private theorem AuxNs985.aux_lem_26838 {q : AuxStruct28 S (S.aux_sym_7389 u)} {n : S.aux_sym_7939} (h : AuxNs985 q.val n)
    (aux_sym_10069 : ∀ i ℓ, (S.A.pl ℓ).aux_sym_10069 (n i ℓ) = 0) : S.AuxNs5439 u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨aux_sym_10069, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.dist_eq_lem_112 aux_lem_5293]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem AuxNs5439.aux_lem_12714 {n : S.aux_sym_7939} (h : S.AuxNs5439 u n) : ∃ q : AuxStruct28 S (S.aux_sym_7389 u), AuxNs985 q.val n := by
  obtain ⟨aux_sym_10069, C, hC⟩ := h
  have coords : AuxNs985 (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => aux_sym_10069 i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.dist_eq_lem_112 aux_lem_5293] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def auxDef_11872 (n : S.aux_sym_7939) : AuxNs6770 S (S.aux_sym_7389 u) :=
  if h : S.AuxNs5439 u n then aux_sym_8508.mk h.aux_lem_12714.choose else aux_sym_8508.mk AuxStruct28.aux_sym_363

private theorem AuxNs985.aux_eq_lem_14851 {q : AuxStruct28 S (S.aux_sym_7389 u)} {n : S.aux_sym_7939} (h : AuxNs985 q.val n) (hn : S.AuxNs5439 u n) :
    auxDef_11872 n = aux_sym_8508.mk q := by
  rw [auxDef_11872, dite_eq_left hn]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => AuxNs3124.ext fun ℓ => (hn.aux_lem_12714.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem aux_lem_4483 (q : ∀ i, AuxNs3124 S.A (u i)) :
    ∃ n : S.aux_sym_7939, AuxNs985 q n ∧ ∀ i ℓ, (S.A.pl ℓ).aux_sym_10069 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ aux_decl_429 (u i) then (q i).aux_sym_271 ⟨ℓ, h⟩ else AuxNs423.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).aux_eq_zero_lem_366 ⟨ℓ, h⟩, (S.A.pl ℓ).aux_eq_zero_lem_1065]

private theorem of_eventually_filter_lem_13 (H : ∀ᶠ i in (R.U : Filter ℕ), (S.aux_sym_7389 u i).AuxNs263) :
    TendstoNhdsFilterStruct u (auxDef_13732 H) auxDef_11872 where
  surj p := by
    obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 p
    obtain ⟨n, h, aux_sym_10069⟩ := aux_lem_4483 q.val
    exact ⟨n, h.aux_lem_26838 aux_sym_10069, h.aux_eq_lem_14851 (h.aux_lem_26838 aux_sym_10069)⟩
  aux_sym_9312 n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.aux_lem_12714
    obtain ⟨q', h'⟩ := hn'.aux_lem_12714
    rw [h.aux_eq_lem_14851 hn, h'.aux_eq_lem_14851 hn']
    exact ((aux_sym_8508.tendsto_nhds_lem_268 q q').pow 2).congr fun i => (h.dist_eq_lem_112 h' i).symm
  aux_sym_9272 g n hn := by
    obtain ⟨q, h⟩ := hn.aux_lem_12714
    have h' : AuxNs985 (q.aux_sym_192 g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.aux_lem_26838 fun i ℓ => (S.A.aux_eq_lem_12039 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.aux_eq_lem_14851 hn, h'.aux_eq_lem_14851 hn']
    exact aux_eq_lem_191 g q
  fld_893 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : AuxNs985 (auxDef_12825 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).aux_sym_344 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.aux_lem_26838 fun i ℓ => ((S.A.pl ℓ).dist_nnreal_eq_zero_lem _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.aux_eq_lem_14851 hn]
    exact (congrArg (auxDef_10354 H) e).trans (aux_eq_lem_3591 H ⟨y, b⟩)
  tendsto_fld x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.aux_lem_12714
    rw [h.aux_eq_lem_14851 hn]
    change Tendsto _ _ (𝓝 (auxDef_10202 x.1 (aux_sym_8508.mk q)))
    rw [e]
    exact (tendsto_nhds_lem_187 H ⟨y, b⟩ q).congr fun i => (h.aux_lem_23084 (y i) i).symm
end aux_sym_5838

theorem aux_exists_lem_194 (u : ℕ → ℕ) :
    ∃ v : S.AuxNs3926, ∃ pt : S.aux_sym_7939 → v.B, (aux_sym_360.fin u).AuxNs149 R → v.AuxNs263 ∧ TendstoNhdsFilterStruct u v pt := by
  by_cases h : (aux_sym_360.fin u).AuxNs149 R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.aux_sym_7389 u i).AuxNs263 := h.1.mono fun i hi => aux_lem_27465 S.A hi
    exact ⟨auxDef_13732 H, auxDef_11872, fun _ => ⟨aux_lem_6347 H, of_eventually_filter_lem_13 H⟩⟩
  · let : AuxNs355 PUnit := { fld_1023 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul aux_sym_7646 PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, aux_sym_5047 := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end AuxStruct10

end aux_sym_4249.AuxNs1028
