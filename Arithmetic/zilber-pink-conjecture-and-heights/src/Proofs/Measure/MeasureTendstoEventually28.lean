module
public import Proofs.Measure.MeasureTendstoNhdsLe11
import Proofs.Topology.TendstoEventuallyNhdsLe18
import Proofs.Metric.DistLogEnnreal
import Proofs.Topology.TendstoEventuallyNhds20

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

private theorem dist_eq_lem_112 {q q' : ∀ i, AuxNs3124 S.A (u i)} {n n' : S.aux_sym_7939} (h : AuxNs985 q n) (h' : AuxNs985 q' n')
    (i : ℕ) : S.distLogSumDef u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [distLogSumDef, mul_pow, sq_abs, AuxNs3124.aux_sym_4449, ← Finset.sum_coe_sort, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, h' i ℓ, aux_sym_631]; ring

private theorem aux_lem_23084 {q : ∀ i, AuxNs3124 S.A (u i)} {n : S.aux_sym_7939} (h : AuxNs985 q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      AuxNs3124.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [AuxNs3124.b, ← Finset.sum_coe_sort, div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, aux_sym_631]; ring

private theorem aux_lem_5293 : AuxNs985 (S := S) (u := u) (fun _ => .aux_sym_363) fun _ _ => AuxNs423.o := fun _ _ => rfl

private theorem aux_lem_4483 (q : ∀ i, AuxNs3124 S.A (u i)) :
    ∃ n : S.aux_sym_7939, AuxNs985 q n ∧ ∀ i ℓ, (S.A.pl ℓ).aux_sym_10069 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ aux_decl_429 (u i) then (q i).aux_sym_271 ⟨ℓ, h⟩ else AuxNs423.o,
    fun i ℓ => by simp [ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [AuxNs3124.aux_eq_zero_lem_366 (q i) ⟨ℓ, h⟩, (S.A.pl ℓ).aux_eq_zero_lem_1065]

private theorem aux_lem_27559 {q : AuxStruct28 S (S.aux_sym_7389 u)} {n : S.aux_sym_7939} (h : AuxNs985 q.val n)
    (aux_sym_10069 : ∀ i ℓ, (S.A.pl ℓ).aux_sym_10069 (n i ℓ) = 0) : S.AuxNs5439 u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨aux_sym_10069, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [dist_eq_lem_112 h aux_lem_5293]
  exact pow_le_pow_left₀ (by positivity) hi 2

private def AuxNs5439.pre {n : S.aux_sym_7939} (h : S.AuxNs5439 u n) : AuxStruct28 S (S.aux_sym_7389 u) where
  val i := AuxNs3124.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1
  bdd := by
    obtain ⟨C, hC⟩ := h.2
    refine ⟨√C, hC.mono fun i hi => ?_⟩
    rw [dist_eq_lem_112 (q := fun i => AuxNs3124.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1) (fun _ _ => rfl)
      aux_lem_5293] at hi
    exact (le_abs_self _).trans (Real.abs_le_sqrt hi)

open Classical in
private def auxDef_11872 (n : S.aux_sym_7939) : AuxNs6770 S (S.aux_sym_7389 u) :=
  if h : S.AuxNs5439 u n then aux_sym_8508.mk h.pre else aux_sym_8508.mk AuxStruct28.aux_sym_363

private theorem aux_eq_lem_14851 {q : AuxStruct28 S (S.aux_sym_7389 u)} {n : S.aux_sym_7939} (h : AuxNs985 q.val n) (hn : S.AuxNs5439 u n) :
    auxDef_11872 n = aux_sym_8508.mk q := by
  simp only [auxDef_11872, hn, ↓reduceDIte]
  exact aux_sym_8508.aux_eq_lem_217 (.of_forall fun i => AuxNs3124.ext fun ℓ => (h i ℓ).symm)

private theorem of_eventually_filter_lem_13 (H : ∀ᶠ i in (R.U : Filter ℕ), (S.aux_sym_7389 u i).AuxNs263) :
    TendstoNhdsFilterStruct u (auxDef_13732 H) auxDef_11872 where
  surj p := by
    obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 p
    obtain ⟨n, hq, aux_sym_10069⟩ := aux_lem_4483 q.val
    exact ⟨n, aux_lem_27559 hq aux_sym_10069, aux_eq_lem_14851 hq (aux_lem_27559 hq aux_sym_10069)⟩
  aux_sym_9312 n n' hn hn' := by
    rw [aux_eq_lem_14851 (q := hn.pre) (fun _ _ => rfl) hn, aux_eq_lem_14851 (q := hn'.pre) (fun _ _ => rfl) hn']
    exact ((aux_sym_8508.tendsto_nhds_lem_268 hn.pre hn'.pre).pow 2).congr fun i =>
      (dist_eq_lem_112 (q := hn.pre.val) (q' := hn'.pre.val) (fun _ _ => rfl) (fun _ _ => rfl) i).symm
  aux_sym_9272 g n hn := by
    have hc : AuxNs985 (hn.pre.aux_sym_192 g).val fun i ℓ => g i • n i ℓ := fun _ _ => rfl
    have hg := aux_lem_27559 hc fun i ℓ => (S.A.aux_eq_lem_12039 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hg, ?_⟩
    change g • auxDef_11872 n = auxDef_11872 _
    rw [aux_eq_lem_14851 (q := hn.pre) (fun _ _ => rfl) hn, aux_eq_lem_14851 hc hg]
    exact aux_eq_lem_191 g _
  fld_893 x y hy := by
    obtain ⟨-, hb, hx⟩ := hy
    have hc : AuxNs985 (auxDef_12825 H ⟨y, hb⟩).val
        fun i ℓ => (S.A.pl ℓ).aux_sym_344 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := aux_lem_27559 hc fun i ℓ => ((S.A.pl ℓ).dist_nnreal_eq_zero_lem _ 0).2.1
    refine ⟨hn, ?_⟩
    change auxDef_10354 H x.1 = _
    rw [hx, aux_eq_lem_14851 hc hn]
    exact aux_eq_lem_3591 H _
  tendsto_fld x y n hy hn := by
    obtain ⟨-, hb, hx⟩ := hy
    change Tendsto _ _ (𝓝 (auxDef_10202 x.1 (auxDef_11872 n)))
    rw [hx, aux_eq_lem_14851 (q := hn.pre) (fun _ _ => rfl) hn]
    exact (tendsto_nhds_lem_187 H ⟨y, hb⟩ hn.pre).congr fun i =>
      (aux_lem_23084 (q := hn.pre.val) (fun _ _ => rfl) (y i) i).symm

end aux_sym_5838

theorem aux_exists_lem_194 (u : ℕ → ℕ) :
    ∃ v : S.AuxNs3926, ∃ pt : S.aux_sym_7939 → v.B, (aux_sym_360.fin u).AuxNs149 R → v.AuxNs263 ∧ TendstoNhdsFilterStruct u v pt := by
  by_cases ok : (aux_sym_360.fin u).AuxNs149 R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.aux_sym_7389 u i).AuxNs263 :=
      ok.1.mono fun i hi => aux_lem_27465 S.A hi
    exact ⟨auxDef_13732 H, auxDef_11872, fun _ => ⟨aux_lem_6347 H, of_eventually_filter_lem_13 H⟩⟩
  · exact ⟨auxDef_13732 (T := fun _ => aux_sym_8607 S.A 2) (.of_forall fun _ => aux_lem_27465 S.A le_rfl),
      fun _ => aux_sym_8508.mk AuxStruct28.aux_sym_363, fun h => absurd h ok⟩
end AuxStruct10

end aux_sym_4249.AuxNs1028
