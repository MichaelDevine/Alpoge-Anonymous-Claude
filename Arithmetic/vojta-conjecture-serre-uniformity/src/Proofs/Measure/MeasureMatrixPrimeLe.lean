module

public import Proofs.Measure.MeasureMatrixPrime
import Proofs.Norm.NormFinsetListEq
import Proofs.Topology.PrimeCoprimeEventually

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxNs4106
set_option warn.classDefReducibility false
universe u

section auxDef_1663
variable (P : AuxNs5145) {f : auxDef_6965 aux_sym_247} (hf : AuxNs144 aux_sym_1917.AuxNs392 P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (aux_sym_6589 : matrixDef_298 v) (β : κ → ℝ)
include hf aux_sym_6589

private theorem norm_sum_le_of_finset_lem_2 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {a b : κ → aux_sym_1917 aux_sym_247}
    (ha : ∀ i, (a i).AuxNs6217 I) (hb : ∀ i, (b i).AuxNs6217 I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).AuxNs392 := fun i => ⟨I, ha i⟩
  have h_step_12929 : ∀ i, ((a i).add (b i)).AuxNs392 := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, dist_eq_lem_127, (P.rep.aux_sym_5814 aux_sym_10855 P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.aux_lem_490 aux_sym_10855 P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨h_step_12929, aux_sym_6589⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.aux_le_lem_8278 aux_sym_10855 P.model (h_step_12929 i) (plus i)
  · refine (hf.aux_lem_490 aux_sym_10855 P.model ⟨v, a, β⟩ _ ⟨plus, aux_sym_6589⟩ h_step_12929).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.aux_le_lem_8278 aux_sym_10855 P.model (plus i) (h_step_12929 i)

private theorem norm_sum_le_of_finset_lem_7 {m : ℕ} {I : Fin m → Finset aux_sym_247} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : AuxNs409 I A) (𝓖 : AuxNs409 I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → aux_sym_1917 aux_sym_247} (hx : ∀ i j, (x i j).AuxNs6217 (I j))
    (total : ∀ i, (𝓕.AuxNs283 𝓕.s (x i)).norm = (𝓖.AuxNs283 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.AuxNs283 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.AuxNs283 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.AuxNs283 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, aux_sym_9758, hg⟩ := 𝓕.aux_eq_lem_11958 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.aux_lem_25177 (hx i) ht
  have aux_sym_10396 := fun i => 𝓖.aux_lem_25177 (hx i) mem
  have off := fun i => 𝓕.aux_lem_25177 (hx i) (Finset.sdiff_subset (t := t))
  have h_step_31934 := fun i => 𝓖.aux_lem_25177 (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.AuxNs283 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.AuxNs283 t (x i), β⟩ := by
    simpa only [aux_sym_10109.auxDef_11642, fun i => hg (x i) (hx i)] using
      hf.aux_sym_8186.move ⟨v, fun i => 𝓕.AuxNs283 t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, aux_sym_6589⟩ aux_sym_9758
  have aux_sym_5108 : ∀ i, (𝓖.AuxNs283 (𝓖.s \ t.image e) (x i)).norm = (𝓕.AuxNs283 (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.aux_eq_lem_3583 ht, 𝓖.aux_eq_lem_3583 mem] at sq
    rw [aux_sym_1917.norm_eq_lem_2 (on i) (off i) (𝓕.i_union_lem_8 ht),
      aux_sym_1917.norm_eq_lem_2 (aux_sym_10396 i) (h_step_31934 i) (𝓖.i_union_lem_8 mem), ← hg (x i) (hx i),
      aux_sym_1917.AuxNs392.norm_eq_lem_67 ⟨_, on i⟩ aux_sym_9758, add_right_inj] at sq
    exact (sq_eq_sq₀ (aux_sym_1917.norm_le_lem_4 _) (aux_sym_1917.norm_le_lem_4 _)).1 sq.symm
  have left := norm_sum_le_of_finset_lem_2 P hf aux_sym_6589 β (𝓕.i_union_lem_8 ht) on off
  have right := norm_sum_le_of_finset_lem_2 P hf aux_sym_6589 β (𝓖.i_union_lem_8 mem) aux_sym_10396 h_step_31934
  simp only [← 𝓕.aux_eq_lem_3583 ht, ← 𝓖.aux_eq_lem_3583 mem, matched, aux_sym_5108] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.AuxNs283 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.AuxNs283 t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.AuxNs283 𝓖.s (x i), β⟩)]

omit hf aux_sym_6589 in
private theorem norm_finset_le_lem {m : ℕ} {W : AuxNs5728} (c : AuxNs6246 m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → aux_sym_1917 aux_sym_247} (hx : ∀ j, (x j).AuxNs6217 (c.I j)) :
    ((aux_decl_196 W c).AuxNs283 ((aux_decl_196 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have aux_sym_5108 : ((aux_decl_196 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [aux_decl_196]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(aux_decl_196 W c).norm_sum_eq_lem_5 hx Finset.sdiff_subset, aux_sym_5108, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [aux_decl_196, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem norm_list_le_lem {m : ℕ} {W : AuxNs5728} (c : AuxNs6246 m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, FinsetSumStruct W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → aux_sym_1917 aux_sym_247}
    (hx : ∀ i j, (x i j).AuxNs6217 (c.I j)) :
    |f ⟨v, fun i => W.AuxNs283 (c.pow (x i)), β⟩ - f ⟨v, fun i => W.AuxNs283 (aux_sym_1917.listDef_84 (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := norm_sum_le_of_finset_lem_7 P hf aux_sym_6589 β (aux_decl_196 W c) (aux_decl_189 W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [aux_eq_lem_9339 W c (hx _), list_eq_lem_31 W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact norm_finset_le_lem c hδ (fun j => (h j).aux_sym_5108) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← aux_eq_lem_9339 W c (hx i), ← list_eq_lem_31 W c (hx i), W.norm_eq_lem_22 (c.list_lem_20 (hx i)).1,
      W.norm_eq_lem_22 (c.list_lem_20 (hx i)).2, c.norm_eq_lem_5 (hx i)]
end auxDef_1663

private theorem of_tendsto_nhds_lem_17 (P : AuxNs5145) {f f' : auxDef_6965 aux_sym_247} (hf : AuxNs144 aux_sym_1917.AuxNs392 P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 aux_sym_247 ρ κ),
      s.AuxNs91 aux_sym_1917.AuxNs392 → Tendsto (fun i => f (s.auxDef_11642 (aux_sym_133 i).AuxNs283)) l (𝓝 (f' s))) : matrixListDef f' := by
  intro m c ρ κ _ _ _ v x β aux_sym_6589 hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.list_lem_20 (hx i)).1, aux_sym_6589⟩).sub
    (lim ⟨v, fun i => aux_sym_1917.listDef_84 (List.ofFn (x i)), β⟩ ⟨fun i => (c.list_lem_20 (hx i)).2, aux_sym_6589⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => eventually_filter_exists_lem (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => norm_list_le_lem P hf aux_sym_6589 β c hδ.le h hx
  have h_step_16051 : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto h_step_16051 (eventually_mem_nhdsWithin.mono small)))

theorem prime_filter_le_lem : ∃ W : ℕ → AuxNs5728, AuxNs5728.AuxNs3805 W ∧ ∀ (P : AuxNs5145) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.AuxNs6793 W 𝒰 J Δ → matrixListDef J ∧ ∀ ℓ, ℓ.Prime → matrixListDef (Δ ℓ) :=
  ⟨aux_sym_133, aux_lem_7794, fun P _ _ _ h𝒰 lim => ⟨of_tendsto_nhds_lem_17 P P.model.aux_sym_234 h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => of_tendsto_nhds_lem_17 P (P.model.of_prime_lem_7 hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end aux_sym_4249
