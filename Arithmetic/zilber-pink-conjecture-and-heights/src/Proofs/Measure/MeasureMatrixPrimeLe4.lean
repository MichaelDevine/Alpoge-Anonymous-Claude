module

public import Proofs.Measure.MeasureMatrixPrime
import Proofs.Norm.NormFinsetListEq2
import Proofs.Topology.PrimeCoprimeEventually2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxNs4106
set_option warn.classDefReducibility false
universe u

section auxDef_1663
variable (P : AuxNs5145) {f : auxDef_6965 aux_sym_247} (hf : AuxNs144 aux_sym_1917.AuxNs392 P.J f) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (aux_sym_6589 : matrixDef_298 v) (β : κ → ℝ)
include hf aux_sym_6589

private theorem norm_sum_le_of_finset_lem_2 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {a b : κ → aux_sym_1917 aux_sym_247}
    (ha : ∀ i, (a i).AuxNs6217 I) (hb : ∀ i, (b i).AuxNs6217 I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have pa : ∀ i, (a i).AuxNs392 := fun i => ⟨I, ha i⟩
  have pab : ∀ i, ((a i).add (b i)).AuxNs392 := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have key : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add _ _ _ _ (ha i) (hb i) hd, aux_sym_10020.dist_eq_lem_127,
      (P.rep.aux_sym_5814 aux_sym_10855 P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨(hf.aux_lem_490 aux_sym_10855 P.model ⟨v, fun i => (a i).add (b i), β⟩ a
    ⟨pab, aux_sym_6589⟩ pa).trans (Finset.sum_le_sum fun i _ => ?_), (hf.aux_lem_490 aux_sym_10855 P.model
    ⟨v, a, β⟩ (fun i => (a i).add (b i)) ⟨pa, aux_sym_6589⟩ pab).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  · exact (P.rep.aux_le_lem_8278 aux_sym_10855 P.model (pab i) (pa i)).trans
      ((dist_comm _ _).trans (key i)).le
  · exact (P.rep.aux_le_lem_8278 aux_sym_10855 P.model (pa i) (pab i)).trans (key i).le
private theorem norm_sum_le_of_finset_lem_7 {m : ℕ} {I : Fin m → Finset aux_sym_247} {A A' : Type} [DecidableEq A]
    [DecidableEq A'] (𝓕 : AuxNs409 I A) (𝓖 : AuxNs409 I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'}
    (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → aux_sym_1917 aux_sym_247} (hx : ∀ i j, (x i j).AuxNs6217 (I j))
    (total : ∀ i, (𝓕.AuxNs283 𝓕.s (x i)).norm = (𝓖.AuxNs283 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.AuxNs283 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.AuxNs283 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.AuxNs283 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, aux_sym_9758, hg⟩ := 𝓕.aux_eq_lem_11958 𝓖 ht inj mem hj hw
  have sF : 𝓕.s \ t ⊆ 𝓕.s := Finset.sdiff_subset
  have aux_sym_6872 : 𝓖.s \ t.image e ⊆ 𝓖.s := Finset.sdiff_subset
  have aux_sym_5884 := norm_sum_le_of_finset_lem_2 P hf aux_sym_6589 β (𝓕.i_union_lem_8 ht) (fun i => 𝓕.aux_lem_25177 (hx i) ht)
    fun i => 𝓕.aux_lem_25177 (hx i) sF
  have aux_sym_3888 := norm_sum_le_of_finset_lem_2 P hf aux_sym_6589 β (𝓖.i_union_lem_8 mem) (fun i => 𝓖.aux_lem_25177 (hx i) mem)
    fun i => 𝓖.aux_lem_25177 (hx i) aux_sym_6872
  have mv : f ⟨v, fun i => 𝓖.AuxNs283 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.AuxNs283 t (x i), β⟩ := by
    rw [← hf.aux_sym_8186.move ⟨v, fun i => 𝓕.AuxNs283 t (x i), β⟩ g ⟨fun i => ⟨_, 𝓕.aux_lem_25177 (hx i) ht⟩, aux_sym_6589⟩ aux_sym_9758]
    simp [aux_sym_10109.auxDef_11642, hg _ (hx _)]
  have nR : ∀ i, (𝓖.AuxNs283 (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.AuxNs283 (𝓕.s \ t) (x i)).norm := fun i => by
    have a1 := aux_sym_1917.norm_eq_lem_2 (𝓕.aux_lem_25177 (hx i) ht) (𝓕.aux_lem_25177 (hx i) sF) (𝓕.i_union_lem_8 ht)
    have a2 := aux_sym_1917.norm_eq_lem_2 (𝓖.aux_lem_25177 (hx i) mem) (𝓖.aux_lem_25177 (hx i) aux_sym_6872) (𝓖.i_union_lem_8 mem)
    rw [← 𝓕.aux_eq_lem_3583 ht, total i] at a1
    rw [← 𝓖.aux_eq_lem_3583 mem, ← hg _ (hx i), aux_sym_1917.AuxNs392.norm_eq_lem_67 ⟨_, 𝓕.aux_lem_25177 (hx i) ht⟩ aux_sym_9758] at a2
    exact le_of_sq_le_sq (by linarith) (aux_sym_1917.norm_le_lem_4 _)
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nR i
  rw [funext fun i => 𝓕.aux_eq_lem_3583 ht (x i), funext fun i => 𝓖.aux_eq_lem_3583 mem (x i)]
  rw [abs_le] at aux_sym_5884 aux_sym_3888 ⊢
  constructor <;> linarith [aux_sym_5884.1, aux_sym_5884.2, aux_sym_3888.1, aux_sym_3888.2]
omit hf aux_sym_6589 in
private theorem norm_finset_le_lem {m : ℕ} {W : AuxNs5728} (c : AuxNs6246 m) {δ : ℝ} (hδ : 0 ≤ δ)
    {T : Fin m → Finset ℕ} (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → aux_sym_1917 aux_sym_247}
    (hx : ∀ j, (x j).AuxNs6217 (c.I j)) :
    ((aux_decl_196 W c).AuxNs283 ((aux_decl_196 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have e : (aux_decl_196 W c).s \ Finset.univ.sigma (fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [aux_decl_196]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(aux_decl_196 W c).norm_sum_eq_lem_5 hx (e ▸ Finset.sdiff_subset), mul_pow, Real.sq_sqrt (by positivity),
    Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [aux_decl_196, Finset.sum_product, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact Finset.sum_congr rfl fun n _ => by field_simp
    _ ≤ δ ^ 2 * (x j).norm ^ 2 := by gcongr; exact hT j
private theorem norm_list_le_lem {m : ℕ} {W : AuxNs5728} (c : AuxNs6246 m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, FinsetSumStruct W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → aux_sym_1917 aux_sym_247}
    (hx : ∀ i j, (x i j).AuxNs6217 (c.I j)) :
    |f ⟨v, fun i => W.AuxNs283 (c.pow (x i)), β⟩ -
      f ⟨v, fun i => W.AuxNs283 (aux_sym_1917.listDef_84 (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  choose T e hA using hW
  rw [funext fun i => aux_eq_lem_9339 W c (hx i), funext fun i => list_eq_lem_31 W c (hx i)]
  have inj : Function.Injective fun a : Σ j, Fin (c.q j) × ℕ => (a.1, e a.1 a.2) := by
    rintro ⟨j, k, n⟩ ⟨j', k', n'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hA j).inj h)
    rfl
  refine (norm_sum_le_of_finset_lem_7 P hf aux_sym_6589 β (aux_decl_196 W c) (aux_decl_189 W c)
    (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (fun ⟨j, k, n⟩ ha => by simpa [aux_decl_196] using (hA j).sub (by simpa using ha)) inj
    (Finset.image_subset_iff.2 fun ⟨j, k, n⟩ ha => by
      simpa [aux_decl_189] using (hA j).mem k n (by simpa using ha))
    (fun _ _ => rfl) (fun ⟨j, k, n⟩ ha => (hA j).weight k n (by simpa using ha)) hx fun i => by
    simp only [← aux_eq_lem_9339 W c (hx i), ← list_eq_lem_31 W c (hx i), W.norm_eq_lem_22, c.list_lem_20 (hx i),
      c.norm_eq_lem_5 (hx i)]).trans ?_
  rw [mul_left_comm δ 2, Finset.mul_sum _ _ δ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    norm_finset_le_lem c hδ (fun j => (hA j).aux_sym_5108) (hx i)) two_pos.le
end auxDef_1663

private theorem of_tendsto_nhds_lem_17 (P : AuxNs5145) {f f' : auxDef_6965 aux_sym_247} (hf : AuxNs144 aux_sym_1917.AuxNs392 P.J f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 aux_sym_247 ρ κ),
      s.AuxNs91 aux_sym_1917.AuxNs392 → Tendsto (fun i => f (s.auxDef_11642 (aux_sym_133 i).AuxNs283)) l (𝓝 (f' s))) :
    matrixListDef f' := by
  intro m c ρ κ _ _ _ v x β aux_sym_6589 hx
  have lim' := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.list_lem_20 (hx i)).1, aux_sym_6589⟩).sub
    (lim ⟨v, fun i => aux_sym_1917.listDef_84 (List.ofFn (x i)), β⟩ ⟨fun i => (c.list_lem_20 (hx i)).2, aux_sym_6589⟩)).abs
  have hC : 0 ≤ 2 * ∑ i, √(∑ j, (x i j).norm ^ 2) := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hδ := div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)
  refine (le_of_tendsto lim' (((Filter.eventually_all.2 fun j =>
    eventually_filter_exists_lem (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono fun i hi =>
      norm_list_le_lem P hf aux_sym_6589 β c hδ.le hi hx)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem prime_filter_le_lem : ∃ W : ℕ → AuxNs5728, AuxNs5728.AuxNs3805 W ∧
    ∀ (P : AuxNs5145) (𝒰 : Ultrafilter ℕ) J Δ, (𝒰 : Filter ℕ) ≤ atTop → P.AuxNs6793 W 𝒰 J Δ →
      matrixListDef J ∧ ∀ ℓ, ℓ.Prime → matrixListDef (Δ ℓ) := by
  exact ⟨aux_sym_133, aux_lem_7794, fun P 𝒰 J Δ hl h =>
    ⟨of_tendsto_nhds_lem_17 P P.model.aux_sym_234 hl fun s hs => (h s hs).1, fun ℓ hℓ =>
      of_tendsto_nhds_lem_17 P (P.model.of_prime_lem_7 hℓ) hl fun s hs => (h s hs).2 ℓ hℓ⟩⟩
end aux_sym_4249
