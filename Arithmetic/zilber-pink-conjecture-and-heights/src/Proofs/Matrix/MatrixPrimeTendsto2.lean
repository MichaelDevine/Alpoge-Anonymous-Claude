module
public import Proofs.Measure.MeasureMatrixTendstoEq5
import Proofs.Integration.IntegralMatrixTendsto

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs640
open aux_sym_1917

variable {ρ κ ρ' κ' : Type}

def auxDef_13660 (k : ℕ) (s : aux_sym_10109 aux_sym_247 ρ κ) : aux_sym_10109 auxDef_9505 ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem aux_lem_20995 [DecidableEq ρ] {s : aux_sym_10109 aux_sym_247 ρ κ} (h : s.AuxNs91 aux_sym_1917.AuxNs423) (k : ℕ) :
    (auxDef_13660 k s).AuxNs91 aux_sym_1917.AuxNs423 := And.intro (fun i => aux_lem_9943 (h.1 i) k) h.2

theorem eq_of_matrix_lem_734 (k : ℕ) (s : aux_sym_10109 aux_sym_247 ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 aux_sym_247 ρ' κ') :
    auxDef_13660 k (s.aux_sym_55 u s') = (auxDef_13660 k s).aux_sym_55 u (auxDef_13660 k s') := by
  simp only [auxDef_13660, aux_sym_10109.aux_sym_55, aux_sym_10109.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

private theorem aux_eq_lem_9360 (k : ℕ) (s : aux_sym_10109 aux_sym_247 ρ κ) (s' : aux_sym_10109 aux_sym_247 ρ' κ') :
    auxDef_13660 k (s.aux_sym_39 s') = (auxDef_13660 k s).aux_sym_39 (auxDef_13660 k s') := eq_of_matrix_lem_734 k s 0 s'

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : AuxNs6375 auxDef_9505}
  {f : auxDef_6965 auxDef_9505} {f' : auxDef_6965 aux_sym_247}

theorem dist_sum_le_of_matrix_lem_2 (hf : AuxNs144 aux_sym_1917.AuxNs423 (integralCardDef m.F) f) {v : Matrix ρ κ ℤ} (aux_sym_6589 : matrixDef_298 v)
    {x x' : κ → aux_sym_1917 auxDef_9505} (hx : ∀ i, (x i).AuxNs423) (hx' : ∀ i, (x' i).AuxNs423) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have key : ∀ y y' : κ → aux_sym_1917 auxDef_9505, (∀ i, (y i).AuxNs423) → (∀ i, (y' i).AuxNs423) →
      f ⟨v, y, β⟩ - f ⟨v, y', β⟩ ≤ ∑ i, dist (m.F (y i)) (m.F (y' i)) := fun y y' hy hy' =>
    (AuxNs144.aux_lem_490 aux_lem_12115 m.aux_lem_7770 hf ⟨v, y, β⟩ y' (And.intro hy aux_sym_6589) hy').trans
      (Finset.sum_le_sum fun i _ => m.rep.aux_le_lem_8278 aux_lem_12115 m.aux_lem_7770 (hy i) (hy' i))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x x' hx hx', by simpa only [dist_comm] using key x' x hx' hx⟩

structure AuxNs1147 (f : auxDef_6965 auxDef_9505) (f' : auxDef_6965 aux_sym_247) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 aux_sym_247 ρ κ), s.AuxNs91 aux_sym_1917.AuxNs423 →
    Tendsto (fun k => f (auxDef_13660 k s)) atTop (𝓝 (f' s))

def filterDef (f : auxDef_6965 auxDef_9505) : auxDef_6965 aux_sym_247 := fun s => limUnder atTop fun k => f (auxDef_13660 k s)

theorem aux_lem_15159 (hf : AuxNs144 aux_sym_1917.AuxNs423 (integralCardDef m.F) f) : AuxNs1147 f (filterDef f) := by
  refine ⟨fun s hs => ?_⟩
  have hC : CauchySeq fun k => f (auxDef_13660 k s) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun p : ℕ × ℕ => ∑ i, dist (m.F ((s.x i).pull p.1)) (m.F ((s.x i).pull p.2))) (fun p => ?_) ?_
    · exact dist_sum_le_of_matrix_lem_2 hf hs.2 (fun i => aux_lem_9943 (hs.1 i) p.1) (fun i => aux_lem_9943 (hs.1 i) p.2) s.β
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        ((tendsto_nhds_lem_97 m (hs.1 i)).comp tendsto_fst).dist ((tendsto_nhds_lem_97 m (hs.1 i)).comp tendsto_snd)
  exact hC.tendsto_limUnder

theorem aux_lem_15281 (m : AuxNs6375 auxDef_9505) : AuxNs1147 (integralCardDef m.F) (integralCardDef (filterDef_5 m)) := by
  refine ⟨fun s hs => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F ((s.x i).pull k)) (filterDef_5 m (s.x i))) (fun k => ?_) ?_⟩
  · rw [Real.dist_eq, aux_eq_lem_11755, aux_eq_lem_11755]
    exact dist_sum_le_lem_12 m.mass hs.2 _ _ _
  · simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_nhds_lem_97 m (hs.1 i)).dist (tendsto_const_nhds (x := filterDef_5 m (s.x i)))

namespace AuxNs1147
variable (lim : AuxNs1147 f f')
include lim

theorem eq {s : aux_sym_10109 aux_sym_247 ρ κ} {s' : aux_sym_10109 aux_sym_247 ρ' κ'} (hs : s.AuxNs91 aux_sym_1917.AuxNs423) (hs' : s'.AuxNs91 aux_sym_1917.AuxNs423)
    (h : ∀ k, f (auxDef_13660 k s) = f (auxDef_13660 k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : aux_sym_10109 aux_sym_247 ρ κ} {s' : aux_sym_10109 aux_sym_247 ρ' κ'} (hs : s.AuxNs91 aux_sym_1917.AuxNs423) (hs' : s'.AuxNs91 aux_sym_1917.AuxNs423)
    (h : ∀ k, f (auxDef_13660 k s) ≤ f (auxDef_13660 k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

private theorem aux_sym_5763 {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs423) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (h : ∀ k, f (auxDef_13660 k s) = u k) : f' s = a :=
  tendsto_nhds_unique (lim.tendsto s hs) (hu.congr fun k => (h k).symm)

theorem move (hf : AuxNs144 aux_sym_1917.AuxNs423 (integralCardDef m.F) f) (s : aux_sym_10109 aux_sym_247 ρ κ) (g : Equiv.Perm (auxDef_77 aux_sym_247))
    (hs : s.AuxNs91 aux_sym_1917.AuxNs423) (hg : AuxNs4763 g) : f' (s.auxDef_11642 (aux_sym_1917.move g)) = f' s := by
  obtain ⟨h, hh, happ⟩ := aux_exists_lem_32 m hs.1 hg
  have hs' : (s.auxDef_11642 (aux_sym_1917.move g)).AuxNs91 aux_sym_1917.AuxNs423 := And.intro (fun i => (happ i).chain) hs.2
  refine tendsto_nhds_unique (lim.tendsto _ hs') ((lim.tendsto s hs).congr_dist ?_)
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F (((s.x i).pull k).move (h k))) (m.F (((s.x i).move g).pull k))) (fun k => ?_) ?_
  · rw [← hf.aux_sym_8186.move (auxDef_13660 k s) (h k) (aux_lem_20995 hs k) (hh k)]
    exact dist_sum_le_of_matrix_lem_2 hf hs.2 (fun i => aux_lem_12115.move (aux_lem_9943 (hs.1 i) k) (hh k))
      (fun i => aux_lem_9943 (happ i).chain k) s.β
  · simpa using tendsto_finsetSum Finset.univ fun i _ => (happ i).tendsto.dist (tendsto_nhds_lem_97 m (happ i).chain)

theorem aux_sym_8186 (hf : AuxNs144 aux_sym_1917.AuxNs423 (integralCardDef m.F) f) : AuxNs263 aux_sym_1917.AuxNs423 f' where
  add s s' hs hs' := lim.aux_sym_5763 (aux_sym_10109.AuxNs91.aux_sym_39 hs hs') ((lim.tendsto s hs).add (lim.tendsto s' hs')) fun k => by
    rw [aux_eq_lem_9360]
    exact hf.aux_sym_8186.add _ _ (aux_lem_20995 hs k) (aux_lem_20995 hs' k)
  diag x β hx := lim.aux_sym_5763 (aux_sym_10109.aux_lem_4578 hx β) tendsto_const_nhds fun k =>
    hf.aux_sym_8186.diag (fun j => (x j).pull k) β fun j => aux_lem_9943 (hx j) k
  mono s s' p p' q hs hs' e e' aux_sym_6589 hq := lim.le hs' hs fun k =>
    hf.aux_sym_8186.mono (auxDef_13660 k s) (auxDef_13660 k s') p p' q (aux_lem_20995 hs k) (aux_lem_20995 hs' k) e e' aux_sym_6589
      fun i i' hi => ⟨congrArg (aux_sym_1917.pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  aux_sym_9805 s u s' hs hs' hb := lim.le (aux_sym_10109.AuxNs91.aux_sym_39 hs hs') hb fun k => by
    rw [aux_eq_lem_9360, eq_of_matrix_lem_734]
    exact hf.aux_sym_8186.aux_sym_9805 _ u _ (aux_lem_20995 hs k) (aux_lem_20995 hs' k) (by rw [← eq_of_matrix_lem_734]; exact aux_lem_20995 hb k)
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' aux_sym_10396 hd := by
    have hs' : (s.auxDef_11642 fun x => x.add x').AuxNs91 aux_sym_1917.AuxNs423 :=
      And.intro (fun i => aux_lem_12115.add (hs.1 i) hx' (on i) aux_sym_10396 hd) hs.2
    refine lim.eq hs' hs fun k => ?_
    have e : auxDef_13660 k (s.auxDef_11642 fun x => x.add x') = (auxDef_13660 k s).auxDef_11642 fun y => y.add (x'.pull k) := by
      simp only [auxDef_13660, aux_sym_10109.auxDef_11642, aux_sym_1917.aux_eq_lem_4721]
    rw [e]
    exact hf.aux_sym_8186.context (auxDef_13660 k s) (aux_sym_247.aux_decl_424 k I) (aux_sym_247.aux_decl_424 k I') (x'.pull k) (aux_lem_20995 hs k)
      (fun i => (aux_sym_1917.aux_lem_27637 k (hs.1 i) (on i)).2) (aux_lem_9943 hx' k) (aux_sym_1917.aux_lem_27637 k hx' aux_sym_10396).2
      (aux_sym_1917.aux_lem_10696 k hd k)
  raise s c hs := lim.aux_sym_5763 (s := s.aux_sym_2890 fun i => s.β i + c) hs ((lim.tendsto s hs).add_const _) fun k =>
    hf.aux_sym_8186.raise (auxDef_13660 k s) c (aux_lem_20995 hs k)
end AuxNs1147

theorem aux_lem_24177 (m : AuxNs6375 auxDef_9505) : AuxNs6835 aux_sym_1917.AuxNs423 (integralCardDef (filterDef_5 m)) fun ℓ => filterDef (m.Δ ℓ) :=
  have lim := aux_lem_15281 m
  have h_step_5520 : ∀ ℓ : ℕ, ℓ.Prime → AuxNs1147 (m.Δ ℓ) (filterDef (m.Δ ℓ)) :=
    fun _ hℓ => aux_lem_15159 (m.aux_lem_7770.of_prime_lem_7 hℓ)
  { aux_sym_8186 := fun ℓ hℓ => (h_step_5520 ℓ hℓ).aux_sym_8186 (m.aux_lem_7770.of_prime_lem_7 hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (h_step_5520 ℓ hℓ).eq hs' hs fun k =>
      m.aux_sym_1155.prime ℓ hℓ _ i (aux_lem_20995 hs k) (aux_lem_20995 hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((h_step_5520 ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.aux_sym_1155.le ℓ hℓ _ (aux_lem_20995 hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, aux_sym_8509, aux_sym_4185⟩ := sum_le_of_matrix_tendsto_lem atTop s.v s.β
        (fun k β => integralCardDef m.F (auxDef_13660 k (s.aux_sym_2890 β))) (fun β => integralCardDef (filterDef_5 m) (s.aux_sym_2890 β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (integralCardDef m.F (auxDef_13660 k s) - m.Δ ℓ (auxDef_13660 k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (integralCardDef (filterDef_5 m) s - filterDef (m.Δ ℓ) s)) (fun β => lim.tendsto (s.aux_sym_2890 β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((h_step_5520 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.aux_sym_1155.star _ (aux_lem_20995 hs k) P hP)
      exact ⟨sh, w, share, aux_sym_8509, aux_sym_4185.trans (le_add_of_nonneg_right hε.le)⟩ }

end aux_sym_4249.AuxNs640
