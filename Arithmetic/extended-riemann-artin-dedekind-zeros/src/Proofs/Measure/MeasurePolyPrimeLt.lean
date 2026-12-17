module
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasurePolyDet2
import Proofs.Topology.PrimeTendstoNhdsEq4

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs3021
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → aux_sym_6424 M) (s : OnePoint K)

omit [Infinite K] in
private theorem aux_lt_lem_883 (f : ℕ) : (0 : ℝ) < ((p : ℝ≥0) ^ f : ℝ≥0) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (aux_ne_zero_lem_371 p f))

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] in
private theorem nnreal_eq_lem_9 (f : ℕ) (x : aux_sym_6424 M) :
    (p : ℝ≥0) ^ (f + f) • x = ((p ^ f : ℕ) : ℝ≥0) • ((p : ℝ≥0) ^ f • x) := by
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem aux_le_lem_10288 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (s') :
    aux_sym_2804 (aux_sym_10283 p N z s) ≤ aux_sym_2804 (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s') := by
  have key : ∀ f, aux_sym_2804 (aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v)) s) ≤
      aux_sym_2804 (aux_sym_10283 p N (fun v => d.aux_sym_4638 (aux_sym_5829 p f (z v))) s') := by
    intro f
    obtain ⟨D, hD⟩ := aux_exists_lem_113 p N f z
    obtain ⟨D', hD'⟩ := aux_lem_28359 p N f (y := fun v => d.aux_sym_4638 (aux_sym_5829 p f (z v))) fun v _ =>
      ⟨p ^ f * f, by rw [← d.eq_of_nnreal_lem_300]; exact AuxNs3021.aux_lem_12947 d (nnreal_lem_24 p f (z v))⟩
    have h := aux_le_lem_8271 d D D' (hD'.g.trans hD.g.symm)
        (fun v => by rw [hD'.z, hD.z, d.eq_of_nnreal_lem_300])
      _ _ (aux_ne_zero_lem_515 (aux_sym_196 p f s)) (aux_ne_zero_lem_515 (aux_sym_196 p f s'))
    rw [hD.fib, hD'.fib, aux_eq_lem_14871, aux_eq_lem_14871] at h
    exact le_of_mul_le_mul_left h (aux_lt_lem_883 p f)
  have cn : Continuous (aux_sym_2804 : aux_sym_6424 M → ℝ) := continuous_id.dist continuous_const
  have h_step_23346 : Continuous (aux_sym_2804 : aux_sym_6424 M' → ℝ) := continuous_id.dist continuous_const
  have lo := (cn.tendsto _).comp (tendsto_nhds_lem_216 p N z s)
  have hi := (h_step_23346.tendsto _).comp (tendsto_nhds_lem_46 p N (y := fun f v => d.aux_sym_4638 (aux_sym_5829 p f (z v)))
    (fun v _ => (d.aux_lem_6366.continuous.tendsto _).comp (tendsto_nhds_lem_99 p (z v))) s')
  exact le_of_tendsto_of_tendsto' lo hi key

theorem aux_lem_9654 {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) :
    aux_sym_6440.AuxNs5301 n n' (aux_sym_10283 p N z s) := fun a =>
  mem_of_card_lem_13 p N (𝒟 := {S | aux_sym_6440.AuxNs6352 n n' S}) hn.aux_subset_lem_98.2.1 hn.aux_subset_lem_98.1
    hn.aux_subset_lem_98.2.2.2.2 (fun D hD q hq b =>
        aux_lem_4136 n n' hn D (fun v => hD v) q hq b) hk s a

omit [Infinite K] in
private theorem aux_eq_lem_6872 {φ : ℝ → ℝ} (h : aux_sym_6440.AuxNs1460 φ) (x : aux_sym_6424 M) {a c : ℝ}
    (hc : ∀ b, a ≤ φ b ↔ c ≤ b) :
    (aux_sym_6440.comp φ h x).step a = x.step c := by
  rw [aux_sym_6440.aux_sym_9987]
  exact le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb))
      (le_iSup₂_of_le c ((hc c).2 le_rfl) le_rfl)

private theorem aux_lem_29433 {φ : ℝ → ℝ} (h : aux_sym_6440.AuxNs1460 φ) : aux_sym_6440.AuxNs1460 fun a => -φ (-a) :=
  ⟨fun _ _ hab => neg_le_neg (h.mono (neg_le_neg hab)), h.aux_sym_1741.imp fun _ hC a =>
      by simpa using hC (-a)⟩

private theorem aux_lem_12704 : aux_sym_6440.AuxNs1460 fun a : ℝ => ((⌊a⌋ : ℤ) : ℝ) :=
  ⟨fun _ _ h => Int.cast_le.2 (Int.floor_mono h), 1, fun a => abs_le.2
    ⟨by linarith [Int.lt_floor_add_one a, neg_abs_le a], by linarith [Int.floor_le a, le_abs_self a]⟩⟩

private theorem aux_lem_25241 (t : ℝ≥0) : aux_sym_6440.AuxNs1460 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) t.2⟩

private theorem of_nnreal_lem_290 (A : ℝ≥0) : aux_sym_6440.AuxNs1460 fun a => max (-(A : ℝ)) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

omit [Infinite K] in
private theorem aux_eq_lem_2663 (x : aux_sym_6424 M) : x.aux_decl_82 1 0 one_pos = aux_sym_6440.comp _ aux_lem_12704 x :=
  aux_sym_6440.ext (funext fun a => by
    rw [aux_sym_6440.aux_eq_lem_12189, aux_eq_lem_6872 _ x fun b => Int.ceil_le.symm.trans Int.le_floor]
    simp)

omit [CharP K p] [PerfectRing K p] in
private theorem nnreal_eq_lem_82 (f : ℕ) (x : ℝ≥0) :
    (p : ℝ≥0) ^ (f + f) * (x / (p : ℝ≥0) ^ f) = x * (p : ℝ≥0) ^ f := by
  have := aux_ne_zero_lem_371 p f
  rw [pow_add]
  field_simp

private theorem nnreal_sum_mem_lem {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • aux_sym_5829 p f n) s =
      aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • aux_sym_5829 p f n := by
  have l₁ := aux_lem_25241 ((p : ℝ≥0) ^ f)
  have l₂ := of_nnreal_lem_290 ((p ^ f * f : ℕ) : ℝ≥0)
  have e : (p : ℝ≥0) ^ f • aux_sym_5829 p f n = aux_sym_6440.comp _ aux_lem_12704 (aux_sym_6440.comp _ l₂ (aux_sym_6440.comp _ l₁ n)) := by
    rw [aux_eq_lem_14205, aux_decl_664, aux_eq_lem_2663, aux_sym_6440.eq_of_nnreal_lem_430 _ l₂, aux_sym_6440.eq_of_nnreal_lem_81 _ l₁]
  have o₁ := hn.comp _ l₁ (aux_lem_29433 l₁)
  have o₂ := o₁.comp _ l₂ (aux_lem_29433 l₂)
  have aux_sym_2786 := o₂.comp _ aux_lem_12704 (aux_lem_29433 aux_lem_12704)
  rw [← e] at aux_sym_2786
  let c : AuxNs66 M := ⟨_, _, p ^ f * f, aux_sym_2786, nnreal_lem_24 p f n⟩
  have sub : ∀ S, aux_sym_6440.AuxNs6352 n n' S → aux_sym_6440.AuxNs6352 c.z c.z' S := fun S hS => by
    show aux_sym_6440.AuxNs6352 ((p : ℝ≥0) ^ f • aux_sym_5829 p f n) _ S
    rw [e]
    exact o₂.aux_lem_24368 _ _ (aux_lem_29433 aux_lem_12704)
      (o₁.aux_lem_24368 _ _ (aux_lem_29433 l₂) (hn.aux_lem_24368 _ _ (aux_lem_29433 l₁) hS))
  have aux_sym_8706 : ∀ v ∈ N, aux_sym_6440.AuxNs5301 c.z c.z' (aux_sym_5829 p f (z v)) := fun v aux_sym_6589 a =>
    aux_mem_lem_2610 p (𝒟 := {S | aux_sym_6440.AuxNs6352 c.z c.z' S}) aux_sym_2786.aux_subset_lem_98.2.1
        aux_sym_2786.aux_subset_lem_98.1
      (fun b => sub _ (hk v aux_sym_6589 b)) f a
  have aux_sym_5223 : ∀ v, (p : ℝ≥0) ^ (f + f) • (aux_sym_5829 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • aux_sym_5829 p f n) =
      (p : ℝ≥0) ^ (f + f) • aux_sym_5829 p f (z v) ⊞₂ (m v : ℝ≥0) • c.z := fun v => by
    show _ = _ ⊞₂ (m v : ℝ≥0) • ((p : ℝ≥0) ^ f • aux_sym_5829 p f n)
    rw [aux_sym_7451, smul_smul, smul_smul, nnreal_eq_lem_82]
  obtain ⟨D, hD⟩ := aux_lem_28359 p N (f + f) (y := fun v => aux_sym_5829 p f (z v)) fun v _ =>
    ⟨_, by rw [nnreal_eq_lem_9]; exact (nnreal_lem_24 p f (z v)).smul _⟩
  obtain ⟨D', hD'⟩ := aux_lem_28359 p N (f + f)
    (y := fun v => aux_sym_5829 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • aux_sym_5829 p f n) fun v _ =>
    ⟨_, by rw [aux_sym_5223, nnreal_eq_lem_9]; exact ((nnreal_lem_24 p f (z v)).smul
        _).box ((nnreal_lem_24 p f n).smul _)⟩
  have box := nnreal_sum_eq_lem_3 c D D' (hD'.g.trans hD.g.symm)
    (fun v => by rw [hD.z v]; exact c.aux_sym_2786.aux_sym_5039 (aux_sym_8706 _ (aux_lem_22181 N v)) _)
    (fun v => m (aux_sym_118 N v)) (fun v => by rw [hD'.z v, hD.z v]; exact aux_sym_5223 _) _
        (aux_ne_zero_lem_515 (aux_sym_196 p (f + f) s))
  rw [hD'.fib, hD.fib] at box
  refine aux_eq_lem_13820 (aux_ne_zero_lem_371 p (f + f)) ?_
  rw [box, aux_sym_7451]
  congr 1
  have hs : ∑ v, ((m (aux_sym_118 N v) : ℕ) : ℝ≥0) = ∑ w ∈ N, (m w : ℝ≥0) := sum_eq_of_finset_lem_102 N fun w =>
      (m w : ℝ≥0)
  show _ • ((p : ℝ≥0) ^ f • aux_sym_5829 p f n) = _
  rw [smul_smul, smul_smul, Nat.cast_sum, hs, ← Finset.sum_div, nnreal_eq_lem_82]

theorem sum_eq_of_nnreal_lem_13 {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    aux_sym_10283 p N (fun v => z v ⊞₂ a v • n) s = aux_sym_10283 p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have lhs := tendsto_nhds_lem_46 p N (y := fun f v => aux_sym_5829 p f (z v) ⊞₂
      (⌊(a v : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0) • aux_sym_5829 p f n) (fun v _ => AuxNs3021.tendsto_nhds_lem_123
    (tendsto_nhds_lem_99 p (z v)) (AuxNs3021.tendsto_nhds_of_nnreal_lem_4 (tendsto_nhds_of_prime_lem p (a v)) (tendsto_nhds_lem_99 p n))) s
  have rhs := AuxNs3021.tendsto_nhds_lem_123 (tendsto_nhds_lem_216 p N z s) (AuxNs3021.tendsto_nhds_of_nnreal_lem_4
    (tendsto_finsetSum N fun v _ => tendsto_nhds_of_prime_lem p (a v)) (tendsto_nhds_lem_99 p n))
  exact tendsto_nhds_unique lhs (rhs.congr fun f =>
    (nnreal_sum_mem_lem p N z s hn hk f fun v => ⌊(a v : ℝ) * p ^ f⌋₊).symm)

private theorem of_card_lem_51 {𝒱 : Set (AuxNs420 M)} {y : OnePoint K → aux_sym_6424 M}
    (hy : ∀ v ∈ N, ∀ a, AuxStruct26.AuxNs457 𝒱 Unit ((y v).step a)) {f : ℕ} {D : AuxStruct29 M N.card}
        (hD : AuxNs2493 p N f (fun v => aux_sym_5829 p f (y v)) D) (v : Fin N.card) (a : ℝ) :
    AuxStruct26.AuxNs457 𝒱 Unit ((D.z v).step a) := by
  rw [hD.z v, aux_sym_6440.aux_sym_10291 (aux_ne_zero_lem_371 p f)]
  exact aux_mem_lem_2610 p (𝒟 := {S | AuxStruct26.AuxNs457 𝒱 Unit S}) (AuxStruct26.AuxNs457.top Unit) (AuxStruct26.AuxNs457.bot Unit)
    (hy _ (aux_lem_22181 N v)) f _

theorem aux_eq_lem_2309 {𝒰 𝒰' : Set (AuxNs420 M)} (h : Indep 𝒰 𝒰')
    (hz : ∀ v ∈ N, ∀ a, AuxStruct26.AuxNs457 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, AuxStruct26.AuxNs457 𝒰' Unit ((z' v).step a)) :
    aux_sym_10283 p N (fun v => z v ⊞₂ z' v) s = aux_sym_10283 p N z s ⊞₂ aux_sym_10283 p N z' s := by
  have key : ∀ f, aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v) ⊞₂ aux_sym_5829 p f (z' v)) s =
      aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v)) s ⊞₂ aux_sym_10283 p N (fun v => aux_sym_5829 p f (z' v)) s := by
    intro f
    obtain ⟨E, hE⟩ := aux_exists_lem_113 p N f z
    obtain ⟨E', h_step_42058⟩ := aux_exists_lem_113 p N f z'
    obtain ⟨E'', h_step_311⟩ := aux_lem_28359 p N f
        (y := fun v => aux_sym_5829 p f (z v) ⊞₂ aux_sym_5829 p f (z' v)) fun v _ =>
      ⟨_, by rw [aux_sym_7451]; exact (nnreal_lem_24 p f (z v)).box (nnreal_lem_24 p f (z' v))⟩
    have sum := aux_sym_10033.add h E E' E'' (of_card_lem_51 p N hz hE) (of_card_lem_51 p N hz' h_step_42058)
      ⟨h_step_42058.g.trans hE.g.symm, h_step_311.g.trans hE.g.symm⟩
          (fun v => by rw [h_step_311.z, hE.z, h_step_42058.z, aux_sym_7451])
      _ (aux_ne_zero_lem_515 (aux_sym_196 p f s))
    rw [h_step_311.fib, hE.fib, h_step_42058.fib, ← aux_sym_7451] at sum
    exact aux_eq_lem_13820 (aux_ne_zero_lem_371 p f) sum
  exact tendsto_nhds_unique (tendsto_nhds_lem_46 p N
      (fun v _ => AuxNs3021.tendsto_nhds_lem_123 (tendsto_nhds_lem_99 p (z v))
      (tendsto_nhds_lem_99 p (z' v))) s)
    ((AuxNs3021.tendsto_nhds_lem_123 (tendsto_nhds_lem_216 p N z s) (tendsto_nhds_lem_216 p N z' s)).congr
        fun f => (key f).symm)

end aux_sym_4249.aux_sym_1256
