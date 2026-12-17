module

public import Proofs.Matrix.MatrixFilterEnnreal2
public import Proofs.Integration.IntegralFilterLog2
import Proofs.Finset.FinsetIff3

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs559
variable {I : Finset auxDef_9505}

theorem eq_zero_of_finset_lem_42 (I : Finset auxDef_9505) : aux_sym_6188 I (⊤ : aux_sym_384 auxDef_9505) = 0 := by
  unfold aux_sym_6188
  exact expect_eq_zero fun a _ => by simp [Setoid.top_def]

open Classical in
private theorem aux_lt_lem_1273 (Y : aux_sym_384 auxDef_9505) (a : aux_decl_75 I) :
    (0 : ℝ) < dens (univ.filter fun b : aux_decl_75 I => Y (aux_sym_383 I a) (aux_sym_383 I b)) := by
  exact_mod_cast Nonempty.dens_pos ⟨a, mem_filter.2 ⟨mem_univ _, Y.iseqv.refl _⟩⟩

private theorem aux_lem_32711 (ω : auxDef_77 auxDef_9505) : aux_sym_3124 I ω (aux_sym_383 I fun n => ω n) :=
  AuxNs2836.aux_iff_lem_2007.2 fun n hn => by simp [aux_sym_383, hn]

theorem aux_lt_lem_253 {Y Y' : aux_sym_384 auxDef_9505} (hY : Y.aux_sym_7508 I) (h : Y < Y') : aux_sym_6188 I Y' < aux_sym_6188 I Y := by
  classical
  obtain ⟨hle, hn⟩ := lt_iff_le_not_ge.1 h
  obtain ⟨ω, ω', h1, h2⟩ : ∃ ω ω', Y' ω ω' ∧ ¬ Y ω ω' := by
    by_contra! H
    exact hn fun a b hab => H a b hab
  have F : ∀ {ω}, Y' ω (aux_sym_383 I fun n => ω n) := (hY.trans hle) (aux_lem_32711 _)
  have sub (a : aux_decl_75 I) : (univ.filter fun b : aux_decl_75 I => Y (aux_sym_383 I a) (aux_sym_383 I b)) ⊆
      univ.filter fun b => Y' (aux_sym_383 I a) (aux_sym_383 I b) :=
    fun b hb => mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hb).2⟩
  have aux_sym_9323 := (ssubset_iff_of_subset (sub fun n => ω n)).2 ⟨fun n => ω' n,
    mem_filter.2 ⟨mem_univ _, Y'.iseqv.trans (Y'.iseqv.symm F) (Y'.iseqv.trans h1 F)⟩,
    fun hb => h2 <| Y.iseqv.trans (hY (aux_lem_32711 ω)) <|
      Y.iseqv.trans (mem_filter.1 hb).2 (Y.iseqv.symm (hY (aux_lem_32711 ω')))⟩
  unfold aux_sym_6188
  exact expect_lt_expect (fun a _ => neg_le_neg (Real.log_le_log (aux_lt_lem_1273 Y a)
    (by exact_mod_cast dens_le_dens (sub a)))) ⟨fun n => ω n, mem_univ _, neg_lt_neg
    (Real.log_lt_log (aux_lt_lem_1273 Y _) (by exact_mod_cast dens_lt_dens aux_sym_9323))⟩

private theorem aux_sym_302 {a b k : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ h ∈ Set.Ioc a b, f h = k) :
    IntervalIntegrable f volume a b ∧ ∫ h in a..b, f h = k * (b - a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_const (C := k) measure_Ioc_lt_top.ne).congr_fun (fun h hh => (hf h hh).symm)
      measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ => k) (.of_forall fun h hh =>
    hf h (by rwa [Set.uIoc_of_le hab] at hh)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

theorem integral_sum_eq_lem {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ)
    (c : Fin q → ℝ) (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  suffices ∀ q (E : Fin (q + 1) → ℝ), Antitone E → ∀ c : Fin q → ℝ,
      (∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) →
      IntervalIntegrable f volume (E (Fin.last q)) (E 0) ∧
        ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) from
    (this q E hE c hf).2
  intro q
  induction q with
  | zero =>
    intro E _ c _
    exact ⟨.refl, by rw [Fin.sum_univ_zero]; exact intervalIntegral.integral_same⟩
  | succ q ih =>
    intro E hE c hf
    obtain ⟨aux_sym_7635, h1⟩ := ih (E ∘ Fin.succ) (hE.comp_monotone (Fin.strictMono_succ.monotone))
      (c ∘ Fin.succ) fun i h hh => hf i.succ h
        (by simpa only [Function.comp_apply, Fin.succ_castSucc] using hh)
    obtain ⟨i0, h0⟩ := aux_sym_302 (hE (Fin.castSucc_lt_succ (i := (0 : Fin (q + 1)))).le) (hf 0)
    simp only [Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one, Fin.castSucc_zero]
      at aux_sym_7635 h1 i0 h0
    refine ⟨aux_sym_7635.trans i0, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals aux_sym_7635 i0, h1, h0, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc]
    ring

structure AuxNs1512 (I : Finset auxDef_9505) where
  q : ℕ
  Y : Fin (q + 1) → aux_sym_384 auxDef_9505
  mono : StrictMono Y
  bot : Y 0 = aux_sym_3124 I
  top : Y (Fin.last q) = ⊤

theorem aux_eq_lem_10048 {S : Set (aux_sym_384 auxDef_9505)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S)
    (hI : ∀ Y ∈ S, aux_sym_384.aux_sym_7508 Y I) : ∃ c : AuxNs1512 I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  have hT := (hS.insert ⊤).insert (aux_sym_3124 I)
  have lo : ∀ Y ∈ insert (aux_sym_3124 I) (insert ⊤ S), aux_sym_3124 I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have ch : IsChain (· ≤ ·) (insert (aux_sym_3124 I) (insert ⊤ S)) :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun b hb _ => .inl (lo b (.inr hb))
  let F := hT.toFinset
  let _ : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun a b => ch.total (hT.mem_toFinset.1 a.2) (hT.mem_toFinset.1 b.2)
    toDecidableLE := Classical.decRel _ }
  have mem {Y} (h : Y ∈ insert (aux_sym_3124 I) (insert ⊤ S)) : Y ∈ F := hT.mem_toFinset.2 h
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card F = q + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨_, mem (.inl rfl)⟩⟩)).symm⟩
  let e := monoEquivOfFin F hq
  refine ⟨⟨q, fun m => (e m).1, Subtype.strictMono_coe _ |>.comp e.strictMono, ?_, ?_⟩,
    fun Y hY => ⟨e.symm ⟨Y, mem (.inr (.inr hY))⟩, by simp⟩⟩
  · exact le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq
      (e.apply_symm_apply ⟨_, mem (.inl rfl)⟩)) (lo _ (hT.mem_toFinset.1 (e 0).2))
  · exact le_antisymm le_top
      ((e.apply_symm_apply ⟨⊤, mem (.inr (.inl rfl))⟩).symm.trans_le (e.monotone (Fin.le_last _)))

namespace AuxNs1512
variable (c : AuxNs1512 I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).aux_sym_7508 I := by
  rw [aux_sym_384.aux_sym_7508, ← c.bot]
  exact c.mono.monotone (Fin.zero_le m)

def e (i : Fin c.q) : ℝ := aux_sym_6188 I (c.Y i.castSucc) - aux_sym_6188 I (c.Y i.succ)

theorem aux_lem_21919 : StrictAnti fun m => aux_sym_6188 I (c.Y m) :=
  fun _ _ h => aux_lt_lem_253 (c.on _) (c.mono h)

theorem aux_sym_1729 (i : Fin c.q) : 0 < c.e i :=
  sub_pos.2 (c.aux_lem_21919 (Fin.castSucc_lt_succ (i := i)))

structure AuxNs1460 (x : aux_sym_1917 auxDef_9505) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : aux_sym_1917 auxDef_9505} {ξ aux_sym_444 : Fin c.q → ℝ}

private theorem aux_eq_lem_1265 (hx : AuxNs2717 I x) {t : ℝ} (ht : 0 < t) : x.aux_decl_158 I t = x t :=
  sup_eq_left.2 (hx.2.pos t ht)

private theorem aux_eq_lem_16235 (hx : AuxNs2717 I x) {t : ℝ} (ht : t ≤ 0) : x.aux_decl_158 I t = aux_sym_3124 I := by
  rw [aux_sym_1917.aux_decl_158, hx.1.2 t ht, bot_sup_eq]

theorem aux_lem_26094 (hx : AuxNs2717 I x) (h : ∀ t, ∃ m, c.Y m = x.aux_decl_158 I t) : ∃ ξ, c.AuxNs1460 x ξ := by
  obtain ⟨t₀, ht₀⟩ := hx.2.high
  have zero (i : Fin c.q) : (0 : ℝ) ∈ {t | x t ≤ c.Y i.castSucc} :=
    (hx.1.2 0 le_rfl).trans_le bot_le
  have bdd (i : Fin c.q) : BddAbove {t | x t ≤ c.Y i.castSucc} := by
    refine ⟨t₀, fun t (ht : x t ≤ _) => le_of_not_gt fun hlt => ?_⟩
    have h1 := (hx.2.mono hlt.le).trans ht
    rw [ht₀, ← c.top] at h1
    exact (c.mono (Fin.castSucc_lt_last i)).not_ge h1
  refine ⟨fun i => sSup {t | x t ≤ c.Y i.castSucc}, fun i => le_csSup (bdd i) (zero i),
    fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [aux_eq_lem_1265 hx ht] at hm
  refine ⟨m, hm.symm, fun i => ⟨fun hmi => le_csSup (bdd i) ?_, fun hti => ?_⟩⟩
  · exact hm.symm.trans_le (c.mono.monotone hmi)
  by_contra hmi
  obtain ⟨ε, hε, hl⟩ := hx.2.left t
  obtain ⟨s, hs : x s ≤ _, aux_sym_1270⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero i⟩ ((sub_lt_self t hε).trans_le hti)
  have : x t ≤ c.Y i.castSucc := by
    rcases le_or_gt t s with h1 | h1
    · exact (hx.2.mono h1).trans hs
    · exact (hl s ⟨aux_sym_1270, h1.le⟩).symm.trans_le hs
  exact (c.mono (not_le.1 hmi)).not_ge (hm.trans_le this)

theorem aux_sym_621 : c.AuxNs1460 aux_sym_1917.aux_sym_256 0 :=
  ⟨fun _ => le_rfl, fun t ht => ⟨Fin.last _, by simp [aux_sym_1917.aux_sym_256, aux_sym_1917.F, ht.not_ge, c.top],
    fun i => by simp [(Fin.castSucc_lt_last i).not_ge, ht.not_ge]⟩⟩

theorem AuxNs1460.aux_decl_870 (h : c.AuxNs1460 x ξ) {y : ℝ} (hy : 0 ≤ y) : c.AuxNs1460 (aux_decl_870 x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [AuxNs65.aux_decl_870] using aux_sym_621
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, by simp [AuxNs65.aux_decl_870, hy.not_ge, aux_sym_1917.aux_sym_226, hm], fun i => by
    rw [hi, div_le_iff₀' hy]; rfl⟩

theorem AuxNs1460.aux_sym_217 (h : c.AuxNs1460 x ξ) (hx : AuxNs2717 I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (aux_sym_6188 I (c.Y i.succ)) (aux_sym_6188 I (c.Y i.castSucc))) : x.aux_sym_217 I s = ξ i := by
  have key (m) : s ≤ aux_sym_6188 I (c.Y m) ↔ m ≤ i.castSucc := by
    refine ⟨fun hm => not_lt.1 fun H => ?_, fun hm => hs.2.trans (c.aux_lem_21919.antitone hm)⟩
    exact (hs.1.trans_le hm).not_ge (c.aux_lem_21919.antitone (Fin.castSucc_lt_iff_succ_le.1 H))
  have : {t | s ≤ aux_sym_6188 I (x.aux_decl_158 I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [aux_eq_lem_16235 hx ht, ← c.bot, key, ht.trans (h.nonneg i)]
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      simp [aux_eq_lem_1265 hx ht, hm, key, hi]
  rw [aux_sym_1917.aux_sym_217, this, csSup_Iic]

theorem AuxNs1460.aux_sym_4755 (h : c.AuxNs1460 x ξ) (h' : c.AuxNs1460 x' aux_sym_444) (hx : AuxNs2717 I x) (hx' : AuxNs2717 I x') :
    aux_sym_1917.aux_sym_4755 I x x' = ∑ i, ξ i * aux_sym_444 i * c.e i := by
  have := integral_sum_eq_lem (fun m => aux_sym_6188 I (c.Y m)) c.aux_lem_21919.antitone
    (fun s => x.aux_sym_217 I s * x'.aux_sym_217 I s) (fun i => ξ i * aux_sym_444 i)
    fun i s hs => by rw [h.aux_sym_217 hx i hs, h'.aux_sym_217 hx' i hs]
  simp only [c.top, c.bot, eq_zero_of_finset_lem_42] at this
  exact this

private theorem aux_le_lem_9832 {n : ℕ} (a b : Fin (n + 1))
    (H : ∀ i : Fin n, b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  exacts [H j le_rfl, Fin.le_last a]

open Classical in
theorem AuxNs1460.aux_lt_lem_116 (h : c.AuxNs1460 x ξ) : AuxNs6574 x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have iff (i : Fin c.q) : m ≤ i.castSucc ↔ m' ≤ i.castSucc := by
    rw [hi, hi']
    exact ⟨fun hsi => (hE _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i),
      hs.trans_le hsi⟩)).resolve_left hsi.not_gt, hst.trans⟩
  rw [hm, hm', le_antisymm (aux_le_lem_9832 _ _ fun i => (iff i).2)
    (aux_le_lem_9832 _ _ fun i => (iff i).1)]

theorem AuxNs1460.mem_of_finset_lem_33 (h : c.AuxNs1460 x ξ) {E : Finset ℝ} (hE : AuxNs6574 x E) {i : Fin c.q}
    (hi : 0 < ξ i) : ξ i ∈ E := by
  by_contra hn
  have ev : ∀ᶠ t in 𝓝[>] ξ i, ξ i < t ∧ ∀ e ∈ E, e < ξ i ∨ t ≤ e := by
    refine (eventually_mem_nhdsWithin (a := ξ i) (s := Set.Ioi _)).and
      ((eventually_all_finset E).2 fun e he => ?_)
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem he hn) with hl | hl
    · exact .of_forall fun _ => .inl hl
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hl)).mono
        fun _ => .inr
  obtain ⟨t, ht, h_step_1203⟩ := ev.exists
  obtain ⟨m, hm, hmi⟩ := h.eq _ hi
  obtain ⟨m', hm', h_step_20067⟩ := h.eq t (hi.trans ht)
  have := hE.2 _ _ hi ht.le h_step_1203
  rw [hm, hm'] at this
  exact ht.not_ge ((h_step_20067 i).1 (c.mono.injective this ▸ (hmi i).2 le_rfl))

end AuxNs1512

theorem aux_exists_lem_456 {x x' : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (hx' : AuxNs2717 I x')
    (hc : aux_sym_1917.AuxNs6159 I x x') :
    ∃ (c : AuxNs1512 I) (ξ aux_sym_444 : Fin c.q → ℝ), c.AuxNs1460 x ξ ∧ c.AuxNs1460 x' aux_sym_444 := by
  have mono {z : aux_sym_1917 auxDef_9505} (hz : AuxNs2717 I z) : Monotone (z.aux_decl_158 I) :=
    fun _ _ hst => sup_le_sup_right (hz.2.mono hst) _
  have fin {z : aux_sym_1917 auxDef_9505} (hz : AuxNs2717 I z) : (Set.range (z.aux_decl_158 I)).Finite :=
    (hz.2.finite.image (· ⊔ aux_sym_3124 I)).subset (Set.range_subset_iff.2 fun t => ⟨z t, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, h_step_13127⟩ := aux_eq_lem_10048 (S := Set.range (x.aux_decl_158 I) ∪ Set.range (x'.aux_decl_158 I))
    ((fin hx).union (fin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      · exact (le_total s t).imp (fun h => mono hx h) (fun h => mono hx h)
      · exact hc.2.2 s t
      · exact (hc.2.2 t s).symm
      · exact (le_total s t).imp (fun h => mono hx' h) (fun h => mono hx' h))
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, h⟩ := AuxNs1512.aux_lem_26094 hx fun t => h_step_13127 _ (.inl ⟨t, rfl⟩)
  obtain ⟨aux_sym_444, h'⟩ := AuxNs1512.aux_lem_26094 hx' fun t => h_step_13127 _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, aux_sym_444, h, h'⟩

end aux_sym_4249.AuxNs65.AuxNs559
