module

public import Proofs.Matrix.MatrixFilterNorm2
public import Proofs.Integration.IntegralFilterLog
import Proofs.Finset.FinsetIff

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs559
variable {I : Finset auxDef_9505}

theorem eq_zero_of_finset_lem_42 (I : Finset auxDef_9505) : aux_sym_6188 I (⊤ : aux_sym_384 auxDef_9505) = 0 := by
  rw [aux_sym_6188]
  refine Finset.expect_eq_zero fun a _ => ?_
  simp

open Classical in
private theorem aux_lt_lem_1273 (Y : aux_sym_384 auxDef_9505) (a : aux_decl_75 I) :
    (0 : ℝ) < dens (univ.filter fun b : aux_decl_75 I => Y (aux_sym_383 I a) (aux_sym_383 I b)) := by
  have : (univ.filter fun b : aux_decl_75 I => Y (aux_sym_383 I a) (aux_sym_383 I b)).Nonempty := ⟨a, by simp⟩
  exact_mod_cast this.dens_pos

private theorem aux_lem_32711 (ω : auxDef_77 auxDef_9505) : aux_sym_3124 I ω (aux_sym_383 I fun n => ω n) :=
  AuxNs2836.aux_iff_lem_2007.2 fun n hn => by simp [aux_sym_383, hn]

theorem aux_lt_lem_253 {Y Y' : aux_sym_384 auxDef_9505} (hY : Y.aux_sym_7508 I) (h : Y < Y') : aux_sym_6188 I Y' < aux_sym_6188 I Y := by
  classical
  have hsub : ∀ a : aux_decl_75 I, (univ.filter fun b : aux_decl_75 I => Y (aux_sym_383 I a) (aux_sym_383 I b)) ⊆
      univ.filter fun b : aux_decl_75 I => Y' (aux_sym_383 I a) (aux_sym_383 I b) := fun a b hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact h.le hb
  obtain ⟨ω, ω', h', hn⟩ : ∃ ω ω', Y' ω ω' ∧ ¬Y ω ω' := by
    by_contra hc
    push Not at hc
    exact h.not_ge fun _ _ e => hc _ _ e
  have hY' : Y'.aux_sym_7508 I := le_trans hY h.le
  rw [aux_sym_6188, aux_sym_6188]
  refine Finset.expect_lt_expect (fun a _ => ?_) ⟨fun n => ω n, mem_univ _, ?_⟩
  · refine neg_le_neg (Real.log_le_log (aux_lt_lem_1273 Y a) ?_)
    exact_mod_cast dens_le_dens (hsub a)
  · refine neg_lt_neg (Real.log_lt_log (aux_lt_lem_1273 Y _) ?_)
    have : (univ.filter fun b : aux_decl_75 I => Y (aux_sym_383 I fun n => ω n) (aux_sym_383 I b)) ⊂
        univ.filter fun b : aux_decl_75 I => Y' (aux_sym_383 I fun n => ω n) (aux_sym_383 I b) := by
      refine (ssubset_iff_of_subset (hsub _)).2 ⟨fun n => ω' n, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact Y'.trans (Y'.symm (hY' (aux_lem_32711 ω))) (Y'.trans h' (hY' (aux_lem_32711 ω')))
      · simp only [mem_filter, mem_univ, true_and]
        exact fun e => hn (Y.trans (hY (aux_lem_32711 ω)) (Y.trans e (Y.symm (hY (aux_lem_32711 ω')))))
    exact_mod_cast dens_lt_dens this

theorem integral_sum_eq_lem {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ) (c : Fin q → ℝ)
    (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  have hle : ∀ i : Fin q, E i.succ ≤ E i.castSucc := fun i => hE Fin.castSucc_lt_succ.le
  have hint : ∀ i : Fin q, IntervalIntegrable f volume (E i.castSucc) (E i.succ) := fun i => by
    refine IntervalIntegrable.symm ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)]
    exact (integrableOn_const (by simp)).congr_fun (fun h hh => (hf i h hh).symm) measurableSet_Ioc
  have aux_sym_1515 : ∀ i : Fin q, ∫ h in E i.castSucc..E i.succ, f h = -(c i * (E i.castSucc - E i.succ)) := fun i => by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (hle i),
      setIntegral_congr_fun measurableSet_Ioc (hf i), setIntegral_const, Real.volume_real_Ioc_of_le (hle i),
      smul_eq_mul, mul_comm]
  let a : ℕ → ℝ := fun k => if h : k < q + 1 then E ⟨k, h⟩ else 0
  have ha : ∀ i : Fin q, a i = E i.castSucc ∧ a (i + 1) = E i.succ := fun i =>
    ⟨dite_eq_left (by omega), dite_eq_left (by omega)⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := a) (n := q)
    fun k hk => by
      rw [(ha ⟨k, hk⟩).1, (ha ⟨k, hk⟩).2]
      exact hint _
  rw [Finset.sum_range, show a 0 = E 0 from dite_eq_left (by omega),
    show a q = E (Fin.last q) from dite_eq_left (by omega)] at hsum
  rw [intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ha i).1, (ha i).2, aux_sym_1515, neg_neg]

structure AuxNs1512 (I : Finset auxDef_9505) where
  q : ℕ
  Y : Fin (q + 1) → aux_sym_384 auxDef_9505
  mono : StrictMono Y
  bot : Y 0 = aux_sym_3124 I
  top : Y (Fin.last q) = ⊤

theorem aux_eq_lem_10048 {S : Set (aux_sym_384 auxDef_9505)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S) (hI : ∀ Y ∈ S, aux_sym_384.aux_sym_7508 Y I) :
    ∃ c : AuxNs1512 I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  let T : Set (aux_sym_384 auxDef_9505) := insert (aux_sym_3124 I) (insert ⊤ S)
  have hon : ∀ Y ∈ T, aux_sym_3124 I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have hT : IsChain (· ≤ ·) T :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun Y hY _ => .inl (hon Y (.inr hY))
  have : Fintype T := ((hS.insert _).insert _).fintype
  let : LinearOrder T := hT.lt_of_le.linearOrder
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card T = q + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨⟨_, .inl rfl⟩⟩).ne'
  let σ := monoEquivOfFin T hq
  have hm : StrictMono fun m => (σ m : aux_sym_384 auxDef_9505) := fun _ _ h => σ.strictMono h
  have hs : ∀ Y ∈ T, ∃ m, (σ m : aux_sym_384 auxDef_9505) = Y := fun Y hY => ⟨σ.symm ⟨Y, hY⟩, by simp⟩
  refine ⟨⟨q, fun m => σ m, hm, le_antisymm ?_ (hon _ (σ 0).2), top_le_iff.1 ?_⟩, fun Y hY => hs Y (.inr (.inr hY))⟩
  · obtain ⟨m, e⟩ := hs _ (.inl rfl)
    exact e ▸ hm.monotone (Fin.zero_le m)
  · obtain ⟨m, e⟩ := hs ⊤ (.inr (.inl rfl))
    exact e ▸ hm.monotone (Fin.le_last m)

namespace AuxNs1512
variable (c : AuxNs1512 I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).aux_sym_7508 I := c.bot.ge.trans (c.mono.monotone (Fin.zero_le m))

def e (i : Fin c.q) : ℝ := aux_sym_6188 I (c.Y i.castSucc) - aux_sym_6188 I (c.Y i.succ)

theorem aux_lem_21919 : StrictAnti fun m => aux_sym_6188 I (c.Y m) := fun m _ h => aux_lt_lem_253 (c.on m) (c.mono h)

theorem aux_sym_1729 (i : Fin c.q) : 0 < c.e i := sub_pos.2 (c.aux_lem_21919 Fin.castSucc_lt_succ)

structure AuxNs1460 (x : aux_sym_1917 auxDef_9505) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : aux_sym_1917 auxDef_9505} {ξ aux_sym_444 : Fin c.q → ℝ}

private theorem aux_eq_lem_1265 (hx : AuxNs2717 I x) {t : ℝ} (ht : 0 < t) : x.aux_decl_158 I t = x t := sup_eq_left.2 (hx.2.pos t ht)

private theorem aux_eq_lem_16235 (hx : AuxNs2717 I x) {t : ℝ} (ht : t ≤ 0) : x.aux_decl_158 I t = aux_sym_3124 I := by
  rw [aux_sym_1917.aux_decl_158, hx.1.2 t ht, bot_sup_eq]

theorem aux_lem_26094 (hx : AuxNs2717 I x) (h : ∀ t, ∃ m, c.Y m = x.aux_decl_158 I t) : ∃ ξ, c.AuxNs1460 x ξ := by
  have key : ∀ i : Fin c.q, ∃ ξ, 0 ≤ ξ ∧ ∀ t, x t ≤ c.Y i.castSucc ↔ t ≤ ξ := fun i => by
    let S := {t | x t ≤ c.Y i.castSucc}
    have h0 : (0 : ℝ) ∈ S := (hx.1.2 0 le_rfl).le.trans bot_le
    obtain ⟨T, hT⟩ := hx.2.high
    have hb : BddAbove S := ⟨T, fun t ht => le_of_not_gt fun hlt => by
      have := (hT.ge.trans (hx.2.mono hlt.le)).trans ht
      rw [← c.top] at this
      exact (c.mono (Fin.castSucc_lt_last i)).not_ge this⟩
    refine ⟨sSup S, le_csSup hb h0, fun t => ⟨fun ht => le_csSup hb ht, fun ht => ?_⟩⟩
    obtain ⟨ε, hε, hl⟩ := hx.2.left (sSup S)
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_lt_self (sSup S) hε)
    exact (hx.2.mono ht).trans ((hl s ⟨hlt, le_csSup hb hs⟩).ge.trans hs)
  choose ξ h0 hξ using key
  refine ⟨ξ, h0, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [aux_eq_lem_1265 hx ht] at hm
  exact ⟨m, hm.symm, fun i => by rw [← hξ, ← hm, c.mono.le_iff_le]⟩

theorem aux_sym_621 : c.AuxNs1460 aux_sym_1917.aux_sym_256 0 where
  nonneg _ := le_rfl
  eq t ht := ⟨Fin.last _, by rw [AuxNs2836.aux_sym_24, ite_eq_right ht.not_ge, c.top], fun i =>
    iff_of_false (Fin.castSucc_lt_last i).not_ge ht.not_ge⟩

theorem AuxNs1460.aux_decl_870 (h : c.AuxNs1460 x ξ) {y : ℝ} (hy : 0 ≤ y) : c.AuxNs1460 (aux_decl_870 x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [zero_smul, AuxNs65.aux_decl_870, ite_eq_left le_rfl]
    exact aux_sym_621
  rw [AuxNs65.aux_decl_870, ite_eq_right hy.not_ge]
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, hm, fun i => by rw [hi, div_le_iff₀' hy, Pi.smul_apply, smul_eq_mul]⟩

theorem AuxNs1460.aux_sym_217 (h : c.AuxNs1460 x ξ) (hx : AuxNs2717 I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (aux_sym_6188 I (c.Y i.succ)) (aux_sym_6188 I (c.Y i.castSucc))) : x.aux_sym_217 I s = ξ i := by
  have key : ∀ m, s ≤ aux_sym_6188 I (c.Y m) ↔ m ≤ i.castSucc := fun m =>
    ⟨fun hm => le_of_not_gt fun hlt => (hm.trans (c.aux_lem_21919.antitone
      (Fin.castSucc_lt_iff_succ_le.1 hlt))).not_gt hs.1, fun hm => hs.2.trans (c.aux_lem_21919.antitone hm)⟩
  have : {t | s ≤ aux_sym_6188 I (x.aux_decl_158 I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · rw [Set.mem_ofPred, aux_eq_lem_16235 hx ht, ← c.bot, key]
      exact iff_of_true (Fin.zero_le _) (ht.trans (h.nonneg i))
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      rw [Set.mem_ofPred, aux_eq_lem_1265 hx ht, hm, key, hi, Set.mem_Iic]
  rw [aux_sym_1917.aux_sym_217, this, csSup_Iic]

theorem AuxNs1460.aux_sym_4755 (h : c.AuxNs1460 x ξ) (h' : c.AuxNs1460 x' aux_sym_444) (hx : AuxNs2717 I x) (hx' : AuxNs2717 I x') :
    aux_sym_1917.aux_sym_4755 I x x' = ∑ i, ξ i * aux_sym_444 i * c.e i := by
  have := integral_sum_eq_lem (fun m => aux_sym_6188 I (c.Y m)) c.aux_lem_21919.antitone
    (fun s => x.aux_sym_217 I s * x'.aux_sym_217 I s) (fun i => ξ i * aux_sym_444 i) fun i s hs => by
      rw [h.aux_sym_217 hx i hs, h'.aux_sym_217 hx' i hs]
  rw [c.top, c.bot, eq_zero_of_finset_lem_42] at this
  exact this

open Classical in
theorem AuxNs1460.aux_lt_lem_116 (h : c.AuxNs1460 x ξ) : AuxNs6574 x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have key : ∀ i : Fin c.q, m ≤ i.castSucc ↔ m' ≤ i.castSucc := fun i => by
    rw [hi, hi']
    refine ⟨fun hle => ?_, hst.trans⟩
    exact (hE (ξ i) (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i), hs.trans_le hle⟩)).resolve_left hle.not_gt
  have hmm : m = m' := by
    rcases m.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl <;> rcases m'.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · exact le_antisymm ((key i').2 le_rfl) ((key i).1 le_rfl)
    · exact absurd ((key i).1 le_rfl) (Fin.castSucc_lt_last i).not_ge
    · exact absurd ((key i').2 le_rfl) (Fin.castSucc_lt_last i').not_ge
    · rfl
  rw [hm, hm', hmm]

theorem AuxNs1460.mem_of_finset_lem_33 (h : c.AuxNs1460 x ξ) {E : Finset ℝ} (hE : AuxNs6574 x E) {i : Fin c.q} (hi : 0 < ξ i) :
    ξ i ∈ E := by
  by_contra hn
  have aux_sym_398 : ∀ᶠ t in 𝓝[>] ξ i, ∀ e ∈ E, e < ξ i ∨ t ≤ e := (eventually_all_finset E).2 fun e he => by
    rcases lt_trichotomy e (ξ i) with hlt | rfl | hlt
    · exact .of_forall fun _ => .inl hlt
    · exact absurd he hn
    · exact (eventually_le_nhds hlt).filter_mono nhdsWithin_le_nhds |>.mono fun _ ht => .inr ht
  obtain ⟨t, ht, hlt⟩ := (aux_sym_398.and self_mem_nhdsWithin).exists
  have hlt : ξ i < t := hlt
  obtain ⟨m, hm, h₁⟩ := h.eq _ hi
  obtain ⟨m', hm', h₂⟩ := h.eq t (hi.trans hlt)
  have hmm : m = m' := c.mono.injective (by rw [← hm, ← hm', hE.2 _ t hi hlt.le ht])
  exact hlt.not_ge ((h₂ i).1 (hmm ▸ (h₁ i).2 le_rfl))

end AuxNs1512

theorem aux_exists_lem_456 {x x' : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (hx' : AuxNs2717 I x') (hc : aux_sym_1917.AuxNs6159 I x x') :
    ∃ (c : AuxNs1512 I) (ξ aux_sym_444 : Fin c.q → ℝ), c.AuxNs1460 x ξ ∧ c.AuxNs1460 x' aux_sym_444 := by
  have hfin : ∀ {x : aux_sym_1917 auxDef_9505}, AuxNs2717 I x → (Set.range (x.aux_decl_158 I)).Finite := fun {x} hx =>
    (hx.2.finite.image (· ⊔ aux_sym_3124 I)).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, hS⟩ := aux_eq_lem_10048 (I := I) ((hfin hx).union (hfin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      exacts [hx.of_finset_lem_24.2.2 s t, hc.2.2 s t, (hc.2.2 t s).symm, hx'.of_finset_lem_24.2.2 s t])
    (by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, hξ⟩ := AuxNs1512.aux_lem_26094 hx fun t => hS _ (.inl ⟨t, rfl⟩)
  obtain ⟨aux_sym_444, h_step_26704⟩ := AuxNs1512.aux_lem_26094 hx' fun t => hS _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, aux_sym_444, hξ, h_step_26704⟩

end aux_sym_4249.AuxNs65.AuxNs559
