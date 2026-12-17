import Proofs.General.AuxDefs32

namespace aux_sym_5167.AuxNs99
namespace SubmoduleLinearMapNs10
open aux_sym_6463.V IsLocalRing WithZero
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem sum_lem_128 (V : AuxNs5 L W) {ι : Type} (s : Finset ι) (a : ι → W) {e : ι → L} (he : ∀ i, e i ∈ V.V) :
    V.aux_sym_27 (∑ i ∈ s, (a i : K) • e i) = ∑ i ∈ s, residue W (a i) • V.aux_sym_27 (e i) := by
  have m : ∀ i, (a i : K) • e i ∈ V.V := fun i => by
    rw [Algebra.smul_def]; exact mul_mem ((V.above _).2 (a i).2) (he i)
  induction s using Finset.induction_on with
  | empty => simp [V.aux_sym_2057]
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, V.aux_sym_3771 (m i) (sum_mem fun j _ => m j), ih, Algebra.smul_def,
      Algebra.smul_def, V.aux_sym_6601 ((V.above _).2 (a i).2) (he i), V.aux_sym_4371]

section Field
variable [IsAlgClosed K] [aux_sym_6047 K L]

theorem aux_sym_308 (aux_sym_1305 : f ≠ 0) (P : aux_sym_360 K L) : P.1 f ≤ 1 ∧ (aux_sym_3308 K f)⁻ P = 0 ∨ 1 < P.1 f ∧ exp ((aux_sym_3308 K f)⁻ P) = P.1 f := by
  have := aux_lem_26630 (k := K) aux_sym_1305 P
  refine (le_or_gt (P.1 f) 1).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, by rwa [max_eq_right h.le] at this⟩
  rwa [max_eq_left h, ← exp_zero, exp_inj] at this

theorem aux_sym_8657 (aux_sym_1305 : f ≠ 0) : f ∈ aux_sym_2217 (aux_sym_3308 K f)⁻ := exp_iff_lem_10.2 fun P => aux_lem_26630 (k := K) aux_sym_1305 P ▸ le_max_right _ _

theorem aux_lem_114 (aux_sym_1305 : f ≠ 0) {D : aux_sym_4569 K L} {y : L} (h : y ∈ aux_sym_2217 (D + (aux_sym_3308 K f)⁻)) (h' : f * y ∈ aux_sym_2217 (D + (aux_sym_3308 K f)⁻)) :
    y ∈ aux_sym_2217 D := exp_iff_lem_10.2 fun P => by
  rcases aux_sym_308 aux_sym_1305 P with ⟨-, e⟩ | ⟨l, e⟩
  · simpa only [Finsupp.add_apply, e, add_zero] using exp_iff_lem_10.1 h P
  · have := exp_iff_lem_10.1 h' P
    rw [Finsupp.add_apply, exp_add, e, map_mul, mul_comm] at this
    exact le_of_mul_le_mul_right this (zero_lt_one.trans l)

theorem bound (aux_sym_1305 : f ≠ 0) {x : L} (h : ∀ P : aux_sym_360 K L, P.1 f ≤ 1 → P.1 x ≤ 1) : ∃ n : ℕ, x ∈ aux_sym_2217 (n • (aux_sym_3308 K f)⁻) := by
  obtain ⟨E, -, hE⟩ := aux_le_lem_9124 (k := K) x
  obtain ⟨M, hM⟩ := E.finite_range.bddAbove
  refine ⟨M.toNat, exp_iff_lem_10.2 fun P => ?_⟩
  rw [Finsupp.smul_apply]
  rcases aux_sym_308 aux_sym_1305 P with ⟨l, e⟩ | ⟨l, e⟩
  · rw [e, smul_zero]; exact h P l
  · rw [← e, ← exp_zero, exp_lt_exp] at l
    refine (exp_iff_lem_10.1 hE P).trans (exp_le_exp.2 ((hM ⟨P, rfl⟩).trans ?_))
    rw [nsmul_eq_mul]
    nlinarith [Int.self_le_toNat M, Int.natCast_nonneg M.toNat]

theorem split [CharZero K] (h : AuxNs1114) (aux_sym_1305 : f ≠ 0) {D : aux_sym_4569 K L} (hD : 2 * (aux_sym_2928 K L : ℤ) - 1 ≤ D.degree) {x : L}
    (hx : x ∈ aux_sym_2217 (D + (aux_sym_3308 K f)⁻ + (aux_sym_3308 K f)⁻)) : ∃ b ∈ aux_sym_2217 (D + (aux_sym_3308 K f)⁻), x - f * b ∈ aux_sym_2217 (D + (aux_sym_3308 K f)⁻) := by
  obtain ⟨b, hb, hα⟩ := (h K L).2 (D + (aux_sym_3308 K f)⁻) D (le_add_of_nonneg_right (negPart_nonneg _)) hD
    (fun P => if P.1 f ≤ 1 then 0 else x / f) fun P => by
      rcases aux_sym_308 aux_sym_1305 P with ⟨l, e⟩ | ⟨l, e⟩
      · simp [l]
      · have := exp_iff_lem_10.1 hx P
        rw [Finsupp.add_apply, exp_add, e] at this
        simpa only [l.not_ge, ite_false, map_div₀, div_le_iff₀ (zero_lt_one.trans l)] using this
  refine ⟨b, hb, exp_iff_lem_10.2 fun P => ?_⟩
  rcases aux_sym_308 aux_sym_1305 P with ⟨l, e⟩ | ⟨l, e⟩
  · refine P.1.map_sub_le (by simpa only [Finsupp.add_apply, e, add_zero] using exp_iff_lem_10.1 hx P) ?_
    simpa using mul_le_mul' l (exp_iff_lem_10.1 hb P)
  · have := hα P
    simp only [Pi.sub_apply, l.not_ge, ite_false] at this
    rw [show x - f * b = (x / f - b) * f by field_simp, map_mul, Finsupp.add_apply, exp_add, e]
    exact mul_le_mul' this le_rfl

end Field

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct179) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem aux_sym_218 (hf : Transcendental K f) (E : Submodule K L) [FiniteDimensional K E] (b : L)
    (H : ∀ (l : K), ∀ u ∈ E, W.valuation l < 1 → (∀ V ∈ aux_decl_481 W f, l • (b - u) ∈ V.V) →
      ∃ u' ∈ E, ∀ V ∈ aux_decl_481 W f, u' ∈ V.V ∧ V.aux_sym_27 u' = V.aux_sym_27 (l • (b - u))) :
    ∃ u ∈ E, ∀ V ∈ aux_decl_481 W f, b - u ∈ V.V := by
  by_cases hb : b ∈ E
  · exact ⟨b, hb, fun V _ => by simp⟩
  obtain ⟨l, aux_sym_7933, hl⟩ := E.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have hl : ∀ u ∈ E, l u = 0 := fun u hu => hl.le ⟨u, hu, rfl⟩
  obtain ⟨e, -, sp, ind, he⟩ := h.lattice K L W hW f hf (E ⊔ K ∙ b) inferInstance
  have aux_sym_5495 := fun i => (he (e i)).1 ⟨Pi.single i 1, fun j => by
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have : ∃ j, l (e j) ≠ 0 := by
    by_contra! z
    have : Submodule.span K (Set.range e) ≤ LinearMap.ker l := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact z j)
    exact aux_sym_7933 (this (sp.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
  obtain ⟨j, hj⟩ := this
  obtain ⟨i, -, top⟩ := Finset.univ.exists_max_image (fun i => W.valuation (l (e i))) ⟨j, Finset.mem_univ j⟩
  have i0 : W.valuation (l (e i)) ≠ 0 := fun z => hj (by simpa [z] using top j (Finset.mem_univ j))
  obtain ⟨u, hu, _, hc, eq⟩ := Submodule.mem_sup.1 (aux_sym_5495 i).1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have c0 : c ≠ 0 := fun z => i0 (by simp [← eq, z, hl u hu])
  have m : -(c⁻¹ • u) ∈ E := E.neg_mem (E.smul_mem _ hu)
  have eq' : c • (b - -(c⁻¹ • u)) = e i := by rw [← eq, sub_neg_eq_add, smul_add, smul_inv_smul₀ c0, add_comm]
  rcases lt_or_ge (W.valuation c) 1 with lt | ge
  · obtain ⟨u', hu', r⟩ := H c _ m lt (eq' ▸ (aux_sym_5495 i).2)
    rw [eq'] at r
    obtain ⟨a, ha, aux_sym_10896⟩ := (he (e i - u')).2 ⟨sub_mem (aux_sym_5495 i).1 (Submodule.mem_sup_left hu'),
      fun V aux_sym_6617 => sub_mem ((aux_sym_5495 i).2 V aux_sym_6617) (r V aux_sym_6617).1⟩
    have z := Fintype.linearIndependent_iff.1 ind (fun j => residue W ⟨a j, ha j⟩) (funext fun V => by
      have := sum_lem_128 V.1 Finset.univ (fun j => ⟨a j, ha j⟩) fun j => (aux_sym_5495 j).2 _ V.2
      rw [← aux_sym_10896, V.1.aux_eq_lem_5028 ((aux_sym_5495 i).2 _ V.2) (r _ V.2).1, (r _ V.2).2, sub_self] at this
      simpa using this.symm)
    have := congrArg l aux_sym_10896
    rw [map_sub, hl u' hu', sub_zero, map_sum] at this
    refine absurd (congrArg W.valuation this) (ne_of_gt (W.valuation.map_sum_lt i0 fun j _ => ?_))
    have lt := (W.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 (z j))
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_mul' le_rfl (top j (Finset.mem_univ j))).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 i0) lt)
  · refine ⟨_, m, fun V aux_sym_6617 => ?_⟩
    rw [(eq_inv_smul_iff₀ c0).2 eq', Algebra.smul_def]
    refine mul_mem ((V.above _).2 ((W.valuation_le_one_iff _).1 ?_)) ((aux_sym_5495 i).2 V aux_sym_6617)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ ge

theorem aux_sym_5823 {c c' : AuxNs4263 W f} (ht : ∀ O, c'.t O = c.t O * if f ∈ O then 1 else f)
    (hE : ∀ V ∈ aux_decl_481 W f, c'.E V = c.E V + (aux_sym_3308 (ResidueField W) (V.aux_sym_27 f))⁻) {y y' : ∀ V : AuxNs5 L W, V.auxDef_206}
    (e : ∀ V ∈ aux_decl_481 W f, y' V = V.aux_sym_27 f * y V) (hy : c'.auxDef_9412 y) (hy' : c'.auxDef_9412 y') : c.auxDef_9412 y := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  have aux_sym_1305 : ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 f ≠ 0 := fun V m z => ((hV V).2.2.1 f).1 m (z ▸ isAlgebraic_zero)
  refine ⟨fun V m => ?_, fun b b' m m' q => ?_⟩
  · obtain ⟨_, -⟩ := hV V
    exact aux_lem_114 (aux_sym_1305 V m) (hE V m ▸ hy.1 V m) (hE V m ▸ e V m ▸ hy'.1 V m)
  by_cases n : f ∈ b.aux_decl_367 f
  · have := hy.2 b b' m m' q
    rwa [ht, ht, ite_eq_left n, ite_eq_left (q ▸ n), mul_one, mul_one] at this
  · have := hy'.2 b b' m m' q
    rwa [ht, ht, ite_eq_right n, ite_eq_right (q ▸ n), e _ m, e _ m', mul_comm _ f, mul_comm _ f,
      b.1.aux_sym_6601 m.1 ((b.1.V.valuation_le_one_iff _).1 (c.unit b m).le),
      b'.1.aux_sym_6601 m'.1 ((b'.1.V.valuation_le_one_iff _).1 (c.unit b' m').le), mul_div_mul_left _ _ (aux_sym_1305 _ m),
      mul_div_mul_left _ _ (aux_sym_1305 _ m')] at this

variable {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

theorem aux_sym_327 (c : AuxNs4263 W f) (hc : ∀ V ∈ aux_decl_481 W f, 2 * V.g - 1 + ν.aux_decl_114 V ≤ (c.E V).degree) :
    2 * (aux_sym_2928 K L : ℤ) - 1 ≤ c.D.degree := by
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  have e := (h.exact K L W hW f m Q ν).2.2.1 c
  have n := ν.count
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at e n
  have s := Finset.card_eq_sum_card_fiberwise (f := fun b : AuxNs364 L W => b.1) (s := ν.N) (t := fin.toFinset)
    fun b hb => fin.mem_toFinset.2 (ν.on b hb)
  have : ∑ V ∈ fin.toFinset, (2 * V.g - 2 + ν.aux_decl_114 V) < ∑ V ∈ fin.toFinset, (c.E V).degree :=
    Finset.sum_lt_sum_of_nonempty (fin.toFinset_nonempty.2 ne) fun V m => by
      have := hc V (fin.mem_toFinset.1 m); omega
  rw [Finset.sum_add_distrib] at this
  have : (ν.N.card : ℤ) = ∑ V ∈ fin.toFinset, ν.aux_decl_114 V := by rw [s]; simp [AuxNs6813.aux_decl_114]
  omega

theorem aux_sym_302 (c : AuxNs4263 W f) (hc : ∀ V ∈ aux_decl_481 W f, 2 * V.g - 1 + ν.aux_decl_114 V ≤ (c.E V).degree) {x : L}
    (hx : x ∈ aux_sym_2217 (c.D + (aux_sym_3308 K f)⁻ + (aux_sym_3308 K f)⁻)) (aux_sym_4537 : ∀ V ∈ aux_decl_481 W f, x ∈ V.V) :
    ∃ b ∈ aux_sym_2217 (c.D + (aux_sym_3308 K f)⁻), x - f * b ∈ aux_sym_2217 (c.D + (aux_sym_3308 K f)⁻) ∧ ∀ V ∈ aux_decl_481 W f, b ∈ V.V := by
  have aux_sym_1305 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨sec, ⟨p, pt, aux_sym_2382, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨c', ht, hD, hE⟩ := add c p 1
  simp only [one_smul, zpow_one, pt, aux_sym_2382] at ht hD hE
  obtain ⟨b, hb, ha⟩ := split h.aux_sym_5969 aux_sym_1305 (aux_sym_327 h hW ν c hc) hx
  have m₁ : ∀ u ∈ aux_sym_2217 c.D, b - u ∈ aux_sym_2217 (c.D + (aux_sym_3308 K f)⁻) := fun u hu =>
    sub_mem hb (aux_le_lem_9854 (le_add_of_nonneg_right (negPart_nonneg _)) hu)
  have m₂ : ∀ u ∈ aux_sym_2217 c.D, x - f * (b - u) ∈ aux_sym_2217 (c.D + (aux_sym_3308 K f)⁻) := fun u hu => by
    convert add_mem ha (aux_mem_lem_1376 hu (aux_sym_8657 aux_sym_1305)) using 1; ring
  obtain ⟨u, hu, r⟩ := aux_sym_218 h hW ν.tr (aux_sym_2217 c.D) b fun l u hu lt r => by
    have aux_sym_2765 : ∀ V : AuxNs5 L W, algebraMap K L l ∈ V.V := fun V => (V.above l).2 ((W.valuation_le_one_iff _).1 lt.le)
    refine h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V aux_sym_6617 _ => hc V aux_sym_6617) _
      (aux_sym_5823 h hW ht (fun V aux_sym_6617 => pE V aux_sym_6617 ▸ hE V) (fun V aux_sym_6617 => ?_)
        ((sec c').2 _ (hD ▸ Submodule.smul_mem _ l (m₁ u hu)) r).2
        ((sec c').2 (f * l • (b - u) - algebraMap K L l * x) ?_ fun V aux_sym_6617 =>
          sub_mem (mul_mem aux_sym_6617.1 (r V aux_sym_6617)) (mul_mem (aux_sym_2765 V) (aux_sym_4537 V aux_sym_6617))).2)
    · rw [V.aux_eq_lem_5028 (mul_mem aux_sym_6617.1 (r V aux_sym_6617)) (mul_mem (aux_sym_2765 V) (aux_sym_4537 V aux_sym_6617)), V.aux_sym_6601 aux_sym_6617.1 (r V aux_sym_6617),
        V.aux_sym_6601 (aux_sym_2765 V) (aux_sym_4537 V aux_sym_6617), V.aux_sym_4371 ⟨l, (V.above l).1 (aux_sym_2765 V)⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 lt), map_zero, zero_mul, sub_zero]
    · rw [hD]
      convert Submodule.smul_mem _ (-l) (m₂ u hu) using 1
      simp only [Algebra.smul_def, map_neg]; ring
  exact ⟨_, m₁ u hu, m₂ u hu, r⟩

end SubmoduleLinearMapNs10
open SubmoduleLinearMapNs10 aux_sym_6463.V

theorem aux_lem_30486 (h : AuxStruct179) : auxDef_5462 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hd x hx
  have aux_sym_1305 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, top, cl, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨hx', aux_sym_4537⟩ := (cl x).1 hx
  obtain ⟨n, hn⟩ := bound aux_sym_1305 ((top x).1 hx')
  have pos : 0 ≤ (aux_sym_3308 K f)⁻ := negPart_nonneg _
  replace hn : x ∈ aux_sym_2217 ((n + 2) • (aux_sym_3308 K f)⁻) := aux_le_lem_9854 (nsmul_le_nsmul_left pos (by omega)) hn
  clear hx hx'
  obtain ⟨-, ⟨p, -, aux_sym_2382, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  induction n generalizing x with
  | zero => exact aux_sym_6336 ⟨hn, aux_sym_4537⟩
  | succ n ih =>
    obtain ⟨c, -, hD, hE⟩ := add p p n
    have e : c.D + (aux_sym_3308 K f)⁻ = (n + 2) • (aux_sym_3308 K f)⁻ := by rw [hD, aux_sym_2382, natCast_zsmul, add_smul, two_smul]; abel
    obtain ⟨b, hb, ha, aux_sym_9404⟩ := aux_sym_302 h hW ν c (fun V aux_sym_6617 => by
      rw [hE, pE V aux_sym_6617, map_add]
      exact le_add_of_le_of_nonneg (hd V aux_sym_6617) (IntermediateFieldValuationNs10.aux_le_lem_931 (smul_nonneg (by simp) (negPart_nonneg _))))
      (by rw [e, ← succ_nsmul]; exact hn) aux_sym_4537
    rw [e] at ha hb
    have aux_sym_2417 : f ∈ aux_sym_2217 (2 • (aux_sym_3308 K f)⁻) := aux_le_lem_9854 (by rw [two_smul]; exact le_add_of_nonneg_right pos) (aux_sym_8657 aux_sym_1305)
    simpa using add_mem (ih (fun V aux_sym_6617 => sub_mem (aux_sym_4537 V aux_sym_6617) (mul_mem aux_sym_6617.1 (aux_sym_9404 V aux_sym_6617))) ha)
      (mul_mem (aux_sym_6336 (x := f) (by exact ⟨aux_sym_2417, fun V aux_sym_6617 => aux_sym_6617.1⟩)) (ih aux_sym_9404 hb))

end aux_sym_5167.AuxNs99
