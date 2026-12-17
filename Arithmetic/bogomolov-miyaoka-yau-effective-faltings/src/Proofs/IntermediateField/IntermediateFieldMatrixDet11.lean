import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly71

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

section

variable {K : Type} [Field K] {A : Subfield K} (tr : EventuallyLogIInfStruct A) {f g : AuxNs147 K → ℝ}

theorem aux_sym_907.aux_decl_157 (h : AuxNs3956 A f) : aux_sym_907 A f := ⟨1, one_ne_zero, by simpa using h⟩

include tr

theorem aux_sym_907.all {ι : Type} [Finite ι] {f : ι → AuxNs147 K → ℝ} (h : ∀ i, aux_sym_907 A (f i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, AuxNs3956 A fun τ => n * f i τ := by
  have := Fintype.ofFinite ι
  choose n h0 h using h
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr fun i _ => h0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  convert tr.int _ c (h i) using 2
  rw [hc]
  push_cast
  ring

theorem aux_sym_907.aux_sym_105 (hf : aux_sym_907 A f) (hg : aux_sym_907 A g) :
    ∃ n : ℕ, n ≠ 0 ∧ (AuxNs3956 A fun τ => n * f τ) ∧ AuxNs3956 A fun τ => n * g τ :=
  (aux_sym_907.all tr (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)).imp fun _ h => ⟨h.1, h.2 0, h.2 1⟩

theorem aux_sym_907.add (hf : aux_sym_907 A f) (hg : aux_sym_907 A g) : aux_sym_907 A fun τ => f τ + g τ :=
  (hf.aux_sym_105 tr hg).imp fun _ h => ⟨h.1, by simpa only [mul_add] using tr.add _ _ h.2.1 h.2.2⟩

theorem aux_sym_907.aux_sym_60 (hf : aux_sym_907 A f) (hg : aux_sym_907 A g) : aux_sym_907 A fun τ => f τ - g τ := (hf.aux_sym_105 tr hg).imp fun _ h =>
  ⟨h.1, by simpa only [sub_eq_add_neg, mul_add, mul_neg] using tr.add _ _ h.2.1 (tr.neg _ h.2.2)⟩

theorem aux_sym_907.aux_decl_213 (hf : aux_sym_907 A f) (hg : aux_sym_907 A g) : aux_sym_907 A fun τ => max (f τ) (g τ) := (hf.aux_sym_105 tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.max _ _ h.2.1 h.2.2⟩

theorem aux_sym_907.aux_decl_208 (hf : aux_sym_907 A f) (hg : aux_sym_907 A g) : aux_sym_907 A fun τ => min (f τ) (g τ) := (hf.aux_sym_105 tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.min _ _ h.2.1 h.2.2⟩

theorem aux_sym_907.aux_sym_218 {ι : Type} [Finite ι] {f : ι → AuxNs147 K → ℝ} (h : ∀ i, aux_sym_907 A (f i)) : aux_sym_907 A fun τ => ⨅ i, f i τ :=
  (aux_sym_907.all tr h).imp fun n h =>
    ⟨h.1, by simpa only [Real.mul_iInf_of_nonneg (Nat.cast_nonneg n)] using tr.inf _ _ h.2⟩

theorem aux_sym_907.aux_sym_138 (hf : aux_sym_907 A f) (q : ℚ) {c : ℝ} (e : c = q) : aux_sym_907 A fun τ => c * f τ := by
  obtain ⟨n, h0, h⟩ := hf
  refine ⟨q.den * n, mul_ne_zero q.den_ne_zero h0, ?_⟩
  convert tr.int _ q.num h using 2
  rw [e, Rat.cast_def]
  push_cast
  field_simp

end

theorem of_subfield_lem_2 (aux_sym_7413 : aux_sym_170.AuxNs263) {S : AuxNs38} {K : Type} [Field K] {A : Subfield K} {z : AuxNs204 K S} (ν : ℕ)
    (m : ℕ → ℕ) (hz : z.auxDef_76 A) : AuxNs3956 A fun τ => (z.map τ.φ).aux_sym_8070 τ.v ν m := by
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, -⟩ := hz
  have al := aux_sym_7413.alg K A
  have aux_sym_1403 := aux_sym_7413.mon K A
  have a0 : aux_sym_9507 A fun _ => 0 := by simpa using al.nat 0
  have h1 (i t) : aux_sym_9507 A fun τ => (z.map τ.φ).aux_sym_1281 ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (aux_sym_9946 _ _).1) (al.atom _ (aux_sym_9946 _ _).2))
        (al.mul _ _ (al.atom _ (aux_sym_9946 _ _).1) (al.atom _ (aux_sym_9946 _ _).2))) (al.atom _ (aux_sym_3185 _ _))
    · simp only [AuxNs204.aux_sym_1281, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (aux_sym_1112 _ _)) (al.atom _ (aux_sym_8362 _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (aux_sym_4723 _ _))
  refine (aux_sym_7413.trop K A).log _ (aux_sym_1403.max _ _ aux_sym_1403.one (aux_sym_1403.sup _ _ fun ⟨t, j⟩ => aux_sym_1403.mul _ _ (aux_sym_1403.atom _ (al.div _ _
    (al.det _ _ fun i l => ?_) (al.det _ _ fun i l => al.atom _ (aux_sym_4723 _ _)))) ?_))
  · simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [h1 _ _, al.atom _ (aux_sym_4723 _ _)]
  · rcases t with t | t | t
    exacts [aux_sym_1403.inv _ (aux_sym_1403.pow _ _ (aux_sym_1403.atom _ (al.atom _ m1))), aux_sym_1403.inv _ (aux_sym_1403.atom _ (al.atom _ m1)), aux_sym_1403.zero]

theorem aux_lem_12167 (aux_sym_7413 : aux_sym_170.AuxNs263) (ce : subfieldDef_7) (aux_sym_1771 : subfieldDef_8) : subfieldDef_13 := by
  intro K _ A S z J ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905, aux_sym_9427⟩
  have al := aux_sym_7413.alg K A
  have aux_sym_1403 := aux_sym_7413.mon K A
  have tr := aux_sym_7413.trop K A
  have h1 := (aux_sym_1771 K A).1
  have h2 (n) : aux_sym_907 A fun τ => aux_sym_308 τ.v (z.map τ.φ).b (z.map τ.φ).u n := .aux_decl_157 <|
    tr.log _ (aux_sym_1403.sup _ _ fun q => aux_sym_1403.sup _ _ fun σ => aux_sym_1403.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (aux_sym_1112 _ _)) (al.atom _ (aux_sym_1112 _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (x) : aux_sym_907 A fun τ => (z.map τ.φ).aux_sym_2008 J τ.v x := by
    obtain ⟨ν, κ⟩ := x
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) κ.ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (aux_sym_9427 ν)
      fun w j => h1 _ _ w _ _ m1 aux_sym_9946 j
    have aux_sym_10146 : aux_sym_907 A fun τ => aux_sym_358 τ.v ((z.map τ.φ).c ν).q :=
      .aux_decl_157 (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (aux_sym_1403.atom _ (al.atom _ (aux_sym_9427 ν).1)))))
    have aux_sym_10046 := aux_sym_10146.aux_sym_138 tr ((κ.2.2 : ℕ) / (J + 1)) (c := κ.α) (by simp [AuxNs75.α])
    have aux_sym_4544 := aux_sym_10146.aux_sym_138 tr (3 * (((κ.2.2 : ℕ) / (J + 1)) ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℚ))) (c := 3 * κ.z)
      (by simp [AuxNs75.z, AuxNs75.α])
    exact ((((((aux_sym_907.aux_decl_157 c1).aux_decl_213 tr ((h2 1).aux_sym_60 tr aux_sym_10046)).add tr (h2 _)).aux_sym_60 tr (h2 1)).aux_sym_138 tr (2 * S.g - 2)
      (by simp)).add tr aux_sym_4544).add tr ((aux_sym_907.aux_decl_157 (tr.add _ _ c2 (of_subfield_lem_2 aux_sym_7413 κ.ν κ.m (aux_sym_9427 ν)))).aux_sym_138 tr S.A (by simp))
  have h4 : aux_sym_907 A fun τ => (z.map τ.φ).iInfDef_3 J τ.v := ((h2 _).aux_sym_138 tr (2 * S.g - 2) (by simp)).aux_decl_208 tr (.aux_sym_218 tr h3)
  exact ⟨h4, ((h4.aux_sym_138 tr (S.m * (S.m - 1) / 2) (by simp)).add tr (.aux_decl_157
    (tr.log _ (aux_sym_7413.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (aux_sym_4723 i j)) (h1 _ _ _ _ _ m1 aux_sym_3185)).1))).aux_sym_60 tr
    (.aux_decl_157 (tr.log _ (aux_sym_7413.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (aux_sym_6905 i j)) (h1 _ _ _ _ _ m1 aux_sym_8362)).1))⟩

theorem aux_decl_300 (ad : ValuationNormNnrealStruct) (aux_sym_4070 : aux_sym_170.AuxNs263) (sp : AuxNs96.AuxNs263) (aux_sym_6786 : finrankLogSumDef) (aux_sym_1771 : subfieldDef_13) (ta : AuxNs332) (aux_sym_3431 : AuxStruct92)
    (aux_sym_6762 : eventuallyDef_10) : AuxNs29 := by
  intro I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D J n' p A hD hn htan hmem ε hε
  obtain ⟨h0, n, n0, h⟩ := aux_sym_1771 K A S D.aux_sym_373 J hmem
  have n1 : (0 : ℝ) < n := by positivity
  obtain ⟨C, Z, aux_sym_5944, hC⟩ := aux_sym_4070.transfer I U K φ κ a hφ halg A _ h (fun L Ω _ _ _ t hB i => by
    have := hB.closed
    have aux_sym_2765 := ad.mean L Ω t hB
    have aux_sym_2891 {f} (h : aux_sym_907 A f) : AuxNs46 fun b : aux_sym_3292 L t => f ⟨Ω, i, aux_sym_7835 b.1⟩ := by
      obtain ⟨n, n0, h⟩ := h
      have := (aux_sym_4070.aux_sym_5298 K L Ω t hB i).1 A _ h
      simpa [n0] using aux_sym_2765.map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.aux_sym_7738 _ _ K F Ω _ _ _ hl
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((aux_sym_6762 _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
      ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
    have h4 := aux_sym_3431 S Ω F' _ h1 L t J n' p hB hn (h3.mpr htan)
    rw [h2] at h4
    exact (mul_nonneg n1.le (h4 (aux_sym_2891 h0))).trans_eq (aux_sym_2765.fld_1035.smul n _ (aux_sym_2891 ⟨n, n0, h⟩)).symm) (n * ε) (by positivity)
  refine ⟨C / n, Z, aux_sym_5944, hC.mono fun i hi E _ _ _ T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hi E T hT
  have h3 : auxDef_241 T fun v => (D.aux_sym_373.map (φ i)).auxDef_11054 J v := h1.subset fun v aux_sym_6589 => mul_ne_zero n1.ne' aux_sym_6589
  refine ⟨h3, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h2.trans_eq ((aux_sym_6786 E T).2.2.1 _ n h3).2)) n1⟩
  field_simp

end aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585
