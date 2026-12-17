import Proofs.IntermediateField.IntermediateFieldValuationDerivation40

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1199
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module AuxNs2047
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} [H : aux_sym_190 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AuxNs364 L W} {V : AuxNs5 L W}
  {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

theorem aux_eq_lem_10546 {k F : Type} [Field k] [Field F] [Algebra k F] (P : aux_sym_360 k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.aux_sym_61 (x / y) = P.aux_sym_61 x - P.aux_sym_61 y := by
  rw [eq_sub_iff_add_eq, ← P.aux_lem_136 (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem aux_lem_32089 {k F : Type} [Field k] [Field F] [Algebra k F] {P : aux_sym_360 k F} {x y : F} (h : P.1 x = P.1 y) :
    P.aux_sym_61 x = P.aux_sym_61 y := by rw [aux_sym_360.aux_sym_61, h, aux_sym_360.aux_sym_61]

def aux_sym_7565 (z : L) (b : AuxNs364 L W) (G h : K[X][Y]) : AuxStruct121 K L m :=
  ⟨f, z, G, h, if e : ∃ j, ν.aux_sym_6215 j = b then some e.choose else none⟩

theorem iff_of_poly_lem_12 {G h : K[X][Y]} {j} : (aux_sym_7565 ν z b G h).aux_sym_6215 = some j ↔ ν.aux_sym_6215 j = b := by
  simp only [aux_sym_7565]
  split_ifs with e
  · rw [Option.some_inj]
    exact ⟨fun i => i ▸ e.choose_spec, fun i => ν.inj (e.choose_spec.trans i.symm)⟩
  · exact iff_of_false (by simp) fun i => e ⟨j, i⟩

theorem aux_eq_lem_4208 (hb : b.1 ∈ aux_decl_481 W f) {j} (e : b.aux_decl_367 f = (ν.aux_sym_6215 j).aux_decl_367 f) : ν.aux_sym_6215 j = b :=
  (only ν (ν.fld_797 j) (ν.off j) hb e).symm

theorem alg_hom_eq_lem_152 (T : ν.AuxNs627) (s : b ∈ ν.N ∨ b ∈ Set.range ν.aux_sym_6215) (hb : b.1 ∈ aux_decl_481 W f) {a : W}
    (h : b.ring.valuation (f - algebraMap K L a) < 1) : b.2.aux_sym_61 (b.1.aux_sym_27 (f - algebraMap K L a)) = 1 := by
  obtain ⟨a', h1, h2⟩ := T.1 b s
  rwa [alg_hom_eq_lem_81 hb.1 (a' := ⟨a', (W.valuation_le_one_iff _).1 h1.le⟩) (aux_iff_lem_666.1 h).2 (exp_ne_zero_lem_3 h2).2.2]

theorem alg_hom_lt_lem_18 (T : ν.AuxNs627) (hr : f ∈ b.ring) {j} (e : ν.aux_sym_6215 j = b) :
    aux_decl_367 W f (aux_sym_4787 W (Q j)) = b.aux_decl_367 f ∧ f - algebraMap K L ((Q j).ev f) ∈ b.aux_decl_367 f ∧
      (Q j).1 (f - algebraMap K L ((Q j).ev f)) < 1 ∧ b.2.aux_sym_61 (b.1.aux_sym_27 (f - algebraMap K L ((Q j).ev f))) = 1 := by
  subst e
  have m := aux_le_lem_583 ν.tr (aux_lem_11360 _) hr aux_sym_5117
  obtain ⟨h1, h2, h3⟩ := alg_hom_lt_lem_13 ν.tr hr (ν.centre j).symm m
  exact ⟨(ν.centre j).symm, h1, h2,
    alg_hom_eq_lem_152 ν T (.inr ⟨j, rfl⟩) (ν.fld_797 j) (a := ⟨_, (aux_sym_3873 ν.tr (ν.centre j).symm m).2⟩) h3⟩

theorem sum_ne_zero_of_poly_lem (T : ν.AuxNs627) (hb : b.1 ∈ aux_decl_481 W f) (hr : f ∈ b.ring) (G h : K[X][Y]) :
    (∀ P, aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f → P.aux_sym_61 ((aux_sym_7565 ν z b G h).aux_decl_124 Q) = (∑ j, aux_sym_283 (Q j)) P) ∧
    ∀ b' : AuxNs364 L W, b'.1 ∈ aux_decl_481 W f → b'.aux_decl_367 f = b.aux_decl_367 f → b'.1.aux_sym_27 ((aux_sym_7565 ν z b G h).aux_decl_124 Q) ≠ 0 ∧
      b'.2.aux_sym_61 (b'.1.aux_sym_27 ((aux_sym_7565 ν z b G h).aux_decl_124 Q)) = ∑ j, if ν.aux_sym_6215 j = b' then 1 else 0 := by
  have aux_sym_5336 {P j} (e : aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f) (i : Q j = P) : ν.aux_sym_6215 j = b :=
    aux_eq_lem_4208 ν hb (by rw [ν.centre, i, e])
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  cases hm : (aux_sym_7565 ν z b G h).aux_sym_6215 with
  | none =>
    have n (j) : ν.aux_sym_6215 j ≠ b := fun i => by simp [(iff_of_poly_lem_12 ν).2 i] at hm
    simp only [AuxStruct121.aux_decl_124, hm, Option.elim, AuxNs5.aux_lem_22769]
    refine ⟨fun P e => ?_, fun b' _ e => ⟨one_ne_zero, ?_⟩⟩
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (aux_sym_5336 e i)]; simp [aux_sym_360.aux_sym_61]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (aux_eq_lem_4208 ν hb (by rw [i, e]))]; simp [aux_sym_360.aux_sym_61]
  | some j =>
    have i := (iff_of_poly_lem_12 ν).1 hm
    obtain ⟨h1, h2, h3, h4⟩ := alg_hom_lt_lem_18 ν T hr i
    obtain ⟨h5, aux_sym_10106⟩ := ((H.h.aux_sym_1139 K L W H.rat f m Q ν).2 b hb (i ▸ ν.off j) _ h1).2 _ h2 h4 h3
    rw [show (aux_sym_7565 ν z b G h).aux_decl_124 Q = f - algebraMap K L ((Q j).ev f) by rw [AuxStruct121.aux_decl_124, hm]; rfl]
    refine ⟨fun P e => ?_, fun b' hb' e => ?_⟩
    · rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj ((aux_sym_5336 e i').trans i.symm))) (by simp)]
      split_ifs with s
      · exact s ▸ h5
      · rw [aux_sym_360.aux_sym_61, (aux_sym_3873 ν.tr e h2).1.antisymm (not_lt.1 fun l => s (aux_sym_10106 P e l).symm)]; simp
    · obtain rfl := only ν hb (i ▸ ν.off j) hb' e
      rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj (i'.trans i.symm))) (by simp), if_pos i]
      exact ⟨(exp_ne_zero_lem_3 h4).1, h4⟩

structure AuxStruct27 (d : Derivation K L L) (C : aux_sym_4569 K L) (O : Subring L) (l : L) : Prop where
  ne : l ≠ 0
  aux_sym_7162 : ∀ P, aux_decl_367 W f (aux_sym_4787 W P) = O → P.aux_sym_61 l = -(C + ∑ j, aux_sym_283 (Q j) : aux_sym_4569 K L) P
  closed : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = O → ∀ x δ, aux_sym_1806 d x b.1 δ → b.1.aux_sym_27 (l / d x) ≠ 0 ∧
    b.2.aux_sym_61 (b.1.aux_sym_27 (l / d x)) = b.2.aux_sym_61 (δ b.2.u) - (if b ∈ ν.N then 1 else 0) - ∑ j, if ν.aux_sym_6215 j = b then 1 else 0

variable {a : W} {G h p : K[X][Y]} (c : AuxNs6620 f z b a G h) {d : Derivation K L L}
include c ν

theorem aux_eq_lem_8971 {P : aux_sym_360 K L} (e : aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  have l := aux_le_lem_583 ν.tr (aux_lem_11360 b) c.aux_sym_53
  have f1 := (aux_sym_3873 ν.tr e (l aux_sym_5117)).1
  have u : P.1 (aevalAeval f z h) = 1 := (aux_sym_3873 ν.tr e (c.mem_of_poly_lem_24 ν.tr c.hmem)).1.antisymm (not_lt.1 fun i =>
    (aux_lt_lem_761 ν.tr (aux_lem_22721 W P) (aux_lem_11360 b) e (e ▸ c.mem_of_poly_lem_24 ν.tr c.hmem) (aux_lt_lem_315 i)).ne c.hunit)
  have key (y) (hy : ∀ P : aux_sym_360 K L, P.1 f ≤ 1 → P.1 y ≤ 1) : aevalAeval f z h * y ∈ gen (⊤ : Subring K) {f, z} := by
    rcases eq_or_ne y 0 with rfl | aux_sym_3129
    · simp
    obtain ⟨μ, aux_sym_3731, -, m⟩ := aux_sym_226 (W := W) ν.tr aux_sym_3129 hy
    have := mul_mem (aux_lem_3770 le_top le_rfl (c.denom _ m)) (alg_hom_mem_of_subring_lem (Subring.mem_top μ))
    rwa [mul_assoc, div_mul_cancel₀ _ (by simpa)] at this
  refine aux_sym_7162 c.eqn ν.tr d P f1 (aux_sym_3873 ν.tr e (l c.mem)).1 fun x hx => ?_
  have := aux_lem_9664 ν.tr
  obtain ⟨s, hs⟩ := poly_finset_le_lem_5 ν.tr inferInstance
  have reg (q : L → K[X]) (P : aux_sym_360 K L) (i : P.1 f ≤ 1) : P.1 (∑ g ∈ s, aeval f (q g) * g) ≤ 1 :=
    P.1.map_sum_le fun g hg => (map_mul _ _ _).trans_le (mul_le_one' (aeval_le_of_poly_lem_7 P i _) ((hs P i).1 g hg))
  obtain ⟨q, q', aux_sym_5336, aux_sym_5555⟩ := (hs P f1).2 x hx
  exact ⟨_, key _ (reg q'), by rw [map_mul, u, aux_sym_5336, one_mul], by rw [mul_assoc, mul_comm _ x, aux_sym_5555]; exact key _ (reg q)⟩

theorem aux_ne_zero_lem_1031 (hd : d ≠ 0) (hb : b'.1 ∈ aux_decl_481 W f) (e : b'.aux_decl_367 f = b.aux_decl_367 f) {δ} (D : aux_sym_1806 d x b'.1 δ) :
    b'.1.aux_sym_27 (aevalAeval f z (derivative G)) ≠ 0 ∧
      b'.2.aux_sym_61 (δ (b'.1.aux_sym_27 f) / b'.1.aux_sym_27 (aevalAeval f z (derivative G))) =
      b'.2.aux_sym_61 (δ b'.2.u) - if b' ∈ ν.N then 1 else 0 := by
  have aux_sym_1305 := aux_ne_zero_lem_975 D.1 (aux_lem_20501 hb)
  by_cases n : b ∈ ν.N
  · obtain ⟨h1, h2, h3⟩ := (aux_sym_118 ν c hd n).2 b' hb e.symm
    have := aux_lem_32089 (ne_zero_of_derivation_lem_38 D.1 _ h2).2
    rw [alg_hom_eq_lem_328 hb.1, map_sub, δ.map_algebraMap, sub_zero] at this
    exact ⟨(exp_ne_zero_lem_3 h1).1, by rw [aux_eq_lem_10546 _ aux_sym_1305 (exp_ne_zero_lem_3 h1).1, this, h1, if_pos h3]⟩
  · obtain rfl := only ν c.on n hb e
    have u := (aux_iff_lem_254.1 (aux_eq_lem_3398 ν c n)).2
    have k := congrArg b'.2.1 (eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_477 ν c hb D))
    rw [Valuation.map_neg, map_mul, map_mul, u, one_mul, (ne_zero_of_derivation_lem_38 D.1 _ c.one).2] at k
    have aux_sym_3129 : b'.1.aux_sym_27 (aevalAeval f z (derivative G)) ≠ 0 := fun i => aux_sym_1305 (by rw [i] at k; simpa using k)
    refine ⟨aux_sym_3129, ?_⟩
    rw [if_neg n, sub_zero]
    exact aux_lem_32089 (by rw [map_div₀, k, mul_div_cancel_left₀ _ (by simpa)])

theorem aux_lem_644 (T : ν.AuxNs627) (hd : d ≠ 0) {C : aux_sym_4569 K L} (hC : AuxNs5102 d C) :
    AuxStruct27 ν d C (b.aux_decl_367 f) ((aux_sym_7565 ν z b G h).aux_decl_95 Q d) := by
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := sum_ne_zero_of_poly_lem (z := z) ν T c.on c.aux_sym_53 G h
  have el : (aux_sym_7565 ν z b G h).aux_decl_95 Q d = d f / aevalAeval f z (derivative G) / (aux_sym_7565 ν z b G h).aux_decl_124 Q :=
    (div_div _ _ _).symm
  rw [el]
  generalize (aux_sym_7565 ν z b G h).aux_decl_124 Q = ε at aux_sym_5336 aux_sym_5555
  have ε0 : ε ≠ 0 := fun i => (aux_sym_5555 b c.on rfl).1 (i ▸ b.1.aux_sym_2057)
  have aux_sym_517 := div_ne_zero (aux_ne_zero_lem_975 hd ν.tr) (aux_ne_zero_lem_253 c.eqn ν.tr)
  refine ⟨div_ne_zero aux_sym_517 ε0, fun P e => ?_, fun b' hb e x δ D => ?_⟩
  · rw [aux_eq_lem_10546 _ aux_sym_517 ε0, aux_sym_5336 P e, aux_lem_32089 (aux_eq_lem_8971 ν c e), Finsupp.add_apply, hC P]; ring
  · obtain ⟨aux_sym_3129, h1⟩ := aux_ne_zero_lem_1031 ν c hd hb e D
    obtain ⟨e0, h2⟩ := aux_sym_5555 b' hb e
    obtain ⟨f1, f2⟩ := D.2 f hb.1
    have aux_sym_2778 := b'.1.aux_iff_lem_786.1 aux_sym_3129
    have n := div_ne_zero (aux_ne_zero_lem_975 D.1 (aux_lem_20501 hb)) aux_sym_3129
    rw [div_right_comm _ ε, div_right_comm _ _ (d x), b'.1.aux_eq_lem_15086 (by rwa [← aux_sym_85, map_div₀, aux_sym_2778, div_one, aux_sym_85])
      (b'.1.aux_iff_lem_786.1 e0), b'.1.aux_eq_lem_15086 f1 aux_sym_2778, f2, aux_eq_lem_10546 _ n e0, h1, h2]
    exact ⟨div_ne_zero n e0, rfl⟩

end aux_sym_5167.AuxNs99.AuxNs1199
