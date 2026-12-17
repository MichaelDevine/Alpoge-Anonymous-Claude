import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq24

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1199
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module AuxNs2047
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} [H : aux_sym_190 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AuxNs364 L W} {V : AuxNs5 L W}
  {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

theorem AuxStruct27.aux_sym_303 {d : Derivation K L L} {C : aux_sym_4569 K L} {O : Subring L} {l : L} (g : AuxStruct27 ν d C O l) (hd : d ≠ 0)
    (hb : b.1 ∈ aux_decl_481 W f) (e : b.aux_decl_367 f = O) : b.1.V.valuation (l / d f) = 1 := by
  obtain ⟨δ, -, D⟩ := eq_of_derivation_lem_187 hd hb
  exact b.1.aux_iff_lem_786.1 (g.closed b hb e f δ D).1

theorem AuxStruct27.aux_sym_177 {d : Derivation K L L} {C : aux_sym_4569 K L} {l η : L} {k : ℕ} (g : AuxStruct27 ν d C (b.aux_decl_367 f) l) (hd : d ≠ 0)
    (hb : b.1 ∈ aux_decl_481 W f) (hr : f ∈ b.ring) (hη : auxDef_2470 W d k (C + ∑ j, aux_sym_283 (Q j)) f η) :
    subringDef_37 (b.aux_decl_367 f) (η / l ^ k) := by
  have aux_sym_5940 : η ≠ 0 := fun i => by simpa [i] using hη.1 _ hb
  have n := div_ne_zero aux_sym_5940 (pow_ne_zero k g.ne)
  have aux_sym_5336 (b' : AuxNs364 L W) (h1 : b'.1 ∈ aux_decl_481 W f) (h2 : b'.aux_decl_367 f = b.aux_decl_367 f) : b'.1.V.valuation (η / l ^ k) = 1 := by
    rw [← div_div_div_cancel_right₀ (pow_ne_zero k (aux_ne_zero_lem_975 hd ν.tr)), ← div_pow, map_div₀, map_pow, hη.1 _ h1,
      g.aux_sym_303 ν hd h1 h2, one_pow, div_one]
  have aux_sym_5555 (P : aux_sym_360 K L) (e : aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f) : P.1 (η / l ^ k) = 1 := by
    rw [P.aux_eq_lem_12141 n, aux_eq_lem_10546 _ aux_sym_5940 (pow_ne_zero k g.ne), ← zpow_natCast, P.aux_eq_lem_11419, g.aux_sym_7162 P e,
      hη.2 P (aux_sym_3873 ν.tr e (aux_le_lem_583 ν.tr (aux_lem_11360 b) hr aux_sym_5117)).1, Finsupp.smul_apply, nsmul_eq_mul,
      mul_neg, sub_self, neg_zero, WithZero.exp_zero]
  have loc := H.h.locality K L W H.rat f ν.tr b.ring (aux_lem_11360 b) (aux_lem_23005 b f)
  exact ⟨n, loc _ (fun b' h1 h2 => aux_sym_85.1 (aux_sym_5336 b' h1 h2).le) fun P e => (aux_sym_5555 P e).le,
    loc _ (fun b' h1 h2 => aux_sym_85.1 (by rw [map_inv₀, aux_sym_5336 b' h1 h2, inv_one])) fun P e => by
      rw [map_inv₀, aux_sym_5555 P e, inv_one]⟩

variable {a : W} {G h p : K[X][Y]} (c : AuxNs6620 f z b a G h) {d : Derivation K L L}
include c ν

theorem aux_sym_50 {S : Set L} (hS : S.Finite) : ∃ h', AuxNs6620 f z b a G h' ∧
    ∀ x ∈ S, x ∈ b.aux_decl_367 f → x ∈ gen W.toSubring {f, z, (aevalAeval f z h')⁻¹} := by
  have : ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧
      ∀ x ∈ S, x ∈ b.aux_decl_367 f → s * x ∈ gen W.toSubring {f, z} := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_mem _, map_one _, by simp⟩
    | @insert y S _ _ ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      by_cases i : y ∈ b.aux_decl_367 f
      · obtain ⟨t, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := clear ν c i
        refine ⟨s * t, mul_mem h1 aux_sym_5336, by rw [map_mul, h2, aux_sym_5555, one_mul], ?_⟩
        rintro x (rfl | hx) j
        · exact mul_assoc s t x ▸ mul_mem h1 aux_sym_3657
        · exact mul_right_comm s x t ▸ mul_mem (h3 x hx j) aux_sym_5336
      · refine ⟨s, h1, h2, ?_⟩
        rintro x (rfl | hx) j
        exacts [(i j).elim, h3 x hx j]
  obtain ⟨s, h1, h2, h3⟩ := this
  obtain ⟨p, hp, rfl⟩ := aux_lem_16876 h1
  have c' : AuxNs6620 f z b a G (p * h) := ⟨c.toAuxStruct9, c.eqn, mul_mem hp c.hmem,
    by rw [map_mul, map_mul, h2, c.hunit, one_mul], fun x hx => by
      rw [map_mul, mul_assoc]; exact mul_mem h1 (c.denom x hx)⟩
  refine ⟨_, c', fun x i j => ?_⟩
  have := mul_mem (aux_sym_6336 (s := {f, z, (aevalAeval f z (p * h))⁻¹}) (x := (aevalAeval f z (p * h))⁻¹) (by simp))
    (aux_lem_3770 le_rfl (by simp [Set.insert_subset_iff]) (mul_mem (h3 x i j) (aux_mem_lem_1421 c.hmem)))
  rwa [mul_right_comm _ x, ← map_mul, inv_mul_cancel_left₀ c'.aux_sym_82] at this

theorem aux_sym_3478 (T : ν.AuxNs627) (hd : d ≠ 0) {w : L} (hw : subringDef_37 (b.aux_decl_367 f) w) : ∃ h', AuxNs6620 f z b a G h' ∧
    (aux_sym_7565 ν z b G h').aux_sym_8606 W.toSubring Q ∧ subringDef_37 ((aux_sym_7565 ν z b G h').ring W.toSubring) w := by
  have (j : Fin m) : ∃ x, ν.aux_sym_6215 j ≠ b → x ∈ b.aux_decl_367 f ∧ 1 < (Q j).1 x := by
    by_contra! i
    exact (i 0).1 (aux_eq_lem_4208 ν c.on (((H.h.fld_1107 K L W H.rat f ν.tr b.ring (aux_lem_11360 b) (aux_lem_23005 b f)).2.2.2 (Q j)
      fun x hx => (i x).2 hx).symm.trans (ν.centre j).symm))
  choose pole hp using this
  obtain ⟨h', c', k⟩ := aux_sym_50 ν c (S := ({w, w⁻¹} ∪ (fun p => (aevalAeval f z p)⁻¹) '' {aux_decl_278 G, derivative G, aux_sym_5764 G}) ∪
    (Set.range pole ∪ Set.range fun j => (z - algebraMap K L ((Q j).ev z)) / (f - algebraMap K L ((Q j).ev f))))
    (Set.toFinite _)
  have unit {p} (hp : p ∈ aux_sym_2937 W.toSubring) (i : p ∈ ({aux_decl_278 G, derivative G, aux_sym_5764 G} : Set K[X][Y]))
      (u : b.ring.valuation (aevalAeval f z p) = 1) :
      subringDef_37 (gen W.toSubring {f, z, (aevalAeval f z h')⁻¹}) (aevalAeval f z p) :=
    ⟨fun e => by simp [e] at u, c'.aux_le_lem_2592 (aux_le_lem_657 c.mem (aux_mem_lem_1421 hp)),
      k _ (.inl (.inr ⟨p, i, rfl⟩)) (aux_mem_lem_2436 ν.tr (aux_lem_11360 b) (c.mem_of_poly_lem_24 ν.tr hp) u)⟩
  refine ⟨h', c', ⟨ν.tr, c.eqn.monic, c.eqn.degree, aux_sym_196 c.eqn, c.eqn.top,
    fun i j => ⟨coeff_iff_lem_5.1 c.eqn.mem i j, coeff_iff_lem_5.1 c'.hmem i j⟩, c'.aux_sym_82, ?_, fun j n => ?_, fun j e => ?_⟩,
    hw.1, k _ (by simp) hw.2.1, k _ (by simp) hw.2.2⟩
  · by_cases n : b ∈ ν.N
    · exact ⟨_, .inr (.inr rfl), unit (aux_mem_lem_2121 c.eqn.mem) (.inr (.inr rfl)) (aux_sym_118 ν c hd n).1⟩
    · exact ⟨_, .inl rfl, unit (aux_mem_lem_143 c.eqn.mem) (.inl rfl) (aux_eq_lem_3398 ν c n)⟩
  · obtain ⟨h1, h2⟩ := hp j fun e => n ((iff_of_poly_lem_12 ν).2 e)
    by_contra! i
    refine h2.not_ge ((aux_lem_7105 (C := (Q j).1.valuationSubring.toSubring)).2 ⟨fun a _ => alg_hom_le_lem_19 _ a, ?_⟩
      (k _ (.inr (.inl ⟨j, rfl⟩)) h1))
    rintro _ (rfl | rfl | rfl)
    exacts [i.1, ((aux_sym_7997 ν.tr).1 c.mem).1 _ i.1, (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ i.2)]
  · have i := (iff_of_poly_lem_12 ν).1 e
    have n : b ∉ ν.N := i ▸ ν.off j
    obtain ⟨h1, h2, h3, h4⟩ := alg_hom_lt_lem_18 ν T c.aux_sym_53 i
    obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := alg_hom_lt_lem_13 ν.tr c.aux_sym_53 h1 (aux_le_lem_583 ν.tr (aux_lem_11360 b) c.aux_sym_53 c.mem)
    refine ⟨unit (aux_mem_lem_2603 c.eqn.mem) (.inr (.inl rfl)) (eq_of_alg_hom_lem_260 ν c hd n (alg_hom_eq_lem_152 ν T (.inr ⟨j, i⟩) c.on c.lt)),
      fun y hy => aux_sym_3873 ν.tr h1 (c'.aux_lem_21301 ν.tr (aux_sym_6336 hy)), ?_⟩
    rw [AuxStruct121.aux_decl_124, e]
    exact k _ (.inr (.inr ⟨j, rfl⟩)) (aux_lem_20423 ν c.on n h1 h2 h4 h3 aux_sym_7014 aux_sym_619)

omit c

theorem aux_lem_4759 (T : ν.AuxNs627) (hU : AuxNs4698 W U) (s : ¬ AuxNs3684 K U f) (hr : f ∈ U) :
    ∃ (b : AuxNs364 L W) (z : L) (a : W) (G h : K[X][Y]), AuxNs6620 f z b a G h ∧ b.aux_decl_367 f = aux_decl_367 W f U := by
  obtain ⟨b, hb, e⟩ := (H.h.fld_1107 K L W H.rat f ν.tr U hU s).1
  obtain ⟨z, a, G, h, c⟩ := exists_of_alg_hom_lem_8 ν hb (aux_mem_lem_1986 ν.tr hU (aux_lem_11360 b) e.symm hr) fun b' n _ =>
    (T.1 b' (.inl n)).imp fun a i => ⟨(W.valuation_le_one_iff _).1 i.1.le, i.2⟩
  exact ⟨b, z, a, G, h, c, e⟩

theorem eq_of_sum_lem_4 (T : ν.AuxNs627) (hd : d ≠ 0) {C : aux_sym_4569 K L} (hC : AuxNs5102 d C) {k : ℕ} {η : L}
    (hη : auxDef_2470 W d k (C + ∑ j, aux_sym_283 (Q j)) f η) (hU : AuxNs4698 W U) (s : ¬ AuxNs3684 K U f) (hr : f ∈ U) :
    ∃ c : AuxStruct121 K L m, c.φ = f ∧ c.auxDef_1945 W U ∧ c.aux_sym_8606 W.toSubring Q ∧
      subringDef_37 (c.ring W.toSubring) (η / c.aux_decl_95 Q d ^ k) := by
  obtain ⟨b, z, a, G, h, c, e⟩ := aux_lem_4759 ν T hU s hr
  obtain ⟨h', c', aux_sym_5336, aux_sym_5555⟩ := aux_sym_3478 ν c T hd ((aux_lem_644 ν c T hd hC).aux_sym_177 ν hd c.on c.aux_sym_53 hη)
  exact ⟨aux_sym_7565 ν z b G h', rfl, ⟨c.mem, c'.aux_le_lem_2592, fun _ i => aux_lem_1651 ν.tr hU (e ▸ c'.aux_lem_21301 ν.tr i)⟩, aux_sym_5336, aux_sym_5555⟩

end aux_sym_5167.AuxNs99.AuxNs1199
