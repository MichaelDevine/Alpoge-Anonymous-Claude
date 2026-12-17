import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.LinearMap.LinearMapRingHomNnreal
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.Height

open AuxNs253
open scoped Classical NNReal

theorem AuxNs2693.gen {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] {t : Ω}
    {b : aux_sym_3292 L t} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {X : Frame Ω F} (cl : AuxNs2638) (aux_sym_6762 : AuxNs5246) (co : algHomDef_52)
    (ht : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) (hM : AuxNs6188 X b.1 M) (x : aux_sym_9762 Ω F) {n : ℤ} (hn : 1 ≤ n) {q : F}
    (hq : q ∈ X.R n 0) (h1 : aux_sym_5384 X n b.1 q ≤ 1) : q * M.gen X (M.sp x) ^ n ∈ M.AuxStruct4 (M.sp x) ∧
      M.red (M.sp x).1 (q * M.gen X (M.sp x) ^ n) = M.aux_sym_8801 X n q _ * M.aux_sym_8801 X (-1) (M.gen X (M.sp x)) _ ^ n ∧
      ∀ j, x.aux_decl_218 (j - n * X.K x) q → x.aux_decl_218 j (q * M.gen X (M.sp x) ^ n) ∧ x.aux_decl_4 x.aux_sym_350 j (q * M.gen X (M.sp x) ^ n) =
        aux_decl_138 X n x.aux_sym_350 x j q * x.val (M.gen X (M.sp x) * X.D x.aux_sym_350) ^ n := by
  obtain ⟨-, f2, aux_sym_2616, -⟩ := aux_sym_6762 L Ω F t ht hg X b S M hM
  obtain ⟨v1, v2, -⟩ := aux_sym_2616 (M.sp x)
  replace f2 := f2 (M.sp x)
  generalize M.gen X (M.sp x) = g at *
  have aux_sym_6713 : g ≠ 0 := fun h => by simp [h, AuxStruct121.aux_sym_4658] at v1
  have e : ∀ z, z ≠ 0 → q * g ^ n = q / z ^ n * (g / z ^ (-1 : ℤ)) ^ n := fun z hz => by
    have := zpow_ne_zero n hz
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have aux_sym_6589 := (aux_lem_17857 hM aux_sym_6762 ht hg hn hq 1).1 h1
  have z0 : ∀ i, M.aux_sym_4658 X (-1) i g = 1 → X.D (M.z i) ≠ 0 := fun i h h' => by simp [h', AuxStruct121.aux_sym_4658] at h
  have aux_sym_4028 : ∀ i, M.aux_sym_4658 X (-1) i g = 1 → M.v i (q * g ^ n) ≤ 1 := fun i h => by
    rw [e _ (z0 i h), map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one]
    exact aux_sym_6589 i
  have aux_sym_10007 : ∀ y, M.Over y (M.sp x) → y.aux_decl_218 (n * X.K y) (g ^ n) := fun y hy =>
    Or.inr (by rw [y.aux_eq_lem_11419 cl.aux_sym_7194 aux_sym_6713, f2 y hy])
  refine ⟨⟨fun y hy => by simpa using y.aux_sym_1014 cl.aux_sym_7194 ((aux_iff_lem_444 cl).1 hq y) (aux_sym_10007 y hy), aux_sym_4028 _ v1, aux_sym_4028 _ v2⟩, ?_,
    fun j hj => ⟨by simpa using x.aux_sym_1014 cl.aux_sym_7194 hj (aux_sym_10007 x (M.aux_sym_9276 x)), ?_⟩⟩
  · rw [e _ (z0 _ v1), hM.aux_sym_6601 _ _ _ (aux_sym_6589 _) (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]),
      hM.toAuxStruct159.aux_eq_lem_1979 v1]
    rfl
  · have aux_sym_7014 := x.aux_eq_lem_12895 cl.fld_1474
    obtain ⟨d0, aux_sym_7216⟩ := X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 x aux_sym_7014
    obtain ⟨-, -, -, -, -, -, a7, aux_sym_10581, aux_sym_6807, -⟩ := co Ω F X x _ aux_sym_7014
    have u0 := mul_ne_zero aux_sym_6713 d0
    have ou : x.aux_sym_61 (g * X.D x.aux_sym_350) = 0 := by rw [cl.aux_sym_7194 Ω F x _ _ aux_sym_6713 d0, f2 x (M.aux_sym_9276 x), aux_sym_7216, neg_add_cancel]
    have aux_sym_9835 : x.aux_decl_218 0 ((g * X.D x.aux_sym_350) ^ n) := Or.inr (by rw [x.aux_eq_lem_11419 cl.aux_sym_7194 u0, ou, mul_zero])
    have := aux_sym_10581 j 0 _ _ ((aux_sym_6807 n j q).1 hj) aux_sym_9835
    rwa [add_zero, ← a7 _ aux_sym_9835, x.aux_eq_lem_201 cl u0 ou, ← div_inv_eq_mul g, ← zpow_neg_one, ← e _ d0, zpow_neg_one,
      div_inv_eq_mul] at this

theorem aux_decl_988 : auxDef_9621 := by
  intro cl aux_sym_2765 aux_sym_6762 co la lo L Ω F _ _ _ _ _ _ t ht hg X b S M hM x n hn j
  have := ht.char
  obtain ⟨-, f2, aux_sym_2616, aux_sym_9157, -⟩ := aux_sym_6762 L Ω F t ht hg X b S M hM
  have aux_sym_7014 := x.aux_eq_lem_12895 cl.fld_1474
  have d0 := X.aux_ne_zero_lem_598 cl.fld_124 cl.aux_sym_4124 cl.fld_949 x aux_sym_7014
  obtain ⟨-, -, -, -, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, -⟩ := co Ω F X x _ aux_sym_7014
  have reg : ∀ y, M.Over y (M.sp x) → y.aux_decl_218 0 (M.gen X (M.sp x) * X.D y.aux_sym_350) := fun y hy =>
    (aux_iff_lem_778 co (y.aux_eq_lem_12895 cl.fld_1474) 0 _).1 (Or.inr (by rw [f2 _ y hy, zero_add]))
  have le : ∀ i, M.aux_sym_4658 X (-1) i (M.gen X (M.sp x)) = 1 → ∀ h, M.v i (M.gen X (M.sp x) * X.D h) ≤ M.v i h :=
    fun i h => hM.aux_sym_1508 i (aux_sym_31 X _) (by simp) (by simpa [AuxStruct121.aux_sym_4658] using h.le)
  have ind : ∀ j : ℕ, ∀ h ∈ M.AuxStruct4 (M.sp x), x.aux_decl_218 j h → b.1 (x.aux_decl_4 x.aux_sym_350 j h) * aux_decl_387 M X b.1 x ^ j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro h hh h0
      rw [pow_zero, mul_one, Nat.cast_zero, ← a7 h h0]
      exact aux_sym_7087.le ((hM.value _ h hh).2 x (M.aux_sym_9276 x))
    | succ j ih =>
      intro h hh h0
      have h1 : x.aux_decl_218 j (X.D h / X.D x.aux_sym_350) := (aux_sym_6135 _ _).2 fun l hl => by
        rw [aux_sym_1912, (aux_sym_6135 _ _).1 h0 _ (by push_cast; omega), mul_zero]
      have e : M.gen X (M.sp x) * X.D h = X.D h / X.D x.aux_sym_350 * (M.gen X (M.sp x) * X.D x.aux_sym_350) := by field_simp
      have := ih (M.gen X (M.sp x) * X.D h) ⟨fun y hy => (((lo Ω F X 0 _ ((la Ω F X).2.1 _).1).2 y _
        (y.aux_eq_lem_12895 cl.fld_1474)).2.1 (reg y hy) h).1 (hh.1 y hy), (le _ (aux_sym_2616 _).1 h).trans hh.2.1,
        (le _ (aux_sym_2616 _).2.1 h).trans hh.2.2⟩ (by simpa [← e] using x.aux_sym_1014 cl.aux_sym_7194 h1 (reg x (M.aux_sym_9276 x)))
      have e2 := aux_sym_10581 _ _ _ _ h1 (reg x (M.aux_sym_9276 x))
      rw [add_zero, ← e, aux_sym_1912, ← a7 _ (reg x (M.aux_sym_9276 x))] at e2
      rw [e2, map_mul, map_mul, (aux_lem_26779 (b := b) _).aux_eq_lem_43 (by norm_cast), one_mul, mul_assoc] at this
      rwa [pow_succ', Nat.cast_succ]
  have one : ∀ q ∈ X.R n 0, x.aux_decl_218 (j - n * X.K x) q → aux_sym_5384 X n b.1 q ≤ 1 →
      b.1 (aux_decl_138 X n x.aux_sym_350 x j q) * aux_decl_387 M X b.1 x ^ (n + j) ≤ 1 := fun q hq h0 h1 => by
    obtain ⟨g1, -, g2⟩ := AuxNs2693.gen cl aux_sym_6762 co ht hg hM x hn hq h1
    have := ind j _ g1 (g2 _ h0).1
    rw [(g2 _ h0).2, map_mul, map_zpow₀, mul_assoc] at this
    rwa [zpow_add' (Or.inr (Or.inl (by omega))), zpow_natCast]
  intro q hq h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.aux_sym_4658 X n i q
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
  have e : aux_sym_5384 X n b.1 q = b.1 c := by rw [aux_sym_9157 n hn q hq, hi, ← hc]; rfl
  by_cases c0 : c = 0
  · obtain rfl : q = 0 := by
      simpa [c0, zpow_ne_zero n (aux_sym_2765.vertex L Ω F t ht X b S M hM.pre i).2.2] using (map_eq_zero _).1 (hc.trans
        (by rw [c0, map_zero]))
    simp [← aux_eq_lem_6843 X co aux_sym_7014]
  have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
  have := one _ (Submodule.smul_mem _ c⁻¹ hq) (aux_lem_20476 cl _ h0)
    ((aux_lem_17857 hM aux_sym_6762 ht hg hn (Submodule.smul_mem _ _ hq) 1).2 fun i => by
      rw [aux_eq_lem_3380 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact (aux_lem_17857 hM aux_sym_6762 ht hg hn hq _).1 e.le i)
  rwa [← aux_eq_lem_6843 X co aux_sym_7014, map_smul, smul_eq_mul, map_mul, map_inv₀, mul_assoc, inv_mul_le_iff₀ cp, mul_one,
    ← e] at this

end aux_sym_5167.AuxNs6291.Height
