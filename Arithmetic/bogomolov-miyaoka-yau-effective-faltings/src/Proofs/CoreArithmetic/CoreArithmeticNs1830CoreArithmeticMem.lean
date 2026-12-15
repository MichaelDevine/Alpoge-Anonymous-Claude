import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1830
open ArtinGaloisNs1868.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem core_arithmetic_mem_lem_380 {X : Type} (D : X →₀ ℤ) (P : X) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def]; rfl

theorem core_arithmetic_mem_lem_794 {U : ValuationSubring L} {φ x : L} (hφ : φ ∈ ({f, f⁻¹} : Set L)) (h_step_hyp_29238 : φ ∈ U)
    (hx : x ∈ tendsto_eq_lem_112 W.toSubring φ) : x ∈ core_arithmetic_eq_lem_236 W f U :=
  Subring.subset_closure ⟨φ, hφ, h_step_hyp_29238, 1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩

theorem core_arithmetic_mem_lem_604 (φ : L) : φ ∈ tendsto_eq_lem_112 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨φ, witt_subspace_mem_lem_370 rfl⟩

theorem core_arithmetic_mem_lem_386 (φ : L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ tendsto_eq_lem_112 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨algebraMap K L a, core_arithmetic_iff_lem_466 ha⟩

theorem core_arithmetic_mem_lem_426 {U : ValuationSubring L} (hfU : f ∈ U) : f ∈ core_arithmetic_eq_lem_236 W f U :=
  core_arithmetic_mem_lem_794 (Set.mem_insert _ _) hfU (core_arithmetic_mem_lem_604 f)

theorem matrix_linear_mem_lem_1210 (U : ValuationSubring L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ core_arithmetic_eq_lem_236 W f U := by
  rcases U.mem_or_inv_mem f with h | h
  · exact core_arithmetic_mem_lem_794 (Set.mem_insert _ _) h (core_arithmetic_mem_lem_386 f ha)
  · exact core_arithmetic_mem_lem_794 (Set.mem_insert_of_mem _ rfl) h (core_arithmetic_mem_lem_386 _ ha)

theorem abs_eq_lem_188 (V : Comp2 L W) {x : L} (hx : V.V.valuation x = 1) (n : ℤ) :
    V.zmodZmodDef (x ^ n) = V.zmodZmodDef x ^ n := by
  have hm : x ∈ V.V := (V.V.valuation_le_one_iff _).1 hx.le
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact V.abs_sum_le_lem_66 hm n
  · rw [zpow_negSucc, zpow_negSucc, V.core_arithmetic_ne_zero_lem_542 (by rw [map_pow, hx, one_pow]), V.abs_sum_le_lem_66 hm]

theorem matrix_linear_eq_lem_6814 (b : MatrixLinearNs118 L W) {y : L} (hy : y ∈ b.1.V) {a : K} (ha : a ∈ W)
    (hlt : b.2.1 (b.1.zmodZmodDef (y - algebraMap K L a)) < 1) : b.2.ev (b.1.zmodZmodDef y) = residue W ⟨a, ha⟩ := by
  apply CoreArithmeticNs226.mvpoly_poly_eq_lem_994
  rwa [b.1.core_arithmetic_eq_lem_7778 hy ((b.1.above a).2 ha),
    show b.1.zmodZmodDef (algebraMap K L a) = _ from b.1.val_iff_lem_208 ⟨a, ha⟩] at hlt

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct462)
  (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f)

include h hW hf in
theorem core_arithmetic_ne_zero_lem_128 (c : MatrixLinearNs1722 W f) {U : ValuationSubring L} (hU : WittSubspaceWeightNs2 W U) (hm : ¬ ConvexMeasureNs1152 K U f) :
    c.t (core_arithmetic_eq_lem_236 W f U) ≠ 0 := by
  obtain ⟨b, hb, hbl⟩ := (h.val_fld_2490 K L W hW f hf U hU hm).1
  intro e
  have := c.unit b hb
  rw [hbl, e, map_zero] at this
  exact zero_ne_one this

include h hW hf in
theorem core_arithmetic_mem_lem_34 (c : MatrixLinearNs1722 W f) {x : L} (hx : x ∈ matrixDef_200 c.D) (hV : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V)
    {U : ValuationSubring L} (hU : WittSubspaceWeightNs2 W U) (hm : ¬ ConvexMeasureNs1152 K U f) : x / c.t (core_arithmetic_eq_lem_236 W f U) ∈ core_arithmetic_eq_lem_236 W f U := by
  have ht := core_arithmetic_ne_zero_lem_128 h hW hf c hU hm
  refine h.locality K L W hW f hf U hU hm _ (fun b hb hbl => ?_) (fun Q hQ => ?_)
  · have hu := c.unit b hb
    rw [hbl] at hu
    have hi : (c.t (core_arithmetic_eq_lem_236 W f U))⁻¹ ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    rw [div_eq_mul_inv]
    exact mul_mem (hV _ hb) hi
  · have hg := c.generic Q
    rw [hQ] at hg
    by_cases x0 : x = 0
    · simp [x0]
    have hx' := (artin_galois_iff_lem_798 x0).1 hx Q
    rw [← CoreArithmeticNs226.val_eq_zero_lem_16, div_eq_mul_inv, CoreArithmeticNs226.artin_galois_ne_zero_lem_4 _ x0 (inv_ne_zero ht), ← zpow_neg_one, CoreArithmeticNs226.artin_galois_eq_zero_lem_668]
    linarith

include h hW hf in
theorem val_mem_lem_34 (c : MatrixLinearNs1722 W f) {x : L} (hx : x ∈ matrixDef_200 c.D) (hV : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V)
    (b : MatrixLinearNs118 L W) (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) :
    x / c.t (b.core_arithmetic_eq_lem_236 f) ∈ core_arithmetic_eq_lem_236 W f b.ring ∧ b.1.V.valuation (c.t (b.core_arithmetic_eq_lem_236 f)) = 1 ∧
      b.1.zmodZmodDef (x / c.t (b.core_arithmetic_eq_lem_236 f)) = b.1.zmodZmodDef x / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f)) := by
  have hB := (h.basic K L W hW).2.2.2.1 b
  exact ⟨core_arithmetic_mem_lem_34 h hW hf c hx hV hB.1 (hB.2 f).1, c.unit b hb, b.1.core_arithmetic_eq_lem_23342 (hV _ hb) (c.unit b hb)⟩

include h hW hf in
theorem matrix_linear_prop_lem_1252 (c : MatrixLinearNs1722 W f) {x : L} (hx : x ∈ matrixDef_200 c.D) (hV : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) :
    c.IsPolynomialRingsExistsPred340 fun V => V.zmodZmodDef x := by
  have := (h.basic K L W hW).1
  refine ⟨fun V hV' => ?_, fun b b' hb hb' hl => ?_⟩
  · have := ((h.basic K L W hW).2.2.1 V).1
    rw [artin_galois_iff_lem_392]
    intro P
    obtain ⟨hy, hu, hr⟩ := val_mem_lem_34 h hW hf c hx hV ⟨V, P⟩ hV'
    have hB := (h.basic K L W hW).2.2.2.1 ⟨V, P⟩
    have hle := ((hB.2 _).2.1.1 ((h.val_fld_5898 K L W hW f hf _ hB.1).2.2.1 hy)).2
    rw [hr] at hle
    have polynomial_rings_eq_lem_148 : c.E V P = -P.nat_deg_exists_lem (V.zmodZmodDef (c.t (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ f))) := c.closed ⟨V, P⟩ hV'
    have t0 : V.zmodZmodDef (c.t (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ f)) ≠ 0 := V.val_iff_lem_198.2 hu
    rw [polynomial_rings_eq_lem_148, ← P.sum_eq_zero_lem_206 t0]
    calc P.1 (V.zmodZmodDef x)
        = P.1 (V.zmodZmodDef x / V.zmodZmodDef (c.t (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ f))) * P.1 (V.zmodZmodDef (c.t (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ f))) := by
          rw [← map_mul, div_mul_cancel₀ _ t0]
      _ ≤ _ := mul_le_of_le_one_left' hle
  · obtain ⟨hy, -, hr⟩ := val_mem_lem_34 h hW hf c hx hV b hb
    obtain ⟨-, -, hr'⟩ := val_mem_lem_34 h hW hf c hx hV b' hb'
    have hl' : core_arithmetic_eq_lem_236 W f b.ring = core_arithmetic_eq_lem_236 W f b'.ring := hl
    rw [← hr, ← hr', ← hl]
    have hB := (h.basic K L W hW).2.2.2.1 b
    have hB' := (h.basic K L W hW).2.2.2.1 b'
    have coreArithmeticDef_2040 := h.val_fld_5898 K L W hW f hf b.ring hB.1
    obtain ⟨a, ha, hlt⟩ := coreArithmeticDef_2040.2.2.2.2.2.2.1 (hB.2 f).1 _ hy
    have hya : x / c.t (b.core_arithmetic_eq_lem_236 f) - algebraMap K L a ∈ core_arithmetic_eq_lem_236 W f b.ring :=
      Subring.sub_mem _ hy (matrix_linear_mem_lem_1210 _ ha)
    have hlt' := ((coreArithmeticDef_2040.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hya).2 hlt
    have hy' : x / c.t (b.core_arithmetic_eq_lem_236 f) ∈ b'.ring := ((coreArithmeticDef_2040.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hy).1
    have e1 := (hB.2 _).2.2.1 hlt
    have e2 := (hB'.2 _).2.2.1 hlt'
    rw [matrix_linear_eq_lem_6814 b ((hB.2 _).2.1.1 (coreArithmeticDef_2040.2.2.1 hy)).1 ha e1.2, matrix_linear_eq_lem_6814 b' ((hB'.2 _).2.1.1 hy').1 ha e2.2]

include h hW hf in
theorem core_arithmetic_mem_lem_1210 : ∃ c : MatrixLinearNs1722 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (val_iff_lem_160 K f)⁻ ∧
    ∀ V ∈ tot_deg_sum_prod_exists_lem W f, c.E V = (val_iff_lem_160 (ResidueField W) (V.zmodZmodDef f))⁻ := by
  have := (h.basic K L W hW).1
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  refine ⟨⟨fun O => if f ∈ O then 1 else f, (val_iff_lem_160 K f)⁻, fun V => (val_iff_lem_160 (ResidueField W) (V.zmodZmodDef f))⁻,
    fun b hb => ?_, fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ _ => rfl⟩
  · have hb' : ConvexMeasureNs1152 K b.1.V f := hb
    try dsimp only
    split_ifs
    · exact map_one _
    · exact le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    try dsimp only
    rw [core_arithmetic_mem_lem_380, supp_eq_lem_4]
    split_ifs with hfl
    · have h1 := ((hs.2 f).2.1.1 ((h.val_fld_5898 K L W hW f hf _ hs.1).2.2.1 hfl)).1
      have h2 := (Q.val_eq_zero_lem_16 f).2 h1
      rw [show Q.nat_deg_exists_lem (1 : L) = 0 by simp [CoreArithmeticNs226.nat_deg_exists_lem]]
      omega
    · have : Q.nat_deg_exists_lem f ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hlt := (Q.val_lt_lem_2 linear_recurrence_eq_lem_96).1 hc
        exact hfl (core_arithmetic_mem_lem_426 ((hs.2 f).2.1.2 ⟨hlt.le, by rw [(Q.artin_galois_iff_lem_356 hlt.le).2 hlt]; exact W.zero_mem⟩))
      omega
  · have hb' : ConvexMeasureNs1152 K b.1.V f := hb
    have := ((h.basic K L W hW).2.2.1 b.1).1
    have hB := (h.basic K L W hW).2.2.2.1 b
    have coreArithmeticDef_2040 := h.val_fld_5898 K L W hW f hf _ hB.1
    try dsimp only
    rw [core_arithmetic_mem_lem_380, supp_eq_lem_4]
    split_ifs with hfl
    · have h1 := ((hB.2 f).2.1.1 (coreArithmeticDef_2040.2.2.1 hfl)).2
      have h2 := (b.2.val_eq_zero_lem_16 _).2 h1
      rw [b.1.ideal_iff_lem_106, show b.2.nat_deg_exists_lem (1 : b.1.PolynomialRingsStruct14) = 0 by simp [CoreArithmeticNs226.nat_deg_exists_lem]]
      omega
    · have : b.2.nat_deg_exists_lem (b.1.zmodZmodDef f) ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hu : b.1.V.valuation f = 1 :=
          le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
        have hlt := (b.2.val_lt_lem_2 (b.1.val_iff_lem_198.2 hu)).1 hc
        exact hfl (core_arithmetic_mem_lem_426 ((hB.2 f).2.1.2 ⟨hb'.1, hlt.le⟩))
      omega

include h hW hf in
theorem core_arithmetic_eq_lem_19680 (c c' : MatrixLinearNs1722 W f) (n : ℤ) : ∃ c'' : MatrixLinearNs1722 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧
    c''.D = c.D + n • c'.D ∧ ∀ V, c''.E V = c.E V + n • c'.E V := by
  refine ⟨⟨fun O => c.t O * c'.t O ^ n, c.D + n • c'.D, fun V => c.E V + n • c'.E V, fun b hb => ?_,
    fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ => rfl⟩
  · simp only [map_mul, map_zpow₀, c.unit b hb, c'.unit b hb, one_zpow, one_mul]
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    have t0 := core_arithmetic_ne_zero_lem_128 h hW hf c hs.1 (hs.2 f).1
    have h_eq_hyp_5686 := core_arithmetic_ne_zero_lem_128 h hW hf c' hs.1 (hs.2 f).1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.generic Q, c'.generic Q]
    rw [CoreArithmeticNs226.artin_galois_ne_zero_lem_4 _ t0 (zpow_ne_zero _ h_eq_hyp_5686), CoreArithmeticNs226.artin_galois_eq_zero_lem_668]
    ring
  · have hu := c.unit b hb
    have hu' := c'.unit b hb
    have m1 := (b.1.V.valuation_le_one_iff _).1 hu.le
    have log_sum_prod_exists_lem : c'.t (b.core_arithmetic_eq_lem_236 f) ^ n ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_zpow₀, hu', one_zpow])
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.closed b hb, c'.closed b hb]
    rw [b.1.zmod_le_lem_74 m1 log_sum_prod_exists_lem, abs_eq_lem_188 _ hu', CoreArithmeticNs226.artin_galois_ne_zero_lem_4 _ (b.1.val_iff_lem_198.2 hu)
      (zpow_ne_zero _ (b.1.val_iff_lem_198.2 hu')), CoreArithmeticNs226.artin_galois_eq_zero_lem_668]
    ring

end CoreArithmeticNs1830

theorem core_arithmetic_eq_lem_23678 (h : CoreArithmeticStruct462) : IsWeightedHomogPrimeTotDegExistsPred := by
  unfold IsWeightedHomogPrimeTotDegExistsPred IsMatrixLinearEqPred1850 IsMatrixLinearMemPred20 MatrixLinearStruct152
  intro K L _ _ _ _ _ _ W hW f hf
  exact ⟨fun c => ⟨fun U hU hm => CoreArithmeticNs1830.core_arithmetic_ne_zero_lem_128 h hW hf c hU hm, fun x hx hV =>
    ⟨fun U hU hm => CoreArithmeticNs1830.core_arithmetic_mem_lem_34 h hW hf c hx hV hU hm, CoreArithmeticNs1830.matrix_linear_prop_lem_1252 h hW hf c hx hV⟩⟩,
    CoreArithmeticNs1830.core_arithmetic_mem_lem_1210 h hW hf, fun c c' n => CoreArithmeticNs1830.core_arithmetic_eq_lem_19680 h hW hf c c' n⟩

end Arithmetic2.CoreArithmeticNs50
