import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.LocalRingAlgHomNs2
open aux_sym_6463.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem aux_eq_lem_4672 {X : Type} (D : X →₀ ℤ) (P : X) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def]; rfl

theorem aux_mem_lem_1697 {U : ValuationSubring L} {φ x : L} (hφ : φ ∈ ({f, f⁻¹} : Set L)) (h_step_25830 : φ ∈ U)
    (hx : x ∈ aux_sym_2147 W.toSubring φ) : x ∈ aux_decl_367 W f U :=
  Subring.subset_closure ⟨φ, hφ, h_step_25830, 1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩

theorem aux_sym_5117 (φ : L) : φ ∈ aux_sym_2147 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨φ, aux_sym_6336 rfl⟩

theorem alg_hom_mem_lem_15 (φ : L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ aux_sym_2147 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨algebraMap K L a, alg_hom_mem_of_subring_lem ha⟩

theorem aux_mem_lem_862 {U : ValuationSubring L} (hfU : f ∈ U) : f ∈ aux_decl_367 W f U :=
  aux_mem_lem_1697 (Set.mem_insert _ _) hfU (aux_sym_5117 f)

theorem alg_hom_mem_lem_27 (U : ValuationSubring L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ aux_decl_367 W f U := by
  rcases U.mem_or_inv_mem f with h | h
  · exact aux_mem_lem_1697 (Set.mem_insert _ _) h (alg_hom_mem_lem_15 f ha)
  · exact aux_mem_lem_1697 (Set.mem_insert_of_mem _ rfl) h (alg_hom_mem_lem_15 _ ha)

theorem aux_eq_lem_1979 (V : AuxNs5 L W) {x : L} (hx : V.V.valuation x = 1) (n : ℤ) :
    V.aux_sym_27 (x ^ n) = V.aux_sym_27 x ^ n := by
  have hm : x ∈ V.V := (V.V.valuation_le_one_iff _).1 hx.le
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact V.aux_eq_lem_5221 hm n
  · rw [zpow_negSucc, zpow_negSucc, V.aux_eq_lem_11444 (by rw [map_pow, hx, one_pow]), V.aux_eq_lem_5221 hm]

theorem aux_lem_15961 (b : AuxNs364 L W) {y : L} (hy : y ∈ b.1.V) {a : K} (ha : a ∈ W)
    (hlt : b.2.1 (b.1.aux_sym_27 (y - algebraMap K L a)) < 1) : b.2.ev (b.1.aux_sym_27 y) = residue W ⟨a, ha⟩ := by
  apply aux_sym_360.aux_sym_4299
  rwa [b.1.aux_eq_lem_5028 hy ((b.1.above a).2 ha),
    show b.1.aux_sym_27 (algebraMap K L a) = _ from b.1.aux_sym_4371 ⟨a, ha⟩] at hlt

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct304)
  (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f)

include h hW hf in
theorem aux_lem_4187 (c : AuxNs4263 W f) {U : ValuationSubring L} (hU : AuxNs4698 W U) (hm : ¬ AuxNs3684 K U f) :
    c.t (aux_decl_367 W f U) ≠ 0 := by
  obtain ⟨b, hb, hbl⟩ := (h.fld_1107 K L W hW f hf U hU hm).1
  intro e
  have := c.unit b hb
  rw [hbl, e, map_zero] at this
  exact zero_ne_one this

include h hW hf in
theorem aux_lem_535 (c : AuxNs4263 W f) {x : L} (hx : x ∈ aux_sym_2217 c.D) (hV : ∀ V ∈ aux_decl_481 W f, x ∈ V.V)
    {U : ValuationSubring L} (hU : AuxNs4698 W U) (hm : ¬ AuxNs3684 K U f) : x / c.t (aux_decl_367 W f U) ∈ aux_decl_367 W f U := by
  have ht := aux_lem_4187 h hW hf c hU hm
  refine h.locality K L W hW f hf U hU hm _ (fun b hb hbl => ?_) (fun Q hQ => ?_)
  · have hu := c.unit b hb
    rw [hbl] at hu
    have hi : (c.t (aux_decl_367 W f U))⁻¹ ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    rw [div_eq_mul_inv]
    exact mul_mem (hV _ hb) hi
  · have hg := c.aux_sym_7162 Q
    rw [hQ] at hg
    by_cases x0 : x = 0
    · simp [x0]
    have hx' := (aux_iff_lem_1910 x0).1 hx Q
    rw [← aux_sym_360.aux_lem_29087, div_eq_mul_inv, aux_sym_360.aux_lem_136 _ x0 (inv_ne_zero ht), ← zpow_neg_one, aux_sym_360.aux_eq_lem_11419]
    linarith

include h hW hf in
theorem aux_eq_lem_8358 (c : AuxNs4263 W f) {x : L} (hx : x ∈ aux_sym_2217 c.D) (hV : ∀ V ∈ aux_decl_481 W f, x ∈ V.V)
    (b : AuxNs364 L W) (hb : b.1 ∈ aux_decl_481 W f) :
    x / c.t (b.aux_decl_367 f) ∈ aux_decl_367 W f b.ring ∧ b.1.V.valuation (c.t (b.aux_decl_367 f)) = 1 ∧
      b.1.aux_sym_27 (x / c.t (b.aux_decl_367 f)) = b.1.aux_sym_27 x / b.1.aux_sym_27 (c.t (b.aux_decl_367 f)) := by
  have hB := (h.basic K L W hW).2.2.2.1 b
  exact ⟨aux_lem_535 h hW hf c hx hV hB.1 (hB.2 f).1, c.unit b hb, b.1.aux_eq_lem_15086 (hV _ hb) (c.unit b hb)⟩

include h hW hf in
theorem aux_sym_5823 (c : AuxNs4263 W f) {x : L} (hx : x ∈ aux_sym_2217 c.D) (hV : ∀ V ∈ aux_decl_481 W f, x ∈ V.V) :
    c.auxDef_9412 fun V => V.aux_sym_27 x := by
  have := (h.basic K L W hW).1
  refine ⟨fun V hV' => ?_, fun b b' hb hb' hl => ?_⟩
  · have := ((h.basic K L W hW).2.2.1 V).1
    rw [exp_iff_lem_10]
    intro P
    obtain ⟨hy, hu, hr⟩ := aux_eq_lem_8358 h hW hf c hx hV ⟨V, P⟩ hV'
    have hB := (h.basic K L W hW).2.2.2.1 ⟨V, P⟩
    have hle := ((hB.2 _).2.1.1 ((h.fld_2605 K L W hW f hf _ hB.1).2.2.1 hy)).2
    rw [hr] at hle
    have aux_sym_446 : c.E V P = -P.aux_sym_61 (V.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V, P⟩ f))) := c.closed ⟨V, P⟩ hV'
    have t0 : V.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V, P⟩ f)) ≠ 0 := V.aux_iff_lem_786.2 hu
    rw [aux_sym_446, ← P.aux_eq_lem_12141 t0]
    calc P.1 (V.aux_sym_27 x)
        = P.1 (V.aux_sym_27 x / V.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V, P⟩ f))) * P.1 (V.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V, P⟩ f))) := by
          rw [← map_mul, div_mul_cancel₀ _ t0]
      _ ≤ _ := mul_le_of_le_one_left' hle
  · obtain ⟨hy, -, hr⟩ := aux_eq_lem_8358 h hW hf c hx hV b hb
    obtain ⟨-, -, hr'⟩ := aux_eq_lem_8358 h hW hf c hx hV b' hb'
    have hl' : aux_decl_367 W f b.ring = aux_decl_367 W f b'.ring := hl
    rw [← hr, ← hr', ← hl]
    have hB := (h.basic K L W hW).2.2.2.1 b
    have hB' := (h.basic K L W hW).2.2.2.1 b'
    have aux_sym_7648 := h.fld_2605 K L W hW f hf b.ring hB.1
    obtain ⟨a, ha, hlt⟩ := aux_sym_7648.2.2.2.2.2.2.1 (hB.2 f).1 _ hy
    have hya : x / c.t (b.aux_decl_367 f) - algebraMap K L a ∈ aux_decl_367 W f b.ring :=
      Subring.sub_mem _ hy (alg_hom_mem_lem_27 _ ha)
    have hlt' := ((aux_sym_7648.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hya).2 hlt
    have hy' : x / c.t (b.aux_decl_367 f) ∈ b'.ring := ((aux_sym_7648.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hy).1
    have e1 := (hB.2 _).2.2.1 hlt
    have e2 := (hB'.2 _).2.2.1 hlt'
    rw [aux_lem_15961 b ((hB.2 _).2.1.1 (aux_sym_7648.2.2.1 hy)).1 ha e1.2, aux_lem_15961 b' ((hB'.2 _).2.1.1 hy').1 ha e2.2]

include h hW hf in
theorem aux_eq_lem_14930 : ∃ c : AuxNs4263 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (aux_sym_3308 K f)⁻ ∧
    ∀ V ∈ aux_decl_481 W f, c.E V = (aux_sym_3308 (ResidueField W) (V.aux_sym_27 f))⁻ := by
  have := (h.basic K L W hW).1
  have aux_sym_1305 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  refine ⟨⟨fun O => if f ∈ O then 1 else f, (aux_sym_3308 K f)⁻, fun V => (aux_sym_3308 (ResidueField W) (V.aux_sym_27 f))⁻,
    fun b hb => ?_, fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ _ => rfl⟩
  · have hb' : AuxNs3684 K b.1.V f := hb
    try dsimp only
    split_ifs
    · exact map_one _
    · exact le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    try dsimp only
    rw [aux_eq_lem_4672, aux_eq_lem_1001]
    split_ifs with hfl
    · have h1 := ((hs.2 f).2.1.1 ((h.fld_2605 K L W hW f hf _ hs.1).2.2.1 hfl)).1
      have h2 := (Q.aux_lem_29087 f).2 h1
      rw [show Q.aux_sym_61 (1 : L) = 0 by simp [aux_sym_360.aux_sym_61]]
      omega
    · have : Q.aux_sym_61 f ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hlt := (Q.aux_lem_281 aux_sym_1305).1 hc
        exact hfl (aux_mem_lem_862 ((hs.2 f).2.1.2 ⟨hlt.le, by rw [(Q.aux_iff_lem_914 hlt.le).2 hlt]; exact W.zero_mem⟩))
      omega
  · have hb' : AuxNs3684 K b.1.V f := hb
    have := ((h.basic K L W hW).2.2.1 b.1).1
    have hB := (h.basic K L W hW).2.2.2.1 b
    have aux_sym_7648 := h.fld_2605 K L W hW f hf _ hB.1
    try dsimp only
    rw [aux_eq_lem_4672, aux_eq_lem_1001]
    split_ifs with hfl
    · have h1 := ((hB.2 f).2.1.1 (aux_sym_7648.2.2.1 hfl)).2
      have h2 := (b.2.aux_lem_29087 _).2 h1
      rw [b.1.aux_lem_22769, show b.2.aux_sym_61 (1 : b.1.auxDef_206) = 0 by simp [aux_sym_360.aux_sym_61]]
      omega
    · have : b.2.aux_sym_61 (b.1.aux_sym_27 f) ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hu : b.1.V.valuation f = 1 :=
          le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
        have hlt := (b.2.aux_lem_281 (b.1.aux_iff_lem_786.2 hu)).1 hc
        exact hfl (aux_mem_lem_862 ((hB.2 f).2.1.2 ⟨hb'.1, hlt.le⟩))
      omega

include h hW hf in
theorem aux_lem_25523 (c c' : AuxNs4263 W f) (n : ℤ) : ∃ c'' : AuxNs4263 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧
    c''.D = c.D + n • c'.D ∧ ∀ V, c''.E V = c.E V + n • c'.E V := by
  refine ⟨⟨fun O => c.t O * c'.t O ^ n, c.D + n • c'.D, fun V => c.E V + n • c'.E V, fun b hb => ?_,
    fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ => rfl⟩
  · simp only [map_mul, map_zpow₀, c.unit b hb, c'.unit b hb, one_zpow, one_mul]
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    have t0 := aux_lem_4187 h hW hf c hs.1 (hs.2 f).1
    have h_step_32677 := aux_lem_4187 h hW hf c' hs.1 (hs.2 f).1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.aux_sym_7162 Q, c'.aux_sym_7162 Q]
    rw [aux_sym_360.aux_lem_136 _ t0 (zpow_ne_zero _ h_step_32677), aux_sym_360.aux_eq_lem_11419]
    ring
  · have hu := c.unit b hb
    have hu' := c'.unit b hb
    have m1 := (b.1.V.valuation_le_one_iff _).1 hu.le
    have aux_sym_1112 : c'.t (b.aux_decl_367 f) ^ n ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_zpow₀, hu', one_zpow])
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.closed b hb, c'.closed b hb]
    rw [b.1.aux_sym_6601 m1 aux_sym_1112, aux_eq_lem_1979 _ hu', aux_sym_360.aux_lem_136 _ (b.1.aux_iff_lem_786.2 hu)
      (zpow_ne_zero _ (b.1.aux_iff_lem_786.2 hu')), aux_sym_360.aux_eq_lem_11419]
    ring

end LocalRingAlgHomNs2

theorem aux_lem_30596 (h : AuxStruct304) : auxDef_208 := by
  unfold auxDef_208 auxDef_13084 auxDef_3935 auxDef_5598
  intro K L _ _ _ _ _ _ W hW f hf
  exact ⟨fun c => ⟨fun U hU hm => LocalRingAlgHomNs2.aux_lem_4187 h hW hf c hU hm, fun x hx hV =>
    ⟨fun U hU hm => LocalRingAlgHomNs2.aux_lem_535 h hW hf c hx hV hU hm, LocalRingAlgHomNs2.aux_sym_5823 h hW hf c hx hV⟩⟩,
    LocalRingAlgHomNs2.aux_eq_lem_14930 h hW hf, fun c c' n => LocalRingAlgHomNs2.aux_lem_25523 h hW hf c c' n⟩

end aux_sym_5167.AuxNs99
