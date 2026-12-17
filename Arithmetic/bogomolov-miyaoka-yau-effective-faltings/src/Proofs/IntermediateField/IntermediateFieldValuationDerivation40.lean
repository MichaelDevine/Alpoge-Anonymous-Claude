import Proofs.IntermediateField.IntermediateFieldValuationDerivationEqZero5

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1199
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module AuxNs2047
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} [H : aux_sym_190 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AuxNs364 L W} {V : AuxNs5 L W}
  {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

def aux_sym_1806 (d : Derivation K L L) (x : L) (V : AuxNs5 L W) (δ : Derivation (ResidueField W) V.auxDef_206 V.auxDef_206) : Prop :=
  δ ≠ 0 ∧ ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.aux_sym_27 (d y / d x) = δ (V.aux_sym_27 y)

theorem eq_of_derivation_lem_187 {d : Derivation K L L} (hd : d ≠ 0) (h : AuxNs3684 K V.V x) :
    ∃ δ, δ (V.aux_sym_27 x) = 1 ∧ aux_sym_1806 d x V δ := by
  obtain ⟨δ, h1, h2⟩ := (H.h.derive K L W H.rat d hd V x h).2.2
  exact ⟨δ, h1, fun e => by simp [e] at h1, h2⟩

theorem only (hb : b.1 ∈ aux_decl_481 W f) (n : b ∉ ν.N) (hb' : b'.1 ∈ aux_decl_481 W f) (e : b'.aux_decl_367 f = b.aux_decl_367 f) : b' = b :=
  by_contra fun c => n (aux_sym_1077 ν hb hb' e.symm (Ne.symm c)).1

theorem aux_sym_3873 (hf : Transcendental K f) {P : aux_sym_360 K L} (e : aux_decl_367 W f (aux_sym_4787 W P) = aux_decl_367 W f U) (h : x ∈ aux_decl_367 W f U) :
    P.1 x ≤ 1 ∧ P.ev x ∈ W := aux_iff_lem_1981.1 (aux_lem_1651 hf (aux_lem_22721 W P) (e ▸ h))

theorem alg_hom_lt_lem_13 (hf : Transcendental K f) (hr : f ∈ b.ring) {P : aux_sym_360 K L} (e : aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f)
    (h : x ∈ b.aux_decl_367 f) : x - algebraMap K L (P.ev x) ∈ b.aux_decl_367 f ∧ P.1 (x - algebraMap K L (P.ev x)) < 1 ∧
      b.ring.valuation (x - algebraMap K L (P.ev x)) < 1 := by
  obtain ⟨h1, h2⟩ := aux_sym_3873 hf e h
  have m := sub_mem h (aux_le_lem_583 hf (aux_lem_11360 b) hr (alg_hom_mem_lem_15 h2))
  exact ⟨m, P.aux_lem_12156 h1, aux_lt_lem_761 hf (aux_lem_22721 W P) (aux_lem_11360 b) e (e ▸ m) (aux_lt_lem_315 (P.aux_lem_12156 h1))⟩

theorem aux_lem_20423 (hb : b.1 ∈ aux_decl_481 W f) (n : b ∉ ν.N) {P : aux_sym_360 K L} (e : aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f) {u : L}
    (hu : u ∈ b.aux_decl_367 f) (o : b.2.aux_sym_61 (b.1.aux_sym_27 u) = 1) (l : P.1 u < 1) (hx : x ∈ b.aux_decl_367 f) (l' : P.1 x < 1) :
    x / u ∈ b.aux_decl_367 f := by
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := ((H.h.aux_sym_1139 K L W H.rat f m Q ν).2 b hb n P e).2 u hu o l
  refine H.h.locality K L W H.rat f ν.tr b.ring (aux_lem_11360 b) (aux_lem_23005 b f) _ (fun b' h1 h2 => ?_) fun P' h => ?_
  · obtain rfl := only ν hb n h1 h2
    rw [← aux_sym_85, map_div₀, b'.1.aux_iff_lem_786.1 (exp_ne_zero_lem_3 o).1, div_one, aux_sym_85]
    exact (aux_lem_23645.1 (aux_lem_1651 ν.tr (aux_lem_11360 b') hx)).1
  · rcases (aux_sym_3873 ν.tr h hu).1.eq_or_lt with i | i
    · rw [map_div₀, i, div_one]; exact (aux_sym_3873 ν.tr h hx).1
    · obtain rfl := aux_sym_5555 P' h i
      exact aux_le_lem_7222 aux_sym_5336 l'

variable {a : W} {G h p : K[X][Y]} (c : AuxNs6620 f z b a G h) {d : Derivation K L L}
include c ν

theorem aux_le_lem_1579 (y : L) (hy : y ∈ gen W.toSubring {f, z}) : b.ring.valuation y ≤ 1 :=
  aux_sym_85.2 (aux_lem_1651 ν.tr (aux_lem_11360 b) (aux_le_lem_583 ν.tr (aux_lem_11360 b) c.aux_sym_53 (aux_le_lem_657 c.mem hy)))

theorem clear (hx : x ∈ b.aux_decl_367 f) :
    ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧ s * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2, h3⟩ := (aux_lem_30767 ν.tr (aux_lem_11360 b) c.aux_sym_53).1 hx
  exact ⟨_, c.denom s h1, by rw [map_mul, c.hunit, h2, one_mul], mul_assoc _ s x ▸ c.denom _ h3⟩

theorem aux_eq_lem_3398 (n : b ∉ ν.N) : b.ring.valuation (aevalAeval f z (aux_decl_278 G)) = 1 := by
  obtain ⟨P, e⟩ := (H.h.fld_1107 K L W H.rat f ν.tr b.ring (aux_lem_11360 b) (aux_lem_23005 b f)).2.1
  have l := aux_le_lem_583 ν.tr (aux_lem_11360 b) c.aux_sym_53
  obtain ⟨f1, f2, aux_sym_2616⟩ := alg_hom_lt_lem_13 ν.tr c.aux_sym_53 e (l aux_sym_5117)
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := alg_hom_lt_lem_13 ν.tr c.aux_sym_53 e (l c.mem)
  have m := (aux_sym_3873 ν.tr e (l c.mem)).2
  have o : b.2.aux_sym_61 (b.1.aux_sym_27 (z - algebraMap K L (P.ev z))) = 1 := by
    rw [alg_hom_eq_lem_81 (a := ⟨_, m⟩) (a' := 0) (aux_lem_2089 ν.tr c.on c.mem) (aux_iff_lem_666.1 aux_sym_2634).2
      (by simpa using (exp_ne_zero_lem_3 c.one).2.2)]
    simpa using c.one
  have z0 : z - algebraMap K L (P.ev z) ≠ 0 := fun i => (exp_ne_zero_lem_3 o).1 (i ▸ b.1.aux_sym_2057)
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := clear ν c (aux_lem_20423 ν c.on n e aux_sym_7014 o aux_sym_619 f1 f2)
  exact eq_of_alg_hom_lem_148 c.eqn _ (aux_le_lem_1579 ν c) s1 aux_sym_7098 (aux_sym_3873 ν.tr e (l aux_sym_5117)).2 m s2 aux_sym_2616 aux_sym_2634 (by field_simp)

theorem aux_mem_lem_1904 (hV : V ∈ aux_decl_481 W f) (hp : p ∈ aux_sym_2937 W.toSubring) : aevalAeval f z p ∈ V.V :=
  aux_lem_2089 ν.tr hV (aux_le_lem_657 c.mem (aux_mem_lem_1421 hp))

theorem aux_eq_lem_11317 (hV : V ∈ aux_decl_481 W f) {δ} (D : aux_sym_1806 d x V δ) (hp : p ∈ aux_sym_2937 W.toSubring) :
    δ (V.aux_sym_27 (aevalAeval f z p)) = V.aux_sym_27 (aevalAeval f z (aux_decl_278 p)) * δ (V.aux_sym_27 f) +
      V.aux_sym_27 (aevalAeval f z (derivative p)) * δ (V.aux_sym_27 z) := by
  obtain ⟨f1, f2⟩ := D.2 f hV.1
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := D.2 z (aux_lem_2089 ν.tr hV c.mem)
  have m1 := aux_mem_lem_1904 ν c hV (aux_mem_lem_143 hp)
  have aux_sym_1112 := aux_mem_lem_1904 ν c hV (aux_mem_lem_2603 hp)
  rw [← (D.2 _ (aux_mem_lem_1904 ν c hV hp)).2, ← f2, ← aux_sym_619, ← V.aux_sym_6601 m1 f1, ← V.aux_sym_6601 aux_sym_1112 aux_sym_7014,
    ← V.aux_sym_3771 (mul_mem m1 f1) (mul_mem aux_sym_1112 aux_sym_7014), aux_decl_49, add_div, mul_div_assoc, mul_div_assoc]

theorem aux_eq_zero_lem_477 (hV : V ∈ aux_decl_481 W f) {δ} (D : aux_sym_1806 d x V δ) : V.aux_sym_27 (aevalAeval f z (aux_decl_278 G)) * δ (V.aux_sym_27 f) +
    V.aux_sym_27 (aevalAeval f z (derivative G)) * δ (V.aux_sym_27 z) = 0 := by
  rw [← aux_eq_lem_11317 ν c hV D c.eqn.mem, aux_sym_196 c.eqn, V.aux_sym_2057, map_zero]

variable (f z b) in
omit c ν in
def aux_sym_2167 (p : K[X][Y]) : ResidueField W := b.2.ev (b.1.aux_sym_27 (aevalAeval f z p))

theorem aux_iff_lem_717 (hp : p ∈ aux_sym_2937 W.toSubring) : aux_sym_2167 f z b p = 0 ↔ b.ring.valuation (aevalAeval f z p) < 1 := by
  rw [aux_sym_2167, b.2.aux_iff_lem_914 (aux_le_lem_10284 ν.tr c.aux_sym_53 (aux_le_lem_657 c.mem (aux_mem_lem_1421 hp))), aux_iff_lem_666, and_iff_right (aux_mem_lem_1904 ν c c.on hp)]

theorem aux_lem_9306 (hp : p ∈ aux_sym_2937 W.toSubring) : aux_sym_2167 f z b p ≠ 0 ↔ b.ring.valuation (aevalAeval f z p) = 1 := by
  rw [Ne, aux_iff_lem_717 ν c hp, not_lt, (aux_le_lem_1579 ν c _ (aux_mem_lem_1421 hp)).ge_iff_eq]

theorem AuxNs336 (hd : d ≠ 0) (hb : b'.1 ∈ aux_decl_481 W f) (e : b.aux_decl_367 f = b'.aux_decl_367 f)
    (o : b'.2.aux_sym_61 (b'.1.aux_sym_27 (f - algebraMap K L a)) = 1) : ∃ σ, (b'.2.aux_sym_61 (b'.1.aux_sym_27 z) = 1 ↔ σ ≠ 0) ∧
    aux_sym_2167 f z b (aux_decl_278 G) + aux_sym_2167 f z b (derivative G) * σ = 0 ∧ (aux_sym_2167 f z b (derivative G) = 0 →
      aux_sym_2167 f z b (aux_decl_278 (aux_decl_278 G)) + aux_sym_2167 f z b (aux_decl_278 (derivative G)) * σ +
        σ * (aux_sym_2167 f z b (aux_decl_278 (derivative G)) + aux_sym_2167 f z b (derivative (derivative G)) * σ) = 0 ∧
      (aux_sym_2167 f z b (aux_decl_278 (derivative G)) + aux_sym_2167 f z b (derivative (derivative G)) * σ ≠ 0 →
        b'.2.aux_sym_61 (b'.1.aux_sym_27 (aevalAeval f z (derivative G))) = 1)) := by
  obtain ⟨δ, d1, D⟩ := eq_of_derivation_lem_187 hd hb
  have r := aux_mem_lem_1986 ν.tr (aux_lem_11360 b) (aux_lem_11360 b') e c.aux_sym_53
  have u : b'.2.1 (δ b'.2.u) = 1 := by
    rw [← (ne_zero_of_derivation_lem_38 D.1 _ o).2, alg_hom_eq_lem_328 hb.1, map_sub, d1]; simp
  have le {y} (hy : b'.2.1 y ≤ 1) : b'.2.1 (δ y) ≤ 1 := (aux_sym_10098 δ _ hy).trans u.le
  have one {y} (hy : b'.2.1 y < 1) : b'.2.aux_sym_61 y = 1 ↔ b'.2.ev (δ y) ≠ 0 := by
    rw [aux_lem_603 D.1 _ hy, u, Ne, b'.2.aux_iff_lem_914 (le hy.le), not_lt, (le hy.le).ge_iff_eq]
  have reg {p} (hp : p ∈ aux_sym_2937 W.toSubring) := aux_le_lem_10284 ν.tr r (aux_le_lem_657 c.mem (aux_mem_lem_1421 hp))
  have h_step_7448 {p} (hp : p ∈ aux_sym_2937 W.toSubring) : b'.2.ev (b'.1.aux_sym_27 (aevalAeval f z p)) = aux_sym_2167 f z b p :=
    (aux_lem_12325 ν.tr c.aux_sym_53 e (c.mem_of_poly_lem_24 ν.tr hp)).symm
  have aux_sym_7014 := le (aux_le_lem_10284 ν.tr r c.mem)
  have mul {x y} (hx : b'.2.1 x ≤ 1) (hy : b'.2.1 y ≤ 1) : b'.2.1 (x * y) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hx hy
  have ch {p} (hp : p ∈ aux_sym_2937 W.toSubring) : b'.2.ev (δ (b'.1.aux_sym_27 (aevalAeval f z p))) =
      aux_sym_2167 f z b (aux_decl_278 p) + aux_sym_2167 f z b (derivative p) * b'.2.ev (δ (b'.1.aux_sym_27 z)) := by
    rw [aux_eq_lem_11317 ν c hb D hp, d1, mul_one, b'.2.aux_sym_3258 (reg (aux_mem_lem_143 hp)) (mul (reg (aux_mem_lem_2603 hp)) aux_sym_7014),
      b'.2.aux_sym_3137 (reg (aux_mem_lem_2603 hp)) aux_sym_7014, h_step_7448 (aux_mem_lem_143 hp), h_step_7448 (aux_mem_lem_2603 hp)]
  have e0 : b'.2.ev 0 = 0 := b'.2.aux_sym_4299 (by simp)
  have aux_sym_3776 := aux_mem_lem_143 c.eqn.mem
  have aux_sym_2423 := aux_mem_lem_2603 c.eqn.mem
  refine ⟨b'.2.ev (δ (b'.1.aux_sym_27 z)), one (aux_iff_lem_666.1 (aux_lt_lem_761 ν.tr (aux_lem_11360 b) (aux_lem_11360 b') e
    (aux_le_lem_583 ν.tr (aux_lem_11360 b) c.aux_sym_53 c.mem) c.aux_lt_lem_628)).2, ?_, fun aux_sym_3129 => ⟨?_, fun n => ?_⟩⟩
  · rw [← ch c.eqn.mem, aux_sym_196 c.eqn, b'.1.aux_sym_2057, map_zero, e0]
  · have := congrArg (fun y => b'.2.ev (δ y)) (aux_eq_zero_lem_477 ν c hb D)
    simp only [d1, mul_one, map_add, δ.leibniz, smul_eq_mul, map_zero, e0] at this
    rwa [b'.2.aux_sym_3258 (le (reg aux_sym_3776)) (b'.2.1.map_add_le (mul (reg aux_sym_2423) (le aux_sym_7014)) (mul aux_sym_7014 (le (reg aux_sym_2423)))),
      b'.2.aux_sym_3258 (mul (reg aux_sym_2423) (le aux_sym_7014)) (mul aux_sym_7014 (le (reg aux_sym_2423))), b'.2.aux_sym_3137 (reg aux_sym_2423) (le aux_sym_7014),
      b'.2.aux_sym_3137 aux_sym_7014 (le (reg aux_sym_2423)), h_step_7448 aux_sym_2423, aux_sym_3129, zero_mul, zero_add, ch aux_sym_3776, ch aux_sym_2423, aux_eq_lem_15934] at this
  · rwa [one ((b'.2.aux_iff_lem_914 (reg aux_sym_2423)).1 ((h_step_7448 aux_sym_2423).trans aux_sym_3129)), ch aux_sym_2423]

theorem eq_of_alg_hom_lem_260 (hd : d ≠ 0) (n : b ∉ ν.N) (o : b.2.aux_sym_61 (b.1.aux_sym_27 (f - algebraMap K L a)) = 1) :
    b.ring.valuation (aevalAeval f z (derivative G)) = 1 := by
  obtain ⟨σ, -, k, -⟩ := AuxNs336 ν c hd c.on rfl o
  exact (aux_lem_9306 ν c (aux_mem_lem_2603 c.eqn.mem)).1 fun e => (aux_lem_9306 ν c (aux_mem_lem_143 c.eqn.mem)).2 (aux_eq_lem_3398 ν c n) (by
    simpa [e] using k)

theorem ne_zero_of_alg_hom_lem_20 (o : b.2.aux_sym_61 (b.1.aux_sym_27 (f - algebraMap K L a)) = 1) (aux_sym_3129 : aux_sym_2167 f z b (derivative G) = 0) :
    aux_sym_2167 f z b (derivative (derivative G)) ≠ 0 := by
  have m := sub_mem c.mem (one_mem _)
  obtain ⟨u, hu, μ, hμ, r, hr, e⟩ := aux_sym_3186 ν a (mul_mem (mul_mem m c.mem) c.mem) fun b' aux_sym_5336 aux_sym_5555 => by
    have k := aux_mem_lem_1699 aux_sym_5555
    have aux_sym_7014 := aux_le_lem_10284 ν.tr k c.mem
    have aux_sym_619 := aux_le_lem_10284 ν.tr k m
    rw [b'.1.aux_sym_6601 (aux_lem_2089 ν.tr aux_sym_5336 (mul_mem m c.mem)) (aux_lem_2089 ν.tr aux_sym_5336 c.mem),
      b'.1.aux_sym_6601 (aux_lem_2089 ν.tr aux_sym_5336 m) (aux_lem_2089 ν.tr aux_sym_5336 c.mem), map_mul, map_mul]
    by_cases i : b.aux_decl_367 f = b'.aux_decl_367 f
    · rcases eq_or_ne b' b with rfl | ne
      · rw [(exp_ne_zero_lem_3 o).2.1, ← (exp_ne_zero_lem_3 c.one).2.1]
        exact mul_lt_of_lt_one_left (by simpa [zero_lt_iff] using (exp_ne_zero_lem_3 c.one).1)
          ((mul_le_of_le_one_left' aux_sym_619).trans_lt (exp_ne_zero_lem_3 c.one).2.2)
      · exact (mul_le_of_le_one_left' (mul_le_one' aux_sym_619 aux_sym_7014)).trans_lt (c.two b' aux_sym_5336 ne i).1
    · rw [c.unit' aux_sym_5336 aux_sym_5555 i, mul_one, mul_one, b'.1.aux_eq_lem_5028 (aux_lem_2089 ν.tr aux_sym_5336 c.mem) (one_mem _), b'.1.aux_lem_22769]
      exact c.unit b' aux_sym_5336 aux_sym_5555 i
  have two : b.ring.valuation 2 = 1 := aux_iff_lem_254.2 ⟨ofNat_mem _ 2, by
    rw [← one_add_one_eq_two, b.1.aux_sym_3771 (one_mem _) (one_mem _), b.1.aux_lem_22769, one_add_one_eq_two,
      ← map_ofNat (algebraMap (ResidueField W) _)]
    exact b.2.2.2 _ two_ne_zero⟩
  refine (aux_lem_9306 ν c (aux_mem_lem_2603 (aux_mem_lem_2603 c.eqn.mem))).2 (eq_of_alg_hom_lem_165 c.eqn _ (aux_le_lem_1579 ν c) (c.denom _ m) (c.denom _ hu)
    (c.denom _ hr) a.2 μ.2 ?_ c.lt c.aux_lt_lem_628 ((alg_hom_lem_212 (aux_lem_11360 b)).2 hμ) (by linear_combination aevalAeval f z h * e)
    ((aux_iff_lem_717 ν c (aux_mem_lem_2603 c.eqn.mem)).1 aux_sym_3129))
  rw [map_mul, map_mul, two, c.hunit, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ c.aux_lt_lem_628, mul_one, mul_one]

theorem aux_sym_118 (hd : d ≠ 0) (n : b ∈ ν.N) : b.ring.valuation (aevalAeval f z (aux_sym_5764 G)) = 1 ∧ ∀ b' : AuxNs364 L W,
    b'.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = b'.aux_decl_367 f → b'.2.aux_sym_61 (b'.1.aux_sym_27 (aevalAeval f z (derivative G))) = 1 ∧
      b'.2.aux_sym_61 (b'.1.aux_sym_27 (f - algebraMap K L a)) = 1 ∧ b' ∈ ν.N := by
  obtain ⟨b₂, n₂, ne, e⟩ := ν.pair b n
  obtain ⟨l, o₂, o⟩ := c.two b₂ (ν.on _ n₂) ne e.symm
  obtain ⟨σ, s0, s1, s2⟩ := AuxNs336 ν c hd c.on rfl o
  obtain ⟨τ, t0, t1, t2⟩ := AuxNs336 ν c hd (ν.on _ n₂) e.symm o₂
  replace s0 := s0.1 c.one
  obtain rfl : τ = 0 := by_contra fun i => l.ne ((exp_ne_zero_lem_3 (t0.2 i)).2.1.trans (exp_ne_zero_lem_3 o₂).2.1.symm)
  have aux_sym_3129 : aux_sym_2167 f z b (derivative G) = 0 := mul_right_cancel₀ s0 (by linear_combination s1 - t1)
  obtain ⟨s2, aux_sym_7098⟩ := s2 aux_sym_3129
  obtain ⟨t2, aux_sym_9222⟩ := t2 aux_sym_3129
  have aux_sym_6666 := ne_zero_of_alg_hom_lem_20 ν c o aux_sym_3129
  have aux_sym_4166 : aux_sym_2167 f z b (aux_decl_278 (aux_decl_278 G)) = 0 := by simpa using t2
  have k : aux_sym_2167 f z b (aux_decl_278 (derivative G)) + aux_sym_2167 f z b (derivative (derivative G)) * σ = -aux_sym_2167 f z b (aux_decl_278 (derivative G)) :=
    mul_right_cancel₀ s0 (by linear_combination s2 - aux_sym_4166)
  have aux_sym_797 : aux_sym_2167 f z b (aux_decl_278 (derivative G)) ≠ 0 := fun i => mul_ne_zero aux_sym_6666 s0 (by simpa [i] using k)
  refine ⟨?_, fun b' h1 h2 => ?_⟩
  · have u := (aux_lem_9306 ν c (aux_mem_lem_143 (aux_mem_lem_2603 c.eqn.mem))).1 aux_sym_797
    have := small _ (aux_le_lem_1579 ν c) ((aux_iff_lem_717 ν c (aux_mem_lem_143 (aux_mem_lem_143 c.eqn.mem))).1 aux_sym_4166) (aux_mem_lem_2603 (aux_mem_lem_2603 c.eqn.mem))
    rw [aux_sym_5764, map_sub, map_mul, map_pow, Valuation.map_sub_eq_of_lt_right _ (by rwa [map_pow, u, one_pow]), map_pow, u,
      one_pow]
  · rcases (aux_sym_1077 ν c.on (ν.on _ n₂) e.symm ne.symm).2 b' h1 h2 with rfl | rfl
    · exact ⟨aux_sym_7098 (k ▸ neg_ne_zero.2 aux_sym_797), o, n⟩
    · exact ⟨aux_sym_9222 (by simpa using aux_sym_797), o₂, n₂⟩

end aux_sym_5167.AuxNs99.AuxNs1199
