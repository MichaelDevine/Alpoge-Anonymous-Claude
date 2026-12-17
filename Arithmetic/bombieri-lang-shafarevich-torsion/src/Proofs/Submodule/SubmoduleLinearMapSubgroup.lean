import Proofs.Matrix.MatrixSubmoduleSubgroup3
import Proofs.LinearMap.LinearMapSubgroupComplexEq
import Proofs.General.AuxModule9

namespace AuxNs4304.aux_sym_280

open AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_2950.T

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : aux_sym_280 g k C Γ)

private theorem aux_sym_2660 {F : V (Fin g) → ℂ} (h : X.AuxNs431 F) :
    AuxNs3529 X.Ω (X.map.comp (auxDef_8694 g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, aux_sym_5201⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, complex_eq_lem_32, complex_eq_lem_304, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (aux_sym_5201 _ hl) (16 • a), aux_sym_79, aux_sym_79, smul_add, aux_eq_lem_2505, aux_eq_lem_1436]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure AuxNs3158 (Y : AuxNs3983 g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (aux_sym_152 a) = 0
  fld_2272 : ∀ σ (a a' : aux_sym_9092 (Fin g)), Y.action σ a = a' ↔ X.action σ (X.map (aux_sym_152 a)) = X.map (aux_sym_152 a')

theorem aux_eq_lem_14071 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, aux_sym_152 a = x :=
  aux_eq_lem_1763 n₀ (aux_iff_lem_303.2 (X.integral _ h))

theorem aux_exists_lem_209 : ∃ Y, X.AuxNs3158 Y := by
  let π := X.map.comp (auxDef_8694 g)
  have up (l) (hl : l ∈ AuxStruct291 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := AuxNs4764.aux_iff_lem_1106.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) : ∃ n : ℕ, n ≠ 0 ∧ X.map (n • aux_sym_152 a) = 0 ∧ X.map (n • aux_sym_152 b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨n, n₀, hn⟩ := AuxNs4764.aux_lem_29426 b
    have e {c} {m : ℕ} (h : m • c ∈ AuxStruct291 (Fin g)) : X.map ((k * m) • aux_sym_152 c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], aux_eq_zero_lem_683 (e hm) (dvd_mul_right _ _),
      aux_eq_zero_lem_683 (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.aux_eq_lem_14071 n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ := aux_sym_4240.aux_sym_7528.aux_eq_lem_8208 ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action) (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : aux_sym_9092 (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have aux_sym_8187 {σ n a a'} (h : AuxNs3684 (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • aux_sym_152 a)) = X.map ((n : ℝ)⁻¹ • aux_sym_152 a') := by
    simpa [π, auxDef_8694, aux_eq_lem_10400] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.aux_sym_5808, X.ne_zero, fun a h => AuxNs4764.aux_iff_lem_1106.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := aux_sym_8187 h
    replace h' := aux_sym_8187 h'
    rw [← aux_eq_lem_1453 n₀ (aux_sym_152 a), ← mul_smul] at ha
    rw [← aux_eq_lem_1453 n₀ (aux_sym_152 b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← aux_eq_lem_2617, ← aux_eq_lem_2617, ← aux_eq_lem_1453 n₀ (aux_sym_152 a),
      ← aux_eq_lem_1453 n₀ (aux_sym_152 b), ← aux_eq_lem_1453 n₀ (aux_sym_152 a'), ← aux_eq_lem_1453 n₀ (aux_sym_152 b')]
    generalize (_ : ℝ) • aux_sym_152 a = x, (_ : ℝ) • aux_sym_152 b = y, (_ : ℝ) • aux_sym_152 a' = x', (_ : ℝ) • aux_sym_152 b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) : X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := aux_eq_lem_3360 (show X.map (U x - x') = 0 by rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((aux_iff_lem_1313 (hU y hb).1 _).2 hb)
    obtain ⟨v, aux_sym_6589⟩ := aux_eq_lem_3360 ((aux_iff_lem_1313 h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, aux_sym_6445.aux_eq_lem_12285] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, aux_sym_6445.aux_eq_lem_11325, aux_eq_lem_2505, aux_eq_lem_1436] at e hu aux_sym_6589 ⊢
    refine ((congrArg (fun t => σ.1 (ex t)) (by push_cast; ring)).trans e).trans (aux_sym_6445.eq_of_complex_lem_13 (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu, ← aux_sym_6589]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.aux_exists_lem_503 σ 0
    refine ⟨16, by norm_num, _, fun z => ?_, _, X.aux_sym_2660 (aux_lem_14317 0), X.aux_sym_2660 hF, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 (X.aux_sym_5808.aux_ne_zero_lem_1108 (m := 2) (by decide) (by decide) 0)
      have e : aux_sym_283 (0 : aux_sym_6119 (Fin g) (16 * k)) = 0 := by ext <;> simp [aux_sym_283]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • aux_sym_283 b)
      rw [aux_eq_lem_1453 (by norm_num), aux_decl_183, e, if_pos (show AuxNs1177 _ _ from fun l _ => ⟨0, by simp [sym]⟩),
        aux_sym_6445.aux_eq_lem_9178] at this
      exact hb (by simp [AuxNs2092.K.aux_sym_317, aux_sym_79, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, aux_eq_lem_1453 N₀] using c N _ _ N₀ (by rwa [sq, mul_smul, aux_eq_lem_1453 N₀]) (aux_sym_8187 h)

noncomputable def aux_sym_226 {t : ℕ} (t₀ : t ≠ 0) : aux_sym_280 g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  aux_sym_5808 := X.aux_sym_5808
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (aux_eq_lem_1453 t₀ a)⟩
  integral a h := X.integral a (by rw [← aux_eq_lem_1453 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (aux_eq_lem_1453 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← aux_eq_lem_1453 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U => Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)), (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : AuxNs3983 g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.AuxNs3158 Y)
include h

theorem AuxNs3158.iff_of_complex_lem_45 {F : V (Fin g) → ℂ} : AuxNs3529 Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.aux_sym_226 t₀).AuxNs431 F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : aux_sym_79 ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      aux_sym_79 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [aux_sym_79, aux_sym_79, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227]
    congr 2
    push_cast
    ring
  rw [AuxNs3529, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using aux_lem_1884 (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (aux_eq_lem_1453 t₀ _))).trans ((h.mem_iff l).1 hl))) _)⟩
  · have := aux_lem_1884 k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a => congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.aux_eq_lem_14071 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : aux_sym_152 b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← aux_eq_lem_1453 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem AuxNs3158.aux_sym_2293 {ι : Type} {ψ : ι → V (Fin g) → ℂ}
    (form : ∀ i, AuxNs3529 Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (aux_sym_2770 : ∀ F, AuxNs3529 Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, AuxNs2310 σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.aux_sym_226 t₀).AuxNs3886 fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.iff_of_complex_lem_45 t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (aux_iff_lem_1313 e _).2 ha
    obtain ⟨x, hx⟩ := X.aux_eq_lem_14071 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.aux_eq_lem_14071 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : V (Fin g)} {x} (hx : aux_sym_152 x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = aux_sym_152 (n • x) := by
      rw [aux_eq_lem_14763, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, aux_eq_lem_14763, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : AuxNs3684 (Y.action σ) n (n • x) (n • x') := by
      rw [AuxNs3684, smul_comm, smul_comm _ n, aux_eq_lem_4417 n₀, aux_eq_lem_4417 n₀, h.fld_2272, hx, hx']
      exact e
    obtain ⟨y, hy⟩ := Y.aux_lem_10226 σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.aux_lem_190 (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.aux_eq_lem_5783 hl (move.aux_mem_lem_30 n₀ mem)
    beta_reduce
    rw [value hx, value hx', AuxNs3983.aux_eq_lem_2603 (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (aux_sym_152 (n • x')), aux_sym_79, aux_eq_lem_8864, aux_sym_6777, aux_eq_lem_9292, ← aux_eq_lem_7463, hz,
      aux_sym_6445.eq_of_complex_lem_13 (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), aux_sym_6445.aux_eq_lem_5043, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (aux_sym_2770 _ ((h.iff_of_complex_lem_45 t₀).2 (aux_lem_14317 b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.aux_sym_226 t₀).aux_decl_183 b) ▸ this

end AuxNs4304.aux_sym_280
