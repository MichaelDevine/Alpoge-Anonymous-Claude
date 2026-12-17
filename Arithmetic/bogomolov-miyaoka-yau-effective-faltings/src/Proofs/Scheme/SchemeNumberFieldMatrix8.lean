import Proofs.Matrix.MatrixSubmoduleSubgroup4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero4
import Proofs.Scheme.SchemeNumberFieldMvpoly7
import Proofs.NumberField.NumberFieldMatrixDetNeZero4

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs5210
namespace AuxNs4304.aux_sym_280

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : aux_sym_280 g k C Γ)

private theorem aux_sym_2660 {F : auxDef_5114 (Fin g) → ℂ} (h : X.AuxNs431 F) :
    AuxNs3529 X.Ω (X.map.comp (auxDef_108 g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, aux_sym_5201⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, complex_eq_lem_749, complex_eq_lem_556,
      smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (aux_sym_5201 _ hl) (16 • a), aux_decl_655, aux_decl_655, smul_add,
    aux_eq_lem_15744, aux_eq_lem_9137]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure AuxNs3158 (Y : AuxNs3983 g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (aux_sym_10426 a) = 0
  fld_2272 : ∀ σ (a a' : auxDef_12653 (Fin g)), Y.action σ a = a' ↔
    X.action σ (X.map (aux_sym_10426 a)) = X.map (aux_sym_10426 a')

theorem aux_eq_lem_14071 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, aux_sym_10426 a = x :=
  aux_eq_lem_4794 n₀ (aux_iff_lem_1042.2 (X.integral _ h))

theorem aux_exists_lem_209 : ∃ Y, X.AuxNs3158 Y := by
  let π := X.map.comp (auxDef_108 g)
  have up (l) (hl : l ∈ auxDef_6338 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := aux_iff_lem_353.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) :
    ∃ n : ℕ, n ≠ 0 ∧ X.map (n • aux_sym_10426 a) = 0 ∧ X.map (n • aux_sym_10426 b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := aux_ne_zero_lem_182 a
    obtain ⟨n, n₀, hn⟩ := aux_ne_zero_lem_182 b
    have e {c} {m : ℕ} (h : m • c ∈ auxDef_6338 (Fin g)) :
      X.map ((k * m) • aux_sym_10426 c) = 0 := by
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
  obtain ⟨Φ, hΦ⟩ :=
    AuxNs4048.aux_eq_lem_9824 ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action)
    (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : auxDef_12653 (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have aux_sym_8187 {σ n a a'} (h : AuxNs3684 (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • aux_sym_10426 a)) = X.map ((n : ℝ)⁻¹ • aux_sym_10426 a') := by
    simpa [π, auxDef_108, aux_eq_lem_10400] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.aux_sym_5808, X.ne_zero, fun a h =>
    aux_iff_lem_353.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := aux_sym_8187 h
    replace h' := aux_sym_8187 h'
    rw [← aux_eq_lem_1453 n₀ (aux_sym_10426 a), ← mul_smul] at ha
    rw [← aux_eq_lem_1453 n₀ (aux_sym_10426 b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← aux_eq_lem_5770,
      ← aux_eq_lem_5770, ← aux_eq_lem_1453 n₀ (aux_sym_10426 a),
      ← aux_eq_lem_1453 n₀ (aux_sym_10426 b), ← aux_eq_lem_1453 n₀ (aux_sym_10426 a'),
        ← aux_eq_lem_1453 n₀ (aux_sym_10426 b')]
    generalize (_ : ℝ) • aux_sym_10426 a = x, (_ : ℝ) • aux_sym_10426 b = y,
      (_ : ℝ) • aux_sym_10426 a' = x', (_ : ℝ) • aux_sym_10426 b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) :
      X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := aux_sym_280.aux_eq_lem_15245 (show X.map (U x - x') = 0 by
      rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((aux_iff_lem_1313 (hU y hb).1 _).2 hb)
    obtain ⟨v, aux_sym_6589⟩ := aux_sym_280.aux_eq_lem_15245 ((aux_iff_lem_1313 h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, aux_eq_lem_10640] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, aux_eq_lem_11614, aux_eq_lem_15744,
      aux_eq_lem_9137] at e hu aux_sym_6589 ⊢
    refine ((congrArg (fun t => σ.1 (complexExpDef_7 t)) (by
      push_cast; ring)).trans e).trans (eq_of_complex_lem_233 (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu,
      ← aux_sym_6589]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.aux_exists_lem_503 σ 0
    refine ⟨16, by
      norm_num, _, fun z => ?_, _, X.aux_sym_2660 (aux_lem_14317 0), X.aux_sym_2660 hF, fun a =>
        ?_⟩
    · obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (X.aux_sym_5808.aux_ne_zero_lem_59 (m := 2) (by decide) (by decide) 0)
      have e : auxDef_9866 (0 : auxDef_246 (Fin g) (16 * k)) = 0 := by
        ext <;> simp [auxDef_9866]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • auxDef_9866 b)
      rw [aux_eq_lem_1453 (by norm_num), aux_decl_183, e, ite_eq_left (show AuxNs1177 _ _ from fun l _ =>
        ⟨0, by
        simp [auxDef_850]⟩),
        eq_of_complex_lem_1005] at this
      exact hb (by simp [auxDef_6720, aux_decl_655, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, aux_eq_lem_1453 N₀] using c N _ _ N₀ (by
      rwa [sq, mul_smul, aux_eq_lem_1453 N₀]) (aux_sym_8187 h)

noncomputable def aux_sym_226 {t : ℕ} (t₀ : t ≠ 0) : aux_sym_280 g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  aux_sym_5808 := X.aux_sym_5808
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (aux_eq_lem_1453 t₀ a)⟩
  integral a h :=
    X.integral a (by
      rw [← aux_eq_lem_1453 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (aux_eq_lem_1453 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← aux_eq_lem_1453 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U =>
      Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)),
        (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : AuxNs3983 g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.AuxNs3158 Y)
include h

theorem AuxNs3158.iff_of_complex_lem_45 {F : auxDef_5114 (Fin g) → ℂ} :
    AuxNs3529 Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.aux_sym_226 t₀).AuxNs431 F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : aux_decl_655 ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      aux_decl_655 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [aux_decl_655, aux_decl_655, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      aux_eq_lem_8181, aux_eq_lem_14144]
    congr 2
    push_cast
    ring
  rw [AuxNs3529, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using aux_lem_1884 (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (aux_eq_lem_1453 t₀ _))).trans ((h.mem_iff l).1 hl)))
        _)⟩
  · have := aux_lem_1884 k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a =>
      congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.aux_eq_lem_14071 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : aux_sym_10426 b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← aux_eq_lem_1453 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem AuxNs3158.aux_sym_2293 {ι : Type} {ψ : ι → auxDef_5114 (Fin g) → ℂ}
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
    have value {a : auxDef_5114 (Fin g)} {x} (hx : aux_sym_10426 x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = aux_sym_10426 (n • x) := by
      rw [aux_eq_lem_14763, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, aux_eq_lem_14763, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : AuxNs3684 (Y.action σ) n (n • x) (n • x') := by
      rw [AuxNs3684, smul_comm, smul_comm _ n, aux_eq_lem_4417 n₀, aux_eq_lem_4417 n₀, h.fld_2272, hx,
        hx']
      exact e
    obtain ⟨y, hy⟩ := Y.aux_lem_10226 σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.aux_lem_190 (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.aux_eq_lem_5783 hl (move.aux_mem_lem_30 n₀ mem)
    beta_reduce
    rw [value hx, value hx', AuxNs3983.aux_eq_lem_2603 (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (aux_sym_10426 (n • x')), aux_decl_655, aux_eq_lem_8864,
        aux_eq_lem_6804, aux_eq_lem_9292, ← aux_eq_lem_7463, hz,
      eq_of_complex_lem_233 (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), aux_eq_lem_15405, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (aux_sym_2770 _ ((h.iff_of_complex_lem_45 t₀).2 (aux_lem_14317 b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.aux_sym_226 t₀).aux_decl_183 b) ▸ this

end AuxNs4304.aux_sym_280

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open CategoryTheory AlgebraicGeometry Matrix

variable {K : intermediateFieldDef_13} [NumberField K] {A : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g k : ℕ}
    {ι : Type} {F : AuxNs4899 A e g}
  {X : aux_sym_280 g k (AuxNs3789 A (e.comp (algebraMap K aux_sym_7787))) (ringHomSubgroupDef (e '' K))}

theorem AuxNs4899.AuxNs151.aux_eq_lem_14683 (cover : F.AuxNs151 X) {σ : ringHomSubgroupDef (e '' K)}
    {s : auxDef_1946 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : algHomDef_172 A, n • P = 0 →
      s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, AuxNs3789.ringHomDef_94 A e rfl P = y :=
    eq_of_ring_hom_alg_hom_lem_34 (A := AuxNs4048.auxDef_3296 A)
      (aux_lem_12413 aux_lem_20477) rfl n₀ hy
  refine AuxNs3789.ext ?_
  conv_rhs => rw [← h P (injective_of_ring_hom_lem_10 (AuxNs4048.auxDef_3296 A) e rfl
    ((map_nsmul (AuxNs3789.ringHomDef_94 A e rfl) n P).trans
      (hy.trans (map_zero (AuxNs3789.ringHomDef_94 A e rfl)).symm)))]
  rw [cover.2]
  change schemeRingHomDef_6 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_6 e ≫ P.schemeRingHomDef = schemeRingHomDef_6 e ≫ schemeRingHomDef_6
    (s.1 : aux_sym_7787 →+* aux_sym_7787) ≫ P.schemeRingHomDef
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (schemeRingHomDef_6 · ≫ P.schemeRingHomDef) (RingHom.ext hs)

theorem AuxNs4899.AuxNs151.alg_hom_exists_of_complex_lem [Fintype ι] (cover : F.AuxNs151 X) {ψ : ι →
    auxDef_5114 (Fin g) → ℂ}
    (s : X.AuxNs3886 ψ) :
      ∃ (B : SchemeStruct7 K) (c : AuxNs6103 B.X ι) (u : auxDef_5114 (Fin g) →+ AuxNs3789 B
      (e.comp (algebraMap K aux_sym_7787))),
      AuxNs6453 A B ∧ Function.Surjective u ∧ ∀ a,
        c.AuxNs2941 (u a).schemeRingHomDef (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.aux_exists_lem_33
  have aux_sym_4310 (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ :=
      mem_of_ring_hom_subfield_lem 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.aux_sym_2455
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).aux_sym_3559 n₀ (fun y =>
        cover.aux_eq_lem_14683 (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) aux_sym_4310
  obtain ⟨B, c, u, hu⟩ := tor.alg_hom_exists_of_complex_lem K fun σ hσ =>
    h.aux_exists_lem_590 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : auxDef_10826 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_complex_eq_lem_4 tor).trans (by simp)
  obtain ⟨F'⟩ := ((aux_lem_23764 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.complex_eq_of_alg_hom_lem_2 tor (w := F'.exp) ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (matrixComplexDef_131 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom,
      aux_lem_28313.aux_lem_19266 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_17 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.complex_iff_lem_42 (g := γ) hσ (hQ'.trans ha') _).2 (h.aux_sym_114 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (AuxNs3789.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change schemeRingHomDef_6 (σ : ℂ →+* ℂ) ≫ schemeRingHomDef_6 e ≫ Q.schemeRingHomDef = schemeRingHomDef_6 e ≫ schemeRingHomDef_6
      (γ.1 : aux_sym_7787 →+* aux_sym_7787) ≫ Q.schemeRingHomDef
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (schemeRingHomDef_6 · ≫ Q.schemeRingHomDef) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).iff_of_scheme_lem_14.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem aux_lem_20356 : numberFieldSubmoduleRingHomDef := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := exists_of_number_field_ring_hom_lem A e
  obtain ⟨Y, law⟩ := X.aux_exists_lem_209
  have fix {σ : ringHomSubgroupDef (e '' K)} {s : auxDef_1946 K} (hs : ∀ z,
    σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : algHomDef_172 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) :
        Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.fld_2272 σ a a).2 (cover.aux_eq_lem_14683 hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_14763, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ =>
    (finset_eq_lem_53 (aux_lem_23560 aux_lem_20477
      (AuxNs4048.auxDef_3296 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := eq_of_ring_hom_complex_lem_22 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : auxDef_1946 K :=
      ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow
        (Int.natCast_dvd_natCast.1
        ((AuxNs6421.aux_iff_lem_1166 ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form aux_sym_2770 fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, aux_sym_1139, co⟩ :=
    AuxNs4899.AuxNs151.alg_hom_exists_of_complex_lem (F := F) (X := X.aux_sym_226 t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [complex_eq_lem_556, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.aux_sym_2293 t₀ form aux_sym_2770 fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, aux_sym_1139.comp fun a => ⟨_, aux_eq_lem_1453 t₀ a⟩,
    fun a => ?_⟩
  change c.AuxNs2941 (u (t • a)).schemeRingHomDef _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), aux_eq_lem_1453 s₀] using co (t • a)

end AuxNs4304

end
