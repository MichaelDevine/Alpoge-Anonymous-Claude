import Proofs.Matrix.MatrixDetIdeal3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L M N d : ℕ} {r : aux_sym_7723 e.toLoc} {𝔞 : aux_sym_7833 r N}
  {P P' Q Q' Q₁ Q₂ : aux_sym_3628 e} {γ : aux_sym_5527 D.n}
variable (𝔞) in
structure aux_sym_6687 (i : aux_sym_4890 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) : Prop where
  hi : (r.A d).subtype.comp i = r.ι
  pd : aux_sym_6279 p I π
  ex : ∃ t ev, r.aux_sym_9184 d t ev
  sep : ∀ y : r.A d, (∀ t ev, r.aux_sym_9184 d t ev → ev y = 0) → y = 0
  ev : ∀ t ev, r.aux_sym_9184 d t ev → ev π ∈ maximalIdeal _ ∧ ev.comp (i.comp C) = e.ι ∧ AuxNs462 (maximalIdeal _) (e.ι.comp constantCoeff) (ev.comp i)
  aux_sym_8492 : ∀ L : ℕ, L.Coprime p → ∀ a ∈ e.𝒜 (3 * L), ∀ a' ∈ e.𝒜 (3 * L), ∀ κ f f' k k' G G',
    ringHomDef_179 a a' r N κ f f' (k'⁻¹ * aux_sym_7757 r.φ₁ 𝔞.G 𝔞.Γ N * k) → ringHomDef_135 a r.φ₁ G f k → ringHomDef_135 a' r.φ₁ G' f' k' →
    ∃ x' Y, AuxNs462 (Ideal.span {π}) (i.comp f') x' ∧ idealRingHomDef_20 a' I (i.comp f') x' Y ∧ AuxNs5395 e N a a' κ (r.ι.comp C) (r.ι.comp f)
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * aux_sym_7757 r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map (r.A d).subtype) ∧ ∀ t ev, r.aux_sym_9184 d t ev →
      ∃ α y, AuxNs2322 e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * aux_sym_7757 r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map ev)
variable (e) in
structure AuxNs2994 : Prop extends AuxNs3644 e where
  aux_sym_6886 : aux_decl_714 e
  aux_sym_3553 : auxDef_13529 (rfl : ringHomDef_171 = aux_sym_9184 _) e
  aux_sym_3555 : ∀ r N (𝔞 : aux_sym_7833 (e := e) r N), ∃ d i I π, aux_sym_6687 (d := d) 𝔞 i I π
theorem aux_lem_23139 (k : aux_sym_9184 AuxNs3644) (aux_sym_3553 : ringHomDef_171) (aux_sym_8492 : idealRingHomCoprimeDef_2) (aux_sym_6011 : idealDef_100) (den : auxDef_10915) : aux_sym_9184 fun e => aux_decl_714 e → AuxNs2994 e :=
  (k.aux_decl_400 (aux_sym_9184.aux_decl_400 aux_sym_3553 ((exists_of_prime_lem_13 aux_sym_8492).aux_decl_400 ((aux_sym_7206 aux_sym_6011).aux_decl_400 (aux_sym_7206 (den 0)))))).mono
  fun {_ _ p _} e ⟨κ, u, ⟨_, aux_sym_8492⟩, ⟨_, aux_sym_6011⟩, _, den⟩ aux_sym_6886 => ⟨κ, aux_sym_6886, u, fun r N 𝔞 => by
    obtain ⟨j, pl, -⟩ := den r ⊤ N _ _ _ _ _ _ 𝔞.ok
    obtain ⟨-, mem, -, aux_sym_6011⟩ := aux_sym_6011 r
    obtain ⟨u, π, hu, hπ, pd, ex, sep⟩ := aux_sym_6011 (2 * j) j le_rfl
    have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast aux_decl_168.one_lt)
    refine ⟨2 * j, r.ι.codRestrict _ (mem _), _, π, rfl, pd, ?_, sep, fun t ev ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ => ?_,
      fun L c a ha a' ha' _ f f' k k' _ _ l ⟨_, _, F⟩ ⟨_, _, F'⟩ => aux_sym_8492 r aux_sym_6886 L c a ha a' ha' N _ f f' _ k k' j _ l
        ((κ.aux_sym_1573 κ.pS).ring_hom_lem_5 (κ.aux_sym_4114 r N 𝔞).1).up (by rintro _ (rfl | rfl); exacts [⟨F.1, F.2.1⟩, ⟨F'.1, F'.2.1⟩]) pl le_rfl _ u π rfl hu hπ⟩
    · obtain ⟨t, h⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (2 * j).succ_pos
      have q := congrArg e.v.ν h
      rw [map_pow, e.v.hp.2] at q
      have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) (2 * j).succ_ne_zero).1 (q ▸ p1)
      exact ⟨⟨t, (e.aux_sym_3482 t).2 l.le⟩, ex _ l (q ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos fun z => aux_decl_168.ne_zero
        (Nat.cast_eq_zero.1 (h.symm.trans (by rw [z]; exact zero_pow (2 * j).succ_ne_zero)))) l (Nat.lt_succ_self _))⟩
    have x : ev ⟨r.ι (X 0), mem _ _⟩ = t := (congrArg ev (Subtype.ext r.aux_sym_9569.2.2.symm)).trans (aux_sym_8421 (r.aux_sym_9569.2.2 ▸ mem _ _))
    refine ⟨(aux_sym_4537 _ _).2 ?_, RingHom.ext fun c => aux_sym_9222 c _, fun s => ?_⟩
    · have : π * ⟨r.ι (X 0), mem _ _⟩ ^ j = p := Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hπ, ← r.aux_sym_9569.2.2, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rfl)
      have := congrArg (fun z => e.v.ν (ev z).1) this
      simp only [map_mul, map_pow, x, map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      refine lt_of_mul_lt_mul_right (a := e.v.ν t.1 ^ j) ?_ (pow_nonneg (e.v.ν.nonneg _) j)
      rw [this, one_mul]
      exact (e.v.hp.2.trans_lt t2).trans_le (pow_le_pow_of_le_one (e.v.ν.nonneg _) t1.le (by omega))
    · obtain ⟨g, h⟩ := aux_sym_9684 s
      have := congrArg (ev.comp (r.ι.codRestrict _ (mem _))) h
      rw [map_sub, map_mul] at this
      exact (congrArg (_ - ·) (aux_sym_9222 _ _).symm).trans this ▸ Ideal.mul_mem_right _ _ (x.symm ▸ (aux_sym_4537 _ _).2 t1 : ev _ ∈ _)⟩
theorem aux_mem_lem_2499 {j α κ} (h : aux_sym_10430 D D (p ^ j) α) (c : normDef_41 (3 * L) (aux_sym_4055 p α) κ) (m : κ ∈ aux_sym_8795 D p 3) : aux_sym_4055 p α ∈ aux_sym_8795 D p 3 :=
  aux_mem_lem_856 h (aux_lem_19064 three_pos (aux_sym_2605.2 fun q => aux_eq_lem_7028 (p := p) (n := D.n) ▸
    ((aux_sym_2605.1 c q).mono (aux_sym_7175 q (dvd_mul_right 3 L))).trans (aux_sym_2605.1 m.2.1 q)))
theorem triv : P.y = aux_sym_79 1 P.y ∧ P.a = aux_sym_4055 p 1 * P.a ∧ P.E * aux_decl_38 (1 : aux_sym_5046 D.n ℚ) = P.E :=
  ⟨(aux_lem_7875 _).symm, by rw [aux_eq_lem_7028, one_mul], by rw [aux_eq_lem_8533, Matrix.mul_one]⟩
theorem aux_eq_lem_13893 : P.y = aux_sym_79 1 P.y ∧ P.a = aux_sym_4055 p 1 * P.a * 1 ∧ P.E * aux_decl_38 (1 : aux_sym_5046 D.n ℚ) = P.E := ⟨triv.1, triv.2.1.trans (mul_one _).symm, triv.2.2⟩
theorem aux_sym_5407 {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => aux_injective_lem_259 _ (DFunLike.congr_fun h r)
theorem aux_lem_9574 (h : 𝔞.aux_sym_6738 M P Q) (u : Eq P P') (v : Eq Q Q') : 𝔞.aux_sym_6738 M P' Q' :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', aux_lem_291 (aux_lem_8412 u) s, aux_lem_291 (aux_lem_8412 v) t, w⟩
theorem aux_lem_18157 (h : 𝔞.aux_sym_6738 M P Q) : Q.AuxNs149 :=
  let ⟨_, _, _, _, _, _, _, t, w⟩ := h; aux_lem_33461 (aux_lem_8412 t) ⟨(aux_exists_lem_521 w).2.elim fun _ => aux_sym_7285, w.2.2.2.1.1⟩
variable {a a' b a₁ a₂ : AuxStruct121 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W} {x₁ : a₁.R →+* e.W} {x₂ : a₂.R →+* e.W}
theorem aux_sym_5928 (cp : L.Coprime p) (ha : a ∈ e.𝒜 _) (hb : b ∈ e.𝒜 _) (u : γ ∈ D.aux_sym_5807 3) {y z z' E E'} (o : a.aux_sym_7508 z y E)
    (o' : b.aux_sym_7508 z' (aux_sym_79 (aux_sym_5088 γ) y) E') : ∃ c ∈ e.𝒜 (3 * L), ∃ c' ∈ e.𝒜 (3 * L), ∃ η g η₂ g₂ η₁ g₁ w E, Over c a η g 1 ∧
      Over c c' η₂ g₂ 1 ∧ Over c' b η₁ g₁ (aux_sym_5088 γ) ∧ c.aux_sym_7508 w y E ∧ w.comp η = z ∧ (w.comp η₂).comp η₁ = z' := by
  obtain ⟨c', h', w', η₁, g₁, E₁, o₁, rfl, v₁⟩ := aux_sym_6318 (L := 3 * L) hb (by ring) cp (Nat.coprime_one_left p) (aux_lem_11085 u) (aux_sym_778 o) o'
  obtain ⟨c, h, η, η₂, g, g₂, w, v, v₂, rfl, rfl, E₂, o₂⟩ := e.fld_1150.meet _ a ha c' h' _ _ _ _ _ o o₁
  exact ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, E₂, v, v₂, v₁, o₂, rfl, rfl⟩
variable (a Q x 𝔞) in
def aux_sym_9083 (i : aux_sym_4890 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) (f : a.R →+* aux_sym_4890 1 e.W) (k : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)) (z : a.R →+* r.A d)
    (Y : aux_sym_5046 e.s.N (r.A d)) : Prop := constantCoeff.comp f = x ∧ auxDef_3608 e.H ⊤ k ∧ AuxNs6441 e.H e.μ k ∧
  aux_decl_752 a Q x (e.aux_sym_6220 𝔞.b N 𝔞.h') (k.map constantCoeff) ∧ AuxNs462 (Ideal.span {π}) (i.comp f) z ∧ idealRingHomDef_20 a I (i.comp f) z Y
theorem aux_sym_6687.aux_sym_10648 {i I π} (R : aux_sym_6687 (d := d) 𝔞 i I π) {f k z Y} (h : aux_sym_9083 𝔞 Q a x i I π f k z Y) {t ev} (v : r.aux_sym_9184 d t ev) :
    AuxNs462 (maximalIdeal _) (e.ι.comp x) (ev.comp z) :=
  h.1 ▸ aux_decl_537 (of_ring_hom_lem_141 (R.ev t ev v).2.2 f) (of_ring_hom_lem_107 h.2.2.2.2.1 ev (ideal_comap_le_of_ring_hom_lem _ (R.ev t ev v).1))
namespace AuxNs2994
variable (κ : AuxNs2994 e) (cp : L.Coprime p)
include κ
theorem aux_lem_24840 (s : 𝔞.AuxNs57 a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : aux_sym_10430 D D 1 α) (o : Over a' b η g α) (m : Q'.a ∈ aux_sym_8795 D p 3)
    (v : Q'.y = aux_sym_79 α Q.y ∧ Q'.a = aux_sym_4055 p α * Q.a ∧ Q'.E * aux_decl_38 α = Q.E) : 𝔞.AuxNs57 a b x (x'.comp η) P Q' :=
  κ.of_coprime_lem_5 (θ := 1) s s.1 hb (Nat.coprime_one_left p) (by simp) aux_lem_5485 h aux_lem_11220 o s.2.2.1 m aux_eq_lem_13893
    ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩
theorem aux_lem_28066 (s : 𝔞.AuxNs57 a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : aux_sym_10430 D D 1 α) (o : Over a b η g α) (m : P'.a ∈ aux_sym_8795 D p 3)
    (v : P'.y = aux_sym_79 α P.y ∧ P'.a = aux_sym_4055 p α * P.a ∧ P'.E * aux_decl_38 α = P.E) : 𝔞.AuxNs57 b a' (x.comp η) x' P' Q :=
  κ.of_coprime_lem_5 (θ := 1) s hb s.2.1 (Nat.coprime_one_left p) (by simp) h aux_lem_5485 o aux_lem_11220 m s.2.2.2.1 ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩ aux_eq_lem_13893
theorem aux_eq_lem_12888 (ha : a ∈ e.𝒜 _) {f k f' k'} (T : auxDef_12272 a r P 𝔞.h 𝔞.G f k) (T' : auxDef_12272 a r P 𝔞.h 𝔞.G f' k')
    (h : constantCoeff.comp f' = constantCoeff.comp f) : f' = f ∧ k' = k := by
  obtain ⟨F, E, o, t⟩ := T
  obtain ⟨F', E', o', t'⟩ := T'
  obtain rfl := aux_eq_lem_15347 κ.aux_lem_226 (dvd_mul_right 3 L) o (h ▸ o')
  exact Prod.mk.inj ((κ.aux_sym_7575 ha (κ.aux_sym_4114 r N 𝔞).1.wn.1 (of_ring_hom_lem_209 F constantCoeff (aux_eq_lem_13834 r))).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨F', h, Matrix.map_injective (f := e.W.subtype) Subtype.val_injective ((IsUnit.of_mul_eq_one _ (κ.aux_sym_8570 (κ.aux_sym_4114 r N 𝔞).2.1.1).1).mul_left_cancel
      (Matrix.map_injective (f := e.K.subtype) Subtype.val_injective (aux_decl_336 o (t'.symm.trans t))))⟩ ⟨F, rfl, rfl⟩)
include cp
theorem aux_decl_344 (s : 𝔞.AuxNs57 a a' x x' P Q) (t : Eq Q Q') (m : Q'.a ∈ aux_sym_8795 D p 3) (hb : b ∈ e.𝒜 _) {z E} (o : b.aux_sym_7508 z Q'.y E) :
    ∃ z₀, z = e.ι.comp z₀ ∧ 𝔞.AuxNs57 a b x z₀ P Q' := by
  obtain ⟨γ, u, v⟩ := aux_lem_26411 κ.aux_lem_226 t s.2.2.2.1 m
  obtain ⟨_, o'⟩ := (aux_exists_lem_521 s).2
  obtain ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, q, rfl⟩ := aux_sym_5928 cp s.2.1 hb u o' (v.1 ▸ o)
  obtain ⟨w, rfl⟩ := κ.aux_eq_lem_8575 h s.2.1 v₀ q
  obtain rfl : w.comp η = x' := aux_sym_5407 q
  exact ⟨_, rfl, κ.aux_lem_24840 (κ.aux_lem_24840 (κ.aux_sym_1541 κ.aux_sym_3553 cp h v₀ o₂ s) h' aux_lem_5485 v₂ s.2.2.2.1 triv) hb (aux_lem_11085 u) v₁ m v⟩
theorem pre (s₁ : 𝔞.AuxNs57 a a₁ x x₁ P Q₁) (s₂ : 𝔞.AuxNs57 a a₂ x x₂ P Q₂) {i I π} (R : aux_sym_6687 (d := d) 𝔞 i I π) : ∃ f₁ k₁ z₁ Y₁ f₂ k₂ z₂ Y₂,
    aux_sym_9083 𝔞 Q₁ a₁ x₁ i I π f₁ k₁ z₁ Y₁ ∧ aux_sym_9083 𝔞 Q₂ a₂ x₂ i I π f₂ k₂ z₂ Y₂ ∧ ∀ t ev, r.aux_sym_9184 d t ev → ∃ γ ∈ D.aux_sym_5807 3,
      normDef_41 (3 * L) (aux_sym_4055 p (aux_sym_5088 γ)) (Q₂.a * Q₁.a⁻¹) ∧ ∃ y E E', a₁.aux_sym_7508 (ev.comp z₁) y E ∧ a₂.aux_sym_7508 (ev.comp z₂) (aux_sym_79 (aux_sym_5088 γ) y) E' ∧
        E' * aux_decl_38 (aux_sym_5088 γ) = ((Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev).map e.w.V.subtype * E := by
  obtain ⟨ha, h₁, aux_sym_8069, m₁, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, W₁⟩, l₁⟩ := s₁
  obtain ⟨-, h₂, -, m₂, f', k', f₂, k₂, q, rfl, T', ⟨F₂, W₂⟩, l₂⟩ := s₂
  obtain ⟨rfl, rfl⟩ := κ.aux_eq_lem_12888 ha T T' q
  obtain ⟨z₁, Y₁, n₁, t₁, ψ₁, -⟩ := R.aux_sym_8492 L cp a ha a₁ h₁ _ _ _ _ _ _ _ l₁ T.1 F₁
  obtain ⟨z₂, Y₂, n₂, t₂, ψ₂, -⟩ := R.aux_sym_8492 L cp a ha a₂ h₂ _ _ _ _ _ _ _ l₂ T.1 F₂
  obtain ⟨A₁, B₁, -⟩ := aux_iff_lem_1770.1 F₁
  obtain ⟨A₂, B₂, -⟩ := aux_iff_lem_1770.1 F₂
  refine ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, ⟨rfl, A₁, B₁, W₁, n₁, t₁⟩, ⟨rfl, A₂, B₂, W₂, n₂, t₂⟩, fun t ev v => ?_⟩
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.aux_exists_lem_540 ha T.1 hs
  have U₁ := aux_lem_31527 (κ.aux_lem_20795 h₁ R.pd n₁ t₁).1 (of_ring_hom_lem_48 (aux_lem_28887 A₁) i)
  have U₂ := aux_lem_31527 (κ.aux_lem_20795 h₂ R.pd n₂ t₂).1 (of_ring_hom_lem_48 (aux_lem_28887 A₂) i)
  have h_step_20903 := aux_lem_17792 κ.aux_lem_226 aux_sym_8069
  have ψ := κ.aux_sym_6886.aux_sym_3790 L cp a ha _ _ _ (aux_sym_3807 r) N _ _ a₁ h₁ a₂ h₂ _ (aux_lem_15787 m₁ h_step_20903) _ (aux_lem_15787 m₂ h_step_20903) _ _ _ _ fr u
    (of_ring_hom_lem_48 (aux_lem_31527 U₂ (aux_lem_28887 U₁)) (r.A d).subtype).1.1 ψ₁ (by
      rwa [← Matrix.map_mul, mul_assoc k₁⁻¹, Matrix.map_mul (L := k₁⁻¹), ← mul_assoc Y₁, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ (det_lem_27 U₁), mul_assoc, ← Matrix.map_mul, ← mul_assoc k₂⁻¹])
  rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc Q₂.a, aux_eq_lem_4967 κ.aux_lem_226 h_step_20903.1, mul_one, ← R.hi] at ψ
  have := aux_lem_15158 ev (aux_sym_1379 (j := i.comp C) (r.A d).subtype Subtype.val_injective (aux_lem_24526 r.aux_sym_3807.1 ψ))
  obtain ⟨α, y, h, c, E, E', o, o', w⟩ := κ.aux_sym_6886.aux_sym_9845 L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)
  obtain ⟨γ, g, rfl⟩ := aux_lem_24660 h (Nat.coprime_one_left p) three_pos (aux_sym_10146 κ.aux_lem_226) (aux_mem_lem_2499 h c (aux_lem_15787 m₂ (aux_lem_17792 κ.aux_lem_226 m₁)))
  exact ⟨γ, g, c, y, E, E', o, o', (one_smul ℂ _).symm.trans w⟩
theorem mem_of_ring_hom_lem_12 {x₁ x₂ : a'.R →+* e.W} (s₁ : 𝔞.AuxNs57 a a' x x₁ P Q₁) (s₂ : 𝔞.AuxNs57 a a' x x₂ P Q₂)
    (m : AuxNs462 (maximalIdeal _) (e.ι.comp x₁) (e.ι.comp x₂)) (c : normDef_41 (3 * L) Q₁.a Q₂.a) : ∃ k ∈ aux_sym_8795 D p (3 * L), Eq Q₁ (Q₂.aux_decl_212 k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.aux_sym_3555 r N 𝔞
  obtain ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  have m₁ := s₁.2.2.2.1
  have m₂ := s₂.2.2.2.1
  have ha := s₁.2.1
  have h : ∀ t ev, r.aux_sym_9184 d t ev → ev.comp z₁ = ev.comp z₂ ∧ (Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev = 1 := fun t ev v => by
    obtain ⟨γ, u, q, y, E, E', o, o', w⟩ := h t ev v
    obtain ⟨δ, u', s⟩ := aux_lem_24660 (aux_lem_11085 u) (Nat.coprime_one_left p) (aux_lem_13786 ((aux_sym_10146 κ.aux_lem_226).mul_left cp)) ((aux_sym_10146 κ.aux_lem_226).mul_left cp)
      ⟨(aux_mem_lem_113 u).1, aux_sym_2605.2 fun l => (aux_sym_2605.1 q l).trans (aux_eq_lem_4967 κ.aux_lem_226 m₁.1 ▸ (aux_sym_2605.1 c l).symm.aux_sym_828 (aux_lem_8454 (norm_nonneg _))
        (norm_nonneg _) (aux_lem_12701 m₂) (aux_iff_lem_890.1 m₁.2.2 l)), (aux_mem_lem_113 u).2.2⟩
    rw [s] at o' w
    have o' := aux_lem_25468 u' o'
    have z := aux_sym_1626 o o' (aux_decl_537 (aux_lem_33138 (R.aux_sym_10648 H₁ v)) (aux_decl_537 m (R.aux_sym_10648 H₂ v)))
    rw [← z] at o'
    rw [aux_eq_lem_15347 κ.aux_lem_226 (dvd_mul_right 3 L) o o'] at w
    exact ⟨z, Matrix.map_injective (f := e.w.V.subtype) Subtype.val_injective ((aux_decl_336 o (w.symm.trans (Matrix.one_mul E).symm)).trans
      (Matrix.map_one _ rfl rfl).symm)⟩
  obtain rfl : z₁ = z₂ := RingHom.ext fun s => sub_eq_zero.1 (R.sep _ fun t ev v =>
    (map_sub ev _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (h t ev v).1 s)))
  have g : Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹ = 1 := Matrix.ext fun s s' => sub_eq_zero.1 (R.sep _ fun t ev v => (map_sub ev _ _).trans
    (sub_eq_zero.2 (congrFun₂ ((h t ev v).2.trans (Matrix.map_one _ (map_zero ev) (map_one ev)).symm) s s')))
  obtain ⟨rfl, A₁, B₁, ⟨E₁, o₁, w₁⟩, n₁, t₁⟩ := H₁
  obtain ⟨rfl, A₂, B₂, ⟨E₂, o₂, w₂⟩, n₂, t₂⟩ := H₂
  have n := aux_decl_537 n₁ (aux_lem_33138 n₂)
  obtain ⟨Y, t⟩ := κ.aux_exists_lem_380 ha R.pd n
  obtain rfl := κ.aux_eq_lem_14547 ha R.pd n₁ (κ.of_ideal_lem_26 ha R.pd n t n₂ t₂) t₁
  have u₁ := of_ring_hom_lem_48 (aux_lem_28887 A₁) i
  have g : k₂⁻¹.map i = Y * k₁⁻¹.map i := (κ.aux_lem_20795 ha R.pd n₂ t₂).1.1.1.mul_left_cancel (by
    rw [← nonsing_inv_mul_cancel_right _ (Y₂ * _) (det_lem_27 (aux_lem_31527 (κ.aux_lem_20795 ha R.pd n₁ t₁).1 u₁)), g, one_mul, mul_assoc])
  obtain ⟨q, rfl⟩ := κ.aux_sym_2534 ha R.pd n t (of_det_lem_7 (aux_decl_667 (aux_lem_100 B₁ (det_lem_27 A₁)) i) (det_lem_27 u₁).isRegular (g ▸ aux_decl_667 (aux_lem_100 B₂ (det_lem_27 A₂)) i))
  have ii : Function.Injective i := .of_comp (f := (r.A d).subtype) (R.hi ▸ κ.aux_sym_8973 r : Function.Injective ((r.A d).subtype.comp i))
  obtain rfl : f₁ = f₂ := RingHom.ext fun s => ii (DFunLike.congr_fun q s)
  obtain rfl : k₂ = k₁ := inv_inj (Matrix.map_injective ii (g.trans (one_mul _))) (det_lem_27 A₂)
  obtain ⟨γ, u, y, w⟩ := (aux_sym_7477 o₁).1 o₂
  have aux_sym_8244 := aux_lem_15787 (aux_mem_lem_113 (p := p) (aux_sym_10111 (dvd_mul_right 3 L) u)) m₁
  exact ⟨_, (aux_lem_18183 κ.aux_lem_226 aux_sym_8244 m₂).1 (aux_sym_2605.2 fun l => one_mul Q₂.a ▸ (aux_sym_2605.1 (aux_mem_lem_113 u).2.1 l).aux_sym_828 (aux_sym_2605.1 c l) (norm_nonneg _)
    (aux_lem_24390 _) (aux_lem_12701 m₂)), aux_lem_833 u ⟨y, (mul_assoc _ _ _).symm.trans (by rw [aux_eq_lem_4967 κ.aux_lem_226 m₂.1, one_mul]),
      show Q₂.E * _ = _ by rw [w₂, w₁, Matrix.mul_assoc, w]⟩⟩
theorem aux_lem_14513 (s₁ : 𝔞.AuxNs57 a a₁ x x₁ P Q₁) (s₂ : 𝔞.AuxNs57 a a₂ x x₂ P Q₂) : ∃ k ∈ aux_sym_8795 D p (3 * L), Eq Q₁ (Q₂.aux_decl_212 k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.aux_sym_3555 r N 𝔞
  obtain ⟨_, _, _, _, _, _, _, _, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨γ, u, q, y, E, E', o, o', -⟩ := h t ev v
  obtain ⟨_, o₁⟩ := (aux_exists_lem_521 s₁).2
  have c1 := Nat.coprime_one_left p
  have m₁ := s₁.2.2.2.1
  obtain ⟨z, ⟨⟨_, w⟩, n⟩, -⟩ := aux_sym_8326 o' (aux_lem_32588 ((e.aux_sym_9828.aux_sym_8097 L 0 cp).2.2 1 c1 _ _ _ (aux_lem_11085 u) (by
    rw [one_pow, mul_one]; exact aux_lem_23106 o₁ o (R.aux_sym_10648 H₁ v))))
  have t := aux_lem_25298 (P := Q₁) (aux_lem_11085 u) c1
  obtain ⟨z, rfl, s⟩ := κ.aux_decl_344 cp s₁ t (aux_lem_15787 (aux_mem_lem_113 u) m₁) s₂.2.1 w
  obtain ⟨k, m, g⟩ := κ.mem_of_ring_hom_lem_12 cp s s₂ (aux_decl_537 n (aux_lem_33138 (R.aux_sym_10648 H₂ v))) (aux_sym_2605.2 fun l => by
    have := (aux_sym_2605.1 q l).aux_sym_828 (aux_lem_8454 (a := Q₁.a) (norm_nonneg _)) (norm_nonneg _) (aux_lem_24390 _) (aux_lem_12701 m₁)
    rwa [mul_assoc, aux_eq_lem_16587 κ.aux_lem_226 m₁.1, mul_one] at this)
  exact ⟨k, m, aux_lem_291 t g⟩
omit cp
theorem aux_sym_10689 (exs : auxDef_13529 (rfl : auxDef_5456 = aux_sym_9184 _) e) (c : M.Coprime p) (f : aux_sym_2504 P 𝔞.h 𝔞.b) (h : 𝔞.aux_sym_6738 M P Q) (m : P.a ∈ aux_sym_8795 D p 3)
    (m' : Q.a ∈ aux_sym_8795 D p 3) {a a' : AuxStruct121 e.w 𝒞 e.s (3 * M ^ 2)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {x E x' E'} (o : a.aux_sym_7508 x P.y E)
    (o' : a'.aux_sym_7508 x' Q.y E') : ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.AuxNs57 a a' x₀ x₀' P Q := by
  obtain ⟨P', Q', b, b', z, z', u, v, s⟩ := h
  have cp := c.pow_left 2
  obtain ⟨γ, g, u⟩ := aux_lem_26411 κ.aux_lem_226 u m s.2.2.1
  obtain ⟨_, o₁⟩ := (aux_exists_lem_521 s).1
  obtain ⟨c₁, h, c', h', η, g₀, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, rfl, q⟩ := aux_sym_5928 cp ha s.1 g o (u.1 ▸ o₁)
  obtain ⟨w, -, rfl, -⟩ := κ.eq_of_coprime_lem_3 f (κ.aux_sym_4114 r N 𝔞).2.1 m c h o₂
  obtain rfl : (w.comp η₂).comp η₁ = z := aux_sym_5407 q
  obtain ⟨a₂, x₂, Q₂, s₂⟩ := exs r κ.aux_sym_6886 N 𝔞 P f m M c c₁ h w _ o₂
  obtain ⟨k, mk, t⟩ := κ.aux_lem_14513 cp s (κ.aux_lem_28066 (κ.aux_lem_28066 s₂ h' aux_lem_5485 v₂ m triv) s.1 (aux_lem_11085 g) v₁ s.2.2.1 u)
  obtain ⟨z₀, rfl, s₃⟩ := κ.aux_decl_344 cp (κ.aux_lem_13921 (κ.aux_lem_28066 s₂ ha aux_lem_5485 v₀ m triv) mk) (aux_lem_8412 (aux_lem_291 v t)) m' ha' o'
  exact ⟨_, _, rfl, rfl, s₃⟩
end AuxNs2994
theorem aux_lem_14513 (k : aux_sym_9184 fun e => aux_decl_714 e → AuxNs2994 e) : coprimeDef_28 := k.mono fun _ κ _ aux_sym_6886 _ _ _ _ _ _ _ _ _ _ _ _ cp => (κ aux_sym_6886).aux_lem_14513 cp
theorem aux_sym_10689 (k : aux_sym_9184 fun e => aux_decl_714 e → AuxNs2994 e) (exs : auxDef_5456) : coprimeDef_8 := (k.aux_decl_400 exs).mono
  fun _ ⟨κ, u⟩ _ aux_sym_6886 _ _ _ _ _ c f h m m' _ ha _ ha' _ _ _ _ => (κ aux_sym_6886).aux_sym_10689 u c f h m m' ha ha'

end aux_sym_6671.aux_sym_4504.X
