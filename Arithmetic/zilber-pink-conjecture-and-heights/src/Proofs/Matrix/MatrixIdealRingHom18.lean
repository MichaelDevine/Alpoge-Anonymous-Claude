import Proofs.Derivation.DerivationMvpolyPolyEq41
import Proofs.Derivation.DerivationMatrixDet50
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.T
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_10933 K A MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
open aux_sym_7836 (AuxNs34 AuxNs781 aux_sym_3395)

variable {D : AuxStruct54} {C : D.AuxNs171} {p d M M' B : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q Q' : aux_sym_3628 e} {y y' : aux_sym_3583 D.n ℝ} {F F' : AuxStruct153 e}
  {a a' k k' : aux_sym_5046 D.n (aux_sym_1633 p)} {α : aux_sym_5046 D.n ℚ} {c c' : AuxStruct121 e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : aux_sym_5046 e.s.N ℂ}
  {j Y : aux_sym_5046 e.s.N e.w.V} {Z : aux_sym_3583 e.s.N e.w.V} {z : aux_sym_3583 e.s.N ℂ}
theorem aux_lem_2171 {i : ℕ} (u : aux_sym_10430 D D (d * p ^ i) α) (cd : d.Coprime p) (m : aux_sym_4055 p α ∈ aux_sym_8795 D p 3) : aux_sym_10430 D D (p ^ i) α := by
  have k : ∀ α : aux_sym_5046 D.n ℚ, (∃ A, aux_sym_3395 A = ((d * p ^ i : ℕ) : ℚ) • α) → (∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α)) → ∃ A, aux_sym_3395 A = ((p ^ i : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ t => aux_sym_10118.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · have e' : (p ^ i : ℕ) * α a b = Rat.divInt (A a b) d := by
          rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast left_ne_zero_of_mul u.1.ne'), mul_comm, Int.cast_natCast, ← mul_assoc,
            ← Nat.cast_mul]
          exact (congrFun₂ e a b).symm
        exact pl.ne_one (Nat.eq_one_of_dvd_coprimes cd (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
      · exact of_norm_lem_18 (q := ⟨⟨l, pl⟩, z⟩) (t _ a b) (by simpa only [Rat.den_natCast, one_mul] using ld.trans (Rat.mul_den_dvd _ _))
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := aux_iff_lem_2089.1 u
  exact aux_iff_lem_2089.2 ⟨pow_pos aux_decl_168.pos i, h1, h2, h3, k α h4 fun _ => aux_lem_12701 m, k _ h5 fun q => aux_eq_lem_13502 (p := p) u ▸ aux_iff_lem_890.1 m.2.2 q⟩
theorem aux_mem_lem_2759 (l : 3 ∣ M) (m : a ∈ aux_sym_8795 D p M) : a ∈ aux_sym_8795 D p 3 := ⟨m.1, aux_lem_7756 l m.2.1, m.2.2⟩
theorem aux_lem_27303 {v : aux_sym_7836.AuxNs5604 p} {n : ℕ} {f γ} (l : 3 ∣ M) (u : AuxNs781 C v M n f) (g : γ ∈ D.aux_sym_5807 M) (m : y ∈ D.X) (i) :
    f (aux_sym_47 γ y) / C.θ 3 (aux_sym_47 γ y) i ^ n = f y / C.θ 3 y i ^ n := by
  obtain ⟨s, s0, t⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y m _ (aux_eq_lem_2869 γ y ▸ (aux_lem_11085 g).2.1.2 y m)).2 ⟨γ, aux_sym_10111 l g, rfl⟩
  rw [u.2.2 γ g y m s t, t, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
section
variable (h3 : 3 < p)
include h3
theorem aux_lem_18183 (u : a ∈ aux_sym_8795 D p M) (u' : a' ∈ aux_sym_8795 D p M) (m : k ∈ aux_sym_8795 D p 3) (m' : k' ∈ aux_sym_8795 D p 3) {b} (i : b ∈ aux_sym_8795 D p 3)
    (t : normDef_41 M (b * (a * k)) (a' * k')) : normDef_41 M b (k' * k⁻¹) := by
  have := aux_lem_707 (aux_iff_lem_890.1 m.2.2) (aux_lem_30736 (aux_lem_4726 (aux_lem_25963 (fun _ => aux_lem_12701 i) (aux_lem_707 (fun _ => aux_lem_12701 m) u.2.1)))
    (aux_lem_30736 t (aux_lem_707 (fun _ => aux_lem_12701 m') u'.2.1)))
  rwa [one_mul, one_mul, mul_assoc, aux_eq_lem_4967 h3 m.1, mul_one] at this
theorem aux_iff_lem_2065 (L : AuxNs34 p M) (r : aux_sym_8586 M k P y F) : aux_sym_8586 M k P y' F' ↔ ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y ∧ F' * aux_decl_38 (aux_sym_5088 γ) = F := by
  obtain ⟨m, a, u, w⟩ := r
  refine ⟨fun ⟨_, a', u', w'⟩ => ?_, fun ⟨γ, g, s, t⟩ => ?_⟩
  · obtain ⟨d, cd, α, hk, t1, (t2 : a' * k = _ * (a * k)), aux_sym_9222⟩ := aux_lem_291 (aux_lem_8412 w) w'
    have i := aux_mem_lem_1592 h3 (aux_lem_15787 (aux_mem_lem_2759 L.2.1 u) m) (t2 ▸ aux_lem_15787 (aux_mem_lem_2759 L.2.1 u') m)
    obtain ⟨γ, g, rfl⟩ := aux_lem_24660 hk cd L.1 L.2.2 ⟨i.1, aux_eq_lem_4967 h3 m.1 ▸ aux_lem_18183 h3 u u' m m i (t2 ▸ aux_sym_6933), i.2.2⟩
    exact ⟨γ, g, t1.trans (aux_eq_lem_2869 _ _), aux_sym_9222⟩
  · have i := aux_mem_lem_1566 h3 (aux_mem_lem_2415 (aux_sym_10111 L.2.1 g))
    exact ⟨m, _, aux_lem_15787 ⟨i.1, of_prime_lem_170 g aux_decl_168, i.2.2⟩ u, aux_lem_291 w (aux_lem_26411 (aux_sym_10111 L.2.1 g) s (mul_assoc _ _ _) t)⟩
theorem exists_of_coprime_lem (L : AuxNs34 p M) (r : aux_sym_8586 M k P y F) (s : aux_sym_22 P Q) (m0 : 0 < M') (aux_sym_9701 : M'.Coprime p) (l : M ∣ 3 * M') :
    ∃ y' F', aux_sym_8586 M k Q y' F' ∧ AuxNs6498.aux_sym_5458 e.w C (3 * M') 0 y' y := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨Q', -, t, -, i, -⟩ := aux_lem_6399 h3 s
  obtain ⟨γ, g, sp, cg⟩ := aux_lem_23561 h3 (aux_lem_6399 h3 s) (aux_lem_21268 t) (aux_lem_21268 w) i (aux_lem_15787 (aux_mem_lem_2759 L.2.1 u) m) M' m0 aux_sym_9701
  have i' := aux_lem_15787 (aux_lem_15787 (aux_mem_lem_1566 h3 (aux_mem_lem_2415 g)) i) (aux_lem_17792 h3 m)
  have q : aux_sym_4055 p (aux_sym_5088 γ) * Q'.a * k⁻¹ * k = aux_sym_4055 p (aux_sym_5088 γ) * Q'.a := by rw [mul_assoc, aux_eq_lem_16587 h3 m.1, mul_one]
  have v := aux_sym_5763 Q' (Nat.coprime_one_left p) (aux_lem_11085 g)
  rw [← q, aux_eq_lem_2869] at v
  exact ⟨_, _, ⟨m, _, ⟨i'.1, aux_eq_lem_4967 h3 m.1 ▸ aux_lem_18183 h3 aux_mem_lem_2615 u m m i' (by rw [one_mul, q]; exact aux_lem_7756 l cg), i'.2.2⟩,
    aux_lem_291 t v⟩, sp⟩
theorem aux_exists_lem_120 (L : AuxNs34 p M) (r : aux_sym_8586 M k P y F) (s : aux_sym_22 P Q) : ∃ y' F', aux_sym_8586 M k Q y' F' :=
  (exists_of_coprime_lem h3 L r s L.1 L.2.2 (dvd_mul_left _ _)).imp fun _ a => a.imp fun _ a => a.1
theorem aux_eq_lem_10983 {i : ℕ} (l : 3 ∣ M) (r : aux_sym_8586 M k P y F) (v : aux_sym_8306 (p ^ i) P Q) (r' : aux_sym_8586 M k' Q y' F') :
    ∃ α ∈ aux_sym_4240 D i M (k' * k⁻¹), y' = aux_sym_79 α y ∧ F' * aux_decl_38 α = F := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨m', a', u', d', c', β', aux_sym_3657, (t1 : y' = _), (t2 : a' * k' = _), (aux_sym_9222 : F' * _ = _)⟩ := r'
  obtain ⟨d, c, β, aux_sym_5336, (s1 : _ = aux_sym_79 β y), (s2 : _ = _ * (a * k)), (aux_sym_7098 : _ = F)⟩ := aux_lem_8412 w
  obtain ⟨α, aux_sym_5555, r1, r2, aux_sym_1252⟩ := v
  have q : aux_sym_4055 p (β' * α * β) * (a * k) = a' * k' := by rw [t2, r2, s2, aux_eq_lem_7517, aux_eq_lem_7517, mul_assoc, mul_assoc]
  have i := aux_mem_lem_1592 h3 (aux_lem_15787 (aux_mem_lem_2759 l u) m) (q ▸ aux_lem_15787 (aux_mem_lem_2759 l u') m')
  exact ⟨β' * α * β, ⟨aux_lem_2171 (mul_right_comm d' _ d ▸ aux_lem_5129 (aux_lem_5129 aux_sym_3657 aux_sym_5555) aux_sym_5336) (c'.mul_left c) i, aux_lem_18183 h3 u u' m m' i (q ▸ aux_sym_6933)⟩,
    by rw [aux_lem_12298, aux_lem_12298, t1, r1, s1], by rw [aux_eq_lem_12289, aux_eq_lem_12289, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_9222, aux_sym_1252, aux_sym_7098]⟩
theorem aux_eq_lem_1743 (l : 3 ∣ M) (r : aux_sym_8586 M k P y F) (u : aux_sym_6738 P c x h) : ∃ F₀, c.aux_sym_7508 x y F₀ ∧ F = h * F₀ := by
  obtain ⟨m, a, v, w⟩ := r
  obtain ⟨y₀, a₀, F₀, w', v', o⟩ := aux_mem_lem_1410 u
  obtain ⟨γ, g, rfl, t⟩ := (aux_iff_lem_2065 h3 (k := 1) ⟨three_pos, dvd_rfl, aux_sym_10146 h3⟩ ⟨aux_mem_lem_2615, _, aux_lem_15787 (aux_mem_lem_2759 l v) m, by rwa [mul_one]⟩).1
    ⟨aux_mem_lem_2615, _, v', by rw [mul_one]; exact w'⟩
  exact ⟨_, aux_lem_19496 g o, by rw [← t, Matrix.mul_assoc]⟩
end

variable (e) in
abbrev aux_sym_4028 (Z : aux_sym_3583 e.s.N e.w.V) : aux_sym_3583 e.s.N ℂ := e.w.V.subtype ∘ Z
theorem aux_iff_lem_1267 {s : AuxStruct242} {F : aux_sym_2504 s D} {z} : AuxNs30 s (ex s.H (-z) * F) 0 y ↔ AuxNs30 s F z y := by rw [AuxNs30, neg_zero, AuxStruct77.aux_eq_lem_5043, Matrix.one_mul, AuxNs30]
theorem of_complex_lem_858 (lx : complexAnalyticNhdsDef_3) {s : AuxStruct242} {F : aux_sym_2504 s D} {q : aux_sym_5046 s.s.N ℂ} (h : AuxNs30 s F 0 y) (a : Lie.AuxNs120 s.H.L q) (f : AuxNs6441 s.H s.μ q) :
    AuxNs30 s (q * F) 0 y := (lx D _ _ _ h).2.1 q a f
theorem complex_eq_lem_128 (lx : complexAnalyticNhdsDef_3) {s : AuxStruct242} {F F' : aux_sym_2504 s D} (h : AuxNs30 s F 0 y) (h' : AuxNs30 s F' 0 y) : ∃ q : aux_sym_5046 s.s.N ℂ, AuxNs6441 s.H s.μ q ∧ F' = q * F :=
  ((lx D _ _ _ h).2.2.1 F' h').imp fun _ a => a.2
theorem aux_lem_10368 (o : c.aux_sym_7508 x y F) : AuxNs30 e.toAuxStruct242 F 0 y :=
  ⟨aux_mem_lem_249 (aux_lem_8419 o), by rw [neg_zero, AuxStruct77.aux_eq_lem_5043, Matrix.one_mul]; exact (c.fr _ _ _ o).2.1⟩
theorem aux_iff_lem_89 (lx : complexAnalyticNhdsDef_3) (u : aux_sym_6738 P c x h) (q : g * h = κ) (t : Lie.AuxNs120 e.H.L κ) : AuxNs30 e.toAuxStruct242 (g * P.E) 0 P.y ↔ AuxNs6441 e.H e.μ κ := by
  obtain ⟨y, a, F, w, -, o⟩ := aux_mem_lem_1410 u
  refine ⟨fun s => ?_, fun f => ?_⟩
  · obtain ⟨d, -, α, hk, (rfl : y = _), -, (r : h * F * _ = _)⟩ := w
    obtain ⟨κ', f, v⟩ := complex_eq_lem_128 lx (F' := κ * F) (aux_lem_10368 o) ((lx D _ _ _ s).2.2.2.1 d α _ hk (by
      rw [← q, ← r, Matrix.mul_assoc g, Matrix.mul_assoc g]))
    rwa [eq_of_complex_lem_511 o v]
  · obtain ⟨d, -, α, hk, (s : _ = aux_sym_79 α y), -, (r : _ = h * F)⟩ := aux_lem_8412 w
    exact s ▸ (lx D _ _ _ (of_complex_lem_858 lx (aux_lem_10368 o) t f)).2.2.2.1 d α _ hk (by rw [Matrix.mul_assoc, r, ← q, Matrix.mul_assoc])
theorem aux_iff_lem_633 : AuxNs6441 e.H e.μ (aux_sym_3836 e j) ↔ AuxNs6441 e.H e.μ j := ⟨fun f a b l => Subtype.ext (f a b l), fun f => aux_decl_667 f _⟩
theorem aux_eq_lem_7604 (B : ℕ) : e.v.ν ((p : e.w.V) ^ B : e.w.V) = (p : ℝ)⁻¹ ^ B := (map_pow e.v.ν _ B).trans (congrArg (· ^ B) aux_lem_102)
theorem aux_lem_12302 (s : aux_sym_10453 e B z) : ∃ Z, z = aux_sym_4028 e ((p : e.w.V) ^ B • Z) ∧ ad e.H.L _ Z ^ 3 = 0 := by
  choose Z aux_sym_5944 using fun i => (aux_iff_lem_35 (e := e.toLoc) (t := ⟨z i, (e.aux_sym_3482 _).2 ((s.2 i).trans (pow_le_one₀ (by positivity)
    (aux_decl_233 (e := e.toLoc)).le))⟩)).2 ((s.2 i).trans (aux_eq_lem_7604 B).ge)
  obtain rfl : z = aux_sym_4028 e ((p : e.w.V) ^ B • Z) := funext fun i => congrArg Subtype.val (aux_sym_5944 i)
  have := Matrix.map_injective Subtype.val_injective (((eq_of_ring_hom_lem_54 e.w.V.subtype).symm.trans s.1).trans (map_zero (aux_sym_3836 e)).symm)
  rw [L.aux_sym_8511, smul_pow] at this
  exact ⟨Z, rfl, (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ aux_decl_421))⟩
theorem aux_lem_5333 (t : ad e.H.L _ Z ^ 3 = 0) : aux_sym_10453 e B (aux_sym_4028 e ((p : e.w.V) ^ B • Z)) :=
  ⟨(eq_of_ring_hom_lem_54 _).trans ((congrArg (aux_sym_3836 e) (aux_sym_8712 t _)).trans (map_zero _)), fun i => (aux_iff_lem_35.1 (dvd_mul_right _ (Z i))).trans_eq (aux_eq_lem_7604 B)⟩
theorem of_ring_hom_alg_hom_lem_27 {R σ : Type} [CommRing R] (ψ : R →+* MvPowerSeries σ e.w.V) (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) :
    aux_sym_2934 (ev.toRingHom.comp ψ) (constantCoeff.comp ψ) := fun f => (e.w.V.valuation_lt_one_iff _).1 (aux_lem_12325 ev (ψ f))
variable (e) in
structure aux_sym_5356 : Prop extends aux_sym_2532 e where
  lx : complexAnalyticNhdsDef_3
  aux_sym_10648 : ∀ {P Q : aux_sym_3628 e}, aux_sym_7106 P Q → aux_sym_7106 Q P ∧ ∀ c x h c' x' h', aux_sym_6738 P c x h → aux_sym_6738 Q c' x' h' → IsUnit h → AuxNs6441 e.H e.μ (h⁻¹ * h') → aux_sym_4504.Eq P Q
namespace aux_sym_5356
variable (E : aux_sym_5356 e)
include E
theorem aux_sym_1573 : AuxStruct77 e.H e.μ e.w.V := (E.K ⊤).aux_sym_1573 _ _ E.v.2 (Ideal.mem_span_singleton_self _)
theorem aux_sym_2167 : aux_sym_6279 p (Ideal.span {(p : e.w.V)}) p := ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 E.v
theorem aux_sym_158 {x'} (u : aux_sym_6738 P c x h) (v : aux_sym_6738 P c' x' h') : ∃ j, auxDef_3608 e.H ⊤ j ∧ AuxNs6441 e.H e.μ j ∧ h = h' * aux_sym_3836 e j := by
  obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := (E.hk P c _ _ u 1 aux_mem_lem_2575).2 _ _ _ ((aux_sym_6640 P).symm ▸ v)
  obtain ⟨_, a, t⟩ := E.G
  obtain ⟨j, aux_sym_3336, rfl⟩ := (aux_sym_5566.aux_eq_lem_7060 (H := e.H) e.w.V.toSubring (a.two (R := e.w.V) (map_natCast e.ι _ ▸ t.map e.ι)) ⊤).ge aux_sym_7167
  exact ⟨j, (E.aux_decl_416 e.ι aux_sym_3336).1, aux_iff_lem_633.1 aux_sym_4350, aux_sym_725⟩
theorem aux_sym_6886 (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : auxDef_3608 e.H ⊤ j) (u : aux_sym_6738 Q c x (h * aux_sym_3836 e j)) :
    AuxNs30 e.toAuxStruct242 (h⁻¹ * Q.E) (aux_sym_4028 e Z) Q.y ↔ AuxNs6441 e.H e.μ (ex e.H (-Z) * j) := by
  rw [← aux_iff_lem_1267, ← Matrix.mul_assoc, ← aux_iff_lem_633]
  exact aux_iff_lem_89 E.lx u (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), map_mul]
    exact congrArg (· * _) (E.aux_sym_1573.aux_eq_lem_8174 e.w.V.subtype (-Z)).symm) (of_ring_hom_lem_48 (aux_lem_31527 (aux_lem_11257 (Λ := ⊤) E.aux_sym_1573 (aux_eq_zero_lem_239 t) fun _ _ => trivial) a) _).1
theorem eq (n : aux_sym_7106 P Q) (l : aux_sym_10258 P h) (l' : aux_sym_10258 Q h) : aux_sym_4504.Eq P Q := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨-, c', x', j', a', f', u'⟩ := l'
  have t := a.1.map (aux_sym_3836 e)
  refine (E.aux_sym_10648 n).2 _ _ _ _ _ _ u u' (i.mul t) ?_
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i)]
  exact aux_sym_3805 (aux_lem_100 (aux_decl_667 f _) ((isUnit_iff_isUnit_det _).1 t)) (aux_decl_667 f' _)
theorem aux_sym_4565 (t : ad e.H.L _ Z ^ 3 = 0) (l : aux_sym_10258 P h) (s : AuxNs11 P h (aux_sym_4028 e Z) Q) : aux_sym_10258 Q (h * ex e.H (aux_sym_4028 e Z)) := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨c', z, z', g, Y, v, v', y⟩ := aux_exists_lem_96 s.1
  obtain ⟨r, r1, r2, aux_sym_1252⟩ := E.aux_sym_158 v u
  have w := aux_lem_31527 (aux_lem_31527 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ r1) (aux_lem_28887 (y.aux_decl_416 E.v (E.K ⊤) (aux_decl_7 v.1)).1)
  obtain rfl : g = h * aux_sym_3836 e (j * r * Y⁻¹) := by
    rw [← (E.aux_eq_lem_14137 (k := g) (aux_decl_7 v.1) y).2, aux_sym_1252, map_mul, map_mul, ← mul_assoc, ← mul_assoc]; rfl
  rw [← E.aux_sym_1573.aux_eq_lem_8174]
  refine ⟨i.mul (of_ring_hom_lem_48 (aux_lem_11257 (Λ := ⊤) E.aux_sym_1573 t fun _ _ => trivial) _).1.1, c', z', _,
    (aux_lem_31527 (aux_lem_11257 (Λ := ⊤) E.aux_sym_1573 (aux_eq_zero_lem_239 t) fun _ _ => trivial) w).1, (E.aux_sym_6886 t i w v').1 s.2, ?_⟩
  rwa [mul_assoc h, ← Matrix.map_mul, ← mul_assoc, mul_eq_one_comm.1 (aux_sym_2931 E.aux_sym_1573 t), one_mul]
theorem aux_lem_361 (t : ad e.H.L _ Z ^ 3 = 0) (l : aux_sym_10258 P h) (s : AuxNs11 P h (aux_sym_4028 e Z) Q) (s' : AuxNs11 P h (aux_sym_4028 e Z) Q') : aux_sym_4504.Eq Q Q' :=
  E.eq (E.trans (E.aux_sym_10648 s.1).1 s'.1) (E.aux_sym_4565 t l s) (E.aux_sym_4565 t l s')
theorem mk' (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : auxDef_3608 e.H ⊤ j) (f : AuxNs6441 e.H e.μ j) (u : aux_sym_6738 P c x (h * aux_sym_3836 e j))
    (y : aux_sym_6522 e.H (aux_sym_78 c) (Ideal.span {(p : e.w.V)}) x x' Y) (f' : AuxNs6441 e.H e.μ (ex e.H (-Z) * j * Y⁻¹)) :
    (∃ Q, AuxNs11 P h (aux_sym_4028 e Z) Q) ∧ ∀ Q, AuxNs11 P h (aux_sym_4028 e Z) Q → aux_sym_6738 Q c x' (h * aux_sym_3836 e (j * Y⁻¹)) := by
  have y : T e.toLoc (aux_sym_78 c) x x' Y := ⟨p, aux_lem_27631 E.aux_lem_226, y⟩
  obtain ⟨Q, r, v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 y.aux_sym_117) (h * aux_sym_3836 e (j * Y⁻¹))
  have s : AuxNs11 P h (aux_sym_4028 e Z) Q := ⟨aux_lem_1942 r (by rwa [map_mul, ← mul_assoc, (E.aux_eq_lem_14137 (aux_decl_7 u.1) y).1]) v y,
    (E.aux_sym_6886 t i (aux_lem_31527 a (aux_lem_28887 (y.aux_decl_416 E.v (E.K ⊤) (aux_decl_7 u.1)).1)) v).2 (mul_assoc _ j _ ▸ f')⟩
  exact ⟨⟨Q, s⟩, fun Q' s' => aux_sym_4737 v (E.aux_lem_361 t ⟨i, c, x, j, a.1, f, u⟩ s s')⟩
theorem aux_sym_5695 (aux_sym_5103 : auxDef_3111) {σ : Type} [Finite σ] {ψ : c.R →+* MvPowerSeries σ e.w.V} (L : AuxNs34 p M) (u : aux_sym_6738 P c (constantCoeff.comp ψ) h)
    {i f₀} (co : AuxNs6498.AuxStruct9 c i f₀) {n f} (aux_sym_4243 : AuxNs781 C e.v M n f) : ∃ G, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y F,
      aux_sym_22 P Q → aux_sym_6738 Q c (ev.toRingHom.comp ψ) h' → aux_sym_8586 M k Q y F → AuxNs6498.AuxStruct76 e.w C i y ∧ f y / C.θ 3 y i ^ n = (ev G).1 := by
  have h3 := E.aux_lem_226
  have c1 := Nat.coprime_one_left p
  have := Fintype.ofFinite σ
  by_cases r : ∃ y F, aux_sym_8586 M k P y F
  swap
  · exact ⟨0, fun _ Q _ y F s _ v => (r (aux_exists_lem_120 h3 L v (aux_lem_6399 h3 s))).elim⟩
  obtain ⟨y₀, F₀, r⟩ := r
  obtain ⟨F₁, o, -⟩ := aux_eq_lem_1743 h3 L.2.1 r u
  obtain ⟨a, aux_sym_9440, ξ, η, g, ⟨F₂, s⟩, hξ, v⟩ := e.fld_1150.aux_sym_6318 1 M 1 y₀ c u.1 _ F₁ c1 L.2.2 (aux_lem_3587 L.1) (aux_mem_lem_249 (aux_lem_8419 o)) ((aux_lem_7875 y₀).symm ▸ o)
  have l : M ∣ 3 * M ^ 2 := ⟨3 * M, by ring⟩
  have O := E.aux_sym_7136 aux_sym_9440 u.1 (L.2.1.trans l) c1 aux_lem_5485 v
  have aux_sym_6346 : ∀ G : MvPowerSeries σ e.w.V, G ∈ (Ideal.span {(p : e.w.V)}).map MvPowerSeries.C ⊔ aux_sym_5200.aux_sym_2169 σ _ ↔
      G.constantCoeff ∈ Ideal.span {(p : e.w.V)} := fun G => by
    rw [← pow_one (_ ⊔ _), aux_sym_5200.aux_lem_614]
    refine ⟨fun a => by simpa using a 0, fun a d => ?_⟩
    by_cases z : d = 0
    · simpa [z] using a
    · simp [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 z))]
  obtain ⟨χ, x1, rfl⟩ := lift ⟨aux_decl_168, h3⟩ (aux_decl_7 aux_sym_9440) (aux_decl_7 u.1) O.ul (aux_sym_5200.of_ideal_lem_54 E.v.2) ((aux_sym_6346 _).2 (by simp)) (MvPowerSeries.C.comp ξ) ψ
    fun r => (aux_sym_6346 _).2 (by simp [show ξ (η r) = _ from DFunLike.congr_fun hξ r])
  have n0 : aux_sym_2934 ξ (constantCoeff.comp χ) := iff_of_ring_hom_lem_3.1 (lt_of_ideal_lem_2 (aux_lem_27631 h3).aux_sym_117 fun r => by simpa using (aux_sym_6346 _).1 (x1 r))
  obtain ⟨i', f', aux_sym_9011, -, fn⟩ := e.fld_1150.fn _ a aux_sym_9440
  obtain ⟨w, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨m, b, r', hr⟩ := fn _ ((aux_sym_5103 D C p e.v w (3 * M ^ 2) wt (mul_pos three_pos (pow_pos L.1 2)) (L.2.1.trans l)).2.2.2 e.w n f i' e.aux_sym_3482
    ⟨aux_sym_4243.1, aux_sym_4243.2.1, fun γ g => aux_sym_4243.2.2 γ (aux_sym_10111 l g)⟩)
  refine ⟨(∑ l, b l • χ (r' l)) * χ (η (f₀ i')) ^ n, fun ev Q h' y F R v' r₁ => ?_⟩
  obtain ⟨y₂, F₃, r₂, sp⟩ := exists_of_coprime_lem h3 L r R (pow_pos L.1 2) (L.2.2.pow_left 2) l
  obtain ⟨F₄, o₂, -⟩ := aux_eq_lem_1743 h3 L.2.1 r₂ v'
  obtain ⟨h_step_47971, o₁, -⟩ := aux_eq_lem_1743 h3 L.2.1 r₁ v'
  obtain ⟨γ, g, rfl, -⟩ := (aux_iff_lem_2065 h3 L r₂).1 r₁
  obtain ⟨aux_sym_444, h_step_9000, s', n'⟩ := aux_exists_lem_35 s (aux_lem_32588 sp)
  obtain ⟨h_step_8114, s₂, -⟩ := O.on aux_sym_444 _ _ s'
  rw [aux_lem_7875] at s₂
  have n₂ := n'.aux_decl_419 ((n0.aux_decl_419 aux_sym_2934.aux_sym_169).aux_decl_419 ((of_ring_hom_alg_hom_lem_27 χ ev).aux_decl_419 aux_sym_2934.aux_sym_169))
  obtain rfl := E.inj aux_sym_9440 u.1 O n₂ (aux_sym_10726 s₂ o₂ fun f => n₂ _)
  refine ⟨(co _ _ _ o₁).1, ?_⟩
  have q : f y₂ / C.θ 3 y₂ i' ^ n = (∑ l, b l * ev (χ (r' l)) : e.w.V) := hr _ _ _ s'
  rw [aux_lem_27303 L.2.1 aux_sym_4243 g (aux_mem_lem_249 (aux_lem_8419 o₂)), map_mul, map_pow, map_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    show (ev (χ (η (f₀ i'))) : ℂ) = _ from (co _ _ _ o₂).2 i']
  simp only [map_smul, smul_eq_mul]
  rw [← q, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (aux_sym_9011 _ _ _ s').1.2.1)]
end aux_sym_5356

variable (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (aux_sym_1524 : aux_sym_5566.auxDef_11238) (aux_sym_7314 : auxDef_6781) (red : aux_sym_4504.auxDef_12687) (lx : complexAnalyticNhdsDef_3)
include ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx
theorem aux_sym_4982 : primeDef_117 fun e _ => aux_sym_5356 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_sym_6527 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c2, -, h2⟩ := aux_sym_847 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem aux_sym_5695 (aux_sym_5103 : auxDef_3111) : auxDef_13823 := fun D C g s => (aux_sym_4982 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx D C g s).imp fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).aux_sym_5695 aux_sym_5103 L u co⟩
theorem aux_sym_233 : auxDef_2938 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_sym_4982 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => aux_iff_lem_2065 E.aux_lem_226 L r, fun Q s _ => aux_exists_lem_120 E.aux_lem_226 L r s,
    fun _ _ _ _ _ => aux_eq_lem_10983 E.aux_lem_226 L.2.1 r⟩, fun P h aux_sym_4565 => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, aux_mem_lem_2615, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id aux_sym_4565
  have a : auxDef_3608 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (aux_iff_lem_89 lx (aux_sym_4737 u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (of_ring_hom_lem_48 a _).1).2 (aux_decl_667 f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := aux_lem_12302 s
  rw [pow_one]
  have t := aux_sym_8712 t p
  obtain ⟨x', Y, -, y, -, f'⟩ := aux_sym_5 (E.K ⊤) (aux_decl_7 u.1) E.aux_sym_2167 x (aux_lem_31527 (aux_lem_11257 E.aux_sym_1573 (aux_eq_zero_lem_239 t) fun _ _ => trivial) a) (aux_lem_14316 f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.aux_sym_4565 t aux_sym_4565 s, fun _ => E.aux_lem_361 t aux_sym_4565 s⟩⟩

end aux_sym_6671.aux_sym_5162.T
