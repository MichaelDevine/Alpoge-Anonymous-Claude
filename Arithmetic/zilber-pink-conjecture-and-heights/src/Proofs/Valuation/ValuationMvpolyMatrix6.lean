import Proofs.Valuation.ValuationMvpolyMatrix8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix AuxStruct54 K
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_5458 auxDef_8790 AuxStruct121)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q T : aux_sym_3628 e} {y y' : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ}
  {a a' η : aux_sym_5046 D.n (aux_sym_1633 p)} {c c' : AuxStruct121 e.w C e.s 3} {h h' : aux_sym_5046 e.s.N ℂ}
theorem aux_lem_21268 (u : Eq P Q) : aux_sym_10607 P.y P.a Q.y Q.a := let ⟨d, c, α, a, b, b', _⟩ := u; ⟨d, α, c, a, b, b'⟩
theorem aux_sym_5763 (P : aux_sym_3628 e) (c : d.Coprime p) (u : aux_sym_10430 D D d α) : Eq P ⟨aux_sym_79 α P.y, aux_sym_4055 p α * P.a, P.E * aux_decl_38 α⁻¹⟩ :=
  ⟨d, c, α, u, rfl, rfl, by rw [Matrix.mul_assoc, aux_eq_lem_10626 u, Matrix.mul_one]⟩
theorem aux_lem_8431 (u : aux_sym_10607 P.y P.a y a) : ∃ E, Eq P ⟨y, a, E⟩ := by
  obtain ⟨d, α, c, u, rfl, rfl⟩ := u
  exact ⟨_, aux_sym_5763 P c u⟩
theorem aux_exists_lem_265 (u : aux_sym_10607 y a P.y P.a) : ∃ E, Eq ⟨y, a, E⟩ P := let ⟨d, α, c, u, a, b⟩ := u; ⟨_, d, c, α, u, a, b, rfl⟩
theorem aux_lem_10780 : Eq P P := ⟨1, Nat.coprime_one_left p, 1, aux_lem_5485, (aux_lem_7875 _).symm, by rw [aux_eq_lem_7028, one_mul],
  by rw [aux_eq_lem_8533, Matrix.mul_one]⟩
theorem aux_lem_8412 (u : Eq P Q) : Eq Q P := by
  obtain ⟨d, c, α, u, a, b, b'⟩ := u
  exact ⟨d, c, α⁻¹, aux_lem_33225 u, by rw [a, ← aux_lem_12298, aux_eq_lem_14076 u, aux_lem_7875], by rw [b, ← mul_assoc, aux_eq_lem_12667 u, one_mul],
    by rw [← b', Matrix.mul_assoc, aux_eq_lem_4216 u, Matrix.mul_one]⟩
theorem aux_lem_291 (u : Eq P Q) (u' : Eq Q T) : Eq P T := by
  obtain ⟨d, c, α, u, a, b, f⟩ := u
  obtain ⟨d', c', β, u', a', b', f'⟩ := u'
  exact ⟨_, c'.mul_left c, _, aux_lem_5129 u' u, by rw [a', a, aux_lem_12298], by rw [b', b, aux_eq_lem_7517, mul_assoc],
    by rw [aux_eq_lem_12289, ← Matrix.mul_assoc, f', f]⟩
theorem aux_lem_11999 (u : Eq P Q) (η) : Eq (P.aux_decl_212 η) (Q.aux_decl_212 η) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, (congrArg (· * η) b).trans (mul_assoc _ _ _), f⟩
theorem aux_lem_30535 (u : Eq P Q) (g) : Eq (P.aux_sym_53 g) (Q.aux_sym_53 g) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, b, (Matrix.mul_assoc _ _ _).trans (congrArg (_ * ·) f)⟩
theorem aux_lem_26411 {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 3) (u : Q.y = aux_sym_47 γ P.y) (v : Q.a = aux_sym_4055 p (aux_sym_5088 γ) * P.a) (w : Q.E * aux_decl_38 (aux_sym_5088 γ) = P.E) :
    Eq P Q := ⟨1, Nat.coprime_one_left p, _, aux_lem_11085 g, u.trans (aux_eq_lem_2869 _ _).symm, v, w⟩
theorem aux_lem_16292 (u : Eq P Q) (o : P.AuxNs149) : Q.AuxNs149 := ⟨(aux_lem_21268 u).aux_sym_6690 o.1, (aux_lem_21268 u).aux_decl_181 o.2⟩
theorem aux_sym_4421 {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (k : a ∈ aux_sym_8795 D p 3) (o : c.aux_sym_7508 x y E) : aux_sym_6738 P c x h :=
  ⟨m, aux_lem_16292 (aux_lem_8412 u) ⟨aux_lem_8419 o, k.1⟩, _, u, k, E, o, rfl⟩
theorem aux_mem_lem_1410 {x} (u : aux_sym_6738 P c x h) : ∃ y a E, Eq P ⟨y, a, h * E⟩ ∧ a ∈ aux_sym_8795 D p 3 ∧ c.aux_sym_7508 x y E := by
  obtain ⟨-, -, ⟨y, a, F⟩, u, k, E, o, rfl⟩ := u
  exact ⟨y, a, E, u, k, o⟩
theorem aux_sym_4737 {x} (u : aux_sym_6738 P c x h) (v : Eq P Q) : aux_sym_6738 Q c x h :=
  let ⟨_, _, _, w, k, o⟩ := aux_mem_lem_1410 u; aux_sym_4421 u.1 (aux_lem_291 (aux_lem_8412 v) w) k o
theorem aux_lem_19898 (u : aux_sym_10607 P.y P.a y a) (v : aux_sym_10607 Q.y Q.a y' a') (k : a ∈ aux_sym_8795 D p 3) (r : aux_sym_7579 e y a y' a') : aux_sym_22 P Q :=
  let ⟨_, u⟩ := aux_lem_8431 u; let ⟨_, v⟩ := aux_lem_8431 v; ⟨_, _, u, v, k, r⟩
theorem iff_of_ring_hom_lem_3 {R : Type} [CommRing R] {x x' : R →+* e.w.V} : (∀ f, e.v.ν (x' f - x f).1 < 1) ↔ aux_sym_2934 x x' :=
  forall_congr' fun f => e.toLoc.aux_sym_117.symm.trans (by rw [Valuation.map_sub_swap]; rfl)
variable (D p) in
def aux_sym_349 : Prop := ∀ a ∈ aux_sym_2902 D p, ∀ y, ∃ y' a', aux_sym_10607 y a y' a' ∧ a' ∈ aux_sym_8795 D p 3
theorem of_coprime_lem_7 (g : ∀ a ∈ aux_sym_2902 D p, (∃ N, AuxNs3969 N a) ∧ ∃ d α, Nat.Coprime d p ∧ aux_sym_10430 D D d α ∧ (aux_sym_4055 p α)⁻¹ * a ∈ aux_sym_8795 D p 3) : aux_sym_349 D p :=
  fun a u _ => let ⟨d, _, c, v, w⟩ := (g a u).2; ⟨_, _, ⟨d, _, c, aux_lem_33225 v, rfl, rfl⟩, aux_eq_lem_13502 (p := p) v ▸ w⟩
theorem aux_sym_5928 (i : auxDef_8790 e.w C y) : ∃ c ∈ e.𝒜 3, ∃ x E, c.aux_sym_7508 x y E := e.fld_1150.cover 1 y (Nat.coprime_one_left p) i
variable (h3 : 3 < p)
include h3
theorem aux_lem_23561 (r : aux_sym_22 P Q) (u : aux_sym_10607 P.y P.a y a) (v : aux_sym_10607 Q.y Q.a y' a') (k : a ∈ aux_sym_8795 D p 3) (k' : a' ∈ aux_sym_8795 D p 3) :
    aux_sym_7579 e y a y' a' := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  exact aux_sym_7579.aux_decl_212 h3 (η := 1) r j (by rw [mul_one]; exact (aux_lem_21268 s).symm.trans u) (by rw [mul_one]; exact (aux_lem_21268 t).symm.trans v) k k'
theorem aux_lem_6399 (r : aux_sym_22 P Q) : aux_sym_22 Q P := let ⟨_, _, s, t, j, r⟩ := r; ⟨_, _, t, s, aux_sym_7579.aux_sym_5702 h3 r j, aux_sym_7579.symm r⟩
theorem aux_lem_15017 (r : aux_sym_22 P Q) (r' : aux_sym_22 Q T) : aux_sym_22 P T := by
  obtain ⟨_, _, s, t, j, w⟩ := r'
  obtain ⟨_, _, s', -, j', -⟩ := id r
  exact ⟨_, _, s', t, j', (aux_lem_23561 h3 r (aux_lem_21268 s') (aux_lem_21268 s) j' j).trans w⟩
theorem aux_lem_7399 (n : aux_sym_349 D p) (r : aux_sym_22 P Q) (g : η ∈ aux_sym_2902 D p) : aux_sym_22 (P.aux_decl_212 η) (Q.aux_decl_212 η) := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  obtain ⟨_, _, u, k⟩ := n _ (aux_mem_lem_2510 j.1 g) P'.y
  obtain ⟨_, _, v, k'⟩ := n _ (aux_mem_lem_2510 (aux_sym_7579.aux_sym_5702 h3 r j).1 g) Q'.y
  exact aux_lem_19898 (((aux_lem_21268 s).aux_decl_212 η).trans u) (((aux_lem_21268 t).aux_decl_212 η).trans v) k (aux_sym_7579.aux_decl_212 h3 r j u v k k')
theorem aux_lem_30891 (n : aux_sym_349 D p) {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (g : a ∈ aux_sym_2902 D p) (o : c.aux_sym_7508 x y E) :
    ∃ c' x' h', aux_sym_6738 P c' x' h' := by
  obtain ⟨_, _, ⟨d, α, cd, v, rfl, rfl⟩, k⟩ := n a g y
  obtain ⟨c', m', x', E', o'⟩ := aux_sym_5928 (e.aux_sym_2926 d α y v (aux_lem_8419 o))
  obtain ⟨j, -, -, w⟩ := (of_coprime_lem_9 h3 m m' cd v o o').symm
  exact ⟨c', x', h * j.map _, aux_sym_4421 m' (aux_lem_291 u ⟨d, cd, α, v, rfl, rfl, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w]⟩) k o'⟩
theorem aux_exists_lem_293 {x x'} (u : aux_sym_6738 P c x h) (n : aux_sym_2934 x x') (h') : ∃ Q, aux_sym_22 P Q ∧ aux_sym_6738 Q c x' h' := by
  obtain ⟨y, a, E, w, k, o⟩ := aux_mem_lem_1410 u
  obtain ⟨y', E', o'⟩ := e.fld_1150.all c u.1 x'
  obtain ⟨a', r⟩ := aux_exists_lem_332 h3 (aux_lem_23106 o o' n) k
  exact ⟨⟨y', a', h' * E'⟩, aux_lem_19898 (aux_lem_21268 w) aux_sym_10607.aux_sym_169 k r, aux_sym_4421 u.1 aux_lem_10780 (r.aux_sym_5702 h3 k) o'⟩
theorem aux_exists_lem_365 {x x'} (u : aux_sym_6738 P c x h) (r : aux_sym_22 P Q) (v : aux_sym_6738 Q c' x' h') : ∃ x'' h'', aux_sym_6738 Q c x'' h'' ∧ aux_sym_2934 x x'' := by
  obtain ⟨y, a, E, w, k, o⟩ := aux_mem_lem_1410 u
  obtain ⟨y', a', E', w', k', o'⟩ := aux_mem_lem_1410 v
  obtain ⟨γ, g, s, -⟩ := aux_lem_23561 h3 r (aux_lem_21268 w) (aux_lem_21268 w') k k' 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨x'', E'', h_step_39265, n⟩ := aux_exists_lem_35 (aux_lem_27498 g o) s
  obtain ⟨j, -, rfl⟩ := e.fld_1150.aux_sym_9570 3 3 c u.1 c' v.1 _ _ _ _ _ _ h_step_39265 o'
  exact ⟨x'', h' * j, aux_sym_4421 u.1 (by rwa [Matrix.mul_assoc]) k' h_step_39265, n⟩
theorem aux_lem_6074 {x} (u : aux_sym_6738 P c x h) (r : aux_sym_22 P Q) (v : aux_sym_6738 Q c x h) : Eq P Q := by
  obtain ⟨y, a, E, w, k, o⟩ := aux_mem_lem_1410 u
  obtain ⟨y', a', E', w', k', o'⟩ := aux_mem_lem_1410 v
  obtain ⟨γ, g, rfl, rfl⟩ := ((c.fr _ _ _ o).2.2 _ _).1 o'
  refine aux_lem_291 w (aux_lem_291 (aux_lem_26411 g rfl (eq_of_coprime_lem h3 fun M m c => ?_) ?_) (aux_lem_8412 w'))
  · obtain ⟨γ', g', s, t⟩ := aux_lem_23561 h3 r (aux_lem_21268 w) (aux_lem_21268 w') k k' M m c
    exact aux_lem_30736 (aux_lem_4726 t) (aux_lem_707 (fun _ => aux_lem_12701 k) (aux_sym_939 e c g' g s))
  · rw [complex_eq_lem_569]; exact Matrix.mul_assoc _ _ _
theorem aux_eq_lem_7999 (n : aux_sym_349 D p) (o : P.AuxNs149) (g : η ∈ aux_sym_8795 D p 3) (r : aux_sym_22 P (P.aux_decl_212 η)) : η = 1 := by
  obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
  refine eq_of_coprime_lem h3 fun M m c => ?_
  obtain ⟨γ, g', s, t⟩ := aux_lem_23561 h3 r u (u.aux_decl_212 η) k (aux_lem_15787 k g) M m c
  have := aux_lem_25963 (aux_iff_lem_890.1 k.2.2) (aux_lem_30736 (aux_lem_4726 t) (aux_lem_707 (fun _ => aux_lem_12701 k)
    (aux_sym_939 e c g' (one_mem _) (by rw [aux_sym_324]; exact s))))
  rwa [aux_eq_lem_11171, aux_eq_lem_7028, one_mul, ← mul_assoc, aux_eq_lem_16587 h3 k.1, one_mul] at this
omit h3
theorem ring_hom_exists_of_mvpoly_ideal_lem (aux_sym_7314 : auxDef_6781) (aux_sym_9957 : auxDef_8135) (e : Loc p) {m : ℕ} {R : Type} [CommRing R] (t : Fin m → R) (pad : AuxNs4262 p R)
    (aux_sym_4369 : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
      ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) (x : R →+* e.w.V) : ∃ x' : R →+* e.W, aux_sym_2934 x (e.ι.comp x') := by
  obtain ⟨⟨-, hϖ, aux_sym_4537⟩, aux_sym_9569, -, -, -, -, aux_sym_625, -⟩ := aux_sym_7314.2 p e
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have z : ∀ a b : e.w.V, IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ e.w.V.valuation (a - b : ℂ) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; rfl
  have s : Function.Surjective ρ := fun r => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, u⟩ := aux_sym_625 r
    exact ⟨a, ((z _ _).2 (e.aux_sym_117.2 u)).symm⟩
  have k : RingHom.ker ρ = Ideal.span {(p : e.W)} := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ s), aux_sym_4537]
    exact congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))
  let ι := RingHom.quotientKerEquivOfSurjective s
  let ξ := ι.symm.toRingHom.comp ((IsLocalRing.residue _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (ξ (t i))
  obtain ⟨x', ⟨u, -⟩, -⟩ := aux_sym_9957 p m R t pad aux_sym_4369 e.W _ (k ▸ aux_sym_9569.2) (k ▸ Ideal.mem_span_singleton_self _) ξ τ hτ
  exact ⟨x', fun f => (z _ _).1 (ι.symm_apply_eq.1 (RingHom.congr_fun u f).symm)⟩
omit [Fact p.Prime] in
theorem aux_sym_6537 (s : AuxStruct242) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
omit [Fact p.Prime] in
theorem aux_lem_23501 (e : Loc p) {c : ℕ} (l : c < p) : aux_sym_5566.AuxNs149 c e.w.V.toSubring := by
  have n : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.factorial_ne_zero
  obtain ⟨a, b, u⟩ := Nat.isCoprime_iff_coprime.2 (e.v.hp.1.coprime_iff_not_dvd.2 fun t => l.not_ge (e.v.hp.1.dvd_factorial.1 t))
  refine ⟨_, (e.w.V.valuation_le_one_iff _).1 ?_, inv_mul_cancel₀ n⟩
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n), ← not_lt]
  intro t
  have i : ∀ (a : ℤ) (z : ℂ), e.w.V.valuation z < 1 → e.w.V.valuation (a * z) < 1 := fun a z w => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((e.w.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le' w
  have := Valuation.map_add_lt _ (i a _ e.w.lt) (i b _ t)
  rw [show (a * p + b * c.factorial : ℂ) = 1 by exact_mod_cast u, map_one] at this
  exact lt_irrefl _ this
theorem aux_sym_27 (grp : auxDef_14198) (aux_sym_3660 : subringComplexDef_5) (aux_sym_7314 : auxDef_6781) (aux_sym_9957 : auxDef_8135) (aux_sym_2674 : ringHomDef_31) (fb : aux_sym_10213) (aux_sym_5282 : aux_sym_5566.subringDef_31) : auxDef_12687 := fun D C g aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, aux_sym_3660⟩ := aux_sym_3660 D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_2674⟩ := aux_sym_2674 D C g aux_sym_10991
  obtain ⟨aux_sym_10046, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨aux_sym_4544, -, aux_sym_5282⟩ := aux_sym_5282 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨aux_sym_10825, G2, aux_sym_8878, -⟩ := grp p e he (by omega)
  replace aux_sym_3660 := aux_sym_3660 p e he (by omega)
  replace aux_sym_2674 := aux_sym_2674 p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := of_coprime_lem_7 aux_sym_8878
  refine ⟨fun P o => ?_, fun P Q => ⟨aux_lem_8412, fun r => ⟨aux_lem_6399 h3 r, fun T t => t.elim (aux_lem_15017 h3 r) fun t => ?_,
    fun η => aux_lem_7399 h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => aux_exists_lem_293 h3 u (iff_of_ring_hom_lem_3.1 t),
      fun Q => aux_lem_6074 h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := aux_sym_5928 (u.aux_sym_6690 o.1)
    obtain ⟨F, v⟩ := aux_exists_lem_265 (P := (⟨y, a, (1 : aux_sym_5046 e.s.N ℂ) * E⟩ : aux_sym_3628 e)) u
    have t := aux_sym_4421 m v k w
    refine ⟨aux_lem_19898 u u k (aux_sym_7579.aux_sym_169 (u.aux_sym_6690 o.1)), ⟨F, c, x, t⟩, ?_, fun η => aux_eq_lem_7999 h3 n o⟩
    obtain ⟨x', aux_sym_8270⟩ := ring_hom_exists_of_mvpoly_ideal_lem aux_sym_7314 aux_sym_9957 e.toLoc c.t ⟨c.aux_sym_6746, c.aux_sym_7045⟩ c.aux_sym_4369 x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := aux_exists_lem_293 h3 t aux_sym_8270 ((1 : aux_sym_5046 e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := aux_sym_2674 3 c m
    obtain ⟨-, aux_sym_9569, -, aux_sym_4565, -⟩ := aux_sym_7314.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ aux_decl_168 (by omega) (aux_sym_6537 _) _ _ _ (ok φ l).1 _ e.ringHomDef_149 x' aux_sym_9569 aux_sym_4565
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((aux_sym_2935 p e.H e.μ e.W * g).map e.W.subtype)⁻¹, aux_lem_19898 (aux_lem_21268 s :) (aux_lem_21268 s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, aux_sym_2935, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, aux_lem_291 (aux_lem_8412 t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := aux_mem_lem_1410 u
    exact aux_lem_30891 h3 n u.1 (aux_lem_11999 w η) (aux_mem_lem_2510 k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := aux_exists_lem_365 h3 u r v
    exact ⟨x'', h'', s, iff_of_ring_hom_lem_3.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := aux_mem_lem_1410 u
  obtain ⟨y', a', E', w', k', o'⟩ := aux_mem_lem_1410 v
  obtain ⟨d, cd, α, hk, (rfl : y' = aux_sym_79 α y), (rfl : a' = aux_sym_4055 p α * (a * η)), f⟩ := aux_lem_291 (aux_lem_8412 (aux_lem_11999 w η)) w'
  obtain ⟨j, -, fl, t⟩ := of_coprime_lem_9 h3 u.1 v.1 cd hk o o'
  have aux_sym_5736 : ∀ k ∈ aux_sym_8795 D p 3, k ∈ e.aux_sym_6952 := fun k u => ⟨1, 1, k, u, aux_lem_5485, by rw [aux_eq_lem_7028, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [aux_eq_lem_8533, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (aux_sym_10825 e.aux_sym_6952 (.inl (.inr rfl))).2
  have s := (I _ (aux_sym_5736 a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, aux_sym_9570⟩ := (I _ (aux_sym_5736 _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, aux_eq_lem_4967 h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := aux_sym_9570 c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := aux_sym_3660 _ _ (aux_lem_5129 (aux_lem_33225 hk₀) hk) (by rwa [aux_eq_lem_7517, f₀, ← mul_assoc, aux_eq_lem_12667 hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.fld_1150.aux_sym_9570 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (aux_sym_5282 ⊤ ℂ e.w.V (aux_lem_23501 e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    eq_of_complex_lem_511 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [eq_of_complex_lem_511 o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← aux_eq_lem_12289,
        ← mul_assoc, aux_eq_lem_8832 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)

end aux_sym_6671.aux_sym_4504.A
