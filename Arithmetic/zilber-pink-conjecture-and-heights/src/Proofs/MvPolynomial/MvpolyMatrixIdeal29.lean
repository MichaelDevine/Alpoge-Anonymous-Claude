import Proofs.Matrix.MatrixDetIdealDefs3
import Proofs.Valuation.ValuationMvpolyMatrix6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 K A
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d M M' M'' : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q : aux_sym_3628 e} {α : aux_sym_5046 D.n ℚ} {η : aux_sym_5046 D.n (aux_sym_1633 p)}
  {a : AuxStruct121 e.w C e.s M} {b : AuxStruct121 e.w C e.s M'} {c c' : AuxStruct121 e.w C e.s 3} {h h' : aux_sym_5046 e.s.N ℂ} {φ : b.R →+* a.R} {Γ : aux_sym_5046 e.s.N a.R}

variable (e) in
abbrev aux_sym_3836 : aux_sym_5046 e.s.N e.w.V →+* aux_sym_5046 e.s.N ℂ := e.w.V.subtype.mapMatrix
variable (a) in
def aux_sym_78 : AuxStruct76 e.s.N e.s.m a.R := e.aux_sym_78 a (Classical.epsilon (AuxNs6498.Lift a))
theorem aux_sym_4565 (m : a ∈ e.𝒜 M) : AuxNs6498.Lift a (Classical.epsilon (AuxNs6498.Lift a)) := Classical.epsilon_spec (aux_exists_lem_184 e m)
theorem aux_decl_7 (m : a ∈ e.𝒜 M) : (aux_sym_78 a).AuxNs149 p e.H e.μ ⊤ := aux_lem_7800 e m (aux_sym_4565 m)
variable (e) in
structure aux_sym_2532 : Prop where
  K : ∀ Λ, AuxStruct224 p e.H e.μ Λ
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ x, (∃! G, aux_sym_7528 p e.H (aux_sym_78 a) e.ringHomDef_149 x G) ∧ ∀ G, aux_sym_7528 p e.H (aux_sym_78 a) e.ringHomDef_149 x G → aux_sym_1456 p e.H e.μ ⊤ G ∧
    ∀ x' G' Y, aux_sym_7528 p e.H (aux_sym_78 a) e.ringHomDef_149 x' G' → aux_sym_6522 e.H (aux_sym_78 a) (Ideal.span {(p : e.W)}) x x' Y → AuxNs4985 e.ringHomDef_149 G G' Y
  G : ∃ c, aux_sym_2949 e.H c ∧ IsUnit (c.factorial : e.W)
  aux_sym_7314 : auxDef_6781
  hk : ∀ (P : aux_sym_3628 e) c x h, aux_sym_6738 P c x h → ∀ η ∈ e.aux_sym_6952, (∃ c' x' h', aux_sym_6738 (P.aux_decl_212 η) c' x' h') ∧
    ∀ c' x' h', aux_sym_6738 (P.aux_decl_212 η) c' x' h' → ∃ k ∈ aux_sym_5566.G e.H ⊤ e.w.V.toSubring, AuxNs6441 e.H e.μ k ∧ h = h' * k
  aux_sym_2058 : ∀ P Q : aux_sym_3628 e, aux_sym_22 P Q → ∀ η ∈ aux_sym_2902 D p, aux_sym_22 (P.aux_decl_212 η) (Q.aux_decl_212 η)
theorem aux_sym_6527 (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (aux_sym_1524 : aux_sym_5566.auxDef_11238) (aux_sym_7314 : auxDef_6781) (red : auxDef_12687) : primeDef_117 fun e _ => aux_sym_2532 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_decl_203 ty nat aux_sym_7426 _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨aux_sym_10146, h3⟩ := aux_sym_3824 aux_sym_1524 g.hH.1
  obtain ⟨aux_sym_10046, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := aux_sym_7314.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242), fun M a m x => (h2 ⊤ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242) _ _ _ (aux_decl_7 m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨aux_sym_10146, h3, of_prime_lem_82 aux_decl_168 (by omega) w.2.1⟩, aux_sym_7314,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (a b φ Γ) in
structure aux_sym_9773 (α : aux_sym_5046 D.n ℚ) : Prop where
  aut : auxDef_3608 e.H ⊤ Γ
  aux_sym_2268 : aux_sym_696 e.toLoc (aux_sym_78 a) (aux_sym_78 b) φ Γ
  ul : AuxNs4682 p φ
  fb : ∀ x G G', aux_sym_7528 p e.H (aux_sym_78 a) e.ringHomDef_149 x G → aux_sym_7528 p e.H (aux_sym_78 b) e.ringHomDef_149 (x.comp φ) G' → AuxNs4985 e.ringHomDef_149 G G' (Γ.map x)
  on : ∀ x y E, a.aux_sym_7508 x y E → ∃ E', b.aux_sym_7508 (x.comp φ) (aux_sym_79 α y) E' ∧ E' * aux_decl_38 α = aux_sym_3836 e (Γ.map x) * E
theorem aux_sym_10726 {x x' y E E'} (u : a.aux_sym_7508 x y E) (v : a.aux_sym_7508 x' y E') (n : aux_sym_2934 x x') : x = x' :=
  ((a.aux_sym_8326 x y E u y).1 (aux_lem_31002 (aux_lem_8419 u))).unique ⟨⟨E, u⟩, aux_sym_2934.aux_sym_169⟩ ⟨⟨E', v⟩, n⟩
theorem aux_lem_433 {x x' : a.R →+* e.w.V} (n : aux_sym_2934 x x') : ∃ π : e.w.V, e.v.ν π < 1 ∧ π ∣ p ∧ AuxNs462 (Ideal.span {π}) x x' := by
  obtain ⟨f, hf, ht⟩ := a.aux_sym_4369
  letI := f.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin e.s.m) (ZMod p)) (a.R ⧸ Ideal.span {(p : a.R)}) := hf
  obtain ⟨k, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := MvPolynomial (Fin e.s.m) (ZMod p))
    (S := a.R ⧸ Ideal.span {(p : a.R)})).1 inferInstance
  choose r hr using fun i => Ideal.Quotient.mk_surjective (g (.X i))
  obtain ⟨π, c, d, d'⟩ := aux_sym_4537 (e := e.toLoc) p fun i => x' (Sum.elim a.t r i) - x (Sum.elim a.t r i)
  have z : ∀ y : a.R →+* e.w.V, ∀ s ∈ Ideal.span {(p : a.R)}, (Ideal.Quotient.mk (Ideal.span {π})).comp y s = 0 := fun y s m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.span_singleton_le_span_singleton.2 d (of_ring_hom_lem_25 y (Ideal.mem_map_of_mem y m)))
  have q : ∀ i, Ideal.Quotient.lift _ _ (z x') (Ideal.Quotient.mk _ (Sum.elim a.t r i)) =
      Ideal.Quotient.lift _ _ (z x) (Ideal.Quotient.mk _ (Sum.elim a.t r i)) := fun i =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (d' i))
  have : Ideal.Quotient.lift _ _ (z x') = Ideal.Quotient.lift _ _ (z x) := (RingHom.cancel_right (f := g.toRingHom) hg).1
    (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (RingHom.ext_zmod _ _) fun i => by
      have := q (.inl i)
      rwa [Sum.elim_inl, ← ht, show f (.X i) = g (.C (.X i)) from (g.commutes _).symm] at this) fun i => by
      have := q (.inr i)
      rwa [Sum.elim_inr, hr] at this)
  exact ⟨π, c.elim (fun u => by rw [u, aux_lem_102]; exact aux_decl_233 (e := e.toLoc)) fun ⟨i, u⟩ => u ▸ iff_of_ring_hom_lem_3.2 n _, d, fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))⟩
theorem aux_sym_6640 (P : aux_sym_3628 e) : P.aux_decl_212 1 = P := congrArg (aux_sym_3628.mk P.y · P.E) (mul_one _)
theorem aux_mem_lem_2575 : 1 ∈ e.aux_sym_6952 := ⟨1, 1, 1, aux_mem_lem_2615, aux_lem_5485, by rw [aux_eq_lem_7028, mul_one], fun _ _ _ _ _ _ =>
  ⟨1, one_mem _, by rw [aux_eq_lem_8533, Matrix.mul_one, Matrix.one_mul]⟩⟩
theorem aux_mem_lem_378 (m : η ∈ e.aux_sym_6952) : η ∈ aux_sym_2902 D p := let ⟨_, _, _, k, u, v, _⟩ := m; v ▸ aux_mem_lem_2510 (aux_mem_lem_2260 u) k.1
theorem aux_mem_lem_953 (h3 : 3 < p) (u : aux_sym_10430 D D d α) (k : η ∈ aux_sym_8795 D p (3 * (d * d))) : aux_sym_4055 p α * (η * aux_sym_4055 p α⁻¹) ∈ aux_sym_8795 D p 3 := by
  have s : ∀ κ ∈ aux_sym_8795 D p (3 * (d * d)), normDef_41 3 (aux_sym_4055 p α * (κ * aux_sym_4055 p α⁻¹)) 1 := fun κ k => by
    have := of_norm_lem_9 u.1 u.1 (fun _ => norm_lem_6 u) (fun _ => norm_lem_6 (aux_lem_33225 u)) k.2.1
    rwa [one_mul, aux_eq_lem_12394 u] at this
  refine ⟨aux_mem_lem_2510 (aux_mem_lem_2260 u) (aux_mem_lem_2510 k.1 (aux_mem_lem_2260 (aux_lem_33225 u))), s _ k, aux_iff_lem_890.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, aux_eq_lem_13502 u, inv_eq_right_inv (aux_eq_lem_12667 u), mul_assoc]
  exact (aux_sym_2605.1 (s _ (aux_lem_17792 h3 k)) q).aux_lem_16179 (aux_sym_10707 q 3) aux_lem_23791

variable (E : aux_sym_2532 e)
include E
theorem aux_sym_2532.aux_lem_226 : 3 < p := (E.K ⊤).hp.2
theorem aux_sym_2532.v : AuxNs4262 p e.w.V := (E.aux_sym_7314.2 p e.toLoc).2.2.1
theorem aux_sym_2532.aux_decl_88 : AuxNs4262 p e.W := (E.aux_sym_7314.2 p e.toLoc).2.1
theorem aux_sym_2532.aux_decl_266 : aux_sym_6279 p (Ideal.span {(p : e.W)}) p := ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 E.aux_decl_88
theorem aux_sym_2532.aux_sym_4537 : IsLocalRing.maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, h⟩ := (E.aux_sym_7314.2 p e.toLoc).1.2; h.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem aux_sym_2532.aux_lem_87 {R : Type} [CommRing R] {x x' : R →+* e.W} (n : aux_sym_2934 (e.ι.comp x) (e.ι.comp x')) : AuxNs462 (Ideal.span {(p : e.W)}) x x' :=
  fun f => E.aux_sym_4537 ▸ fun u => (iff_of_ring_hom_lem_3.2 n f).not_ge ((map_one e.v.ν).ge.trans (aux_iff_lem_35.1 ((map_sub e.ι _ _ ▸ u.map e.ι :).dvd (a := 1))))
theorem aux_sym_2532.t {R : Type} [CommRing R] {m : ℕ} {a : AuxStruct76 e.s.N m R} {x x' : R →+* e.W} {Y} (y : aux_sym_6522 e.H a (Ideal.span {(p : e.W)}) x x' Y) :
    T e.toLoc a (e.ι.comp x) (e.ι.comp x') (Y.map e.ι) := ⟨p, aux_lem_27631 E.aux_lem_226, of_ring_hom_lem_90 _ y (of_ring_hom_lem_25 _)⟩
theorem aux_sym_2532.aux_sym_294 (m : a ∈ e.𝒜 M) {ψ} (f : AuxNs6498.Lift a ψ) {x G} : aux_sym_7528 p e.H (e.aux_sym_78 a ψ) e.ringHomDef_149 x G ↔ aux_sym_7528 p e.H (aux_sym_78 a) e.ringHomDef_149 x G :=
  have l := (E.aux_sym_7314.2 p e.toLoc).2.2.2.1
  ⟨of_ring_hom_lem_70 e (E.K ⊤) m f (aux_sym_4565 m) E.aux_decl_88 l, of_ring_hom_lem_70 e (E.K ⊤) m (aux_sym_4565 m) f E.aux_decl_88 l⟩
theorem aux_sym_2532.aux_sym_7136 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (l : 3 ∣ M) {g} (c : d.Coprime p) (u : aux_sym_10430 D D d α) (o : AuxNs6498.Over a b φ g α) :
    aux_sym_9773 a b φ g.1 α := by
  have aux_sym_1524 : auxDef_3608 e.H ⊤ g.1 := ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩
  have fl : ∀ i, derivationRingHomSumDef e.H (aux_sym_78 a) (aux_sym_78 b) (a.d i) (RingHom.id _) φ g.1 := fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q
  have aux_sym_2268 : aux_sym_696 e.toLoc (aux_sym_78 a) (aux_sym_78 b) φ g.1 := fun A _ => (E.K ⊤).nat _ _ _ (aux_decl_7 m) A _ _ _ ⊤ φ _ (aux_decl_7 m') fl
  refine ⟨aux_sym_1524, aux_sym_2268, fun A _ I π x y d => (E.K ⊤).aux_lem_15459 (aux_decl_7 m) d (aux_decl_7 m') aux_sym_1524 (fun i j t => o.2.1 i j (by
    have := e.hH.2.2 i; have := e.hH.2.2 j; rw [Fin.lt_def]; omega)) fl x y, fun x G G' f f' => ?_, fun x y F k => ?_⟩
  · obtain ⟨ψ, p1, p2, aux_sym_838⟩ := e.fld_1150.nat M M' a m b m' φ g α d c u o _ (aux_sym_4565 m')
    obtain ⟨Y, y, rfl⟩ := (E.aux_sym_294 m p1).2 f
    obtain ⟨Y', y', rfl⟩ := f'
    have := aux_sym_2268 _ _ _ (x.comp ψ) (e.ringHomDef_149.comp x) Y Y' E.aux_decl_266 y.1 (aux_lem_27110 y _ _) (by
      rw [show (x.comp ψ).comp φ = _ from congrArg x.comp p2]; exact y')
    refine (mul_assoc _ _ _).trans ((congrArg (Y' * ·) ((map_mul x.mapMatrix _ _).symm.trans ((congrArg x.mapMatrix aux_sym_838).trans
      (map_mul _ _ _)))).trans ?_)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) this).trans (mul_assoc _ _ _))
  · obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y F k
    rw [aux_sym_9219 E.aux_lem_226 l u k, Nat.cast_one, one_smul] at w
    exact ⟨F', u', w⟩
theorem aux_sym_2532.comp {c : AuxStruct121 e.w C e.s M''} {φ' Γ'} (m : b ∈ e.𝒜 M') (o : aux_sym_9773 a b φ Γ 1) (o' : aux_sym_9773 b c φ' Γ' α) :
    aux_sym_9773 a c (φ.comp φ') (Γ'.map φ * Γ) α := by
  have q : ∀ {A : Type} [CommRing A] (x : a.R →+* A), (Γ'.map φ * Γ).map x = Γ'.map (x.comp φ) * Γ.map x := fun _ => Matrix.map_mul
  refine ⟨aux_lem_31527 (of_ring_hom_lem_48 o'.aut φ) o.aut, fun A _ I π x x' Y Y' d n y y' => ?_, fun A _ I π x y d n => ?_, fun x G G' f f' => ?_,
    fun x y F k => ?_⟩
  · obtain ⟨Z, z, -⟩ := ((E.K ⊤).ty _ _ _ (aux_decl_7 m) A I π (x.comp φ) (x'.comp φ) d fun f => n (φ f)).1
    rw [q, q, ← mul_assoc, o'.aux_sym_2268 A I π _ _ Z Y' d (fun f => n (φ f)) z y', mul_assoc, o.aux_sym_2268 A I π x x' Y Z d n y z, mul_assoc]
  · obtain ⟨z, aux_sym_7014, rfl⟩ := o'.ul A I π (x.comp φ) y d n
    obtain ⟨w, aux_sym_3055, rfl⟩ := o.ul A I π x z d aux_sym_7014
    exact ⟨w, aux_sym_3055, rfl⟩
  · obtain ⟨Z, z, -⟩ := (E.fb _ b m (x.comp φ)).1
    rw [AuxNs4985, q, ← mul_assoc, o'.fb _ Z G' z f', mul_assoc, o.fb x G Z f z, Matrix.map_mul, mul_assoc]
  · obtain ⟨F', u, w⟩ := o.on x y F k
    rw [aux_lem_7875] at u
    obtain ⟨F'', u', w'⟩ := o'.on _ y F' u
    exact ⟨F'', u', by rw [w', q, map_mul, Matrix.mul_assoc, ← w, aux_eq_lem_8533, Matrix.mul_one]⟩
theorem aux_sym_2532.inj (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : aux_sym_9773 a b φ Γ α) {x x' : a.R →+* e.w.V} (n : aux_sym_2934 x x')
    (z : x.comp φ = x'.comp φ) : x = x' :=
  let ⟨_, u, v, w⟩ := aux_lem_433 n; aux_sym_10933.inj E.v (E.K ⊤) (aux_decl_7 m) (aux_decl_7 m') o.ul u v w z
theorem aux_sym_2532.eq_of_ring_hom_lem_168 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : aux_sym_9773 a b φ Γ α) {z : a.R →+* e.w.V} {x} (u : z.comp φ = e.ι.comp x) :
    ∃ w, z = e.ι.comp w ∧ w.comp φ = x := by
  obtain ⟨y, n⟩ := ring_hom_exists_of_mvpoly_ideal_lem E.aux_sym_7314 MvpolyMatrixNs36.aux_sym_9957 e.toLoc a.t ⟨a.aux_sym_6746, a.aux_sym_7045⟩ a.aux_sym_4369 z
  obtain ⟨w, aux_sym_3055, rfl⟩ := o.ul _ _ _ y x E.aux_decl_266 (aux_lem_33138 (E.aux_lem_87 (u ▸ fun f => n (φ f))))
  exact ⟨w, E.inj m m' o ((n.aux_decl_419 aux_sym_2934.aux_sym_169).aux_decl_419 (iff_of_ring_hom_lem_3.1 (lt_of_ideal_lem_2 (aux_lem_27631 E.aux_lem_226).aux_sym_117 fun f =>
    of_ring_hom_lem_25 e.ι (map_sub e.ι _ _ ▸ Ideal.mem_map_of_mem e.ι (aux_sym_3055 f) :)))) u, rfl⟩
theorem aux_sym_2532.aux_sym_4737 {x x'} (u : aux_sym_6738 P c x h) (v : aux_sym_6738 P c x' h') (n : aux_sym_2934 x x') : x = x' ∧ h = h' := by
  obtain ⟨y, a, F, w, k, o⟩ := aux_mem_lem_1410 u
  obtain ⟨y', a', F', w', k', o'⟩ := aux_mem_lem_1410 v
  obtain ⟨d, cd, α, hk, t1, t2, aux_sym_9222⟩ := aux_lem_291 (aux_lem_8412 w) w'
  obtain ⟨γ, g, rfl⟩ := aux_lem_24660 hk cd three_pos (aux_sym_10146 E.aux_lem_226) (aux_mem_lem_1592 E.aux_lem_226 k ((show a' = _ from t2) ▸ k'))
  have aux_sym_6212 := aux_lem_19496 g (show c.aux_sym_7508 x' (aux_sym_47 γ y) F' from aux_eq_lem_2869 γ y ▸ (show y' = _ from t1) ▸ o')
  obtain rfl := aux_sym_10726 o aux_sym_6212 n
  exact ⟨rfl, eq_of_complex_lem_511 o (by
    rw [← show h' * (F' * aux_decl_38 (aux_sym_5088 γ)) = h * F from (Matrix.mul_assoc _ _ _).symm.trans aux_sym_9222, ← aux_sym_9219 E.aux_lem_226 dvd_rfl o aux_sym_6212])⟩
theorem aux_sym_2532.aux_sym_1028 {x x'} (u : aux_sym_6738 P c x h) (u' : aux_sym_6738 (P.aux_decl_212 η) c' x' h') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z φ φ' Γ Γ' α, aux_sym_9773 a c φ Γ 1 ∧
    aux_sym_9773 a c' φ' Γ' α ∧ RingHom.comp z φ = x ∧ RingHom.comp z φ' = x' ∧ h * aux_sym_3836 e (Γ.map z) = h' * aux_sym_3836 e (Γ'.map z) ∧ ∀ Q z' k k', aux_sym_22 Q P →
      aux_sym_2934 z z' → aux_sym_6738 Q c (z'.comp φ) k → k * aux_sym_3836 e (Γ.map z') = k' * aux_sym_3836 e (Γ'.map z') → aux_sym_6738 (Q.aux_decl_212 η) c' (z'.comp φ') k' := by
  have h3 := E.aux_lem_226
  obtain ⟨y, a₀, F, w, aux_sym_5270, o⟩ := aux_mem_lem_1410 u
  obtain ⟨y', a', F', w', aux_sym_5336, o'⟩ := aux_mem_lem_1410 u'
  obtain ⟨d, cd, β, hk, (rfl : y' = aux_sym_79 β y), (rfl : a' = aux_sym_4055 p β * (a₀ * η)), (t : h' * F' * aux_decl_38 β = h * F)⟩ :=
    aux_lem_291 (aux_lem_8412 (aux_lem_11999 w η)) w'
  have X := aux_mem_lem_249 (aux_lem_8419 o)
  have c1 := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  obtain ⟨a, aux_sym_9440, ξ, φ, g, ⟨G, s⟩, rfl, v⟩ := e.fld_1150.aux_sym_6318 1 d β y c' u'.1 x' F' c1 cd hk X o'
  obtain ⟨b, aux_sym_9404, aux_sym_444, φ', g', ⟨G', s'⟩, rfl, v'⟩ := e.fld_1150.aux_sym_6318 1 d 1 y c u.1 x F c1 cd (aux_lem_3587 hk.1) X ((aux_lem_7875 y).symm ▸ o)
  obtain ⟨f, aux_sym_2417, ψ, ψ', j, j', z, r, r', rfl, rfl, G'', s''⟩ := e.fld_1150.meet _ a aux_sym_9440 b aux_sym_9404 ξ aux_sym_444 y G G' s s'
  have aux_sym_9003 := E.comp aux_sym_9404 (E.aux_sym_7136 aux_sym_2417 aux_sym_9404 l c1 aux_lem_5485 r') (E.aux_sym_7136 aux_sym_9404 u.1 l c1 aux_lem_5485 v')
  have aux_sym_6212 := E.comp aux_sym_9440 (E.aux_sym_7136 aux_sym_2417 aux_sym_9440 l c1 aux_lem_5485 r) (E.aux_sym_7136 aux_sym_9440 u'.1 l cd hk v)
  refine ⟨_, f, aux_sym_2417, z, _, _, _, _, β, aux_sym_9003, aux_sym_6212, rfl, rfl, ?_, fun Q z' k k' R n q t' => ?_⟩
  · obtain ⟨aux_sym_5369, p1, aux_sym_1323⟩ := aux_sym_9003.on z y _ s''
    obtain ⟨aux_sym_4354, p2, aux_sym_1492⟩ := aux_sym_6212.on z y _ s''
    rw [aux_lem_7875] at p1
    refine eq_of_complex_lem_511 s'' ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← aux_sym_1323, ← aux_sym_1492, aux_eq_lem_8533, Matrix.mul_one, aux_sym_9219 h3 dvd_rfl p1 o, aux_sym_9219 h3 dvd_rfl p2 o',
      ← Matrix.mul_assoc, t]
  obtain ⟨y₁, a₁, F₁, w₁, k₁, o₁⟩ := aux_mem_lem_1410 q
  obtain ⟨γ, g, sp, cg⟩ := aux_lem_23561 h3 R (aux_lem_21268 w₁) (aux_lem_21268 w) k₁ aux_sym_5270 (d ^ 2) (pow_pos hk.1 2) (cd.pow_left 2)
  obtain ⟨h_step_48239, G₁, s₁, n'⟩ := aux_exists_lem_35 s'' (aux_lem_32588 sp)
  obtain ⟨aux_sym_5369, p1, aux_sym_1323⟩ := aux_sym_9003.on h_step_48239 _ _ s₁
  obtain ⟨aux_sym_4354, p2, aux_sym_1492⟩ := aux_sym_6212.on h_step_48239 _ _ s₁
  rw [aux_lem_7875] at p1
  obtain rfl := E.inj aux_sym_2417 u.1 aux_sym_9003 (n'.aux_decl_419 n) (aux_sym_10726 p1 (aux_lem_27498 g o₁) fun f => n'.aux_decl_419 n _)
  have κ := aux_lem_15787 (aux_lem_15787 (aux_mem_lem_1566 h3 (aux_mem_lem_2415 g)) k₁) (aux_lem_17792 h3 aux_sym_5270)
  refine aux_sym_4421 u'.1 (aux_lem_291 (aux_lem_11999 w₁ η) ⟨_, cd.mul_left c1, _, aux_lem_5129 hk (aux_lem_11085 g), by rw [aux_lem_12298, aux_eq_lem_2869]; rfl, ?_, ?_⟩)
    (aux_lem_15787 (aux_mem_lem_953 h3 hk ⟨κ.1, sq d ▸ aux_eq_lem_4967 h3 aux_sym_5270.1 ▸ aux_lem_707 (aux_iff_lem_890.1 aux_sym_5270.2.2) cg, κ.2.2⟩) aux_sym_5336) p2
  · change _ * _ = _ * (a₁ * η)
    simp only [aux_eq_lem_7517, mul_assoc]
    rw [← mul_assoc _ (aux_sym_4055 p β), aux_eq_lem_12667 hk, one_mul, ← mul_assoc _ a₀, aux_eq_lem_16587 h3 aux_sym_5270.1, one_mul]
  · change k' * aux_sym_4354 * _ = k * F₁
    rw [aux_eq_lem_12289, ← Matrix.mul_assoc, Matrix.mul_assoc k', aux_sym_1492, ← Matrix.mul_assoc k', ← t', Matrix.mul_assoc k, ← aux_sym_1323, aux_eq_lem_8533, Matrix.mul_one,
      aux_sym_9219 h3 dvd_rfl p1 (aux_lem_27498 g o₁), Matrix.mul_assoc, Matrix.mul_assoc, ← aux_lem_692, aux_eq_lem_10626 (aux_lem_11085 g), Matrix.mul_one]

end aux_sym_6671.aux_sym_4504.aux_sym_10933
