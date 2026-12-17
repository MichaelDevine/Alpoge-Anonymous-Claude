import Proofs.MvPolynomial.MvpolyMatrixIdealEq7
import Proofs.Derivation.DerivationMatrixSubmodule4
import Proofs.Derivation.DerivationMatrixSubmodule5
import Proofs.Matrix.MatrixLinearMapLocalRing2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
theorem aux_lt_lem_938 {Q : ∀ {n l : ℕ}, aux_sym_7836.AuxNs4060 n l → ℕ → aux_sym_5566.AuxStruct24 l → Prop} (h : aux_sym_5566.AuxNs366 Q) : aux_sym_9184 fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem aux_sym_4258 {Q : ∀ (_ : ℕ) {n l : ℕ}, aux_sym_7836.AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop} (h : auxDef_4276 Q) :
    aux_sym_9184 fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := (aux_lt_lem_938 h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ aux_decl_168 l (aux_sym_9586 e.toAuxStruct242)⟩
theorem aux_sym_7206 {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : auxDef_3532 Q) : aux_sym_9184 fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h g.toAuxStruct242; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem exists_of_prime_lem_13 {Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop} (h : primeDef_117 Q) : aux_sym_9184 fun e => ∃ c, Q e c :=
  fun D C g s => let ⟨c, h0, u⟩ := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
variable (e) in
structure AuxStruct224 : Prop where
  k : aux_sym_10933.AuxStruct224 p e.H e.μ ⊤
  fb : ∀ m (R : Type) [CommRing R] (a : AuxStruct76 _ m R), a.AuxNs149 p e.H e.μ ⊤ → derivationIdealRingHomDef_6 p e.H e.μ ⊤ a
  aux_sym_7314 : auxDef_6781
  rel : ∀ (F : Type) [CommRing F] (A : Subring F) (j : e.W →+* F), (∀ w, j w ∈ A) → ∀ g ∈ aux_sym_5566.G e.H ⊤ A,
    Lie.AuxNs120 e.H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ aux_sym_5566.G e.H ⊤ A, g * g' = 1
theorem aux_sym_7252 (w : auxDef_6781) {c : ℕ} (l : c < p) {F : Type} [CommRing F] {A : Subring F} (j : e.W →+* F) (h : ∀ w, j w ∈ A) : aux_sym_5566.AuxNs149 c A := by
  obtain ⟨a, b, t⟩ : IsCoprime (c.factorial : e.W) p := Nat.Coprime.cast (aux_decl_168.coprime_factorial_of_lt l).symm
  obtain ⟨u, s⟩ := (isUnit_of_mul_isUnit_right (aux_sym_10933.aux_sym_5020 (z := a * c.factorial) (w.2 p e.toLoc).2.1.2
    (Ideal.mem_span_singleton'.2 ⟨-b, by linear_combination -t⟩))).exists_left_inv
  exact ⟨j u, h u, by simpa using congrArg j s⟩
theorem aux_decl_203 (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (w : auxDef_6781) : aux_sym_9184 AuxStruct224 := ((aux_sym_4258 (aux_sym_10933.aux_decl_203 ty nat aux_sym_7426)).aux_decl_400 ((aux_sym_4258 fb).aux_decl_400
  (aux_lt_lem_938 aux_sym_5566.AuxNs1677))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (aux_sym_7252 w l j h)).2.1⟩
variable {L L' d : ℕ} {a : AuxStruct121 e.w 𝒞 e.s L} {b : AuxStruct121 e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : aux_sym_5046 e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : aux_sym_5046 D.n ℚ}
theorem aux_lem_3969 {φ₀} (h : aux_sym_6522 e.H (e.aux_sym_78 a φ₀) I x x' Y) : idealRingHomDef_20 a I x x' Y := fun _ => aux_sym_10933.aux_lem_27110 h _ _
theorem of_ideal_ring_hom_lem_7 (h : idealRingHomDef_20 a I x x' Y) (τ : A →+* B) {J : Ideal B} (l : I ≤ J.comap τ) : idealRingHomDef_20 a J (τ.comp x) (τ.comp x') (Y.map τ) :=
  fun φ => of_ring_hom_lem_90 (h φ) τ l
theorem aux_iff_lem_1770 : ringHomDef_135 a φ G x k ↔ auxDef_3608 e.H ⊤ k ∧ AuxNs6441 e.H e.μ k ∧ ∃ G₁, AuxNs3051 e a φ x G₁ ∧ AuxNs4985 φ G₁ G k :=
  ⟨fun ⟨φ₀, l, u, v, G₁, w, z⟩ => ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩, fun ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩ => ⟨φ₀, l, u, v, G₁, w, z⟩⟩
theorem of_ring_hom_lem_209 (h : ringHomDef_135 a φ G x k) (τ : A →+* B) {ψ : B →+* B} (t : ψ.comp τ = τ.comp φ) :
    ringHomDef_135 a ψ (G.map τ) (τ.comp x) (k.map τ) := let ⟨φ₀, l, u⟩ := h; ⟨φ₀, l, of_ring_hom_lem_96 u τ t⟩
theorem aux_sym_3308 (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : e.v.ν u.1 ≤ e.v.ν v.1) : v ∣ u :=
  have z : v.1 ≠ 0 := fun t => z (Subtype.ext t)
  ⟨⟨u.1 / v.1, (e.aux_sym_3482 _).2 (by rw [map_div₀]; exact div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem aux_lem_28916 (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : u ∈ maximalIdeal _) : ∃ k, Ideal.span {u} ^ k ≤ Ideal.span {v} := by
  obtain ⟨k, t⟩ := exists_pow_lt_of_lt_one (e.v.ν.pos fun t => z (Subtype.ext t)) ((aux_sym_4537 e u).1 h)
  exact ⟨k, by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]; exact aux_sym_3308 e z (by simpa using t.le)⟩
theorem aux_mem_lem_1844 (e : Loc p) : (p : e.w.V) ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 e.w.lt
theorem aux_sym_6819 {x x' : a.R →+* e.w.V} (m : AuxNs462 (maximalIdeal _) x x') :
    ∃ ϖ ∈ maximalIdeal e.w.V, (p : e.w.V) ∈ Ideal.span {ϖ} ∧ AuxNs462 (Ideal.span {ϖ}) x x' := by
  classical
  obtain ⟨f, h, -⟩ := a.aux_sym_4369
  have t : ((f.comp MvPolynomial.C).comp (Int.castRingHom (ZMod p))).FiniteType := (RingHom.FiniteType.comp
    (.of_finitePresentation ((RingHom.etale_iff_formallyUnramified_and_smooth f).1 h).2.finitePresentation)
    (RingHom.finiteType_algebraMap.2 inferInstance)).comp (.of_surjective _ (ZMod.ringHom_surjective _))
  rw [Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), RingHom.finiteType_algebraMap] at t
  obtain ⟨s, hs⟩ := t.1
  choose u hu using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : a.R)})
  let T : Finset e.w.V := insert (p : e.w.V) (s.image fun r => x' (u r) - x (u r))
  obtain ⟨ϖ, w⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (T : Set e.w.V)) ⟨T, rfl⟩
  have w : ∀ v ∈ T, v ∈ Ideal.span {ϖ} := fun v h => w.le (Ideal.subset_span h)
  have aux_sym_9569 := w p (Finset.mem_insert_self _ _)
  refine ⟨ϖ, (Ideal.span_le (s := T)).2 (fun v h => ?_) (‹_ = Submodule.span _ {ϖ}›.ge (Submodule.mem_span_singleton_self _)), aux_sym_9569, fun r => ?_⟩
  · obtain rfl | h := Finset.mem_insert.1 h
    · exact aux_mem_lem_1844 _
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h; exact m _
  let q : ∀ x : a.R →+* e.w.V, a.R ⧸ Ideal.span {(p : a.R)} →+* e.w.V ⧸ Ideal.span {ϖ} := fun x =>
    Ideal.quotientMap _ x (ideal_comap_le_of_ring_hom_lem x (map_natCast x p ▸ aux_sym_9569))
  have : (q x').toIntAlgHom = (q x).toIntAlgHom := AlgHom.ext_of_adjoin_eq_top hs fun r h => by
    rw [← hu r]; exact Ideal.Quotient.eq.2 (w _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ r))
namespace AuxStruct224
variable (κ : AuxStruct224 e)
include κ
theorem aux_lem_226 : 3 < p := κ.k.hp.2
theorem aux_decl_266 (P : AuxNs4262 p A) : aux_sym_6279 p (Ideal.span {(p : A)}) p := aux_sym_10933.ideal_of_prime_lem_6 aux_decl_168 κ.aux_lem_226 P
theorem aux_sym_1573 (P : AuxNs4262 p A) : AuxStruct77 e.H e.μ A := κ.k.aux_sym_1573 A _ P.2 (Ideal.mem_span_singleton_self _)
theorem aux_sym_5994 : AuxNs4262 p e.W := (κ.aux_sym_7314.2 p e.toLoc).2.1
theorem aux_sym_3329 : Lift p e.ringHomDef_149 := (κ.aux_sym_7314.2 p e.toLoc).2.2.2.1
theorem ideal_eq_lem_64 : maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, t⟩ := (κ.aux_sym_7314.2 p e.toLoc).1.2; t.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem aux_sym_158 : (maximalIdeal e.w.V).comap e.ι = Ideal.span {(p : e.W)} :=
  ((κ.ideal_eq_lem_64 ▸ maximalIdeal.isMaximal e.W).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
    (ideal_comap_le_of_ring_hom_lem _ (map_natCast e.ι p ▸ aux_mem_lem_1844 _))).symm
theorem aux_sym_8570 {g : aux_sym_5046 e.s.N e.K} (h : g ∈ aux_sym_5566.G e.H ⊤ ⊤) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', u, v⟩ := κ.rel _ ⊤ e.W.subtype (fun _ => trivial) g h
  rw [inv_eq_right_inv v]; exact ⟨v, mul_eq_one_comm.1 v, u⟩
theorem aux_sym_3884 {g : aux_sym_5046 e.s.N e.K} (h : g ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring) :
    g⁻¹ ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring ∧ ∃ k : aux_sym_5046 e.s.N e.W, k.map e.W.subtype = g ∧ auxDef_3608 e.H ⊤ k := by
  obtain ⟨s, t, g', u, v⟩ := κ.rel _ _ e.W.subtype (fun w => w.2) g h
  have t' := (κ.rel _ _ e.W.subtype (fun w => w.2) g' u).2.1
  have i : Function.Injective fun M : aux_sym_5046 e.s.N e.W => M.map e.W.subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨inv_eq_right_inv v ▸ u, of fun i j => ⟨_, t i j⟩, rfl, ⟨.of_mul_eq_one (of fun i j => ⟨_, t' i j⟩) (i
    (Matrix.map_mul.trans (v.trans (Matrix.map_one _ rfl rfl).symm))), fun z => i ?_⟩, fun _ _ _ => trivial⟩
  simp only [Matrix.map_mul, ← aux_eq_lem_10227, ← aux_eq_lem_1058]
  exact s.2 _
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : aux_sym_6279 p I π) (m : AuxNs462 (Ideal.span {π}) x x')
include P m
theorem aux_exists_lem_380 : ∃ Y, idealRingHomDef_20 a I x x' Y :=
  let ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha; (κ.k.ty _ _ _ (aux_sym_10933.aux_lem_7800 e ha l) A I π x x' P m).1.exists.imp fun _ => aux_lem_3969
theorem aux_eq_lem_14547 (h : idealRingHomDef_20 a I x x' Y) (h' : idealRingHomDef_20 a I x x' Y') : Y = Y' :=
  let ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha; (κ.k.ty _ _ _ (aux_sym_10933.aux_lem_7800 e ha l) A I π x x' P m).1.unique (h _) (h' _)
theorem aux_lem_20795 (h : idealRingHomDef_20 a I x x' Y) : auxDef_3608 e.H ⊤ Y ∧ aux_sym_5566.idealDef_9 (Ideal.span {π}) Y 1 :=
  let ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha; ((κ.k.ty _ _ _ (aux_sym_10933.aux_lem_7800 e ha l) A I π x x' P m).2 Y (h _)).imp_right (·.1)
theorem of_ideal_lem_26 (h : idealRingHomDef_20 a I x x' Y) (m' : AuxNs462 (Ideal.span {π}) x' x'') (h' : idealRingHomDef_20 a I x' x'' Y') : idealRingHomDef_20 a I x x'' (Y' * Y) :=
  let ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha; aux_lem_3969 (((κ.k.ty _ _ _ (aux_sym_10933.aux_lem_7800 e ha l) A I π x x' P m).2 Y (h _)).2.2.2 _ _ m' (h' _))
theorem aux_sym_2534 (h : idealRingHomDef_20 a I x x' Y) (f : AuxNs6441 e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha
  obtain rfl := κ.k.aux_sym_2534 (aux_sym_10933.aux_lem_7800 e ha l) P m (h _) f
  exact ⟨rfl, κ.aux_eq_lem_14547 ha P m h (aux_lem_3969 (κ.k.aux_sym_62 (aux_sym_10933.aux_lem_7800 e ha l) P x))⟩
theorem aux_sym_2745 {c} (h : ∀ i, a.d i c = 0) : x c = x' c := by
  obtain ⟨φ, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha
  have o := aux_sym_10933.aux_lem_7800 e ha l
  obtain ⟨Y, t⟩ := κ.aux_exists_lem_380 ha P m
  obtain z | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin e.s.N)
  · rw [(κ.aux_sym_2534 ha P m t fun i => z.elim i).1]
  have := κ.k.nat _ _ _ o A _ _ _ ⊤ (.id _) (scalar _ c) o (fun i => by
    have : (scalar (Fin e.s.N) c).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c, h]
    exact (congrArg (· + _) this).trans ((zero_add _).trans (scalar_commute c (fun _ => .all _ _) _).eq)) I π x x' Y Y P m (t φ) (t φ)
  rw [scalar_apply, diagonal_map (map_zero _), diagonal_map (map_zero _), ← scalar_apply, ← scalar_apply,
    ← (scalar_commute _ (fun _ => .all _ _) _).eq, (κ.aux_lem_20795 ha P m t).1.1.1.mul_left_inj] at this
  simpa using congrFun₂ this i i
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem aux_sym_121 (h : idealRingHomDef_20 a I x x' Y) (h' : idealRingHomDef_20 b I (x.comp η) (x'.comp η) Y') : Y' * g.1.map x = g.1.map x' * Y :=
  let ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha; let ⟨_, l'⟩ := aux_sym_10933.aux_exists_lem_184 e hb
  κ.k.nat _ _ _ (aux_sym_10933.aux_lem_7800 e ha l) A _ _ _ ⊤ η g.1 (aux_sym_10933.aux_lem_7800 e hb l') (aux_lem_28487 o _ _) I π x x' Y Y' P m (h _) (h' _)
theorem aux_lem_24223 (h : idealRingHomDef_20 a I x x' Y) : idealRingHomDef_20 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x) := by
  obtain ⟨Y', t⟩ := κ.aux_exists_lem_380 hb P (of_ring_hom_lem_141 m η)
  rwa [← κ.aux_sym_121 ha P m hb o h t, mul_assoc, eq_of_ring_hom_lem_160, mul_one]
omit m in
theorem aux_lem_15459 {y} (m : AuxNs462 (Ideal.span {π}) (x.comp η) y) : ∃ x', AuxNs462 (Ideal.span {π}) x x' ∧ x'.comp η = y :=
  let ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha; let ⟨_, l'⟩ := aux_sym_10933.aux_exists_lem_184 e hb
  κ.k.aux_lem_15459 (aux_sym_10933.aux_lem_7800 e ha l) P (aux_sym_10933.aux_lem_7800 e hb l') (aux_lem_6248 o) (aux_lem_21437 o) (aux_lem_28487 o _ _) x y m
end
section
variable (P : AuxNs4262 p A) (l : Lift p φ)
include P l
theorem exists_of_ring_hom_lem_8 (x : a.R →+* A) : ∃ G, AuxNs3051 e a φ x G :=
  let ⟨φ₀, u⟩ := aux_sym_10933.aux_exists_lem_184 e ha; (κ.fb _ _ _ (aux_sym_10933.aux_lem_7800 e ha u) A φ x P l).1.exists.imp fun _ h => ⟨φ₀, u, h⟩
theorem aux_lem_26778 (h : AuxNs3051 e a φ x G) {φ₀} (u : AuxNs6498.Lift a φ₀) : aux_sym_7528 p e.H (e.aux_sym_78 a φ₀) φ x G :=
  let ⟨_, v, w⟩ := h; aux_sym_10933.of_ring_hom_lem_70 e κ.k ha v u P l w
theorem aux_lem_24327 (h : AuxNs3051 e a φ x G) : aux_sym_1456 p e.H e.μ ⊤ G := let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (aux_sym_10933.aux_lem_7800 e ha v) A φ x P l).2 G w).1
theorem of_ideal_lem_73 (h : AuxNs3051 e a φ x G) (h' : AuxNs3051 e a φ x' G') (t : idealRingHomDef_20 a (Ideal.span {(p : A)}) x x' Y) : AuxNs4985 φ G G' Y :=
  let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (aux_sym_10933.aux_lem_7800 e ha v) A φ x P l).2 G w).2.2 x' G' Y (κ.aux_lem_26778 ha P l h' v) (t _)
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : aux_sym_10430 D D d α) (o : Over a b η g α)
include hb c h o
theorem aux_lem_32046 (u : AuxNs3051 e a φ x G) (v : AuxNs3051 e b φ (x.comp η) G') : AuxNs4985 φ G G' (g.1.map x) := by
  obtain ⟨ψ, v, Y', t', rfl⟩ := v
  obtain ⟨ψ', w, s, z⟩ := e.fld_1150.nat L L' a ha b hb η g α d c h o ψ v
  obtain ⟨Y, t, rfl⟩ := κ.aux_lem_26778 ha P l u w
  have := κ.aux_sym_121 ha (κ.aux_decl_266 P) t.1 hb o (aux_lem_3969 t) (by
    have := aux_lem_3969 t'; rwa [show (x.comp η).comp (e.aux_sym_78 b ψ).φ = (x.comp ψ').comp η from congrArg x.comp s.symm] at this)
  have z := congrArg (·.map x) z
  simp only [Matrix.map_mul] at z
  exact (mul_assoc _ _ _).trans ((congrArg (Y' * ·) z).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) this).trans (mul_assoc _ _ _))))
theorem aux_iff_lem_173 : ringHomDef_135 a φ G x (k * g.1.map x) ↔ ringHomDef_135 b φ G (x.comp η) k := by
  have u := of_ring_hom_lem_48 (aux_lem_6248 o) x
  have f := aux_decl_667 (aux_lem_21437 o) x
  have i := mul_nonsing_inv_cancel_right _ k (det_lem_27 u)
  simp only [aux_iff_lem_1770]
  refine ⟨fun ⟨r, s, G₁, t, z⟩ => ⟨i ▸ aux_lem_31527 r (aux_lem_28887 u), of_det_lem_7 f (det_lem_27 u).isRegular s, ?_⟩, fun ⟨r, s, G₁, t, z⟩ => ⟨aux_lem_31527 r u, aux_sym_3805 s f, ?_⟩⟩
  · exact (κ.exists_of_ring_hom_lem_8 hb P l _).imp fun _ v => ⟨v, i ▸ aux_sym_828 (aux_sym_7539 (κ.aux_lem_32046 ha P l hb c h o t v) (det_lem_27 u)) z⟩
  · exact (κ.exists_of_ring_hom_lem_8 ha P l _).imp fun _ v => ⟨v, aux_sym_828 (κ.aux_lem_32046 ha P l hb c h o v t) z⟩
theorem aux_lem_7539 (u : ringHomDef_135 a φ G x k) : ringHomDef_135 b φ G (x.comp η) (k * g⁻¹.1.map x) :=
  (κ.aux_iff_lem_173 ha P l hb c h o).1 (by rwa [mul_assoc, eq_of_ring_hom_lem_79, mul_one])
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem aux_sym_211 : IsUnit (Matrix.of fun i j => a.d i (η (b.t j))).det := by
  obtain ⟨φ, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha
  obtain ⟨φ', l'⟩ := aux_sym_10933.aux_exists_lem_184 e hb
  have P : AuxNs4262 p a.R := ⟨a.aux_sym_6746, a.aux_sym_7045⟩
  have m := Ideal.mem_span_singleton_self (p : a.R)
  have : ∀ j : Fin e.s.m, ∃ v : Fin e.s.m → a.R, ∀ i, (p : a.R) ∣ (1 : aux_sym_5046 e.s.m a.R) j i - ∑ r, v r * a.d r (η (b.t i)) := fun j => by
    obtain ⟨y, ⟨u, v⟩, -⟩ := (aux_sym_10933.aux_lem_7800 e hb l').aux_sym_4369 _ _ a.aux_sym_7045 m η (fun i => η (b.t i) + p * (1 : aux_sym_5046 e.s.m a.R) j i) fun i =>
      (congrArg (· ∈ Ideal.span {(p : a.R)}) (add_sub_cancel_left (η (b.t i)) _)).mpr (Ideal.mul_mem_right _ _ m)
    obtain ⟨x, s, rfl⟩ := κ.aux_lem_15459 ha (x := .id _) (κ.aux_decl_266 P) hb o u
    choose w hw using fun i => Ideal.mem_span_singleton.1 (s (a.t i))
    refine ⟨w, fun i => ?_⟩
    obtain ⟨z, t⟩ := aux_sym_10933.aux_sym_6762 (aux_sym_10933.aux_lem_7800 e ha l) m s (Ideal.span_singleton_pow _ 2).le (fun i => ⟨_, hw i⟩) (η (b.t i))
    refine ⟨z, a.aux_sym_6746.left ?_⟩
    have v : x (η (b.t i)) = _ := v i
    have hw : ∀ i, x ((e.aux_sym_78 a φ).t i) - RingHom.id _ ((e.aux_sym_78 a φ).t i) = _ := hw
    simp only [hw, v] at t
    simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_two, ← t, RingHom.id_apply, add_sub_add_left_eq_sub]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_assoc _ _ _).symm)
  choose v aux_sym_6589 using this
  refine aux_sym_9398 ((Ideal.span_singleton_le_iff_mem _).2 (aux_sym_6424.aux_sym_211 P)) ?_
  rw [RingHom.map_det]
  refine isUnit_det_of_left_inverse (B := (Ideal.Quotient.mk _).mapMatrix (of v)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : a.R)})).mapMatrix]
  exact Matrix.ext fun i j => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (aux_sym_6589 i j))).symm
theorem aux_sym_6015 {x x' : a.R →+* e.w.V} (m : AuxNs462 (maximalIdeal _) x x') (h : x.comp η = x'.comp η) : x = x' := by
  obtain ⟨φ, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha
  obtain ⟨ϖ, w, aux_sym_9569, m⟩ := aux_sym_6819 m
  have P := (κ.aux_sym_7314.2 p e.toLoc).2.2.1
  let δ : Fin e.s.m → e.w.V := fun i => x' (a.t i) - x (a.t i)
  obtain ⟨π, s⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (Set.range δ)) (Submodule.fg_span (Set.finite_range δ))
  have d : ∀ i, π ∣ δ i := fun i => Ideal.mem_span_singleton.1 (s.le (Ideal.subset_span ⟨i, rfl⟩))
  have le : ∀ J : Ideal e.w.V, (∀ i, δ i ∈ J) → π ∈ J := fun J t =>
    Ideal.span_le.2 (Set.range_subset_iff.2 t) (s.ge (Submodule.mem_span_singleton_self _))
  obtain rfl | z := eq_or_ne π 0
  · obtain ⟨k, t⟩ := aux_lem_28916 e.toLoc P.1.ne_zero w
    exact ((aux_sym_10933.aux_lem_7800 e ha l).aux_sym_4369 _ _ (aux_sym_10933.aux_lem_32548 P.2 ((Ideal.span_singleton_le_iff_mem _).2 aux_sym_9569) t) aux_sym_9569 x _ fun i => m _).unique
      ⟨aux_lem_8257, fun i => (sub_eq_zero.1 (zero_dvd_iff.1 (d i))).symm⟩ ⟨m, fun _ => rfl⟩
  obtain ⟨k, t⟩ := aux_lem_28916 e.toLoc (pow_ne_zero 2 z) w
  have u := (κ.aux_sym_211 ha hb o).map x
  rw [RingHom.map_det] at u
  obtain ⟨c, t⟩ := Ideal.mem_span_singleton.1 (le (Ideal.span {π ^ 2}) fun i => by
    rw [← vecMul_one δ, ← mul_nonsing_inv _ u, ← vecMul_vecMul]
    show ∑ j : Fin e.s.m, _ * _ ∈ _
    refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_)
    have := aux_sym_10933.aux_sym_6762 (aux_sym_10933.aux_lem_7800 e ha l) aux_sym_9569 m t d (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun h _).symm, sub_add_cancel_left, dvd_neg] at this
    exact this.trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
  exact ((Ideal.span_singleton_le_iff_mem _).2 w (le _ fun i => m _) (.of_mul_eq_one c
    (mul_left_cancel₀ z (by rw [mul_one, ← mul_assoc, ← pow_two, ← t])))).elim
theorem aux_eq_lem_8575 {x : a.R →+* e.w.V} {x₀} (h : x.comp η = e.ι.comp x₀) : ∃ x₁, x = e.ι.comp x₁ := by
  let q := Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.aux_sym_158.ge
  let ε := RingEquiv.ofBijective q ⟨Ideal.quotientMap_injective' κ.aux_sym_158.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.aux_sym_7314.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((aux_sym_4537 _ _).2 t)).symm⟩⟩
  let z := ε.symm.toRingHom.comp ((Ideal.Quotient.mk _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (z (a.t i))
  obtain ⟨y, ⟨u, -⟩, -⟩ := MvpolyMatrixNs36.aux_sym_9957 p _ _ a.t ⟨a.aux_sym_6746, a.aux_sym_7045⟩ a.aux_sym_4369 _ _ κ.aux_sym_5994.2 (Ideal.mem_span_singleton_self _) z τ hτ
  have m : AuxNs462 (maximalIdeal _) x (e.ι.comp y) := fun f =>
    Ideal.Quotient.eq.1 ((congrArg ε (DFunLike.congr_fun u f)).trans (ε.apply_symm_apply _))
  obtain ⟨x₁, s, t⟩ := κ.aux_lem_15459 ha (x := y) (κ.aux_decl_266 κ.aux_sym_5994) hb o (y := x₀) fun f => κ.aux_sym_158.le (by
    have := aux_lem_33138 (of_ring_hom_lem_141 m η) f
    rw [h] at this; exact Ideal.mem_comap.2 (map_sub e.ι _ _ ▸ this))
  exact ⟨x₁, κ.aux_sym_6015 ha hb o (aux_decl_537 m (of_ring_hom_lem_107 s _ κ.aux_sym_158.ge)) (by rw [h, ← t]; rfl)⟩
end AuxStruct224
theorem aux_sym_3306 (k : aux_sym_9184 AuxStruct224) : idealRingHomCoprimeDef_3 := k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.aux_iff_lem_173 ha P l hb c h o, fun _ _ _ _ P m => κ.aux_lem_24223 ha P m hb o⟩

end aux_sym_6671.aux_sym_4504.X
