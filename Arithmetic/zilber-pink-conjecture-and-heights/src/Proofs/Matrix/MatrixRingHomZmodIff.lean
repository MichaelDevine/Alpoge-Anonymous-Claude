import Proofs.Valuation.ValuationMvpolyMatrix6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix AuxStruct54 K
open aux_sym_7836 (aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_5458 auxDef_8790 AuxStruct121)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d n M : ℕ} {y y' y'' z z' : aux_sym_3583 D.n ℝ} {α β : aux_sym_5046 D.n ℚ} {a b u v : aux_sym_5046 D.n (aux_sym_1633 p)}
  {τ τ₂ : ℂ ≃+* ℂ} {w w' : ℕ → aux_sym_5046 D.n ℤ}
theorem zmod_iff_lem_10 {A B : aux_sym_5046 n ℤ} : aux_sym_2711 M A B ↔ (Int.castRingHom (ZMod M)).mapMatrix A = (Int.castRingHom (ZMod M)).mapMatrix B :=
  ⟨fun h => Matrix.ext fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2 (h i j)).symm,
    fun h i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ h i j).symm⟩
theorem aux_lem_27584 {A B : aux_sym_5046 n ℤ} (h : aux_sym_2711 M A B) : normDef_41 M (aux_sym_4055 p (aux_sym_3395 A)) (aux_sym_4055 p (aux_sym_3395 B)) := fun i j q => by
  obtain ⟨z, e⟩ := h i j
  rw [show (aux_sym_4055 p (aux_sym_3395 A) - aux_sym_4055 p (aux_sym_3395 B)) i j q = (((A - B) i j : ℤ) : ℚ_[q.1.1]) by simp [aux_sym_4055, aux_sym_3395], e, Int.cast_mul, norm_mul,
    Int.cast_natCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
theorem aux_lem_17243 (h : AuxNs6770 w a) (h' : AuxNs6770 w' b) : AuxNs6770 (fun N => w N * w' N) (a * b) := fun M m c => by
  have := aux_lem_30736 (aux_lem_25963 (fun _ => aux_lem_23385 (w M)) (h' M m c)) (aux_lem_707 (fun _ => h'.int) (h M m c))
  rwa [← aux_eq_lem_7517, ← show aux_sym_3395 _ = _ * AuxNs6498.aux_sym_3395 _ from aux_eq_lem_7136 _ _] at this
theorem aux_lem_7017 (h : AuxNs6770 w a) (k : ∀ N, 0 < N → aux_sym_2711 N (w' N) (w N)) : AuxNs6770 w' a := fun M m c => aux_lem_30736 (aux_lem_27584 (k M m)) (h M m c)
theorem aux_eq_lem_9187 (c : ℚ) (α : aux_sym_5046 n ℚ) : aux_sym_4055 p (c • α) = aux_sym_7115 p c • aux_sym_4055 p α := Matrix.ext fun i j => map_mul (aux_sym_7115 p) c (α i j)
theorem aux_lem_27155 (l : aux_sym_5838 w w' α β) (m : C.AuxNs1714 τ y y' w) (h : ∃ A, aux_sym_3395 A = (d : ℚ) • α) : ∃ B, aux_sym_3395 B = (d : ℚ) • β := by
  obtain ⟨d₀, A, B, d0, e, e', l⟩ := l
  obtain ⟨A', h⟩ := h
  obtain ⟨i, -, hi⟩ := C.inv _ _ _ _ m
  have z : ∀ (k : ℕ) (A : aux_sym_5046 D.n ℤ), aux_sym_3395 (k • A) = (k : ℚ) • aux_sym_3395 A := fun k A =>
    (map_nsmul (Int.castRingHom ℚ).mapMatrix k A).trans (Nat.cast_smul_eq_nsmul ℚ k _).symm
  have s : d • A = d₀ • A' := aux_lem_3805 (by rw [z, z, h, show aux_sym_3395 A = _ from e, smul_comm])
  have t := zmod_iff_lem_10.1 (hi d₀ d0)
  have t' := zmod_iff_lem_10.1 (l d₀ d0)
  rw [map_mul, map_one, mul_eq_one_comm] at t
  rw [map_mul, map_mul] at t'
  have : aux_sym_2711 d₀ (d • B) 0 := zmod_iff_lem_10.2 (by
    rw [map_zero, map_nsmul, ← mul_one (RingHom.mapMatrix _ B), ← t, ← mul_assoc, ← t', ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, s,
      map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod d₀), ZMod.natCast_self, zero_smul, mul_zero, zero_mul])
  choose Z aux_sym_5944 using this
  refine ⟨of Z, smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d₀ : ℚ) ≠ 0) ?_⟩
  change (d₀ : ℚ) • _ = (d₀ : ℚ) • _
  rw [smul_comm, ← e', ← z]
  exact (congrArg aux_sym_3395 (Matrix.ext fun i j => (nsmul_eq_mul _ _).trans ((aux_sym_5944 i j).symm.trans (sub_zero _)))).trans (z d B)
variable (C τ y y' u) in
def aux_sym_1861 : Prop := u ∈ aux_sym_8795 D p 3 ∧ ∃ w, C.AuxNs1714 τ y y' w ∧ AuxNs6770 w u
theorem aux_sym_1861.X (h : aux_sym_1861 C y y' u τ) : y ∈ D.X ∧ y' ∈ D.X := let ⟨_, _, m, _⟩ := h; ⟨(C.wf _ _ _ _ m).1, (C.wf _ _ _ _ m).2.1⟩
variable [Fact p.Prime]
theorem aux_sym_1861.mul (h : aux_sym_1861 C y y' u τ) (h' : aux_sym_1861 C y' y'' v τ₂) : aux_sym_1861 C y y'' (v * u) (τ.trans τ₂) :=
  let ⟨k, _, m, l⟩ := h; let ⟨k', _, m', l'⟩ := h'; ⟨aux_lem_15787 k' k, _, C.mul _ _ _ _ _ _ _ m m', aux_lem_17243 l' l⟩
theorem aux_sym_1861.split (aux_sym_5702 : ∀ y y' w, C.AuxNs1714 τ₂ y y' w → ∃ u ∈ aux_sym_8795 D p 3, AuxNs6770 w u) (h : aux_sym_1861 C y y' u τ) (m : C.AuxNs1714 (τ.trans τ₂) y y'' w) :
    ∃ v, aux_sym_1861 C y' y'' v τ₂ ∧ AuxNs6770 w (v * u) := by
  obtain ⟨-, w₁, m₁, l⟩ := h
  obtain ⟨i, aux_sym_3, hi⟩ := C.inv _ _ _ _ m₁
  have := C.mul _ _ _ _ _ _ _ aux_sym_3 m
  rw [show τ.symm.trans (τ.trans τ₂) = τ₂ from RingEquiv.ext fun x => by simp] at this
  obtain ⟨v, k, l'⟩ := aux_sym_5702 _ _ _ this
  exact ⟨v, ⟨k, _, this, l'⟩, aux_lem_7017 (aux_lem_17243 l' l) fun N h => zmod_iff_lem_10.2 (by
    rw [mul_assoc, map_mul, zmod_iff_lem_10.1 (hi N h), map_one, mul_one])⟩
variable (e : aux_sym_6649 D C p)
structure AuxStruct77 (τ : ℂ ≃+* ℂ) (τ' : e.w.V →+* e.w.V) : Prop where
  co : ∀ x, (τ' x : ℂ) = τ x
  nu : ∀ a, e.v.ν (τ a) = e.v.ν a
  aux_sym_10622 : τ (C.ζ 3) = C.ζ 3
  aux_sym_5702 : ∀ y y' w, C.AuxNs1714 τ y y' w → ∃ u ∈ aux_sym_8795 D p 3, AuxNs6770 w u
  sg : ∀ c ∈ e.𝒜 3, ∀ c' ∈ e.𝒜 3, ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : aux_sym_5046 e.s.N ℂ), aux_sym_10430 D D d α → c.aux_sym_7508 x y E →
    c'.aux_sym_7508 x₁ (aux_sym_79 α y) E₁ → aux_sym_1861 C y y' u τ → aux_sym_1861 C (aux_sym_79 α y) (aux_sym_79 β y') u₁ τ → aux_sym_4055 p β * u = u₁ * aux_sym_4055 p α → c.aux_sym_7508 (τ'.comp x) y' E' →
    c'.aux_sym_7508 (τ'.comp x₁) (aux_sym_79 β y') E₁' → E₁ * aux_decl_38 α = k * E → E₁' * aux_decl_38 β = k.map τ * E'
  sp : ∀ M, 0 < M → M.Coprime p → ∀ y y' z z' (u v : aux_sym_5046 D.n (aux_sym_1633 p)), aux_sym_1861 C y y' u τ → aux_sym_1861 C z z' v τ → normDef_41 (3 * M) u v →
    aux_sym_5458 e.w C (3 * M) 0 y z → aux_sym_5458 e.w C (3 * M) 0 y' z'
variable {e} {τ' τ₂' : e.w.V →+* e.w.V}
theorem AuxStruct77.ex (G : AuxStruct77 e τ τ') (h : y ∈ D.X) : ∃ y', ∃ u : aux_sym_5046 D.n (aux_sym_1633 p), aux_sym_1861 C y y' u τ :=
  let ⟨y', w, m, _⟩ := (C.ex 3 τ three_pos dvd_rfl G.aux_sym_10622).1 y h; let ⟨u, k, l⟩ := G.aux_sym_5702 _ _ _ m; ⟨y', u, k, w, m, l⟩
theorem AuxStruct77.on (G : AuxStruct77 e τ τ') {c : AuxStruct121 e.w C e.s 3} (m : c ∈ e.𝒜 3) {x E} (o : c.aux_sym_7508 x y E) (h : aux_sym_1861 C y y' u τ) :
    ∃ E', c.aux_sym_7508 (τ'.comp x) y' E' := by
  obtain ⟨-, w, h, -⟩ := h
  obtain ⟨-, X', s, s0, hs⟩ := (C.ex 3 τ three_pos dvd_rfl G.aux_sym_10622).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨z, F, o'⟩ := e.fld_1150.all c m (τ'.comp x)
  obtain ⟨i, f, co, -⟩ := e.fld_1150.fn 3 c m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨⟨X, n', -⟩, t'⟩ := co _ _ _ o'
  have n1 := τ.map_ne_zero_iff.2 n
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y' X' z X).1 ⟨C.θ 3 z i / (τ (C.θ 3 y i) * s),
    div_ne_zero n' (mul_ne_zero n1 s0), funext fun j => by
      have := (t' j).symm.trans ((G.co _).trans (congrArg τ (t j)))
      rw [map_div₀, div_eq_iff n'] at this
      rw [hs, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp⟩
  exact ⟨_, aux_lem_19496 g o'⟩
theorem of_ring_hom_complex_lem_59 (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a) {R : Type} [CommRing R] {x x' : R →+* e.w.V}
    (h : aux_sym_2934 x x') : aux_sym_2934 (τ'.comp x) (τ'.comp x') := fun f => e.toLoc.aux_sym_117.2 (by
  rw [RingHom.comp_apply, RingHom.comp_apply, co, co, ← map_sub, nu]; exact e.toLoc.aux_sym_117.1 (h f))
variable (h3 : 3 < p)
include h3
theorem aux_eq_lem_11561 (h : AuxNs6770 w a) (h' : AuxNs6770 w b) : a = b := eq_of_prime_lem_114 aux_decl_168 h3 fun M l => aux_lem_30736 (aux_lem_4726 (h M l.1 l.2.2)) (h' M l.1 l.2.2)
theorem AuxStruct77.aux_sym_9440 (G : AuxStruct77 e τ τ') (m : C.AuxNs1714 τ y y' w) (l : AuxNs6770 w u) : aux_sym_1861 C y y' u τ :=
  let ⟨_, k, l'⟩ := G.aux_sym_5702 _ _ _ m; ⟨aux_eq_lem_11561 h3 l' l ▸ k, w, m, l⟩
theorem AuxStruct77.aux_sym_378 (G : AuxStruct77 e τ τ') (m : 0 < M) (c : M.Coprime p) (h : aux_sym_1861 C y y' u τ) (X : z ∈ D.X) :
    ∃ z' v, aux_sym_1861 C z z' v τ ∧ normDef_41 (3 * M) v u := by
  obtain ⟨-, w, h, l⟩ := h
  have m' : 0 < 3 * M := by omega
  obtain ⟨_, -, t⟩ := C.lin _ _ _ _ _ m' (Dvd.intro M rfl) h
  obtain ⟨z', w', h', s⟩ := (t z X).1
  obtain ⟨v, k, l'⟩ := G.aux_sym_5702 _ _ _ h'
  have c' := (aux_sym_10146 h3).mul_left c
  exact ⟨z', v, ⟨k, _, h', l'⟩, aux_lem_30736 (aux_lem_4726 (l' _ m' c')) (aux_lem_30736 (aux_lem_27584 s) (l _ m' c'))⟩
theorem aux_eq_lem_8061 (l : aux_sym_5838 w w' α β) (h : AuxNs6770 w u) (h' : AuxNs6770 w' v) : aux_sym_4055 p β * u = v * aux_sym_4055 p α := by
  obtain ⟨d, A, B, d0, e, e', l⟩ := l
  have k : ∀ A : aux_sym_5046 D.n ℤ, AuxNs6770 (fun _ => A) (aux_sym_4055 p (aux_sym_3395 A)) := fun _ _ _ _ => aux_sym_6933
  have := aux_eq_lem_11561 h3 (aux_lem_17243 h' (k A)) (aux_lem_7017 (aux_lem_17243 (k B) h) l)
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← inv_smul_smul₀ n α, ← inv_smul_smul₀ n β, ← e, ← e', aux_eq_lem_9187, aux_eq_lem_9187, smul_mul_assoc, mul_smul_comm]
  exact congrArg (_ • ·) this.symm
variable (fn : auxDef_5492)
include fn
theorem aux_eq_lem_13768 (hk : aux_sym_10430 D D d α) (h : aux_sym_1861 C y y' u τ) (h' : aux_sym_1861 C (aux_sym_79 α y) z' v τ) :
    ∃ β, aux_sym_10430 D D d β ∧ z' = aux_sym_79 β y' ∧ aux_sym_4055 p β * u = v * aux_sym_4055 p α := by
  obtain ⟨k, w, m, l⟩ := h
  obtain ⟨-, w', m', l'⟩ := h'
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := aux_iff_lem_2089.1 hk
  obtain ⟨β, g, s, t⟩ := fn D D C C τ α y y' z' w w' h1 m m'
  obtain ⟨β', g', s', -⟩ := fn D D C C τ α⁻¹ _ z' y' w' w h2 m' (by
    rwa [show _ *ᵥ _ = y from (aux_lem_12298 α⁻¹ α y).symm.trans (by rw [aux_eq_lem_14076 hk, aux_lem_7875])])
  have q := aux_eq_lem_8061 h3 s l l'
  have i : β' * β = 1 := aux_lem_30062 (aux_eq_lem_10746 h3 k.1 (by
    rw [aux_eq_lem_7517, mul_assoc, q, ← mul_assoc, aux_eq_lem_8061 h3 s' l' l, mul_assoc, aux_eq_lem_12667 hk, aux_eq_lem_7028, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  exact ⟨β, aux_iff_lem_2089.2 ⟨d0, mul_eq_one_comm.1 i, g, g', aux_lem_27155 s m h4, aux_lem_27155 s' m' h5⟩, t, q⟩
theorem aux_lem_11564 (t : aux_sym_10607 y a z b) (h : aux_sym_1861 C y y' u τ) (h' : aux_sym_1861 C z z' v τ) : aux_sym_10607 y' (u * a) z' (v * b) := by
  obtain ⟨d, α, c, hk, rfl, rfl⟩ := t
  obtain ⟨β, g, s, q⟩ := aux_eq_lem_13768 h3 fn hk h h'
  exact ⟨d, β, c, g, s, by rw [← mul_assoc, ← q, mul_assoc]⟩
theorem of_complex_lem_482 (f : e.w.auxDef_8896 τ ∨ e.w.AuxNs3849 τ) (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a)
    (aux_sym_5702 : ∀ y y' w, C.AuxNs1714 τ y y' w → ∃ u ∈ aux_sym_8795 D p 3, AuxNs6770 w u) : AuxStruct77 e τ τ' := by
  refine ⟨co, nu, (e.aux_sym_9828.fix τ f).1, aux_sym_5702, ?_, ?_⟩
  · rintro c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ ⟨j, w, h, l⟩ ⟨-, w₁, h₁, l₁⟩ q
    obtain ⟨β', -, s, -⟩ := fn D D C C τ α y y' _ w w₁ hk.2.1 h h₁
    obtain rfl := aux_lem_30062 (aux_eq_lem_10746 h3 j.1 ((aux_eq_lem_8061 h3 s l l₁).trans q.symm))
    exact e.fld_1150.sg τ τ' f co c m c' m' d α _ x x₁ y y' w w₁ E E₁ E' E₁' k hk o o₁ h h₁ s
  rintro M m c y y' z z' u v ⟨-, w, h, l⟩ ⟨-, w', h', l'⟩ q s
  obtain ⟨a, aux_sym_9440, x, E, o⟩ := e.fld_1150.cover M y c (aux_lem_7191 s)
  obtain ⟨x', E', o', n⟩ := aux_exists_lem_35 o s
  obtain ⟨b, -, ι, -, -, t⟩ := e.fld_1150.sig τ τ' _ y y' w f co h a aux_sym_9440
  have m' : 0 < 3 * M := by omega
  have c' := (aux_sym_10146 h3).mul_left c
  obtain ⟨_, r⟩ := t x y E y' w o h (zmod_iff_lem_10.2 rfl)
  obtain ⟨_, r'⟩ := t x' z E' z' w' o' h' (aux_lem_5527 m' c' (aux_lem_30736 (l' _ m' c') (aux_lem_4726 (aux_lem_30736 (l _ m' c') q))))
  exact aux_lem_23106 r r' fun f => of_ring_hom_complex_lem_59 co nu n _
theorem AuxStruct77.comp (G : AuxStruct77 e τ τ') (G' : AuxStruct77 e τ₂ τ₂') : AuxStruct77 e (τ.trans τ₂) (τ₂'.comp τ') := by
  have sp : ∀ {y y' y'' : aux_sym_3583 D.n ℝ} {u v : aux_sym_5046 D.n (aux_sym_1633 p)}, aux_sym_1861 C y y' u τ → aux_sym_1861 C y y'' v (τ.trans τ₂) →
      ∃ v', aux_sym_1861 C y' y'' v' τ₂ ∧ v = v' * u := fun h ⟨_, _, m, l⟩ =>
    let ⟨v', s, t⟩ := h.split G'.aux_sym_5702 m; ⟨v', s, aux_eq_lem_11561 h3 l t⟩
  refine ⟨fun x => (G'.co _).trans (congrArg τ₂ (G.co x)), fun a => (G'.nu _).trans (G.nu a), (congrArg τ₂ G.aux_sym_10622).trans G'.aux_sym_10622,
    fun y y' w m => ?_, fun c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ h h₁ q o' h_step_25023 f => ?_,
    fun M m c y y' z z' u v h h' q s => ?_⟩
  · obtain ⟨_, u, h⟩ := G.ex (C.wf _ _ _ _ m).1
    obtain ⟨v, s, t⟩ := h.split G'.aux_sym_5702 m
    exact ⟨_, aux_lem_15787 s.1 h.1, t⟩
  · obtain ⟨z, a, r⟩ := G.ex h.X.1
    obtain ⟨z₁, a₁, r₁⟩ := G.ex h₁.X.1
    obtain ⟨δ, hk', rfl, q'⟩ := aux_eq_lem_13768 h3 fn hk r r₁
    obtain ⟨F, s⟩ := G.on m o r
    obtain ⟨F₁, s₁⟩ := G.on m' o₁ r₁
    obtain ⟨b, t, rfl⟩ := sp r h
    obtain ⟨b₁, t₁, rfl⟩ := sp r₁ h₁
    exact G'.sg c m c' m' d δ β _ _ z y' b b₁ F F₁ E' E₁' _ hk' s s₁ t t₁ (aux_eq_lem_10746 h3 r.1.1 (by
      rw [mul_assoc, q, mul_assoc, mul_assoc, q'])) o' h_step_25023 (G.sg c m c' m' d α δ x x₁ y z a a₁ E E₁ F F₁ k hk o o₁ r r₁ q' s s₁ f)
  obtain ⟨z₁, b, r'⟩ := G.ex h'.X.1
  obtain ⟨y₁, a, r, j⟩ := G.aux_sym_378 h3 m c r' h.X.1
  obtain ⟨u, t, rfl⟩ := sp r h
  obtain ⟨v, t', rfl⟩ := sp r' h'
  refine G'.sp M m c _ _ _ _ u v t t' ?_ (G.sp M m c _ _ _ _ a b r r' j s)
  simpa only [mul_assoc, aux_eq_lem_4967 h3 r'.1.1, mul_one] using
    aux_lem_707 (aux_iff_lem_890.1 r'.1.2.2) (aux_lem_30736 (aux_lem_4726 (aux_lem_25963 (fun _ => aux_lem_12701 t.1) j)) q)
theorem aux_lem_33386 (aux_sym_5702 : ∀ y y' w, C.AuxNs1714 e.v.σ y y' w → ∃ u ∈ aux_sym_8795 D p 3, AuxNs6770 w u) :
    (∃ τ', AuxStruct77 e e.v.σ τ') ∧ ∀ f : ℕ, ∃ τ', AuxStruct77 e (e.v.σ ^ f) τ' := by
  have nu := fun a => (e.v.fr a).1
  have G : AuxStruct77 e e.v.σ ((e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
      (e.aux_sym_3482 _).2 ((nu _).trans_le ((e.aux_sym_3482 _).1 a.2))) :=
    of_complex_lem_482 h3 fn (.inl fun x m => e.toLoc.aux_sym_117.2 ((e.v.fr x).2 ((e.aux_sym_3482 x).1 m))) (fun _ => rfl) nu aux_sym_5702
  refine ⟨⟨_, G⟩, fun f => ?_⟩
  induction f with
  | zero =>
    rw [pow_zero]
    refine ⟨.id _, of_complex_lem_482 (τ := .refl ℂ) h3 fn (.inr fun x _ => by simp) (fun _ => rfl) (fun _ => rfl) fun y y' w m => ?_⟩
    obtain ⟨γ, g, -, t⟩ := (C.one y (C.wf _ _ _ _ m).1 y' w).1 m
    exact ⟨_, aux_mem_lem_1566 h3 (aux_mem_lem_2415 g), fun M m _ => aux_lem_27584 (t M m)⟩
  | succ f ih =>
    rw [pow_succ']
    exact ih.elim fun _ G' => ⟨_, G'.comp h3 fn G⟩

end aux_sym_6671.aux_sym_4504.A
