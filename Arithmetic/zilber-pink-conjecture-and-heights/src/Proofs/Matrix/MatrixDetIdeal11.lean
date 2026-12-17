import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule21

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2628.N
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_4504.A aux_sym_6671.aux_sym_4504.aux_sym_10933
open AuxNs6498 (aux_sym_360 AuxStruct121 aux_sym_10430 aux_sym_79 aux_decl_38 Over aux_sym_7859)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : AuxStruct23 C p} {M M' d d' : ℕ} {a : AuxStruct121 e.v C e.s M} {b : AuxStruct121 e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : aux_sym_5046 D.n ℚ} {x : a.R →+* e.v.V} {k : aux_sym_5046 e.s.N e.v.V} {y : aux_sym_3583 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ φ' : a.R →+* a.R} {G G' : aux_sym_5046 e.s.N a.R} {ψ : b.R →+* b.R} {Γ : aux_sym_5046 e.s.N b.R}

variable (a) in
abbrev aux_sym_4952 {A : Type} [CommRing A] (x x' : a.R →+* A) (Y : aux_sym_5046 e.s.N A) : Prop := aux_sym_6522 e.H (aux_sym_78 a (.id _) 0) (.span {(p : A)}) x x' Y
variable (a φ G) in
def aux_sym_10993 (x : a.R →+* e.v.V) (k : aux_sym_5046 e.s.N e.v.V) : Prop := ∃ Y, aux_sym_4952 a (e.σ'.comp x) (x.comp φ) Y ∧ G.map x * k = Y * (k.map e.σ' * e.G₀)
variable (a φ G) in
def AuxNs6449 : Prop := (aux_sym_78 a φ G).AuxNs149 p e.H e.μ ⊤ ∧ ∃ h, ¬ (p : a.R) ∣ h ∧ ∀ x k, AuxNs231 a x k → IsUnit (x h) → aux_sym_10993 a φ G x k
include e in
theorem aux_decl_266 {A : Type} [CommRing A] (h : AuxNs4262 p A) : aux_sym_6279 p (.span {(p : A)}) p := ideal_of_prime_lem_6 e.K.hp.1 e.K.hp.2 h
theorem aux_decl_77 : AuxNs4262 p a.R := ⟨a.aux_sym_6746, a.aux_sym_7045⟩
theorem aux_sym_5243 (l : Lift p φ) (l' : Lift p φ') : AuxNs462 (.span {(p : a.R)}) φ φ' := fun r =>
  sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (l' r) (l r)
theorem aux_sym_3679 (l : Lift p φ) {x' : a.R →+* e.v.V} (h : AuxNs462 (.span {(p : e.v.V)}) (x.comp φ) x') (f) : ¬ IsUnit (x' f - e.σ'.comp x f) := by
  have q : Ideal.span {(p : e.v.V)} ≤ IsLocalRing.maximalIdeal _ := (Ideal.span_singleton_le_iff_mem _).2 aux_sym_10535
  have t : e.σ' (x f) - x f ^ p ∈ IsLocalRing.maximalIdeal _ := aux_sym_344.2 (by
    simpa [e.aux_sym_484.2] using e.aux_sym_484.1 _ (x f).2)
  have := sub_mem (add_mem (q (h f)) (q (of_ring_hom_lem_25 x (Ideal.mem_map_of_mem x (l f))))) t
  rwa [map_sub, map_pow, RingHom.comp_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
section
variable (m : a ∈ e.𝒜 M)
include m
theorem aux_sym_3448 {A : Type} [CommRing A] (c : AuxNs4262 p A) {x x' : a.R →+* A} (h : AuxNs462 (.span {(p : A)}) x x') : ∃! Y, aux_sym_4952 a x x' Y :=
  (aux_sym_3139 m).aux_exists_lem_380 Fact.out (aux_decl_266 (e := e) c) h
theorem aux_sym_9351 {X} (h : aux_sym_10647 p X) (q : ∀ x ∈ X, G.map x = G'.map (x : a.R →+* e.v.V)) : G = G' :=
  Matrix.ext fun i j => h.eq e.pad.1 aux_sym_10535 aux_decl_77 fun x u => congrFun₂ (q x u) i j
theorem aux_sym_10993.lift (h : aux_sym_10993 a φ G x k) {Y} (t : aux_sym_4952 a φ φ' Y) : aux_sym_10993 a φ' (Y * G) x k := by
  obtain ⟨Z, z, q⟩ := h
  have t' := of_ring_hom_lem_90 x t (of_ring_hom_lem_25 x)
  exact ⟨_, (aux_sym_3139 m).aux_lem_31803 Fact.out (aux_decl_266 (e := e) e.pad) z.1 z t'.1 t', by rw [Matrix.map_mul, mul_assoc, q, mul_assoc]⟩
theorem AuxNs6449.lift (h : AuxNs6449 a φ G) (l : Lift p φ') {Y} (t : aux_sym_4952 a φ φ' Y) : AuxNs6449 a φ' (Y * G) :=
  have f := (use aux_sym_6522.aux_sym_304 e.lt.1 _ _ _ h.1 _ φ' (.id _) aux_decl_77 l).2 (Y * G) ⟨Y, aux_lem_27110 t _ _, rfl⟩
  ⟨aux_lem_15846 m l f.1 fun _ => f.2.1 _, h.2.imp fun _ u => ⟨u.1, fun x k o c => (u.2 x k o c).lift m t⟩⟩
theorem AuxNs6449.aux_lem_361 (h : AuxNs6449 a φ G) (h' : AuxNs6449 a φ G') : G = G' := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine aux_sym_9351 m (((den m).aux_decl_367 (aux_sym_9431 m) n).aux_decl_367 (aux_sym_9431 m) n') fun x ⟨⟨⟨k, o⟩, c⟩, c'⟩ => ?_
  obtain ⟨Y, t, q⟩ := u x k o c
  obtain ⟨Y', t', q'⟩ := u' x k o c'
  exact (o.aux_decl_416 m).1.1.1.mul_right_cancel (q.trans ((aux_sym_3448 m e.pad t.1).unique t t' ▸ q'.symm))
variable (m' : b ∈ e.𝒜 M') (o : Over a b η g α)
include m' o
theorem aux_decl_92 : (∀ r, (p : a.R) ∣ η r → (p : b.R) ∣ r) ∧ (∀ ψ, Lift p ψ → ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ) ∧
    ∀ x x' : a.R →+* e.v.V, (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x :=
  have h := (use e.mor e.lt.2.1 _ _ _ _ _ η (aux_sym_3139 m') aux_sym_1211 (aux_sym_5923 m') _ (aux_sym_3139 m) aux_sym_1211 (aux_sym_5923 m) (aux_sym_1372 o).1 (aux_sym_1372 o).2.1 (aux_sym_1372 o).2.2).2
  ⟨h.1, h.2.1, fun x x' => h.2.2 _ x x' e.pad.2.toIsHausdorff⟩
variable (c : φ.comp η = η.comp ψ)
include c
theorem aux_sym_9805 (h : AuxNs462 (.span {(p : e.v.V)}) (e.σ'.comp x) (x.comp φ)) : ∃ Y Y', (aux_sym_10993 a φ G x k ↔ G.map x * k = Y) ∧
    (aux_sym_10993 b ψ Γ (x.comp η) (g.1.map x * k) ↔ (Γ.map η * g.1).map x * k = Y') ∧ Y' = (g.1.map φ).map x * Y := by
  obtain ⟨Y, t, u⟩ := aux_sym_3448 m e.pad h
  have q : (x.comp φ).comp η = (x.comp η).comp ψ := congrArg x.comp c
  obtain ⟨Y', t', u'⟩ := aux_sym_3448 m' e.pad (x := e.σ'.comp (x.comp η)) (x' := (x.comp η).comp ψ) (q ▸ fun f => h (η f))
  have n := (aux_sym_3139 m).eq_of_ring_hom_lem_372 Fact.out (aux_decl_266 (e := e) e.pad) h t (aux_sym_3139 m') (aux_sym_1372 o).2.2 (q ▸ t')
  have z : Γ.map (x.comp η) * (g.1.map x * k) = (Γ.map η * g.1).map x * k := by rw [Matrix.map_mul, mul_assoc]; rfl
  refine ⟨_, _, ⟨fun ⟨_, s, w⟩ => u _ s ▸ w, fun w => ⟨Y, t, w⟩⟩, ⟨fun ⟨_, s, w⟩ => z ▸ u' _ s ▸ w, fun w => ⟨Y', t', z ▸ w⟩⟩, ?_⟩
  rw [Matrix.map_mul, mul_assoc, ← mul_assoc Y', ← mul_assoc _ Y]
  exact congrArg (· * _) n
theorem aux_sym_10993.aux_decl_44 (n : Γ.map η * g.1 = g.1.map φ * G) (h : aux_sym_10993 a φ G x k) : aux_sym_10993 b ψ Γ (x.comp η) (g.1.map x * k) := by
  obtain ⟨Y, _, s, t, rfl⟩ := aux_sym_9805 m m' o c (G := G) (k := k) (Γ := Γ) h.choose_spec.1.1
  rw [t, n, Matrix.map_mul, mul_assoc, s.1 h]
theorem aux_sym_10993.up (u : (aux_sym_78 a φ G).AuxNs149 p e.H e.μ ⊤) (u' : (aux_sym_78 b ψ Γ).AuxNs149 p e.H e.μ ⊤) (n : Γ.map η * g.1 = g.1.map φ * G)
    (h : aux_sym_10993 b ψ Γ (x.comp η) (g.1.map x * k)) : aux_sym_10993 a φ G x k := by
  obtain ⟨x', w, q⟩ := e.K.aux_lem_15459 u (aux_decl_266 (e := e) e.pad) u' (aux_sym_1372 o).1 (aux_sym_1372 o).2.1 (aux_sym_1372 o).2.2 (x.comp φ) (e.σ'.comp (x.comp η))
    ((congrArg x.comp c : (x.comp φ).comp η = (x.comp η).comp ψ) ▸ aux_lem_33138 h.choose_spec.1.1)
  obtain rfl := (aux_decl_92 m m' o).2.2 _ _ (aux_sym_3679 u.pad.2 w) q
  obtain ⟨Y, _, s, t, rfl⟩ := aux_sym_9805 m m' o c (G := G) (k := k) (Γ := Γ) (aux_lem_33138 w)
  rw [t, n, Matrix.map_mul, mul_assoc] at h
  exact s.2 ((of_ring_hom_lem_48 (of_ring_hom_lem_48 (aux_sym_1372 o).1 φ) x).1.1.mul_left_cancel h)
theorem AuxNs6449.aux_sym_121 (w : d.Coprime p) (v : aux_sym_10430 D D d α) (h : AuxNs6449 a φ G) (h' : AuxNs6449 b ψ Γ) : Γ.map η * g.1 = g.1.map φ * G := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine aux_sym_9351 m (((den m).aux_decl_367 (aux_sym_9431 m) n).aux_decl_367 (aux_sym_9431 m) (mt ((aux_decl_92 m m' o).1 r') n')) fun x ⟨⟨⟨k, z⟩, i⟩, i'⟩ => ?_
  obtain ⟨Y, _, s, t, rfl⟩ := aux_sym_9805 m m' o c (G := G) (k := k) (Γ := Γ) (u x k z i).choose_spec.1.1
  refine (z.aux_decl_416 m).1.1.1.mul_right_cancel ((t.1 (u' _ _ (z.map m m' w v o) i')).trans ?_)
  rw [Matrix.map_mul, mul_assoc, s.1 (u x k z i)]
omit o c m m' in
theorem aux_sym_3211 : Γ.map η * (1 : GL _ a.R).1 = (1 : GL _ a.R).1.map φ * G ↔ Γ.map η = G := by
  rw [Units.val_one, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
omit o in
theorem AuxNs6449.pull (s : aux_sym_7859 a b η) (l : Lift p φ) (h : AuxNs6449 b ψ Γ) : AuxNs6449 a φ (Γ.map η) := by
  have f := (use aux_sym_6522.aux_sym_304 e.lt.1 _ _ _ h.1 _ φ η aux_decl_77 l).2 _ ((use e.can e.lt.2.2 _ _ _ h.1 _).2.1 φ η c.symm)
  have u : (aux_sym_78 a φ (Γ.map η)).AuxNs149 p e.H e.μ ⊤ := aux_lem_15846 m l f.1 fun i => by
    simpa only [derivationRingHomSumDef, aux_sym_78, RingHom.comp_apply, RingHom.id_apply, fun j => (s.1 j).1, fun j => (s.1 j).2] using f.2.1 (a.d i)
  obtain ⟨u', r, n, t⟩ := h
  exact ⟨u, η r, mt ((aux_decl_92 m m' s.2).1 r) n, fun x k z i =>
    (t _ _ (z.map m m' (Nat.coprime_one_left p) aux_lem_5485 s.2) i).up m m' s.2 c u u' (aux_sym_3211.2 rfl)⟩
end

variable (a φ) in
def AuxNs3026 : aux_sym_5046 e.s.N a.R := Classical.epsilon (AuxNs6449 a φ)
theorem aux_sym_103 (ι : b.R ≃+* a.R) (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) : Lift p ψ := fun f => by
  have := of_ring_hom_lem_25 ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l (ι f)))
  rw [← h] at this
  simpa using this
theorem ring_hom_eq_lem_63 (ι : b.R ≃+* a.R) (φ : a.R →+* a.R) : ∃ ψ : b.R →+* b.R, ∀ f, ι (ψ f) = φ (ι f) :=
  ⟨ι.symm.toRingHom.comp (φ.comp ι.toRingHom), fun _ => ι.apply_symm_apply _⟩
variable (e) in
def aux_sym_2678 : Prop := ∀ a ∈ e.𝒜 3, ∀ φ, Lift p φ → ∃ G, AuxNs6449 a φ G
variable (ex : aux_sym_2678 e) (m : a ∈ e.𝒜 M)
include ex m
theorem aux_sym_493 (l : Lift p φ) : AuxNs6449 a φ (AuxNs3026 a φ) := by
  obtain ⟨-, b, m', j, s⟩ := e.F.aux_sym_5807 M a m
  obtain ⟨ψ, h⟩ := ring_hom_eq_lem_63 j φ
  obtain ⟨Γ, u⟩ := ex b m' ψ (aux_sym_103 j l h)
  exact Classical.epsilon_spec ⟨_, u.pull m m' (RingHom.ext fun f => (h f).symm) s l⟩
theorem aux_sym_7737 (l : Lift p φ) (l' : Lift p φ') : ∃ Y, aux_sym_4952 a φ φ' Y ∧ AuxNs3026 a φ' = Y * AuxNs3026 a φ :=
  (aux_sym_3448 m aux_decl_77 (aux_sym_5243 l l')).exists.imp fun _ t => ⟨t, (aux_sym_493 ex m l').aux_lem_361 m ((aux_sym_493 ex m l).lift m l' t)⟩
theorem aux_sym_121 (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : aux_sym_10430 D D d α) (o : Over a b η g α) (l : Lift p ψ) :
    ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ ∧ (AuxNs3026 b ψ).map η * g.1 = g.1.map φ * AuxNs3026 a φ :=
  ((aux_decl_92 m m' o).2.1 ψ l).imp fun _ h => ⟨h.1, h.2, (aux_sym_493 ex m h.1).aux_sym_121 m m' o h.2 w v (aux_sym_493 ex m' l)⟩
omit ex in
theorem aux_sym_5729 : ∃ φ : a.R →+* a.R, Lift p φ := (e.aux_sym_2804 p _ _ _ Fact.out (aux_sym_5923 m)).2.2.2.2.1
theorem aux_sym_10993.aux_decl_103 (l : Lift p φ) (l' : Lift p φ') (h : aux_sym_10993 a φ (AuxNs3026 a φ) x k) : aux_sym_10993 a φ' (AuxNs3026 a φ') x k :=
  let ⟨_, t, q⟩ := aux_sym_7737 ex m l l'; q ▸ h.lift m t
theorem AuxNs231.aux_sym_2167 (h : AuxNs231 a x k) (l : Lift p φ) : aux_sym_10993 a φ (AuxNs3026 a φ) x k := by
  have i : AuxNs262 e fun a x k => ∀ φ, Lift p φ → aux_sym_10993 a φ (AuxNs3026 a φ) x k := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun t ψ l => let ⟨φ, l', c, n⟩ := aux_sym_121 ex m m' w v o l; (t φ l').aux_decl_44 m m' o c n, fun t φ' l' =>
      let ⟨ψ, l⟩ := aux_sym_5729 m'; let ⟨_, l'', c, n⟩ := aux_sym_121 ex m m' w v o l
      ((t ψ l).up m m' o c (aux_sym_493 ex m l'').1 (aux_sym_493 ex m' l).1 n).aux_decl_103 ex m l'' l'⟩
  obtain ⟨-, r, n, u⟩ := aux_sym_493 ex m l
  obtain ⟨x', ⟨k', o⟩, c⟩ := den m r n
  exact (aux_iff_lem_1462 i m h).2 ((aux_iff_lem_1462 i m o).1 fun _ l' => (u _ _ o c).aux_decl_103 ex m l l') φ l
theorem aux_sym_6944 (f₀ : AuxNs6441 e.H e.μ e.G₀ ∧ IsRegular e.G₀.det) (l : Lift p φ) (f : AuxNs6441 e.H e.μ (AuxNs3026 a φ)) (h : AuxNs231 a x k) :
    x.comp φ = e.σ'.comp x ∧ (AuxNs3026 a φ).map x * k = k.map e.σ' * e.G₀ := by
  obtain ⟨Y, t, q⟩ := h.aux_sym_2167 ex m l
  have u := h.aux_decl_416 m
  have o := (aux_sym_493 ex m l).1
  have := e.K.aux_sym_2534 o (aux_decl_266 (e := e) e.pad) t.1 (aux_lem_27110 t _ _) (of_det_lem_7 (aux_sym_3805 (aux_decl_667 u.2 _) f₀.1)
    (det_mul _ e.G₀ ▸ (det_lem_27 (of_ring_hom_lem_48 u.1 e.σ')).isRegular.mul f₀.2) (q ▸ aux_sym_3805 (aux_decl_667 f x) u.2))
  rw [← this] at t
  rw [(aux_sym_3448 m e.pad t.1).unique t (aux_lem_27110 (e.K.aux_sym_62 o (aux_decl_266 (e := e) e.pad) _) _ _), one_mul] at q
  exact ⟨this.symm, q⟩
omit ex m in
theorem aux_iff_lem_1976 {z w : a.R} {u : a.Rˣ} (h : (p : a.R) ∣ z - u * w) : IsUnit (x z) ↔ IsUnit (x w) := by
  obtain ⟨t, q⟩ := h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← IsUnit.mul_iff.trans (and_iff_right (u.isUnit.map x)),
    ← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_mul, eq_add_of_sub_eq q, map_add, map_add, map_mul x, map_mul, map_natCast x,
    (IsLocalRing.residue_eq_zero_iff _).2 (aux_sym_10535 (e := e)), zero_mul, zero_add]
theorem aux_iff_lem_918 (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : aux_sym_10430 D D d α) (o : Over a b η g α) (l : Lift p φ) (l' : Lift p ψ) :
    IsUnit (x (aux_decl_814 e.H e.μ (AuxNs3026 a φ))) ↔ IsUnit (x (η (aux_decl_814 e.H e.μ (AuxNs3026 b ψ)))) := by
  obtain ⟨φ', l₁, c, n⟩ := aux_sym_121 ex m m' w v o l'
  obtain ⟨Y, t, q⟩ := aux_sym_7737 ex m l₁ l
  have c1 := use e.can e.lt.2.2 _ _ _ (aux_sym_493 ex m' l').1 a.R
  obtain ⟨-, _, u⟩ := c1.2.2.1 φ' η _ _ _ aux_decl_77 l₁ (c1.2.1 φ' η c.symm) (aux_sym_493 ex m l₁).1.wn (aux_sym_1372 o).1 (aux_sym_1372 o).2.1 n
  obtain ⟨-, _, u'⟩ := (use e.can e.lt.2.2 _ _ _ (aux_sym_493 ex m l₁).1 a.R).2.2.1 φ (.id _) _ _ 1 aux_decl_77 l ⟨Y, aux_lem_27110 t _ _, q⟩
    (aux_sym_493 ex m l).1.wn aux_lem_28096 aux_lem_30365 (by rw [AuxNs4985, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]; rfl)
  exact (aux_iff_lem_1976 u').trans (aux_iff_lem_1976 u)
omit ex m in
theorem aux_sym_1899 : (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det = aux_decl_814 e.H e.μ G :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    change _ = 2 ↔ _
    omega) (G.submatrix (fun i : {i // e.H.wt i ⬝ᵥ e.μ = 1} => i.1) fun i => i.1)
theorem aux_sym_1870 (l : Lift p φ) : AuxNs6498.AuxNs3026 a φ (AuxNs3026 a φ) := by
  have o := (aux_sym_493 ex m l).1
  obtain ⟨g, u, q⟩ := o.wn
  replace q : AuxNs3026 a φ = _ := q
  refine ⟨fun i => (e.hH.2.1 ▸ o.flat i :), fun z => ?_, u.1.1.unit, aux_eq_lem_6482 (e := e) a.R ▸ q⟩
  rw [q, ← e.hH.2.1, mul_assoc, u.1.2, ← mul_assoc, ← smul_mul_assoc,
    (e.K.aux_sym_1573 _ _ a.aux_sym_7045 (Ideal.mem_span_singleton_self _)).aux_eq_lem_7882, mulVec_mulVec, mul_assoc]
theorem aux_sym_8814 (l : Lift p φ) (l' : Lift p φ') (q : (Fin e.s.m → ℕ) → a.R)
    (h : ∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) (k : ℕ) : ∀ᶠ n in Filter.atTop,
      ∃ Q : aux_sym_5046 e.s.N a.R, AuxNs3026 a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (AuxNs6498.aux_sym_3864 a (AuxNs6498.aux_sym_133 I)).map φ) * AuxNs3026 a φ =
        p ^ k • Q := by
  obtain ⟨Y, ⟨-, q', h', t⟩, w⟩ := aux_sym_7737 ex m l l'
  obtain rfl : q = q' := funext fun I => (aux_sym_6522.aux_decl_298 Fact.out (aux_decl_266 (e := e) aux_decl_77)).aux_lem_7641
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _) ((h I).trans (h' I).symm)
  have j : aux_sym_3864 e.H (aux_sym_78 a (.id _) 0) = AuxNs6498.aux_sym_3864 a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [aux_sym_3864, ih, e.hH.2.1]; rfl
  refine (t k).mono fun n s => ?_
  simp only [j, aux_sym_5566.idealDef_9, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at s
  choose Z z using s
  refine ⟨of Z * AuxNs3026 a φ, ?_⟩
  rw [w, ← sub_mul, ← smul_mul_assoc]
  exact congrArg (· * _) (Matrix.ext fun i j => (z i j).trans (by simp))
theorem aux_decl_336 (l : Lift p φ) (o : a.aux_sym_7508 x y E) (h : IsUnit (x (aux_decl_814 e.H e.μ (AuxNs3026 a φ)))) : ∃ b ∈ e.𝒜 M, ∃ η c x' φ',
    Over b a η c 1 ∧ (∃ E', b.aux_sym_7508 x' y E') ∧ RingHom.comp x' η = x ∧ Lift p φ' ∧ AuxNs6498.AuxNs6441 (AuxNs3026 b φ') := by
  obtain ⟨b, m', η, s⟩ := e.F.loc M a m _ fun u => aux_sym_10535 (isUnit_of_dvd_unit (map_natCast x p ▸ map_dvd x u) h)
  obtain ⟨x', rfl, -⟩ := s.2.2.2.2.2 _ x e.pad.2 h
  obtain ⟨ψ, l', -, n⟩ := aux_sym_121 ex m' m (Nat.coprime_one_left p) aux_lem_5485 s.1.2 l
  obtain ⟨ψ', ⟨l₁, _, ⟨Y, t, rfl⟩, f⟩, -⟩ := (use e.can e.lt.2.2 _ _ _ (aux_sym_493 ex m' l').1 a.R).2.2.2.2 (by
    have := s.2.1
    rw [aux_decl_814, RingHom.map_det] at this
    exact show IsUnit (aux_decl_814 e.H e.μ (AuxNs3026 b ψ)) from aux_sym_3211.1 n ▸ this)
  exact ⟨b, m', η, 1, x', ψ', s.1.2, ⟨E, s.2.2.2.2.1 _ _ _ o⟩, rfl, l₁,
    aux_lem_5231.2 (((aux_sym_493 ex m' l').lift m' l₁ (aux_lem_27110 t _ _)).aux_lem_361 m' (aux_sym_493 ex m' l₁) ▸ f)⟩
theorem aux_sym_369 {b : AuxStruct121 e.v C e.s M} {c : AuxStruct121 e.v C e.s 3} (m' : b ∈ e.𝒜 M) (m'' : c ∈ e.𝒜 3) (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R)
    (s : aux_sym_7859 b c j.toRingHom) (s' : aux_sym_7859 a c (j.trans ι).toRingHom) {ψ} (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) :
    (AuxNs3026 b ψ).map ι = AuxNs3026 a φ := by
  obtain ⟨χ, u⟩ := ring_hom_eq_lem_63 j ψ
  have l' := aux_sym_103 ι l h
  have t := aux_sym_493 ex m'' (aux_sym_103 j l' u)
  rw [(aux_sym_493 ex m' l').aux_lem_361 m' (t.pull m' m'' (RingHom.ext fun f => (u f).symm) s l'),
    (aux_sym_493 ex m l).aux_lem_361 m (t.pull m m'' (RingHom.ext fun f => ((congrArg ι (u f)).trans (h _)).symm) s' l)]
  rfl

end aux_sym_6671.AuxNs2628.N
