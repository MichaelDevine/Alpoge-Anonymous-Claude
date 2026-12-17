import Proofs.MvPolynomial.MvpolyMatrixIdeal29
import Proofs.Matrix.MatrixFinsetCard14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 K A MvPowerSeries
open AuxNs6498 (AuxStruct121)
section
variable {n l p : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : aux_sym_5046 n A}
theorem aux_lem_2262 (h : AuxNs4985 φ G G' k) (h' : AuxNs4985 φ G' G'' k') : AuxNs4985 φ G G'' (k' * k) := by
  rw [AuxNs4985, ← mul_assoc, h', mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem aux_lem_28022 (h : AuxNs4985 φ G G' k) (u : IsUnit k.det) : AuxNs4985 φ G' G k⁻¹ := by
  rw [AuxNs4985, ← mul_nonsing_inv_cancel_right _ G' u, h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem aux_sym_2467 {Λ} {S : Subring A} (h : k ∈ aux_sym_5566.G H Λ S) : k ∈ aux_sym_5566.G H ⊤ ⊤ := (sup_le (aux_sym_5566.aux_sym_10381 fun ν _ _ _ => aux_sym_5566.aux_lem_7219
  (aux_sym_5566.aux_mem_lem_1549 ν trivial trivial)) (aux_sym_5566.aux_sym_2393 fun _ a _ _ _ => aux_sym_5566.aux_mem_lem_2281 (Λ := ⊤) (A := ⊤) a trivial trivial) : aux_sym_5566.T H S ⊔ aux_sym_5566.U H S Λ ≤ aux_sym_5566.G H ⊤ ⊤) h
theorem aux_eq_lem_15608 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {ϖ : Aˣ} (h : ϖ.1 = p) : H.aux_sym_9569 μ ϖ * aux_sym_2935 p H μ A = (p : A) • 1 ∧
    aux_sym_2935 p H μ A * H.aux_sym_9569 μ ϖ = (p : A) • 1 := by
  rw [aux_sym_2935, aux_sym_7836.AuxNs4060.aux_sym_9569, (commute_diagonal _ _).eq, and_self, diagonal_mul_diagonal, smul_one_eq_diagonal]
  refine congrArg _ (funext fun i => ?_)
  rw [← h, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add,
    Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w i)).2), sub_add_cancel, _root_.zpow_one]
theorem aux_sym_7769 {R : Type} [CommRing R] (h : AuxNs4262 p R) (f : Lift p φ) (s : Function.Surjective φ) (ι : A →+* R) (d : aux_sym_10287 R) (x : A) :
    d (ι x) = 0 := aux_lem_465 h.2 fun k => by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨x, rfl⟩ := s x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f x)
    rw [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, map_add, ← nsmul_eq_mul, map_nsmul, Derivation.leibniz_pow,
      ← nsmul_add, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (add_mem (ih y) (Ideal.mul_mem_left _ _ (ih x)))
theorem aux_lem_33302 {Λ} (h : auxDef_3608 H Λ k) : auxDef_3608 H ⊤ k := ⟨h.1, fun _ _ _ => trivial⟩
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q : aux_sym_3628 e} {η : aux_sym_5046 D.n (aux_sym_1633 p)} {Λ : aux_sym_5566.AuxStruct24 e.l}
  {c c' : AuxStruct121 e.w C e.s 3} {h h' b b' g : aux_sym_5046 e.s.N e.K} {k k' : aux_sym_5046 e.s.N ℂ} {G G' j : aux_sym_5046 e.s.N e.W} {Y : aux_sym_5046 e.s.N e.w.V}
variable (e) in
abbrev aux_sym_3549 : aux_sym_5046 e.s.N e.K →+* aux_sym_5046 e.s.N ℂ := e.K.subtype.mapMatrix
variable (e) in
abbrev aux_sym_4323 : aux_sym_5046 e.s.N e.W →+* aux_sym_5046 e.s.N e.K := e.W.subtype.mapMatrix
variable (e) in
abbrev aux_decl_436 : aux_sym_5046 e.s.N e.K →+* aux_sym_5046 e.s.N e.K := (e.σ : e.K →+* e.K).mapMatrix
theorem aux_lem_11776 : Function.Injective (aux_sym_3549 e) := Matrix.map_injective Subtype.val_injective
theorem aux_lem_1942 {x x'} (r : aux_sym_22 P Q) (u : aux_sym_6738 P c x (k * aux_sym_3836 e Y)) (v : aux_sym_6738 Q c x' k) (t : T e.toLoc (aux_sym_78 c) x x' Y) : aux_sym_7106 P Q :=
  let ⟨π, s, y⟩ := t; ⟨r, c, x, x', k, _, π, Y, u, v, s, y⟩
theorem aux_exists_lem_96 (n : aux_sym_7106 P Q) : ∃ c x x' k Y, aux_sym_6738 P c x (k * aux_sym_3836 e Y) ∧ aux_sym_6738 Q c x' k ∧ T e.toLoc (aux_sym_78 c) x x' Y :=
  let ⟨_, c, x, x', k, _, π, Y, u, v, s, y⟩ := n; ⟨c, x, x', k, Y, u, v, π, s, aux_lem_27110 y _ _⟩
theorem aux_lem_12270 {x} (u : aux_sym_6738 P c x k) (g) : aux_sym_6738 (P.aux_sym_53 g) c x (aux_sym_3549 e g * k) :=
  let ⟨_, _, _, w, k, o⟩ := aux_mem_lem_1410 u; aux_sym_4421 u.1 (by rw [Matrix.mul_assoc]; exact aux_lem_30535 w g) k o
theorem aux_lem_13289 (r : aux_sym_22 P Q) (g) : aux_sym_22 P (Q.aux_sym_53 g) ∧ aux_sym_22 (P.aux_sym_53 g) (Q.aux_sym_53 g) :=
  let ⟨P', Q', u, v, w⟩ := r; ⟨⟨P', Q'.aux_sym_53 g, u, aux_lem_30535 v g, w⟩, P'.aux_sym_53 g, Q'.aux_sym_53 g, aux_lem_30535 u g, aux_lem_30535 v g, w⟩
theorem aux_sym_4429 {S : aux_sym_3628 e} (r : aux_sym_22 P Q) (u : Eq Q S) : aux_sym_22 P S := let ⟨P', Q', s, v, w⟩ := r; ⟨P', Q', s, aux_lem_291 (aux_lem_8412 u) v, w⟩
theorem aux_lem_1231 {S : aux_sym_3628 e} (n : aux_sym_7106 P Q) (u : Eq Q S) : aux_sym_7106 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := aux_exists_lem_96 n; aux_lem_1942 (aux_sym_4429 n.1 u) a (aux_sym_4737 b u) t
theorem aux_sym_7737 (q : b * aux_decl_436 e h * aux_sym_4323 e G = (p : e.K) • h) (u : AuxNs4985 e.ringHomDef_149 G' G j) :
    b * aux_decl_436 e (h * aux_sym_4323 e j) * aux_sym_4323 e G' = (p : e.K) • (h * aux_sym_4323 e j) := by
  rw [map_mul, ← smul_mul_assoc, ← q, mul_assoc _ (aux_sym_4323 e G), ← map_mul (aux_sym_4323 e), u, map_mul, ← mul_assoc, ← mul_assoc]
  rfl
theorem aux_sym_5716 : IsRegular (p : e.K) := e.hϖ ▸ e.ϖ.isUnit.isRegular
variable (P h b c G) in
def aux_sym_3725 (x : c.R →+* e.W) : Prop := h ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ aux_sym_6738 P c (e.ι.comp x) (aux_sym_3549 e h) ∧ aux_sym_7528 p e.H (aux_sym_78 c) e.ringHomDef_149 x G ∧
  b * aux_decl_436 e h * aux_sym_4323 e G = (p : e.K) • h
theorem aux_sym_3725.mk {x} (m : aux_sym_3725 P c h b G x) : aux_sym_7954 P h b := ⟨m.1, c, x, m.2.1, _, G, aux_sym_4565 m.2.1.1, m.2.2⟩

variable (E : aux_sym_2532 e)
include E
theorem aux_sym_2532.aux_sym_4542 (m : aux_sym_7954 P h b) : ∃ c G x, aux_sym_3725 P c h b G x :=
  let ⟨u, c, x, a, _, G, f, v, w⟩ := m; ⟨c, G, x, u, a, (E.aux_sym_294 a.1 f).1 v, w⟩
theorem aux_sym_2532.aux_decl_416 {R : Type} [CommRing R] (τ : e.W →+* R) {g : aux_sym_5046 e.s.N R} (m : g ∈ aux_sym_5566.G e.H Λ ⊤) : auxDef_3608 e.H Λ g ∧ g⁻¹ ∈ aux_sym_5566.G e.H Λ ⊤ ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S), φ.mapMatrix g ∈ aux_sym_5566.G e.H Λ ⊤ :=
  let ⟨_, a, u⟩ := E.G; have u := map_natCast τ _ ▸ u.map τ
  ⟨(a.aut u m).1, (a.aut u m).2, fun φ => aux_sym_5566.aux_sym_6413 φ (a.two u) m⟩
theorem aux_sym_2532.aux_sym_10449 : g ∈ aux_sym_5566.G e.H Λ e.W.toSubring ↔ ∃ j ∈ aux_sym_5566.G e.H Λ ⊤, aux_sym_4323 e j = g :=
  let ⟨_, a, u⟩ := E.G; (aux_sym_5566.aux_eq_lem_7060 (H := e.H) e.W.toSubring (a.two (R := e.W) u) Λ).symm ▸ Iff.rfl
theorem aux_sym_2532.aux_decl_209 (a : auxDef_3608 e.H ⊤ j) (m : aux_sym_3549 e (aux_sym_4323 e j) ∈ aux_sym_5566.G e.H ⊤ ⊤) : j ∈ aux_sym_5566.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; b.desc (e.K.subtype.comp e.W.subtype) u a m
theorem aux_sym_2532.aux_sym_3679 {x x' : c.R →+* e.W} (m : c ∈ e.𝒜 3) (y : aux_sym_6522 e.H (aux_sym_78 c) (Ideal.span {(p : e.W)}) x x' j) : j ∈ aux_sym_5566.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; let ⟨s, t, _⟩ := ((E.K ⊤).ty _ _ _ (aux_decl_7 m) _ _ _ _ _ E.aux_decl_266 y.1).2 j y; b.aux_sym_3679 u s (E.aux_sym_4537 ▸ t)
theorem aux_sym_2532.aux_eq_lem_14137 {R : Type} [CommRing R] {m} {a : AuxStruct76 e.s.N m R} (o : a.AuxNs149 p e.H e.μ Λ) {x x'} (t : T e.toLoc a x x' Y) :
    k * aux_sym_3836 e Y⁻¹ * aux_sym_3836 e Y = k ∧ k * aux_sym_3836 e Y * aux_sym_3836 e Y⁻¹ = k := by
  have u := det_lem_27 (t.aux_decl_416 E.v (E.K Λ) o).1
  simp only [mul_assoc, ← map_mul, nonsing_inv_mul _ u, mul_nonsing_inv _ u, map_one, mul_one, and_self]
theorem aux_sym_2532.aux_sym_192 {u} (n : aux_sym_7106 P Q) (v : aux_sym_6738 (Q.aux_decl_212 η) c' u k) : ∃ u' Y, aux_sym_6738 (P.aux_decl_212 η) c' u' (k * aux_sym_3836 e Y) ∧ T e.toLoc (aux_sym_78 c') u' u Y := by
  obtain ⟨c, x, x', h, Y, a, a', t⟩ := aux_exists_lem_96 n
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', rfl, rfl, q, r⟩ := E.aux_sym_1028 a' v
  obtain ⟨z', Z, rfl, s, aux_sym_1323⟩ := t.up E.v (E.K ⊤) (aux_decl_7 m) o.aux_sym_2268 o.ul
  obtain ⟨Y', s', aux_sym_1492⟩ := s.aux_decl_44 E.v (E.K ⊤) (aux_decl_7 v.1) o'.aux_sym_2268
  exact ⟨_, Y', r P z' _ _ n.1 ((iff_of_ring_hom_lem_3.1 s.aux_sym_117).aux_decl_419 aux_sym_2934.aux_sym_169) a (by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, aux_sym_1323, aux_sym_1492, map_mul, map_mul, ← mul_assoc, q, mul_assoc]), s'⟩
theorem aux_sym_2532.aux_sym_5343 {u} (n : aux_sym_7106 P Q) (v : aux_sym_6738 Q c' u k) : ∃ u' Y, aux_sym_6738 P c' u' (k * aux_sym_3836 e Y) ∧ T e.toLoc (aux_sym_78 c') u' u Y :=
  aux_sym_6640 P ▸ E.aux_sym_192 n ((aux_sym_6640 Q).symm ▸ v)
theorem aux_sym_2532.trans {S : aux_sym_3628 e} (n : aux_sym_7106 P Q) (n' : aux_sym_7106 Q S) : aux_sym_7106 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := aux_exists_lem_96 n'; let ⟨_, _, a', t'⟩ := E.aux_sym_5343 n a
  aux_lem_1942 (aux_lem_15017 E.aux_lem_226 n.1 n'.1) (by rwa [map_mul, ← mul_assoc]) b (t'.trans E.v (E.K ⊤) (aux_decl_7 a.1) t)
theorem aux_sym_2532.aux_sym_5103 {x x'} (n : aux_sym_7106 P Q) (u : aux_sym_6738 P c x k) (v : aux_sym_6738 Q c x' k') (t : T e.toLoc (aux_sym_78 c) x x' Y) : k = k' * aux_sym_3836 e Y := by
  obtain ⟨z, Z, a, s⟩ := E.aux_sym_5343 n v
  obtain ⟨rfl, rfl⟩ := E.aux_sym_4737 u a (((iff_of_ring_hom_lem_3.1 t.aux_sym_117).aux_decl_419 aux_sym_2934.aux_sym_169).aux_decl_419 ((iff_of_ring_hom_lem_3.1 s.aux_sym_117).aux_decl_419 aux_sym_2934.aux_sym_169))
  rw [s.aux_lem_361 E.v (E.K ⊤) (aux_decl_7 v.1) t]
theorem aux_sym_2532.aux_eq_lem_11867 {x u} (m : aux_sym_3725 P c h b G x) (i : η ∈ e.aux_sym_6952) (v : aux_sym_6738 (P.aux_decl_212 η) c' u k) :
    ∃ x' j G', u = e.ι.comp x' ∧ j ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ aux_sym_3725 (P.aux_decl_212 η) c' (h * aux_sym_4323 e j) b G' x' := by
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := m
  obtain ⟨k₁, aux_sym_5336, -, aux_sym_5555⟩ := (E.hk P c _ _ aux_sym_1112 η i).2 _ _ _ v
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', s, rfl, q, -⟩ := E.aux_sym_1028 aux_sym_1112 v
  obtain ⟨w, rfl, rfl⟩ := E.eq_of_ring_hom_lem_168 m aux_sym_1112.1 o s
  obtain ⟨F, f1, -⟩ := (E.fb _ f m w).1
  obtain ⟨G', f2, -⟩ := (E.fb _ c' v.1 (w.comp φ')).1
  have a := of_ring_hom_lem_48 o'.aut w
  obtain rfl : k = aux_sym_3549 e (h * aux_sym_4323 e (Γ.map w * (Γ'.map w)⁻¹)) := by
    rw [map_mul, map_mul, map_mul, ← mul_assoc, show aux_sym_3549 e h * aux_sym_3549 e (aux_sym_4323 e (Γ.map w)) = k * aux_sym_3549 e (aux_sym_4323 e (Γ'.map w)) from q, mul_assoc,
      ← map_mul, ← map_mul, mul_nonsing_inv _ (det_lem_27 a), map_one, map_one, mul_one]
  rw [map_mul, mul_assoc] at aux_sym_5555
  have j := E.aux_decl_209 (aux_lem_31527 (of_ring_hom_lem_48 o.aut w) (aux_lem_28887 a)) (inv_eq_left_inv (((E.aux_decl_416 e.W.subtype m1).1.1.1.map (aux_sym_3549 e)).mul_left_cancel
    (aux_sym_5555.symm.trans (mul_one _).symm)) ▸ (E.aux_decl_416 (e.K.subtype.comp e.W.subtype) (aux_sym_2467 aux_sym_5336)).2.1)
  exact ⟨_, _, G', rfl, j, mul_mem m1 ((E.aux_decl_416 (.id _) j).2.2 _), v, f2,
    aux_sym_7737 aux_sym_3185 (aux_lem_2262 (aux_lem_28022 (o'.fb w F G' f1 f2) (det_lem_27 a)) (o.fb w F G f1 aux_sym_9946))⟩
theorem aux_sym_2532.aux_sym_3054 {x} (m : aux_sym_3725 P c h b G x) : ∃ j ∈ aux_sym_5566.G e.H ⊤ ⊤, h⁻¹ * b * aux_decl_436 e h = aux_sym_4323 e j * e.H.aux_sym_9569 e.μ e.ϖ := by
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := m
  obtain ⟨g, a, q⟩ := ((E.fb _ c aux_sym_1112.1 x).2 G aux_sym_9946).1
  obtain ⟨Y, y, q'⟩ := aux_sym_9946
  obtain ⟨g₀, g1, g2⟩ := e.fld_1150.inr 3 c aux_sym_1112.1 _ (e.ι.comp x) (aux_sym_4565 aux_sym_1112.1)
  obtain ⟨d1, d2⟩ := aux_eq_lem_15608 (aux_sym_6537 e.toAuxStruct242) e.hϖ
  have aux_sym_1323 : aux_sym_4323 e G = aux_sym_2935 p e.H e.μ e.K * aux_sym_4323 e g := by rw [q, map_mul, ← eq_of_ring_hom_lem_222 e.W.subtype]; rfl
  have : aux_sym_3549 e (aux_sym_4323 e g) = aux_sym_3549 e (e.H.aux_sym_9569 e.μ e.ϖ * aux_sym_4323 e Y) * g₀ := aux_eq_lem_12856 (.of_ne_zero (Nat.cast_ne_zero.2 (aux_decl_168 (p := p)).ne_zero)) (by
    rw [← mul_smul_comm, ← g2, show (p : ℂ) • aux_sym_3549 e (aux_sym_4323 e g) = aux_sym_3549 e ((p : e.K) • aux_sym_4323 e g) from rfl, ← smul_one_mul, ← d1, mul_assoc,
      ← aux_sym_1323, q', map_mul (aux_sym_4323 e), ← mul_assoc, map_mul]
    rfl)
  have j := E.aux_decl_209 a (this ▸ mul_mem ((E.aux_decl_416 e.W.subtype (mul_mem (aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 _ trivial trivial))
    ((E.aux_decl_416 (.id _) (E.aux_sym_3679 aux_sym_1112.1 y)).2.2 _))).2.2 _) g1)
  refine ⟨_, (E.aux_decl_416 (.id _) j).2.1, aux_eq_lem_12856 aux_sym_5716 ?_⟩
  rw [← mul_smul_one, ← d2, ← mul_one (aux_sym_2935 _ _ _ _), ← map_one (aux_sym_4323 e), ← mul_nonsing_inv _ (det_lem_27 a), map_mul, ← mul_assoc (aux_sym_2935 _ _ _ _),
    ← aux_sym_1323, mul_assoc (aux_sym_4323 e G), ← mul_assoc, mul_assoc h⁻¹, mul_assoc h⁻¹, aux_sym_3185, mul_smul_comm,
    nonsing_inv_mul _ (det_lem_27 (E.aux_decl_416 e.W.subtype m1).1), smul_one_mul]
theorem aux_sym_2532.aux_sym_1126 {x x'} (m : aux_sym_3725 P c h b G x) (m' : aux_sym_3725 Q c' h' b' G' x') (r : aux_sym_22 P Q) : ∃ z, ∃ j ∈ aux_sym_5566.G e.H ⊤ ⊤, ∃ F, ∃ Y ∈ aux_sym_5566.G e.H ⊤ ⊤,
    aux_sym_3725 Q c (h' * aux_sym_4323 e j) b' F z ∧ T e.toLoc (aux_sym_78 c) (e.ι.comp x) (e.ι.comp z) (Y.map e.ι) ∧ AuxNs4985 e.ringHomDef_149 G F Y := by
  obtain ⟨u, k, v, n⟩ := aux_exists_lem_365 E.aux_lem_226 m.2.1 r m'.2.1
  obtain ⟨z, j, F, rfl, aux_sym_7167, w⟩ := E.aux_eq_lem_11867 m' aux_mem_lem_2575 ((aux_sym_6640 Q).symm ▸ v)
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (aux_decl_7 v.1) _ _ _ _ _ E.aux_decl_266 (E.aux_lem_87 n)).1
  exact ⟨z, j, aux_sym_7167, F, Y, E.aux_sym_3679 v.1 y, aux_sym_6640 Q ▸ w, E.t y, ((E.fb _ c v.1 x).2 G m.2.2.1).2 z F Y w.2.2.1 y⟩
theorem aux_sym_2532.aux_decl_336 (m : h ∈ aux_sym_5566.G e.H ⊤ ⊤) (q : b * g = (p : e.K) • h) : IsUnit b ∧ IsUnit g :=
  have := (isUnit_iff_isUnit_det _).1 (q ▸ e.hϖ ▸ (E.aux_decl_416 e.W.subtype m).1.1.1.smul e.ϖ : IsUnit (b * g))
  by rwa [det_mul, IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at this

omit E
variable (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (aux_sym_1524 : aux_sym_5566.auxDef_11238) (aux_sym_7314 : auxDef_6781) (red : auxDef_12687)
include ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red
theorem aux_sym_847 : auxDef_996 := fun D C g s => (aux_sym_6527 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s).imp fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := aux_exists_lem_96 n
    refine ⟨aux_lem_1942 (aux_lem_6399 E.aux_lem_226 n.1) ((E.aux_eq_lem_14137 (aux_decl_7 u.1) t).2.symm ▸ v) u (t.symm E.v K (aux_decl_7 u.1)), fun S w => w.elim (E.trans n) (aux_lem_1231 n),
      fun η i => ?_, fun g => aux_lem_1942 (aux_lem_13289 n.1 g).2 (by rw [mul_assoc]; exact aux_lem_12270 u g) (aux_lem_12270 v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.aux_sym_192 n w
      exact aux_lem_1942 (E.aux_sym_2058 P Q n.1 η (aux_mem_lem_378 i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.aux_sym_5343 n a'
    obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := (E.hk P c _ _ a 1 aux_mem_lem_2575).2 _ _ _ ((aux_sym_6640 P).symm ▸ w)
    have r : h⁻¹ * h' * (aux_sym_3836 e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← aux_sym_725, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := of_det_lem_7 aux_sym_4350 (det_lem_27 (E.aux_decl_416 (e.K.subtype.comp e.W.subtype) (aux_sym_2467 aux_sym_7167)).1).isRegular
      (inv_eq_right_inv r ▸ aux_lem_100 f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.aux_sym_2534 E.v K (aux_decl_7 w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact aux_lem_6074 E.aux_lem_226 w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.aux_sym_4542 m
  have u := m.2.1
  have o := aux_decl_7 u.1
  have d := fun {g} (m : g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring e.K)) => det_lem_27 (E.aux_decl_416 e.W.subtype m).1
  refine ⟨aux_lem_1942 ?_ (by rwa [map_one, mul_one]) u (.aux_sym_169 E.v K o _), (E.aux_sym_3054 m).elim fun j w => ⟨_, E.aux_sym_10449.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => aux_sym_3725.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact aux_lem_12270 u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := aux_mem_lem_1410 u
    exact aux_lem_19898 (aux_lem_21268 w) (aux_lem_21268 w) k (aux_sym_7579.aux_sym_169 (aux_lem_8419 o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, aux_sym_7167, w⟩ := E.aux_eq_lem_11867 m i w
    exact ⟨_, w.mk, _, E.aux_sym_10449.2 ⟨j, aux_sym_7167, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = aux_decl_436 e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.aux_decl_416 e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.aux_sym_4542 m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, aux_sym_7167, F, Y, aux_sym_2778, w, t, q⟩ := E.aux_sym_1126 m m' n.1
      obtain rfl : h = h' * aux_sym_4323 e j * aux_sym_4323 e Y := aux_lem_11776 ((E.aux_sym_5103 n u w.2.1 t).trans (map_mul (aux_sym_3549 e) _ (aux_sym_4323 e Y)).symm)
      have s := aux_sym_7737 w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.aux_decl_416 (.id _) (mul_mem aux_sym_7167 aux_sym_2778)
      exact ⟨(E.aux_decl_336 m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.aux_sym_10449.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (det_lem_27 i.1), map_one, mul_one]⟩
    obtain ⟨z, j, aux_sym_7167, F, Y, aux_sym_2778, w, t, -⟩ := E.aux_sym_1126 m m' r
    have i := mul_mem w.1 ((E.aux_decl_416 (.id _) aux_sym_2778).2.2 e.W.subtype)
    have s : ∀ g, aux_sym_3549 e g * aux_sym_3549 e (h' * aux_sym_4323 e j) * aux_sym_3836 e (Y.map e.ι) = aux_sym_3549 e (g * (h' * aux_sym_4323 e j * aux_sym_4323 e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (aux_sym_4323 e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.aux_decl_416 e.W.subtype i).2.1, aux_lem_1942 (aux_lem_13289 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (aux_lem_12270 w.2.1 _) t⟩, fun g n => by
        rw [aux_lem_11776 ((E.aux_sym_5103 n.2 u (aux_lem_12270 w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.aux_sym_7426 E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 t.aux_sym_117) (aux_sym_3549 e h * aux_sym_3836 e Y⁻¹)
  refine ⟨Q, c, x', _, aux_lem_1942 r ((E.aux_eq_lem_14137 o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = aux_sym_3549 e h * aux_sym_3836 e Y⁻¹ * aux_sym_3836 e Y from (E.aux_eq_lem_14137 o t).1.symm, mul_assoc _ (aux_sym_3836 e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.aux_decl_416 e.W.subtype m.1).1.1.1.map (aux_sym_3549 e)).mul ((aux_lem_28887 (t.aux_decl_416 E.v K o).1).1.1.map (aux_sym_3836 e))))]⟩

theorem aux_sym_8326 (aux_sym_6733 : ringHomDef_10) (aux_sym_445 : idealRingHomDef_10) : auxDef_11107 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_sym_6527 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c2, -, h2⟩ := aux_sym_6733 _ _ g.H g.hH.1
  obtain ⟨aux_sym_10146, -, h3⟩ := aux_sym_445 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + aux_sym_10146, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, aux_sym_5270, rfl⟩ i ⟨j, aux_sym_3336, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, aux_sym_9946, aux_sym_3185⟩ := E.aux_sym_4542 m
  obtain ⟨k, aux_sym_5336, rfl⟩ := E.aux_sym_10449.1 aux_sym_5270
  obtain ⟨j, aux_sym_7167, rfl⟩ := E.aux_sym_10449.1 aux_sym_3336
  have w := aux_sym_7314.2 p e.toLoc
  have aux_sym_1197 := (E.aux_decl_416 (.id _) aux_sym_5336).1
  have aux_sym_10368 := (E.aux_decl_416 (.id _) aux_sym_7167).1
  obtain ⟨n, a, o, aux_sym_9569, aux_sym_2072, aux_sym_6713⟩ := h2 Λ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242) _ e.ringHomDef_149 _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, aux_lem_28887 aux_sym_10368, rfl⟩
  have cm : AuxNs4985 e.ringHomDef_149 (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.aux_decl_336 m1 aux_sym_3185).1.mul_left_cancel (show _ * aux_sym_4323 e _ = _ * aux_sym_4323 e _ by
      rw [aux_sym_6713, map_mul, ← mul_assoc, aux_sym_3185, map_mul, show aux_sym_4323 e (k.map e.ringHomDef_149) = aux_decl_436 e (aux_sym_4323 e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (det_lem_27 (E.aux_decl_416 e.W.subtype i).1), mul_assoc (h * aux_sym_4323 e k),
        show (h * aux_sym_4323 e k)⁻¹ * b * aux_decl_436 e (h * aux_sym_4323 e k) = _ from q, map_mul, show aux_sym_4323 e (aux_sym_2935 p e.H e.μ e.W) = _ from eq_of_ring_hom_lem_222 _,
        mul_assoc (h * aux_sym_4323 e k), mul_assoc (aux_sym_4323 e j), ← mul_assoc (e.H.aux_sym_9569 _ _), (aux_eq_lem_15608 (aux_sym_6537 e.toAuxStruct242) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (det_lem_27 aux_sym_10368), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, aux_sym_2616, aux_sym_9157⟩, Y, y, aux_sym_3991⟩, -⟩ := h3 ⊤ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242) _ _ _ (aux_decl_7 u.1) _ n e.ringHomDef_149 a.φ x G a.G k⁻¹ aux_sym_9569
    (E.aux_sym_4537 ▸ inferInstance) aux_sym_9946 (o.wn.imp fun _ t => ⟨aux_lem_33302 t.1, t.2⟩) (aux_lem_28887 aux_sym_1197) (aux_lem_28022 cm (det_lem_27 aux_sym_1197))
  obtain ⟨Q, r, v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 (E.t y).aux_sym_117) (aux_sym_3549 e (h * aux_sym_4323 e k) * aux_sym_3549 e (aux_sym_4323 e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(aux_sym_2072 i).1, aux_sym_9569.2.2.1 i⟩, aux_sym_9569.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, aux_sym_4565 u.1, aux_sym_2616, aux_sym_9157⟩, _, i, Q, aux_lem_1942 r (by
    rwa [show aux_sym_3836 e (Y.map e.ι) = aux_sym_3549 e (aux_sym_4323 e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from aux_sym_3991, mul_assoc, ← map_mul, mul_nonsing_inv _ (det_lem_27 aux_sym_1197), map_one, mul_one]) v (E.t y), v⟩, rfl⟩

theorem aux_sym_4405 (aux_sym_1652 : ringHomDef_120) : auxDef_11336 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_sym_6527 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c2, -, h2⟩ := aux_sym_1652 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, aux_sym_2072, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, aux_sym_2616, aux_sym_9157⟩, h, i, P, aux_sym_10648, u⟩ Z ρ z aux_sym_3459 r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := aux_sym_7314.2 p e.toLoc
  have aux_sym_1197 : auxDef_3608 e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, aux_sym_9551, aux_sym_5355, t, fl⟩ := T.aux_sym_7426 E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (aux_sym_3459 i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.aux_decl_44 E.v (E.K ⊤) (aux_decl_7 u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (aux_decl_7 u.1) fun i =>
    h2 Λ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242) _ _ a o _ _ _ _ ⊤ n e.ringHomDef_149 a.φ (.id _) F a.G G _ (aux_lem_7800 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (aux_sym_2072 i).2, pc⟩ ⟨1, K.aux_sym_62 o (ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 o.pad.1) a.φ, (one_mul _).symm⟩ aux_sym_2616
      (aux_lem_28022 aux_sym_9157 (det_lem_27 aux_sym_1197)) _ (aux_sym_7769 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 t'.aux_sym_117) (aux_sym_3549 e h * aux_sym_3836 e Y⁻¹ * aux_sym_3836 e (κ.map ev))
  have n' : aux_sym_7106 Q U := E.trans aux_sym_10648 (aux_lem_1942 r (by
    rw [aux_lem_25977 (det_lem_27 aux_sym_1197), aux_lem_25977 (det_lem_27 aux_sym_1197)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (det_lem_27 (of_ring_hom_lem_48 aux_sym_1197 (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 aux_sym_1197 ev)), map_mul, ← mul_assoc, (E.aux_eq_lem_14137 o t).1]) v t')
  obtain ⟨y, b, F', s, aux_sym_1352, -⟩ := aux_mem_lem_1410 v
  obtain ⟨_, aux_sym_3824, aux_sym_1959⟩ := E.G
  have ay := t.aux_decl_416 E.v K o
  have gi := mul_mem ((E.aux_decl_416 e.W.subtype i).2.2 e.K.subtype) ((E.aux_decl_416 e.ι (E.aux_decl_416 e.ι (aux_sym_3824.aux_sym_3679 (map_natCast e.ι _ ▸ aux_sym_1959.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have aux_sym_6346 : AuxNs462 I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (aux_sym_5355 f)
  refine ⟨_, ev, _, aux_sym_1352, aux_lem_1231 n' s, ⟨(aux_lem_1231 n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (aux_decl_233 (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, aux_sym_4737 v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.aux_sym_4369 _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => aux_lem_8257 _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using aux_sym_6346 (.C (constantCoeff f)), fun j => by
        simp [(aux_sym_2072 j).1]⟩ ⟨aux_lem_8257 _, fun _ => rfl⟩) (.C x)
  · refine (aux_iff_lem_35.1 (by simpa using Ideal.mem_span_singleton.1 (aux_sym_5355 (X j)))).trans (aux_sym_9551.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ aux_sym_3459 i)
    rw [u, aux_lem_102]
    exact r1
  rwa [show e.C h = aux_sym_3549 e h * aux_sym_3836 e Y⁻¹ * aux_sym_3836 e Y from (E.aux_eq_lem_14137 o t).1.symm, mul_assoc _ (aux_sym_3836 e Y),
    nonsing_inv_mul_cancel_left _ _ (det_lem_27 (E.aux_decl_416 (e.K.subtype.comp e.W.subtype) gi).1)]

end aux_sym_6671.aux_sym_4504.aux_sym_10933
