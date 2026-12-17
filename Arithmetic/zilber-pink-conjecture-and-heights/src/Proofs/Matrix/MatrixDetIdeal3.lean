import Proofs.Matrix.MatrixIdealLocalRing10
import Proofs.Matrix.MatrixDetIdealEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
section
variable {n l p : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : aux_sym_5046 n A}
theorem aux_sym_9684 (f : aux_sym_4890 1 A) : X 0 ∣ f - C (constantCoeff f) := X_dvd_iff.2 fun m h => by
  obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp
theorem eq_of_ring_hom_lem_23 {φ₀ : A →+* A} {φ : aux_sym_4890 1 A →+* aux_sym_4890 1 A} (p0 : p ≠ 0) (h : ringHomDef_14 p φ₀ φ) : φ₀.comp constantCoeff = constantCoeff.comp φ :=
  RingHom.ext fun f => by
    obtain ⟨g, t⟩ := aux_sym_9684 f
    rw [sub_eq_iff_eq_add.1 t]; simp [h.2.2.1, h.2.2.2, p0]
theorem aux_eq_lem_6005 (h : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → Y j b = 0) : aux_decl_814 H μ (X' * Y) = aux_decl_814 H μ X' * aux_decl_814 H μ Y := by
  rw [aux_decl_814, aux_decl_814, aux_decl_814, ← det_mul]
  congr 1; ext a b
  rw [submatrix_apply, mul_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ H.wt i ⬝ᵥ μ = 1})) fun j _ => mul_eq_zero_of_right _ (h j b j.2 b.2), add_zero]
  rfl
theorem aux_lem_17408 (τ : A →+* B) : aux_decl_814 H μ (G.map τ) = τ (aux_decl_814 H μ G) := (τ.map_det _).symm
theorem of_det_lem_20 {Λ φ} (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : AuxNs4262 p A) (c : AuxNs4985 φ G₁ G k) (u : aux_sym_1456 p H μ Λ G₁) (a : IsUnit k.det)
    (f : AuxNs6441 H μ k) (h : IsUnit (aux_decl_814 H μ G)) : IsUnit (aux_decl_814 H μ G₁) := by
  have z : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → k j b = 0 := fun j b s t => f j b (by have := abs_le.1 (w j); omega)
  have i : IsUnit (aux_decl_814 H μ k) := .of_mul_eq_one_right (aux_decl_814 H μ k⁻¹) (by
    rw [← aux_eq_lem_6005 z, nonsing_inv_mul _ a, aux_decl_814, submatrix_one _ Subtype.val_injective, det_one])
  have := (h.mul i).map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  rw [← aux_eq_lem_6005 z, c, ← aux_lem_17408, Matrix.map_mul, aux_eq_lem_6005, aux_lem_17408 (G := G₁)] at this
  · exact aux_sym_9398 ((Ideal.span_singleton_le_iff_mem _).2 (aux_sym_6424.aux_sym_211 P)) (isUnit_of_mul_isUnit_right this)
  obtain ⟨g, -, rfl⟩ := u
  intro j b s _
  rw [map_apply, aux_sym_2935, diagonal_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
    (by have := abs_le.1 (w j); omega)))
end
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
variable (e) in
structure AuxNs3644 : Prop extends AuxStruct224 e where
  aux_sym_1486 : powerSeriesIdealRingHomDef
  aux_sym_445 : ∀ m (R : Type) [CommRing R] (a : AuxStruct76 _ m R), a.AuxNs149 p e.H e.μ ⊤ → ∀ (A : Type) [CommRing A] m' φ₀
    (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, ringHomDef_14 p φ₀ φ → IsReduced (A ⧸ Ideal.span {(p : A)}) → aux_sym_7528 p e.H a φ₀ x₀ G₀ →
    aux_sym_1456 p e.H e.μ ⊤ G → auxDef_3608 e.H ⊤ k₀ → AuxNs4985 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × aux_sym_5046 _ _,
    auxDef_3608 e.H ⊤ z.2 ∧ AuxNs6441 e.H e.μ z.2 ∧ (∃ G₁, aux_sym_7528 p e.H a φ z.1 G₁ ∧ AuxNs4985 φ G₁ G z.2) ∧
    ∃ Y, aux_sym_6522 e.H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
  aux_sym_4114 : ∀ (r : aux_sym_7723 e.toLoc) N (𝔞 : aux_sym_7833 r N), Pair p e.H e.μ ⊤ r.φ₁ N 𝔞.G 𝔞.G' 𝔞.Γ ∧ e.aux_sym_7879 ⊤ 𝔞.b 𝔞.h (𝔞.G.map constantCoeff) ∧
    e.aux_sym_7879 ⊤ 𝔞.b 𝔞.h' (𝔞.G'.map constantCoeff)
theorem aux_lem_26170 (k : aux_sym_9184 AuxStruct224) (aux_sym_1486 : powerSeriesIdealRingHomDef) (aux_sym_445 : idealRingHomDef_10) : aux_sym_9184 AuxNs3644 := (k.aux_decl_400 ((aux_sym_4258 aux_sym_445).aux_decl_400 (aux_sym_4258 (aux_sym_4114 aux_sym_1486)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, aux_sym_1486, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.aux_sym_5994 s).2.2 1 _ _ _ _ r.aux_sym_9569.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩
variable {L L' N d : ℕ} {r : aux_sym_7723 e.toLoc} {𝔞 : aux_sym_7833 r N} {P P' Q Q' : aux_sym_3628 e}
theorem aux_eq_lem_13834 (r : aux_sym_7723 e.toLoc) : e.ringHomDef_149.comp constantCoeff = constantCoeff.comp r.φ₁ := eq_of_ring_hom_lem_23 aux_decl_168.ne_zero r.aux_sym_9569.1
theorem aux_sym_3807 (r : aux_sym_7723 e.toLoc) : AuxNs790 e (r.ι.comp C) r.φ := ⟨r.aux_sym_3807.1, r.aux_sym_3807.2.1, RingHom.ext fun c =>
  (DFunLike.congr_fun r.aux_sym_9569.2.1 (C c)).trans (congrArg r.ι (r.aux_sym_9569.1.2.2.2 c)), r.aux_sym_3807.2.2.1⟩
theorem aux_sym_7042 {f} (h : ¬ (p : aux_sym_4890 1 e.W) ∣ f) : IsUnit (r.ι f) := by
  obtain ⟨y, i, m, t⟩ := r.aux_sym_3807.2.2.1.exists_inv fun z => h (r.aux_sym_3807.2.2.2 f (Ideal.mem_span_singleton.1 z))
  exact isUnit_of_mul_isUnit_right (aux_sym_10933.aux_sym_5020 (z := y * r.ι f) r.aux_sym_3807.1.2 (by rw [← t, sub_add_cancel_left]; exact neg_mem m))
theorem aux_exists_lem_521 {a a' : AuxStruct121 e.w 𝒞 e.s L} {x x'} (s : 𝔞.AuxNs57 a a' x x' P Q) :
    (∃ E, a.aux_sym_7508 (e.ι.comp x) P.y E) ∧ ∃ E, a'.aux_sym_7508 (e.ι.comp x') Q.y E :=
  let ⟨_, _, _, _, _, _, _, _, u, v, ⟨_, E, w, _⟩, ⟨_, E', w', _⟩, _⟩ := s; ⟨⟨E, u ▸ w⟩, E', v ▸ w'⟩
namespace AuxNs3644
variable (κ : AuxNs3644 e)
include κ
theorem pS : AuxNs4262 p (aux_sym_4890 1 e.W) := (κ.aux_sym_1486 p 1 _ _ aux_decl_168 κ.aux_sym_5994 κ.aux_sym_3329).2.2.1
theorem aux_sym_7881 (r : aux_sym_7723 e.toLoc) : Lift p r.φ₁ := (κ.aux_sym_1486 p 1 _ _ aux_decl_168 κ.aux_sym_5994 κ.aux_sym_3329).2.1 _ r.aux_sym_9569.1
theorem aux_sym_8973 (r : aux_sym_7723 e.toLoc) : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun f h =>
  aux_eq_zero_lem_1112 κ.pS fun i => aux_lem_2370 r.aux_sym_3807.2.2.2 r.aux_sym_3807.1.1 i f (h ▸ dvd_zero _)
section
variable {a : AuxStruct121 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)} {f : a.R →+* aux_sym_4890 1 e.W}
include ha
theorem aux_sym_7575 {x k₀} (w : aux_sym_1456 p e.H e.μ ⊤ G) (h : ringHomDef_135 a e.ringHomDef_149 (G.map constantCoeff) x k₀) : ∃! z : (a.R →+* aux_sym_4890 1 e.W) × aux_sym_5046 _ _,
    ringHomDef_135 a r.φ₁ G z.1 z.2 ∧ constantCoeff.comp z.1 = x ∧ z.2.map constantCoeff = k₀ := by
  obtain ⟨φ, l, u, v, G₀, fb, c⟩ := h
  have := (Ideal.isRadical_iff_quotient_reduced _).1 (κ.ideal_eq_lem_64 ▸ maximalIdeal.isMaximal e.W).isPrime.isRadical
  obtain ⟨z, ⟨h1, h2, h3, Y, t, s⟩, aux_sym_1952⟩ := κ.aux_sym_445 _ _ _ (aux_sym_10933.aux_lem_7800 e ha l) _ 1 _ _ x G₀ G k₀ r.aux_sym_9569.1 this fb w u c
  have i := det_lem_27 (of_ring_hom_lem_48 h1 constantCoeff)
  obtain ⟨rfl, rfl⟩ := κ.aux_sym_2534 ha (κ.aux_decl_266 κ.aux_sym_5994) t.1 (aux_lem_3969 t) (by
    rw [← nonsing_inv_mul_cancel_left _ Y i, s]; exact aux_sym_3805 (aux_lem_100 (aux_decl_667 h2 _) i) v)
  refine ⟨z, ⟨⟨φ, l, h1, h2, h3⟩, rfl, mul_one (z.2.map constantCoeff) ▸ s⟩, fun z' ⟨g, g1, g2⟩ => ?_⟩
  obtain ⟨aux_sym_8244, aux_sym_10718, G₁, aux_sym_1654, aux_sym_4651⟩ := aux_iff_lem_1770.1 g
  exact aux_sym_1952 z' ⟨aux_sym_8244, aux_sym_10718, ⟨G₁, κ.aux_lem_26778 ha κ.pS (κ.aux_sym_7881 r) aux_sym_1654 l, aux_sym_4651⟩, 1, g1 ▸ κ.k.aux_sym_62 (aux_sym_10933.aux_lem_7800 e ha l) (κ.aux_decl_266 κ.aux_sym_5994) _, (mul_one _).trans g2⟩
theorem aux_decl_623 {c} (h : ∀ i, a.d i c = 0) : f c = C (constantCoeff (f c)) := by
  have q : ∀ (u : e.W) (g : aux_sym_4890 1 e.W) m, coeff m (rescale (fun _ => u) g) = u ^ m 0 * coeff m g := fun u g m => by
    rw [coeff_rescale, Finsupp.prod_pow, Fin.prod_univ_one]
  have := κ.aux_sym_2745 ha (x := (rescale fun _ => 0).comp f) (x' := (rescale fun _ => (p : e.W)).comp f) (κ.aux_decl_266 κ.pS) (fun s => by
    choose u hu using fun m : ℕ => sub_dvd_pow_sub_pow (p : e.W) 0 m
    refine Ideal.mem_span_singleton.2 ⟨fun m => u (m 0) * coeff m (f s), MvPowerSeries.ext fun m => ?_⟩
    rw [map_sub, RingHom.comp_apply, RingHom.comp_apply, q, q, ← sub_mul, hu, ← map_natCast C, sub_zero, mul_assoc]
    exact (coeff_C_mul m (fun m => u (m 0) * coeff m (f s)) _).symm) h
  rw [← rescale_zero_apply]
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (coeff m) this
  rw [RingHom.comp_apply, RingHom.comp_apply, q, q] at this
  refine Eq.symm ((q 0 _ m).trans ?_)
  obtain z | z := eq_or_ne (m 0) 0
  · rw [z, pow_zero, one_mul]
  · rw [zero_pow z, zero_mul] at this ⊢
    exact ((κ.aux_sym_5994.1.pow _).left.mul_left_eq_zero_iff.1 this.symm).symm
theorem aux_sym_297 {y E} (o : a.aux_sym_7508 (e.ι.comp (constantCoeff.comp f)) y E) {A : Type} [CommRing A] {i : aux_sym_4890 1 e.W →+* A} {I π z}
    (P : aux_sym_6279 p I π) (m : AuxNs462 (Ideal.span {π}) (i.comp f) z) : aux_sym_7730 e a (i.comp C) z :=
  ⟨_, y, E, o, fun _ h => ⟨_, rfl, (κ.aux_sym_2745 ha P m h).symm.trans (congrArg i (κ.aux_decl_623 ha h))⟩⟩
theorem aux_exists_lem_540 (F : ringHomDef_135 a r.φ₁ G f k) (h : ¬ (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ G) :
    ∃ G₁, AuxNs3051 e a r.φ (r.ι.comp f) G₁ ∧ IsUnit (aux_decl_814 e.H e.μ G₁) :=
  let ⟨u, v, G₁, s, t⟩ := aux_iff_lem_1770.1 (of_ring_hom_lem_209 F r.ι r.aux_sym_9569.2.1)
  ⟨G₁, s, of_det_lem_20 (aux_sym_9586 e.toAuxStruct242) r.aux_sym_3807.1 t (κ.aux_lem_24327 ha r.aux_sym_3807.1 r.aux_sym_3807.2.1 s) (det_lem_27 u) v (aux_lem_17408 r.ι ▸ aux_sym_7042 h)⟩
end
variable {a a' c : AuxStruct121 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem of_coprime_lem_5 (s : 𝔞.AuxNs57 a a' x x' P Q) {b b' : AuxStruct121 e.w 𝒞 e.s (3 * L')} (hb : b ∈ e.𝒜 _) (hb' : b' ∈ e.𝒜 _) {η g α η' g' α' θ}
    (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α')
    (m : P'.a ∈ aux_sym_8795 D p 3) (m' : Q'.a ∈ aux_sym_8795 D p 3) (u : P'.y = aux_sym_79 α P.y ∧ P'.a = aux_sym_4055 p α * P.a * θ ∧ P'.E * aux_decl_38 α = P.E)
    (v : Q'.y = aux_sym_79 α' Q.y ∧ Q'.a = aux_sym_4055 p α' * Q.a * θ ∧ Q'.E * aux_decl_38 α' = Q.E) : 𝔞.AuxNs57 b b' (x.comp η) (x'.comp η') P' Q' := by
  obtain ⟨ha, ha', aux_sym_8069, mQ, f, k, f', k', rfl, rfl, ⟨F, W⟩, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have aux_sym_2187 := dvd_mul_right 3 L
  refine ⟨hb, hb', m, m', f.comp η, _, f'.comp η', _, rfl, rfl, ⟨κ.aux_lem_7539 ha κ.pS (κ.aux_sym_7881 r) hb c h o F,
    by rw [Matrix.map_mul]; exact aux_lem_6617 κ.aux_lem_226 aux_sym_2187 h o W u.1 u.2.2⟩, ⟨κ.aux_lem_7539 ha' κ.pS (κ.aux_sym_7881 r) hb' c h' o' F',
    by rw [Matrix.map_mul]; exact aux_lem_6617 κ.aux_lem_226 aux_sym_2187 h' o' W' v.1 v.2.2⟩, z.comp η', _, κ.aux_lem_24223 ha' (κ.aux_decl_266 r.aux_sym_3807.1) (t (.id _)).1 hb' o' t, ?_⟩
  have := aux_lem_24945 κ.aux_lem_226 (aux_lem_15787 mQ (aux_lem_17792 κ.aux_lem_226 aux_sym_8069)) (aux_lem_15787 m' (aux_lem_17792 κ.aux_lem_226 m)) c (mul_assoc 3 _ _ ▸ mul_dvd_mul_left 3 l)
    (dvd_mul_right 3 L') h h' o o' (by
      have : θ = P.a⁻¹ * aux_sym_4055 p α⁻¹ * P'.a := by rw [u.2.1, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (aux_sym_4055 p α), aux_eq_lem_12667 h, mul_one,
        aux_eq_lem_16587 κ.aux_lem_226 aux_sym_8069.1, one_mul]
      rw [v.2.1, this, ← mul_assoc, mul_assoc _ P'.a, aux_eq_lem_4967 κ.aux_lem_226 m.1, mul_one, ← mul_assoc, mul_assoc _ _ (aux_sym_4055 p α), aux_eq_lem_12667 h, mul_one,
        mul_assoc]) ψ
  convert this using 1
  have i := eq_of_ring_hom_lem_79 (g := g') (r.ι.comp f')
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (eq_of_ring_hom_lem_160 (g := g') f'), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g'.1.map z * (Y * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _)))
theorem aux_lem_13921 (s : 𝔞.AuxNs57 a a' x x' P Q) {k} (m : k ∈ aux_sym_8795 D p (3 * L)) : 𝔞.AuxNs57 a a' x x' P (Q.aux_decl_212 k) :=
  let ⟨ha, ha', aux_sym_8069, mQ, f, k, f', k', h1, h2, T, T', z, Y, t, ψ⟩ := s
  ⟨ha, ha', aux_sym_8069, aux_lem_15787 mQ (aux_mem_lem_2709 m (dvd_mul_right 3 L)), f, k, f', k', h1, h2, T, T', z, Y, t, aux_lem_19565 (aux_sym_2605.2 fun q =>
    (mul_one Q.a ▸ (aux_lem_8454 (a := Q.a) (norm_nonneg _)).aux_sym_828 (aux_sym_2605.1 m.2.1 q).symm (norm_nonneg _) (aux_lem_12701 mQ) (aux_lem_12701 m)).aux_sym_828
      (aux_lem_8454 (norm_nonneg _)) (norm_nonneg _) (aux_lem_12701 mQ) (aux_iff_lem_890.1 aux_sym_8069.2.2 q)) ψ⟩
theorem aux_sym_1541 (aux_sym_3553 : auxDef_13529 (rfl : ringHomDef_171 = aux_sym_9184 _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.aux_sym_7508 (e.ι.comp x'') Q.y E) (s : 𝔞.AuxNs57 a a' x (x''.comp η) P Q) : 𝔞.AuxNs57 a c x x'' P Q := by
  obtain ⟨ha, ha', aux_sym_8069, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have aux_sym_2187 := dvd_mul_right 3 L
  have wn := of_ring_hom_lem_53 (κ.aux_sym_4114 r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have aux_sym_849 := of_ring_hom_lem_209 F' constantCoeff (aux_eq_lem_13834 r)
  rw [e'] at aux_sym_849 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.aux_sym_7575 (r := r) hc wn ((κ.aux_iff_lem_173 hc κ.aux_sym_5994 κ.aux_sym_3329 ha' c1 aux_lem_5485 o).2 aux_sym_849)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.aux_sym_7575 ha' wn aux_sym_849).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.aux_lem_7539 hc κ.pS (κ.aux_sym_7881 r) ha' c1 aux_lem_5485 o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (eq_of_ring_hom_lem_160 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.aux_decl_266 r.aux_sym_3807.1
  obtain ⟨z, m, rfl⟩ := κ.aux_lem_15459 hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.aux_exists_lem_380 hc pd m
  obtain rfl := κ.aux_eq_lem_14547 ha' pd (t (.id _)).1 (κ.aux_lem_24223 hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.aux_exists_lem_540 ha T.1 hs
  refine ⟨ha, hc, aux_sym_8069, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ aux_lem_4560 κ.aux_lem_226 aux_sym_2187 aux_sym_2187 o w W'⟩, z, Y₁, t₁,
    aux_sym_3553 L cp a ha _ _ _ (aux_sym_3807 r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.aux_sym_297 hc w pd m) ?_⟩
  convert ψ using 1
  have i := eq_of_ring_hom_lem_79 (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (eq_of_ring_hom_lem_160 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end AuxNs3644
theorem aux_lem_1467 (k : aux_sym_9184 AuxNs3644) (aux_sym_3553 : ringHomDef_171) : ringHomCoprimeDef := (k.aux_decl_400 aux_sym_3553).mono fun _ ⟨κ, u⟩ _ _ _ _ _ _ _ _ _ _ s cp =>
  ⟨fun _ _ _ hb _ hb' _ _ _ _ _ _ _ _ _ => κ.of_coprime_lem_5 s hb hb', fun _ hc _ _ _ _ o t w => κ.aux_sym_1541 u cp hc o w (t ▸ s), fun _ => κ.aux_lem_13921 s⟩

end aux_sym_6671.aux_sym_4504.X
