import Proofs.Derivation.DerivationMatrixSubmodule4
import Proofs.PowerSeries.PowerSeriesMatrixIdeal
import Proofs.MvPolynomial.MvpolyMatrixDetDefs12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.Y
open Matrix aux_sym_6424 aux_sym_10933 MvPowerSeries
open aux_sym_7836 (AuxNs4060)
variable {n l m m' p N : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : AuxStruct76 n m R} {a' : AuxStruct76 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A} {Y Y' g k k' G G' Γ : aux_sym_5046 n A}
  {φ : A →+* A} {ψ : B →+* B} {S : Subring A}
theorem aux_decl_900 (h2 : IsUnit (2 : A)) (τ : A →+* B) {S' : Subring B} (hA : ∀ a ∈ S, τ a ∈ S') (le : Λ ≤ Λ') (h : g ∈ aux_sym_5566.G H Λ S) :
    g.map τ ∈ aux_sym_5566.G H Λ' S' :=
  (sup_le (aux_sym_5566.aux_sym_10381 fun ν u a b => Submonoid.mem_comap.2 ((aux_sym_5566.aux_sym_10593 τ ν u).symm ▸ aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 ν (hA _ a) (hA _ b))))
    (aux_sym_5566.aux_sym_2393 fun i a b x c => Submonoid.mem_comap.2 ((aux_sym_5566.aux_sym_1708 τ h2 i x).symm ▸ aux_sym_5566.aux_mem_lem_2281 a (le b) (hA _ c))) :
    aux_sym_5566.T H S ⊔ aux_sym_5566.U H S Λ ≤ (aux_sym_5566.G H Λ' S').comap (τ.mapMatrix : aux_sym_5046 n A →+* aux_sym_5046 n B)) h
theorem aux_lem_29800 (h : g ∈ aux_sym_5566.G H Λ S) : aux_sym_5458 H Λ g := by
  have one : aux_sym_5458 H Λ (1 : aux_sym_5046 n A) := aux_lem_25459 Λ.zero_mem _
  let M : Submonoid (aux_sym_5046 n A) := ⟨⟨{g | aux_sym_5458 H Λ g}, fun a b => aux_sym_5458.mul a b fun _ s _ t => Λ.add_mem s t⟩, one⟩
  refine (sup_le (aux_sym_5566.aux_sym_10381 fun ν u _ _ => aux_lem_25459 Λ.zero_mem _) (aux_sym_5566.aux_sym_2393 fun i _ b x _ => ?_) : _ ≤ M) h
  have s : aux_sym_5458 H Λ (ad H.L A (Pi.single i 1)) := aux_sym_8288.ad fun j e => by
    by_cases c : j = i
    · exact c ▸ b
    · exact (e (Pi.single_eq_of_ne c _)).elim
  exact (one.add (s.smul _)).add (aux_sym_5458.smul (M.pow_mem s 2) _)
theorem aux_lem_33302 (h : auxDef_3608 H Λ g) : auxDef_3608 H ⊤ g := ⟨h.1, fun _ _ _ => trivial⟩
theorem aux_lem_2943 (h : aux_sym_1456 p H μ Λ G) : aux_sym_1456 p H μ ⊤ G := let ⟨g, a, b⟩ := h; ⟨g, aux_lem_33302 a, b⟩
theorem aux_sym_7817 (h : aux_sym_10408 p H Λ N Γ) : aux_sym_10408 p H ⊤ N Γ := ⟨h.1, h.2.1, fun _ _ _ => trivial⟩
theorem aux_decl_340 (h : auxDef_3608 H Λ g) : g * g⁻¹ = 1 := mul_nonsing_inv _ (det_lem_27 h)
theorem aux_decl_274 (h : auxDef_3608 H Λ g) : g⁻¹ * g = 1 := nonsing_inv_mul _ (det_lem_27 h)
theorem aux_decl_370 (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) (g : aux_sym_5046 n A) : (g.map τ).map ψ = (g.map φ).map τ :=
  Matrix.ext fun i j => RingHom.congr_fun e (g i j)
theorem aux_decl_902 (h : AuxNs4985 φ G G' k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : AuxNs4985 ψ (G.map τ) (G'.map τ) (k.map τ) := by
  rw [AuxNs4985, aux_decl_370 τ e, ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem of_ring_hom_lem_53 (h : aux_sym_1456 p H μ Λ G) (τ : A →+* B) : aux_sym_1456 p H μ Λ (G.map τ) :=
  let ⟨_, a, b⟩ := h; ⟨_, of_ring_hom_lem_48 a τ, by rw [b, Matrix.map_mul, eq_of_ring_hom_lem_222]⟩
theorem eq_of_ring_hom_lem_61 (τ : A →+* B) (c : A) (g : aux_sym_5046 n A) : (c • g).map τ = τ c • g.map τ := Matrix.ext fun _ _ => map_mul τ _ _
theorem aux_sym_341 (τ : A →+* B) : (1 : aux_sym_5046 n A).map τ = 1 := map_one τ.mapMatrix
theorem of_ring_hom_lem_14 (h : aux_sym_10408 p H Λ N Γ) (τ : A →+* B) : aux_sym_10408 p H Λ N (Γ.map τ) :=
  ⟨fun v => by simpa using aux_eq_lem_801 τ h.1 v, let ⟨_, e⟩ := h.2.1; ⟨_, by rw [← Matrix.map_mul, e, eq_of_ring_hom_lem_61, aux_sym_341, map_pow, map_natCast]⟩,
    aux_sym_5458.map (H := H) (S := Λ) h.2.2 τ⟩
theorem aux_sym_5810 (r : IsRegular (p : A)) (h : aux_sym_10408 p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨Γ', e⟩ := h.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem of_ring_hom_lem_119 (h : aux_sym_7528 p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : aux_sym_7528 p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc x τ ψ, e]; exact of_ring_hom_lem_90 τ t (of_ring_hom_lem_25 τ), Matrix.map_mul⟩
theorem of_ring_hom_lem_106 (h : AuxStruct302 p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : AuxStruct302 p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  let ⟨a, b, _, c, d⟩ := h; ⟨of_ring_hom_lem_48 a τ, aux_decl_667 b τ, _, of_ring_hom_lem_119 c τ e, aux_decl_902 d τ e⟩
theorem ring_hom_eq_lem_72 {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) : (ψ ^ N : B →+* B).comp τ = τ.comp (φ ^ N : A →+* A) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih]; rfl
theorem aux_eq_lem_14773 {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) : (aux_sym_7757 φ G Γ N).map τ = aux_sym_7757 ψ (G.map τ) (Γ.map τ) N := by
  have : ∀ N, (aux_decl_495 φ G N).map τ = aux_decl_495 ψ (G.map τ) N := fun N => by
    induction N with
    | zero => exact aux_sym_341 τ
    | succ N ih => rw [aux_decl_495, aux_decl_495, Matrix.map_mul, ← ih, aux_decl_370 τ e]
  rw [aux_sym_7757, aux_sym_7757, Matrix.map_mul, this, aux_decl_370 τ (ring_hom_eq_lem_72 e N)]
theorem of_ring_hom_lem_107 {J : Ideal B} (τ : A →+* B) (h : AuxNs462 (Ideal.span {π}) x x') (e : τ π ∈ J) : AuxNs462 J (τ.comp x) (τ.comp x') := fun f => by
  obtain ⟨c, u⟩ := Ideal.mem_span_singleton'.1 (h f)
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← u, map_mul]
  exact J.mul_mem_left _ e
theorem aux_sym_135 (aux_sym_6886 : powerSeriesIdealRingHomDef) (hp : p.Prime) {ψ : aux_sym_4890 m A →+* aux_sym_4890 m A} (w : ringHomDef_14 p φ ψ) : φ.comp constantCoeff = constantCoeff.comp ψ :=
  ((aux_sym_6886 p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique ⟨rfl, fun i => by simp⟩
    ⟨RingHom.ext fun a => congrArg constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
theorem aux_sym_13 (aux_sym_6886 : powerSeriesIdealRingHomDef) (hp : p.Prime) {ψ : aux_sym_4890 m A →+* aux_sym_4890 m A} (w : ringHomDef_14 p φ ψ) :
    ψ.comp (MvPowerSeries.map φ) = (MvPowerSeries.map φ).comp ψ :=
  have z := (aux_sym_6886 p m A φ hp w.1 w.2.1).2.2.2.2
  (z.1 _ _ z.2.1 (C.comp (φ.comp φ)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
    ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩ ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩
theorem aux_sym_3679 (aux_sym_6886 : powerSeriesIdealRingHomDef) (hp : p.Prime) (P : AuxNs4262 p A) (l : Lift p φ) {J : Ideal B} {u v : aux_sym_4890 m A →+* B} (c : u.comp C = v.comp C)
    (hu : ∀ i, u (X i) ∈ J) (aux_sym_6589 : ∀ i, v (X i) ∈ J) : AuxNs462 J u v := fun f => Ideal.Quotient.eq.1 (RingHom.congr_fun
  (((aux_sym_6886 p m A φ hp P l).2.2.2.2.1 _ ⊥ inferInstance ((Ideal.Quotient.mk J).comp (v.comp C)) 0 fun _ => zero_mem _).unique
    (y₁ := (Ideal.Quotient.mk J).comp v) (y₂ := (Ideal.Quotient.mk J).comp u) ⟨rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (aux_sym_6589 i)⟩
    ⟨c ▸ rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hu i)⟩) f)
section
variable (hp : p.Prime) {σ : R →+* R} (aux_sym_4565 : Lift p σ) (s : Function.Surjective σ)
include aux_sym_4565 s
theorem aux_sym_3853 (c : R) : ∃ u v, c = u ^ p + p * v := by
  obtain ⟨u, rfl⟩ := s c
  obtain ⟨v, e⟩ := Ideal.mem_span_singleton.1 (aux_sym_4565 u)
  exact ⟨u, v, by rw [← e, add_sub_cancel]⟩
theorem aux_eq_zero_lem_574 (P : AuxNs4262 p A) (d : Derivation ℤ A A) (j : R →+* A) (c : R) : d (j c) = 0 := aux_lem_465 P.2 fun k => by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, v, rfl⟩ := aux_sym_3853 aux_sym_4565 s c
    have m := Ideal.mem_span_singleton_self (p : A)
    rw [map_add, map_pow, map_mul, map_natCast, map_add, d.leibniz_pow, d.leibniz, d.map_natCast, smul_zero, add_zero, pow_succ',
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul m (Ideal.mul_mem_left _ _ (ih u))) (Ideal.mul_mem_mul m (ih v))
include hp in
theorem aux_eq_lem_14902 (hs : ∀ z, (∀ k, π ^ k ∣ z) → z = 0) (q : π ∣ p) (h : AuxNs462 (Ideal.span {π}) x x') : x' = x :=
  RingHom.ext fun c => sub_eq_zero.1 (hs _ fun k => by
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, v, rfl⟩ := aux_sym_3853 aux_sym_4565 s c
      have e : x' (u ^ p + p * v) - x (u ^ p + p * v) =
          (∑ i ∈ Finset.range p, x' u ^ i * x u ^ (p - 1 - i)) * (x' u - x u) + p * (x' v - x v) := by
        rw [(Commute.all _ _).geom_sum₂_mul]; simp only [map_add, map_pow, map_mul, map_natCast]; ring
      rw [e, pow_succ']
      exact dvd_add (mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (Ideal.mem_span_singleton.1 (h u))).2 (q.mul_right _)) (ih u))
        (mul_dvd_mul q (ih v)))
end
variable (K : AuxStruct224 p H μ Λ) (o : a.AuxNs149 p H μ Λ)
include K o
theorem aux_lem_361 (d : aux_sym_6279 p I π) (m : AuxNs462 (Ideal.span {π}) x x') (m' : AuxNs462 (Ideal.span {π}) x x'') (t : aux_sym_6522 H a I x x' Y)
    (t' : aux_sym_6522 H a I x x'' Y') (f : AuxNs6441 H μ (Y * Γ)) (f' : AuxNs6441 H μ (Y' * Γ)) (r : IsRegular Γ.det) : x' = x'' ∧ Y = Y' := by
  have m₃ := aux_decl_537 (aux_lem_33138 m) m'
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ a o A I π _ _ d m₃
  obtain ⟨u, c⟩ := K.ty _ _ a o A I π _ _ d m
  obtain rfl := (K.ty _ _ a o A I π _ _ d m').1.unique t' ((c Y t).2.2.2 _ _ m₃ z)
  obtain rfl := K.aux_sym_2534 o d m₃ z (of_det_lem_7 f (det_mul Y Γ ▸ (det_lem_27 (c Y t).1).isRegular.mul r) (Matrix.mul_assoc Z Y Γ ▸ f'))
  exact ⟨rfl, u.unique t t'⟩
theorem ideal_exists_of_ring_hom_lem (d : aux_sym_6279 p I π) (x : R →+* A) {Z} (u : auxDef_3608 H Λ k) (f : AuxNs6441 H μ k) (z : AuxNs1402 H μ Λ Z) (h : AuxNs6441 H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, AuxNs462 (Ideal.span {π}) x x' ∧ aux_sym_6522 H a I x x' Y ∧ AuxNs6441 H μ (Y * k⁻¹ * Γ) := by
  have E := K.aux_sym_1573 A I d.2.2.1 d.2.2.2.1
  have lo : ∀ {Z}, AuxNs1402 H μ Λ Z → auxDef_3608 H Λ (ex H (π • Z)) := fun z => E.aux_lem_4144 fun i e => z i (right_ne_zero_of_mul e)
  obtain ⟨g1, g2⟩ := K.aux_sym_7426 _ _ a o A I π x d
  obtain ⟨Z₁, ⟨aux_sym_7014, f1⟩, -⟩ := g2 _ (aux_lem_31527 (lo z) u) fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.aux_eq_lem_8174, show Ideal.Quotient.mk (Ideal.span {π}) ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)),
      show ex H (0 : aux_sym_3583 n (A ⧸ Ideal.span {π})) = 1 by simp [ex, L.aux_eq_zero_lem_1359], Matrix.one_mul]
    exact aux_decl_667 f _ : AuxNs6441 H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  obtain ⟨x', ⟨m, Y, t, f2⟩, -⟩ := g1 Z₁ aux_sym_7014
  refine ⟨x', Y, m, t, ?_⟩
  have := aux_sym_3805 (aux_sym_3805 f2 (aux_lem_100 f1 (det_lem_27 (aux_lem_31527 (aux_lem_31527 (lo z) u) (lo aux_sym_7014))))) h
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Y, aux_decl_340 (lo aux_sym_7014), Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Y * k⁻¹), aux_decl_274 (lo z), Matrix.mul_one] at this
variable (K' : AuxStruct224 p H μ Λ') (o' : a'.AuxNs149 p H μ Λ') {η : R' →+* R} {k₀ : aux_sym_5046 n R} (u : auxDef_3608 H Λ' k₀)
  (fl : ∀ i, derivationRingHomSumDef H a a' (a.d i) (.id R) η k₀⁻¹)
include K' o' u fl
theorem pull (d : aux_sym_6279 p I π) (m : AuxNs462 (Ideal.span {π}) x x') (t : aux_sym_6522 H a I x x' Y) :
    aux_sym_6522 H a' I (x.comp η) (x'.comp η) ((k₀.map x')⁻¹ * Y * k₀.map x) := by
  obtain ⟨⟨Y', t', -⟩, -⟩ := K'.ty _ _ a' o' A I π (x.comp η) (x'.comp η) d fun f => m (η f)
  rwa [← aux_lem_25977 (det_lem_27 u), ← K.nat _ _ a o A _ _ a' Λ' η _ o' fl I π x x' Y Y' d m t t', Matrix.mul_assoc, ← Matrix.map_mul, aux_decl_274 u,
    aux_sym_341, Matrix.mul_one]
theorem aux_lem_9779 {G₀} (f : AuxNs6441 H μ k₀) (b : aux_sym_7528 p H a' a.φ η G₀) (c : AuxNs4985 a.φ G₀ a.G k₀) (le : Λ ≤ Λ') (P : AuxNs4262 p A) (l : Lift p φ)
    (h : AuxStruct302 p H μ Λ a φ G x k) : AuxStruct302 p H μ Λ' a' φ G (x.comp η) (k * k₀.map x) := by
  obtain ⟨h1, h2, _, ⟨Y, t, rfl⟩, h3⟩ := h
  obtain ⟨Y₀, t₀, rfl⟩ := b
  have d := ideal_of_prime_lem_6 K.hp.1 K.hp.2 P
  have s₀ := of_ring_hom_lem_90 x t₀ (of_ring_hom_lem_25 x)
  have s := pull K o K' o' u fl d t.1 t
  refine ⟨aux_lem_31527 ⟨h1.1, fun i j e => le (h1.2 i j e)⟩ (of_ring_hom_lem_48 u x), aux_sym_3805 h2 (aux_decl_667 f x), _,
    ⟨_, ((K'.ty _ _ a' o' A _ _ _ _ d s₀.1).2 _ s₀).2.2.2 _ _ s.1 s, rfl⟩, ?_⟩
  have e : a.G.map x * k₀.map x = k₀.map (x.comp a.φ) * (Y₀.map x * a'.G.map (x.comp η)) := by
    rw [← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [AuxNs4985, ← Matrix.mul_assoc, h3, Matrix.map_mul, show (k₀.map x).map φ = k₀.map (φ.comp x) from rfl]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 u _)), e]

end aux_sym_6671.aux_sym_4504.Y
