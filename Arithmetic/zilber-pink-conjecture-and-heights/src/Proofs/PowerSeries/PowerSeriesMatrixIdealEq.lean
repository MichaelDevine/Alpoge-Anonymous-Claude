import Proofs.Matrix.MatrixIdealRingHom4
import Proofs.Matrix.MatrixDetIdeal3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : aux_sym_5046 n A}
theorem ring_hom_eq_lem_73 (e : ψ.comp τ = τ.comp φ) (N : ℕ) (G : aux_sym_5046 n A) : (G.map (φ ^ N : A →+* A)).map τ = (G.map τ).map (ψ ^ N : B →+* B) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [← aux_eq_lem_6453, ← aux_eq_lem_6453, ← ih]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem aux_eq_lem_14773 (e : ψ.comp τ = τ.comp φ) : (aux_sym_7757 φ G Γ N).map τ = aux_sym_7757 ψ (G.map τ) (Γ.map τ) N := by
  rw [aux_sym_7757, aux_sym_7757, Matrix.map_mul, ring_hom_eq_lem_73 e]
  congr 1
  induction N with
  | zero => exact Matrix.map_one _ (map_zero τ) (map_one τ)
  | succ N ih => rw [ring_hom_eq_lem_66, ring_hom_eq_lem_66, Matrix.map_mul, ring_hom_eq_lem_73 e, ih]
theorem aux_lem_410 (a : Pair p H μ Λ φ N G G' Γ) (e : ψ.comp τ = τ.comp φ) : Pair p H μ Λ ψ N (G.map τ) (G'.map τ) (Γ.map τ) :=
  ⟨⟨of_ring_hom_lem_53 a.wn.1 τ, of_ring_hom_lem_53 a.wn.2 τ⟩, of_ring_hom_lem_14 a.up τ, aux_decl_902 a.aux_sym_1126 τ e⟩
theorem aux_eq_lem_14343 (a : AuxNs4985 φ G₁ G c) : aux_sym_7757 φ G₁ (Γ * c) N = aux_sym_7757 φ G Γ N * c := by
  rw [aux_sym_7757, aux_sym_7757, Matrix.map_mul, mul_assoc, mul_assoc, ring_hom_eq_lem_82 a]
theorem power_series_of_ideal_lem (h : (Ideal.span {(p : A)}).IsMaximal) (p0 : p ≠ 0) : auxDef_5292 p (PowerSeries A) := fun f ⟨g, e⟩ => by
  have := h.isPrime
  have z := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) e
  rw [map_pow, map_mul, ← map_natCast PowerSeries.C, PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul, pow_eq_zero_iff p0] at z
  choose w hw using fun k => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((PowerSeries.coeff_map _ k f).symm.trans ((congrArg _ z).trans (map_zero _))))
  exact ⟨PowerSeries.mk w, PowerSeries.ext fun k => by
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hw]⟩
theorem ring_hom_eq_of_prime_lem_2 (cp : auxDef_13510) (hp : p.Prime) (r : IsRegular (p : A)) (l : Lift p φ) (h : A) (P : AuxNs4262 p B) (s : aux_sym_305 p τ)
    (e : ψ.comp τ = τ.comp φ) (u : IsUnit (τ h)) (Q : AuxNs4262 p R) (ρ : A →+* R) (v : IsUnit (ρ h)) :
    ∃ (T : Type) (_ : CommRing T) (i : A →+* T) (χ : T →+* T) (β : T →+* B) (β' : T →+* R), AuxNs4262 p T ∧ Lift p χ ∧
      χ.comp i = i.comp φ ∧ IsUnit (i h) ∧ aux_sym_305 p β ∧ β.comp i = τ ∧ ψ.comp β = β.comp χ ∧ β'.comp i = ρ := by
  obtain ⟨T, _, i, χ, h1, h2, h3, h4, h5, -, aux_sym_10106⟩ := cp p A φ h hp r l
  obtain ⟨β, rfl, -⟩ := aux_sym_10106 B τ P.2 u
  obtain ⟨β', h7, -⟩ := aux_sym_10106 R ρ Q.2 v
  refine ⟨T, _, i, χ, β, β', h1, h2, h3, h4, fun b d => ?_, rfl, (aux_sym_10106 B (ψ.comp (β.comp i)) P.2 (u.map ψ)).unique rfl
    (by rw [e, RingHom.comp_assoc, h3]; rfl), h7⟩
  obtain ⟨a, k, d'⟩ := h5 b
  have d1 := map_dvd β d'
  rw [map_natCast, map_sub, map_mul] at d1
  have d2 := map_dvd i (s a ((dvd_sub_right (d.mul_left _)).1 d1))
  rw [map_natCast] at d2
  exact (h4.pow k).dvd_mul_left.1 ((dvd_sub_left d2).1 d')
theorem aux_decl_351 (r : IsRegular (p : A)) {φ₁ : aux_sym_4890 1 A →+* aux_sym_4890 1 A} {φ₂ : aux_sym_4890 2 A →+* aux_sym_4890 2 A} {aux_sym_3354 : Fin 2 → aux_sym_4890 2 A →+* aux_sym_4890 1 A}
    {pr : Fin 2 → aux_sym_4890 1 A →+* aux_sym_4890 2 A} (h : ∀ i, φ₁.comp (aux_sym_3354 i) = (aux_sym_3354 i).comp φ₂ ∧ constantCoeff.comp (aux_sym_3354 i) = constantCoeff ∧
      (pr i).comp C = C ∧ ∀ j, (aux_sym_3354 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff)
    {U U' V U₁ h_step_47555 V₁ : aux_sym_5046 n (aux_sym_4890 1 A)} (a : AuxNs4853 p H μ Λ φ₁ G G' Γ U U' V) (b : AuxNs4853 p H μ Λ φ₁ G G' Γ U₁ h_step_47555 V₁) :
    ∃ S S' T, AuxNs4853 p H μ Λ φ₂ G G' Γ S S' T ∧ (S.map (aux_sym_3354 0) = U ∧ S'.map (aux_sym_3354 0) = U' ∧ T.map (aux_sym_3354 0) = V) ∧
      S.map (aux_sym_3354 1) = U₁ ∧ S'.map (aux_sym_3354 1) = h_step_47555 ∧ T.map (aux_sym_3354 1) = V₁ := by
  obtain ⟨g, α, α', β, β', rfl, a, a1, a2, rfl, a3, rfl⟩ := a
  obtain ⟨g', γ, γ', δ, δ', e, b, aux_sym_8407, aux_sym_6691, rfl, aux_sym_5404, rfl⟩ := b
  obtain rfl := aux_eq_lem_12943 r e
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at a b
  have aux_sym_10198 : ∀ i (M : aux_sym_5046 n A), (M.map C).map (pr i) = M.map C := fun i M => congrArg (fun f : A →+* _ => M.map f) (h i).2.2.1
  have ap : ∀ i j (M : aux_sym_5046 n (aux_sym_4890 1 A)), (M.map (pr j)).map (aux_sym_3354 i) = if i = j then M else (M.map constantCoeff).map C := fun i j M =>
    (congrArg (fun f : aux_sym_4890 1 A →+* _ => M.map f) ((h i).2.2.2 j)).trans (by split_ifs <;> rfl)
  have aux_sym_905 : ∀ i (M : aux_sym_5046 n A), (M.map C).map (aux_sym_3354 i) = M.map C := fun i M => by rw [← aux_sym_10198 i M, ap, ite_eq_left rfl]
  have k : ∀ u v : aux_sym_5046 n (aux_sym_4890 1 A), auxDef_3608 H Λ u ∧ u.map constantCoeff = 1 → auxDef_3608 H Λ v ∧ v.map constantCoeff = 1 →
      (auxDef_3608 H Λ (u.map (pr 0) * v.map (pr 1)) ∧ (u.map (pr 0) * v.map (pr 1)).map constantCoeff = 1) ∧
      (u.map (pr 0) * v.map (pr 1)).map (aux_sym_3354 0) = u ∧ (u.map (pr 0) * v.map (pr 1)).map (aux_sym_3354 1) = v := fun u v a b => by
    have e0 : (u.map (pr 0) * v.map (pr 1)).map (aux_sym_3354 0) = u := by simp [Matrix.map_mul, ap, b.2, -Matrix.map_map]
    exact ⟨⟨aux_lem_31527 (of_ring_hom_lem_48 a.1 _) (of_ring_hom_lem_48 b.1 _), by rw [← (h 0).2.1]; exact (congrArg (·.map constantCoeff) e0).trans a.2⟩, e0,
      by simp [Matrix.map_mul, ap, a.2, -Matrix.map_map]⟩
  have q : ∀ (u u' v v' w : aux_sym_5046 n (aux_sym_4890 1 A)) (z : aux_sym_5046 n (aux_sym_4890 2 A)), (∀ i, w.map (pr i) = z) → u' * w = w * u → v' * w = w * v →
      u'.map (pr 0) * v'.map (pr 1) * z = z * (u.map (pr 0) * v.map (pr 1)) := fun u u' v v' w z e s t => by
    rw [mul_assoc, ← e 1, ← Matrix.map_mul, t, Matrix.map_mul, e, ← mul_assoc, ← e 0, ← Matrix.map_mul, s, Matrix.map_mul, mul_assoc]
  obtain ⟨c1, d1, f1⟩ := k _ _ a.1 b.1
  obtain ⟨c2, d2, f2⟩ := k _ _ a.2.1 b.2.1
  obtain ⟨aux_sym_10146, d3, aux_sym_2616⟩ := k _ _ a.2.2.1 b.2.2.1
  obtain ⟨aux_sym_10046, aux_sym_5663, aux_sym_9157⟩ := k _ _ a.2.2.2 b.2.2.2
  have e1 := q _ _ _ _ _ _ (aux_sym_10198 · Γ) a1 aux_sym_8407
  have e2 := q _ _ _ _ _ (Γ.map C * aux_sym_2935 p H μ _) (fun i => by rw [Matrix.map_mul, aux_sym_10198, eq_of_ring_hom_lem_222]) a2 aux_sym_6691
  generalize α.map (pr 0) * γ.map (pr 1) = x at *
  generalize α'.map (pr 0) * γ'.map (pr 1) = x' at *
  generalize β.map (pr 0) * δ.map (pr 1) = y at *
  generalize β'.map (pr 0) * δ'.map (pr 1) = y' at *
  have t : ∀ i, (y.map φ₂).map (aux_sym_3354 i) = (y.map (aux_sym_3354 i)).map φ₁ := fun i => (congrArg (fun f : aux_sym_4890 2 A →+* _ => y.map f) (h i).1).symm
  refine ⟨_, G'.map C * x' * y'⁻¹, _, ⟨g, x, x', y, y', rfl, by simp [c1, c2, aux_sym_10146, aux_sym_10046], e1, e2, rfl,
    nonsing_inv_mul_cancel_right _ _ (det_lem_27 aux_sym_10046.1), rfl⟩, ?_⟩
  simp only [Matrix.map_mul, eq_of_ring_hom_lem_222, aux_lem_25977 (det_lem_27 aux_sym_10046.1), aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 aux_sym_10146.1 φ₂)), t, aux_sym_905, d1, d2, d3, aux_sym_5663, f1, f2, aux_sym_2616, aux_sym_9157, true_and,
    and_true]
  exact ⟨by rw [← a3, mul_nonsing_inv_cancel_right _ _ (det_lem_27 a.2.2.2.1)], by rw [← aux_sym_5404, mul_nonsing_inv_cancel_right _ _ (det_lem_27 b.2.2.2.1)]⟩
end

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N : ℕ} {κ : aux_sym_5046 D.n (aux_sym_1633 p)} {A B : Type} [CommRing A] [CommRing B]
theorem of_ring_hom_lem_94 {a a' : AuxNs6498.AuxStruct121 e.w 𝒞 e.s L} {j : e.W →+* A} {x x' Γ} (h : aux_decl_878 a a' N κ j x x' Γ) (τ : A →+* B) :
    aux_decl_878 a a' N κ (τ.comp j) (τ.comp x) (τ.comp x') (Γ.map τ) :=
  let ⟨_, _, t, s⟩ := h
  ⟨_, _, of_ideal_ring_hom_lem_7 t τ (aux_sym_5684 τ), by rw [← Matrix.map_mul]; exact aux_lem_25266 τ s⟩
variable (e) in
structure AuxNs6684 : Prop extends AuxNs3644 e where
  W : aux_sym_4778 p e.H e.μ ⊤
  aux_sym_7045 : auxDef_13510
  aux_sym_10015 : auxDef_13529 (rfl : auxDef_13267 = aux_sym_9184 _) e
  ring_hom_fld_4 : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : aux_sym_5046 _ B), AuxNs4262 p B → Lift p φ → auxDef_5292 p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (aux_decl_814 e.H e.μ G) → IsUnit (aux_decl_814 e.H e.μ G') → ∃ Z, AuxNs1402 e.H e.μ ⊤ Z ∧ AuxNs6441 e.H e.μ (ex e.H ((p : B) • Z) * aux_sym_7757 φ G Γ N)
  aux_sym_8474 : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : aux_sym_4890 m e.W →+* aux_sym_4890 m e.W) G₁ aux_sym_3778 Γ, ringHomDef_14 p φ ψ →
    AuxNs4853 p e.H e.μ ⊤ ψ G G' γ G₁ aux_sym_3778 Γ → Pair p e.H e.μ ⊤ ψ N G₁ aux_sym_3778 Γ
theorem aux_sym_8598 (k : aux_sym_9184 AuxNs3644) (W : auxDef_8074) (aux_sym_6886 : powerSeriesIdealRingHomDef) (cp : auxDef_13510) : aux_sym_9184 AuxNs6684 := (k.aux_decl_400 (W.aux_decl_400 (aux_sym_9184.aux_decl_400 (aux_sym_10015 W aux_sym_6886) ((aux_sym_4258 aux_sym_61).aux_decl_400 (aux_sym_4258 (aux_sym_4114 aux_sym_6886)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.aux_sym_5994 a).2.2 m ψ _ _ _ w b).1⟩
namespace AuxNs6684
variable (J : AuxNs6684 e)
include J
theorem aux_eq_lem_4660 {b h G G'} (w : e.aux_sym_7879 ⊤ b h G) (w' : e.aux_sym_7879 ⊤ b h G') : G = G' := Matrix.map_injective e.W.subtype_injective
  (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := G.map e.W.subtype * (p : e.K)⁻¹ • h⁻¹) (by
    rw [← mul_assoc, w.2.2, smul_mul_smul_comm, (J.aux_sym_8570 w.1).1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 J.W.hp.1.ne_zero),
      one_smul]))).mul_left_cancel (w.2.2.trans w'.2.2.symm))
theorem aux_decl_454 (ok : aux_decl_714 e) (c : L.Coprime p) {a a' : AuxNs6498.AuxStruct121 e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _)
    (m : κ ∈ aux_sym_8795 D p 3) {j : e.W →+* A} {φ : A →+* A} (t : AuxNs790 e j φ) {i : e.W →+* B} {ψ : B →+* B} {β : B →+* PowerSeries A}
    {φ' : PowerSeries A →+* PowerSeries A} (P : AuxNs4262 p B) (l : Lift p ψ) (s : aux_sym_305 p β) (bi : β.comp i = PowerSeries.C.comp j)
    (f1 : φ' .X = .X ^ p) (f2 : ∀ c, φ' (.C c) = .C (φ c)) (aux_sym_2616 : φ'.comp β = β.comp ψ) {G G' Γ x k x' k'}
    (pr : Pair p e.H e.μ ⊤ ψ N G G' Γ) (u : IsUnit (aux_decl_814 e.H e.μ G)) (u' : IsUnit (aux_decl_814 e.H e.μ G')) (F : ringHomDef_135 a ψ G x k)
    (F' : ringHomDef_135 a' ψ (G'.map (ψ ^ N : B →+* B)) x' k') (h : aux_decl_878 a a' N κ j ((PowerSeries.constantCoeff.comp β).comp x)
      ((PowerSeries.constantCoeff.comp β).comp x') ((k'⁻¹ * aux_sym_7757 ψ G Γ N * k).map (PowerSeries.constantCoeff.comp β))) :
    aux_decl_878 a a' N κ i x x' (k'⁻¹ * aux_sym_7757 ψ G Γ N * k) := by
  obtain ⟨aux_sym_5336, aux_sym_5555, G₁, b, c₁⟩ := aux_iff_lem_1770.1 F
  obtain ⟨k1', aux_sym_1630, aux_sym_3778, b', c₁'⟩ := aux_iff_lem_1770.1 F'
  have E := J.aux_sym_1573 P
  have q := E.ring_hom_lem_5 pr
  obtain ⟨Z, z, f⟩ := J.ring_hom_fld_4 B ψ N G G' Γ P l (fun v d => s v (power_series_of_ideal_lem t.2.2.2 J.W.hp.1.ne_zero _ (by simpa using map_dvd β d))) pr u u'
  obtain ⟨Y, y, g⟩ := E.left (Γ := k'⁻¹ * aux_sym_7757 ψ G Γ N * k) P.1 (aux_sym_211 P) k1' aux_sym_1630 z (by
    rw [mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (det_lem_27 k1'), ← mul_assoc]; exact aux_sym_3805 f aux_sym_5555)
  exact J.aux_sym_10015 ok L c a ha A j φ t N a' ha' κ m B i ψ β φ' x x' G₁ aux_sym_3778 _ Y P l s bi f1 f2 aux_sym_2616 b b'
    (of_det_lem_20 E.w P c₁ (J.aux_lem_24327 ha P l b) (det_lem_27 aux_sym_5336) aux_sym_5555 u) ⟨⟨J.aux_lem_24327 ha P l b, J.aux_lem_24327 ha' P l b'⟩, aux_lem_6271 (aux_lem_28887 k1') q.up aux_sym_5336,
      aux_sym_828 c₁ (aux_sym_828 q.aux_sym_1126 (aux_sym_7539 c₁' (det_lem_27 k1')))⟩ y g h
theorem eq_of_ring_hom_lem_204 {a : AuxNs6498.AuxStruct121 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 _) (r : aux_sym_7723 e.toLoc) {φ₂ : aux_sym_4890 2 e.W →+* aux_sym_4890 2 e.W} (w : ringHomDef_14 p e.ringHomDef_149 φ₂)
    {aux_sym_3354 : aux_sym_4890 2 e.W →+* aux_sym_4890 1 e.W} (h1 : r.φ₁.comp aux_sym_3354 = aux_sym_3354.comp φ₂) (h2 : constantCoeff.comp aux_sym_3354 = constantCoeff) {G f k}
    (wn : aux_sym_1456 p e.H e.μ ⊤ G) (F : ringHomDef_135 a r.φ₁ (G.map aux_sym_3354) f k) : ∃ f₂ k₂, ringHomDef_135 a φ₂ G f₂ k₂ ∧ aux_sym_3354.comp f₂ = f ∧ k₂.map aux_sym_3354 = k := by
  obtain ⟨φ₀, l₀, F⟩ := F
  have o := aux_sym_10933.aux_lem_7800 e ha l₀
  have aux_sym_849 := of_ring_hom_lem_96 F constantCoeff (aux_eq_lem_13834 r)
  obtain ⟨⟨f₂, k₂⟩, ⟨F₂, e1, e2⟩, -⟩ := J.W.aux_lem_2414 o J.aux_sym_1486 w wn (by rw [← h2]; exact aux_sym_849)
  rw [← h2] at e1 e2
  exact ⟨f₂, k₂, ⟨φ₀, l₀, F₂⟩, Prod.ext_iff.1 ((J.W.aux_lem_2414 o J.aux_sym_1486 r.aux_sym_9569.1 (of_ring_hom_lem_53 wn aux_sym_3354) aux_sym_849).unique (y₁ := (aux_sym_3354.comp f₂, k₂.map aux_sym_3354))
    (y₂ := (f, k)) ⟨of_ring_hom_lem_96 F₂ aux_sym_3354 h1, e1, e2⟩ ⟨F, rfl, rfl⟩)⟩
end AuxNs6684

set_option maxHeartbeats 1000000 in
theorem aux_sym_5076 (J : aux_sym_9184 AuxNs6684) (two : aux_sym_7009) : auxDef_3591 := (J.aux_decl_400 (aux_sym_7206 two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, k₁⟩ ⟨_, _, _, U, U', V, k₂⟩ P Q rfl rfl rfl ⟨s1, s2, s⟩
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id k₁
  obtain ⟨U₀, h_step_45381, δ, v, v', t', -, h_step_21207, o, o'⟩ := id k₂
  obtain rfl := J.aux_eq_lem_4660 w v
  obtain rfl := J.aux_eq_lem_4660 w' v'
  obtain rfl : γ = δ := Matrix.map_injective e.W.subtype_injective
    (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (J.aux_sym_8570 w'.1).1)).mul_left_cancel (t.trans t'.symm))
  obtain ⟨φ₂, aux_sym_3354, pj, β, w₂, st, aux_sym_3389, aux_sym_10347, h_step_14489, hx⟩ := two r
  obtain ⟨S, S', T, a₂, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := aux_decl_351 J.aux_sym_5994.1 hx ar h_step_21207
  have p₂ := J.aux_sym_8474 _ N _ _ _ pr 2 φ₂ _ _ _ w₂ a₂
  obtain ⟨-, l₂, P₂, -⟩ := J.aux_sym_1486 p 2 _ _ J.W.hp.1 J.aux_sym_5994 J.aux_sym_3329
  obtain ⟨h_step_21536, φ', -, f1, f2⟩ := (J.aux_sym_1486 p 0 _ _ J.W.hp.1 r.aux_sym_3807.1 r.aux_sym_3807.2.1).2.2.2.2.2.2.2
  rw [aux_lem_17408] at n n' o o'
  obtain ⟨B, _, i, ψ, β₁, β₂, PB, h_step_35810, h_step_33498, u, s₁, rfl, aux_sym_2616, i₂⟩ := ring_hom_eq_of_prime_lem_2 J.aux_sym_7045 J.W.hp.1 P₂.1 (l₂ _ w₂) (aux_decl_814 e.H e.μ S * aux_decl_814 e.H e.μ S')
    h_step_21536 st (h_step_14489 φ' f1 f2) (PowerSeries.isUnit_iff_constantCoeff.2 ((DFunLike.congr_fun aux_sym_3389 _).symm ▸ (by
      rw [map_mul]; exact (aux_sym_7042 n).mul (aux_sym_7042 n')) : IsUnit (PowerSeries.constantCoeff.comp β _))) r.aux_sym_3807.1 (r.ι.comp (aux_sym_3354 1))
    (by rw [map_mul]; exact (aux_sym_7042 o).mul (aux_sym_7042 o'))
  rw [map_mul, IsUnit.mul_iff, ← aux_lem_17408, ← aux_lem_17408] at u
  refine ⟨s1, s2, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, aux_sym_3262⟩ := s M c
  obtain ⟨f, k, F₂, rfl, rfl⟩ := J.eq_of_ring_hom_lem_204 ha r w₂ (hx 0).1 (hx 0).2.1 p₂.wn.1 F
  obtain ⟨f', k', F₃, rfl, rfl⟩ := J.eq_of_ring_hom_lem_204 ha' r w₂ (hx 0).1 (hx 0).2.1 (of_ring_hom_lem_53 p₂.wn.2 (φ₂ ^ N)) ((ring_hom_eq_lem_73 (hx 0).1 N S').symm ▸ F')
  have cc : constantCoeff.comp (aux_sym_3354 1) = constantCoeff.comp (aux_sym_3354 0) := (hx 1).2.1.trans (hx 0).2.1.symm
  have g : ∀ (R : Type) [CommRing R] (τ : aux_sym_4890 2 e.W →+* R) χ, RingHom.comp χ τ = τ.comp φ₂ → (k'.map τ)⁻¹ * aux_sym_7757 χ (S.map τ) (T.map τ) N *
      k.map τ = (k'⁻¹ * aux_sym_7757 φ₂ S T N * k).map τ := fun R _ τ χ q => by
    rw [Matrix.map_mul, Matrix.map_mul, aux_eq_lem_14773 q, aux_lem_25977 (det_lem_27 (aux_iff_lem_1770.1 F₃).1)]
  have h_step_35810 := of_ring_hom_lem_94 (J.aux_decl_454 ok (c.pow_left 2) ha ha' (K.aux_lem_15787 m' (K.aux_lem_17792 J.aux_lem_226 m)) (aux_sym_3807 r) (i := i.comp C) PB h_step_35810 s₁ (RingHom.ext aux_sym_10347)
    f1 f2 aux_sym_2616 (aux_lem_410 p₂ h_step_33498) u.1 u.2 (of_ring_hom_lem_209 F₂ i h_step_33498) (ring_hom_eq_lem_73 h_step_33498 N S' ▸ of_ring_hom_lem_209 F₃ i h_step_33498) (by
      rw [g _ i ψ h_step_33498]
      have : aux_decl_878 a a' N _ _ ((r.ι.comp (aux_sym_3354 0)).comp f) ((r.ι.comp (aux_sym_3354 0)).comp f') (Matrix.map _ (r.ι.comp (aux_sym_3354 0))) :=
        (congrArg (ringHomDef_179 a a' r N _ _ _) (g _ _ _ (hx 0).1)).mp aux_sym_3262
      rw [← aux_sym_3389] at this
      exact this)) β₂
  rw [g _ i ψ h_step_33498] at h_step_35810
  replace h_step_35810 : aux_decl_878 a a' N _ ((β₂.comp i).comp C) ((β₂.comp i).comp f) ((β₂.comp i).comp f') (Matrix.map _ (β₂.comp i)) := h_step_35810
  rw [i₂, RingHom.comp_assoc C, ← (hx 1).2.2.1, ← RingHom.comp_assoc C, (hx 1).2.2.2, ite_eq_left rfl] at h_step_35810
  exact ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', (aux_sym_3354 1).comp f, k.map (aux_sym_3354 1), (aux_sym_3354 1).comp f', k'.map (aux_sym_3354 1), rfl, rfl,
    ⟨of_ring_hom_lem_209 F₂ _ (hx 1).1, (congrArg (fun τ : aux_sym_4890 2 e.W →+* e.W => aux_decl_752 a P' (τ.comp f) _ (k.map τ)) cc).mpr O⟩,
    ⟨ring_hom_eq_lem_73 (hx 1).1 N S' ▸ of_ring_hom_lem_209 F₃ _ (hx 1).1, (congrArg (fun τ : aux_sym_4890 2 e.W →+* e.W => aux_decl_752 a' Q' (τ.comp f') _ (k'.map τ)) cc).mpr O'⟩,
    (congrArg (ringHomDef_179 a a' r N _ ((aux_sym_3354 1).comp f) ((aux_sym_3354 1).comp f')) (g _ _ _ (hx 1).1)).mpr h_step_35810⟩

end aux_sym_6671.aux_sym_4504.aux_sym_6424
