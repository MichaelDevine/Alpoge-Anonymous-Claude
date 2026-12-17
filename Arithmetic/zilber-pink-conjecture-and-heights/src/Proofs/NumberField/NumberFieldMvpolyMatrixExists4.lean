import Proofs.NumberField.NumberFieldMvpolyMatrixIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9640
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open Subring (inclusion closure)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y y' : aux_sym_3583 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : aux_sym_5046 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : aux_sym_360 p} {H : aux_sym_7836.AuxNs4060 s.N l}
variable {R Q : Type} [CommRing R] [CommRing Q] (δ : W.AuxStruct249 v M R)
theorem aux_sym_8248 (r : W.aux_decl_14 v.V M δ.j (δ.S.map Ψ.toRingHom)) (fx : ∀ a ∈ W.S δ.j, Ψ a = a) {x₀ : R →+* v.V}
    (h : ∀ a : δ.S, W.aux_sym_9184 y (Ψ a) (x₀ (δ.lam a))) : ∃ δ' : W.AuxStruct249 v M R, δ.aux_sym_10453 δ' (.id R) ∧
      ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.aux_sym_9184 y (Ψ a) (x (δ.lam a))) → δ'.aux_sym_6738 x y := by
  have e : (δ.lam.comp (aux_sym δ.S Ψ.toRingHom).symm.toRingHom).comp (inclusion r.le) = δ.φ := RingHom.ext fun a =>
    congrArg δ.lam (Subtype.ext (Ψ.injective ((eq_of_ring_hom_lem_357 (f := Ψ.toRingHom) _).trans (fx a a.2).symm)))
  have q : ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.aux_sym_9184 y (Ψ a) (x (δ.lam a))) →
      W.aux_sym_3628 y ((aux_sym_5049 v x).comp (δ.lam.comp (aux_sym δ.S Ψ.toRingHom).symm.toRingHom)) := fun x y h a => by
    rw [← eq_of_ring_hom_lem_357 a]; exact h _
  exact ⟨⟨δ.j, _, r, δ.aux_sym_1175, _, δ.g, e.symm ▸ δ.aux_sym_8744, e.symm ▸ δ.iso, x₀, y, q _ _ h⟩, ⟨rfl, rfl, fun a => DFunLike.congr_fun e a⟩, q⟩
theorem aux_sym_10894 (μ : S →+* R) {b : S} {c : aux_sym_4014} (e : b.1 = algebraMap _ _ c) : IsAlgebraic ℤ (μ b) :=
  ((isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (e.symm ▸ ((isAlgebraic_algHom_iff (algebraMap aux_sym_4014 ℂ).toIntAlgHom
    (algebraMap aux_sym_4014 ℂ).injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (aux_lem_19041 c))).algHom (algebraMap aux_sym_4014 W.F).toIntAlgHom :
      IsAlgebraic ℤ b.1)).algHom μ.toIntAlgHom
theorem aux_sym_7175 {n : ℕ} {t : Fin n → R} (g : AuxStruct114 p t) : ¬ (p : R) ∣ 1 := fun h =>
  ((Ideal.Quotient.isDomain_iff_prime _).1 g.2.2).ne_top (Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one h))
variable (A : W.AuxNs5052 H N)
include A
theorem eq_of_ring_hom_alg_hom_lem_45 {ε : S →+* ℂ} (h : W.aux_sym_3628 y ε) {b : S} {c : aux_sym_4014} (e : b.1 = algebraMap _ _ c) : ε b = c := (h b).aux_lem_361 (e ▸ A.aux_lem_23390 h.aux_sym_208 c)
variable (P : W.AuxNs635 N v) (aux_sym_10180 : auxDef_2223)
include P aux_sym_10180
theorem sig (aux_sym_7045 : auxDef_13510) (x : R →+* v.V) : ∃ σ, AuxNs399 v.V σ ∧ ∀ (b : δ.S) (c : aux_sym_4014), b.1 = algebraMap _ _ c → (x (δ.lam b) : ℂ) = σ c := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨⟨R', _, ι, cp⟩, q⟩ := aux_sym_7045 p _ R _ P.pr.1 δ.aux_sym_8744
  obtain ⟨x₁, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x₀ P.pr.2.2.1).exists
  obtain ⟨x₂, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x P.pr.2.2.1).exists
  obtain ⟨σ, c, e⟩ := (aux_sym_10180 p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.aux_sym_8744 (x₁.comp ι)).2 R' ι x₁ x₂ cp
  exact ⟨σ, c, fun b c f => (e _ (aux_sym_10894 (ι.comp δ.lam) f)).trans (congrArg σ (eq_of_ring_hom_alg_hom_lem_45 A h f))⟩
variable (pt : AuxNs189)
include pt
theorem up (η : R →+* Q) (g : AuxStruct114 p (η.comp δ.φ ∘ (W.P δ.j).t)) (r : Q) (n : ¬ (p : Q) ∣ r) :
    ∃ (x : Q →+* v.V) (y : _), δ.aux_sym_6738 (x.comp η) y ∧ IsUnit (x r) ∧ ∀ a, IsAlgebraic ℚ (x a : ℂ) := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨x, a, b, c⟩ := (aux_sym_10180 p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.aux_sym_8744 x₀).1 Q η r g n
  obtain ⟨y, e⟩ := ((pt D C s K W l H N A δ.j).2.2 _ _ _ ((aux_sym_5049 v (x.comp η)).comp δ.lam) δ.aux_sym_8942).1 fun b c' f =>
    (congrArg Subtype.val (c _ (aux_sym_10894 δ.lam f))).trans (eq_of_ring_hom_alg_hom_lem_45 A h f)
  exact ⟨x, y, e, a, b⟩
omit A P in
theorem aux_sym_6332 (aux_sym_7045 : auxDef_13510) : complexDef_643 := fun D C s K W l H N A p _ v P M R _ δ => by
  obtain ⟨x₀, y₀, h₀⟩ := δ.pt
  have L := δ.aux_sym_8942.aux_sym_10587.1
  have q := pt D C s K W l H N A δ.j
  refine ⟨⟨⟨δ.j, _, aux_lem_18356 A P, ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_right N)).symm, δ.φ, δ.g, δ.aux_sym_8744, δ.iso,
    x₀, y₀, h₀.aux_sym_81 δ.aux_sym_8942.le⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, fun _ _ => Iff.rfl⟩, fun x => ?_, fun σ z z' u h k => ?_,
    fun Q _ η g r n => let ⟨x, y, a, b, _⟩ := up δ A P aux_sym_10180 pt η g r n; ⟨x, y, a, b⟩⟩
  · obtain ⟨σ, h, e⟩ := sig δ A P aux_sym_10180 aux_sym_7045 x
    obtain ⟨y', u, k, c⟩ := aux_lem_19665 A (aux_lem_18661 A P h) h₀.aux_sym_208
    refine ⟨?_, fun y f => ⟨A.aux_sym_78 (ε := x.comp δ.φ) f, ?_⟩⟩
    · rintro rfl
      exact (q.2.2 _ _ _ _ δ.aux_sym_8942).1 fun b c' f => (e b c' f).trans (((δ.aux_sym_8942.aux_sym_6944 σ).2 (.inr h) b b.2 _ _ _ _ k c
        (f ▸ A.aux_lem_23390 h₀.aux_sym_208 c')).aux_lem_361 (f ▸ A.aux_lem_23390 (C.wf _ _ _ _ k).2.1 c'))
    obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (aux_lem_18661 A P h) k
    have r := aux_lem_16325 A P δ.aux_sym_8942 h k t
    have fx : ∀ a ∈ W.S δ.j, Ψ a = a := aux_lem_32682 A (aux_lem_18661 A P h) t
    obtain ⟨y₁, g⟩ := (q.2.2 _ _ _ ((aux_sym_5049 v x).comp (δ.lam.comp (aux_sym δ.S Ψ.toRingHom).symm.toRingHom)) r).1 fun b c' f =>
      (e _ (aux_sym_273 σ.symm c') (Ψ.injective ((eq_of_ring_hom_lem_357 b).trans (f.trans (t.cs _ c' (σ.apply_symm_apply _).symm).symm)))).trans
        (σ.apply_symm_apply _)
    have g' : ∀ a : δ.S, W.aux_sym_9184 y₁ (Ψ a) (x (δ.lam a)) := fun a => by
      have : W.aux_sym_9184 y₁ (Ψ a) (x (δ.lam ((aux_sym δ.S Ψ.toRingHom).symm (aux_sym δ.S _ a)))) := g (aux_sym δ.S Ψ.toRingHom a)
      rwa [RingEquiv.symm_apply_apply] at this
    obtain ⟨γ, m, rfl⟩ := ((q.2.1 _).2 y y₁ f).1 fun a => fx a a.2 ▸ g' (inclusion δ.aux_sym_8942.le a)
    have g2 := fun a => (A.aux_iff_lem_818 m f.aux_sym_208).2 (g' a)
    obtain ⟨δ', a, b⟩ := aux_sym_8248 δ (Ψ := Ψ.trans (W.π (aux_sym_3395 γ.1)).toRingEquiv) (by
      have := aux_lem_24676 A P r m
      rwa [pS, Subring.map_map] at this) (fun a n => (congrArg (W.π _) (fx a n)).trans (A.aux_eq_lem_9244 m n)) g2
    exact ⟨δ', a, b x y g2⟩
  · obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (aux_lem_18661 A P h) k
    have c : ∀ (x x' : R →+* v.V) y y' w, δ.aux_sym_6738 x y → (∀ r, (x' r : ℂ) = σ (x r)) → C.AuxNs1714 σ y y' w → aux_sym_2711 M (w M) (u M) →
        ∀ a : δ.S, W.aux_sym_9184 y' (Ψ a) (x' (δ.lam a)) := fun x x' y y' w e f k c a =>
      (f _).symm ▸ (t.lv M L a).2 (δ.aux_sym_8942.aux_sym_10587.2.1 a.2) _ _ _ _ k c (e a)
    obtain ⟨x, y, e, -, f⟩ := up δ A P aux_sym_10180 pt (.id R) δ.aux_sym_8744 1 (aux_sym_7175 δ.aux_sym_8744)
    obtain ⟨y', w, k', c'⟩ := aux_exists_lem_121 k L.1 L.2 e.aux_sym_208
    obtain ⟨δ', a, b⟩ := aux_sym_8248 δ (aux_lem_16325 A P δ.aux_sym_8942 h k t) (aux_lem_32682 A (aux_lem_18661 A P h) t) (c x ((σ.toRingHom.comp (aux_sym_5049 v x)).codRestrict v.V
      fun r => (h _ (f r)).2 (x r).2) y y' w e (fun _ => rfl) k' c')
    exact ⟨δ', a, fun x x' y y' w e f k c' => b _ _ (c x x' y y' w e f k c')⟩
end aux_sym_6671.aux_sym_2206.aux_sym_9640
