import Proofs.NumberField.NumberFieldMvpolyMatrix130

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9640
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open Subring (inclusion closure)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y y' : aux_sym_3583 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : aux_sym_5046 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : aux_sym_360 p} {H : aux_sym_7836.AuxNs4060 s.N l}
open IsLocalRing
theorem aux_decl_91 (V : ValuationSubring ℂ) : IsAlgClosed (ResidueField V) := IsAlgClosed.of_exists_root _ fun P m ir => by
  obtain ⟨Q, e, d, aux_sym_3042⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts P).2
    (Polynomial.map_surjective (residue V) residue_surjective P)) m
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ (R := V) Subtype.val_injective Q
    (d ▸ (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, aux_sym_3042, hz⟩ : IsIntegral V z)
  refine ⟨residue V z, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V ℂ), Polynomial.coe_aeval_eq_eval] at hz
  rw [← e, Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero]
theorem aux_sym_8811 (v : aux_sym_360 p) : (p : v.V) ∈ maximalIdeal v.V := (v.V.valuation_lt_one_iff p).2 v.lt
theorem aux_eq_zero_lem_2080 (v : aux_sym_360 p) : (p : ResidueField v.V) = 0 := (map_natCast (residue v.V) p).symm.trans ((residue_eq_zero_iff _).2 (aux_sym_8811 v))
theorem eq_of_ring_hom_lem_317 {ε ε' : S →+* v.V} (h : W.aux_sym_3628 y (aux_sym_5049 v ε)) (h' : W.aux_sym_3628 y (aux_sym_5049 v ε')) : ε = ε' :=
  RingHom.ext fun a => Subtype.ext ((h a).aux_lem_361 (h' a))
section
variable {S₀ S₁ : Type} [CommRing S₀] [CommRing S₁] (𝔪 : Ideal S₀) [𝔪.IsMaximal]
theorem aux_sym_3431 : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : S₀ →+* k), RingHom.ker x = 𝔪 := by
  let := Ideal.Quotient.field 𝔪
  exact ⟨_, _, inferInstance, (algebraMap (S₀ ⧸ 𝔪) (AlgebraicClosure (S₀ ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem aux_sym_240 [Algebra.FiniteType ℤ S₀] (hp : p.Prime) (m : (p : S₀) ∈ 𝔪) {k : Type} [Field k] [IsAlgClosed k] (e : (p : k) = 0) :
    ∃ x : S₀ →+* k, RingHom.ker x = 𝔪 := by
  have := Fact.mk hp
  let := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType ℤ (S₀ ⧸ 𝔪) := .of_surjective (Ideal.Quotient.mk 𝔪).toIntAlgHom Ideal.Quotient.mk_surjective
  have : CharP (S₀ ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (Ideal.Quotient.mk 𝔪) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 e
  let := ZMod.algebra (S₀ ⧸ 𝔪) p
  let := ZMod.algebra k p
  have : Algebra.FiniteType (ZMod p) (S₀ ⧸ 𝔪) := .of_restrictScalars_finiteType ℤ _ _
  have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (S₀ ⧸ 𝔪)
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := S₀ ⧸ 𝔪) (M := k)).toRingHom.comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem aux_lem_7290 (aux_sym_3403 : matrixRingHomDef_5) (cmp : auxDef_10406) (aux_sym_5310 : derivationRingHomDef_4) (aux_sym_9403 : powerSeriesRingHomComplexDef) (aux_sym_5928 : auxDef_10081) {n : ℕ} {t : Fin n → S₀} (aux_sym_3994 : aux_sym_10607 t) {ψ : S₀ →+* S₁}
    (aux_sym_4369 : ψ.Etale) (hp : p.Prime) (v : aux_sym_360 p) (aux_sym_7730 : ∀ (R : Type) [CommRing R], (S₀ →+* R) → Prop)
    (mp : ∀ (R R' : Type) [CommRing R] [CommRing R'] φ (η : R →+* R'), aux_sym_7730 R φ → aux_sym_7730 R' (η.comp φ))
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S₀ →+* k), ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R) (y : R →+* k),
      φ.Etale ∧ aux_sym_7730 R φ ∧ y.comp φ = x) : ∃ (ι : Type) (_ : Finite ι) (Q : ι → Type) (_ : ∀ a, CommRing (Q a)) (μ : ∀ a, S₁ →+* Q a),
      (∀ a, AuxStruct114 p ((μ a).comp ψ ∘ t) ∧ aux_sym_7730 _ ((μ a).comp ψ)) ∧ ∀ ε : S₁ →+* v.V, ∃ (a : ι) (x : Q a →+* v.V), x.comp (μ a) = ε := by
  have : ∀ 𝔪 : MaximalSpectrum S₀, ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R), φ.Etale ∧ aux_sym_7730 R φ ∧
      ∃ q : Ideal R, q.IsPrime ∧ q.comap φ = 𝔪.1 := fun 𝔪 => by
    have := 𝔪.2
    obtain ⟨k, _, _, x, e⟩ := aux_sym_3431 𝔪.1
    obtain ⟨R, _, φ, y, a, b, rfl⟩ := h k x
    exact ⟨R, _, φ, a, b, _, RingHom.ker_isPrime y, e⟩
  choose R _ φ h_step_34247 h_step_33492 q using this
  obtain ⟨E, hE⟩ := (aux_sym_5928 _ _ R φ h_step_34247).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, q _⟩
  choose Q _ η η' e1 _ aux_sym_7858 _ aux_sym_6595 _ using fun b => aux_sym_5310 S₀ (R b) S₁ (φ b) ψ
  choose F f1 f2 using fun b => cmp _ _ _ (((aux_sym_3403 _ _ t aux_sym_3994).2.2.2.1 _ _).1.2 (of_ring_hom_lem_235 (h_step_34247 b) (aux_sym_7858 b aux_sym_4369))) p (.inr hp)
  refine ⟨Σ b : E, F b, inferInstance, fun z => Localization.Away z.2.1, inferInstance, fun z => (algebraMap (Q z.1) _).comp (η' z.1),
    fun z => ?_, fun ε => ?_⟩
  · rw [RingHom.comp_assoc, ← e1]
    exact ⟨(f1 _ _ z.2.2).2, mp _ _ _ _ (mp _ _ _ _ (h_step_33492 _))⟩
  have := aux_decl_91 v.V
  obtain ⟨b, hb, x₀, e⟩ := hE _ ((residue v.V).comp (ε.comp ψ)) fun a m => by rw [Ideal.mem_bot.1 m, map_zero]
  obtain ⟨x, x1, -⟩ := ((aux_sym_9403 _ _ _ (h_step_34247 b)).1 v.V _ x₀ e).exists
  obtain ⟨ζ, -, rfl⟩ := aux_sym_6595 b _ x ε x1
  obtain ⟨w, hw, h1⟩ := f2 b _ ((residue v.V).comp ζ) ((map_natCast _ p).trans (aux_eq_zero_lem_2080 v))
  have u : IsUnit (ζ w) := (residue_ne_zero_iff_isUnit _).1 (h1.trans_ne one_ne_zero)
  exact ⟨⟨⟨b, hb⟩, w, hw⟩, IsLocalization.Away.lift w u, by rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp]⟩
end
variable (A : W.AuxNs5052 H N)
include A
theorem aux_decl_26 (aux_sym_3403 : matrixRingHomDef_5) {R : Type} [CommRing R] (δ : W.AuxStruct249 v M R) (e : j = δ.j) : ∃ φ : W.S j →+* R, φ.Etale ∧
    (∀ b, φ b = δ.φ ⟨b.1, e ▸ b.2⟩) ∧ ∀ x y, δ.aux_sym_6738 x y → W.aux_sym_3628 y (aux_sym_5049 v (RingHom.comp x φ)) := by
  subst e
  exact ⟨δ.φ, (iff_of_ring_hom_lem_7 A aux_sym_3403 _).1 δ.aux_sym_8744.1, fun _ => rfl, fun _ _ h => h.aux_sym_81 δ.aux_sym_8942.le⟩
variable (P : W.AuxNs635 N v)
include P
theorem ring_hom_exists_lem_3 (h : auxDef_8790 v C y) : ∃ j, ∃ ε : W.S j →+* v.V, W.aux_sym_3628 y (aux_sym_5049 v ε) := by
  obtain ⟨i, m, n, aux_sym_6589, T, hT, hu⟩ := h
  obtain ⟨ε, t⟩ := ring_hom_exists_lem (S := W.aux_sym_5849 y v.V.toSubring) v fun s => (aux_iff_lem_1181 m).1
  have k := fun a => (aux_iff_lem_1181 (O := v.V.toSubring) m).2 ⟨_, (aux_sym_9048 A v.V a).2, A.aux_lem_10138 m a⟩
  have f := fun l => (aux_iff_lem_1181 (O := v.V.toSubring) m).2 ⟨_, aux_sym_6589 l, A.aux_lem_22957 m n l⟩
  have aux_sym_1850 : ∀ a, IsUnit (ε a) → a.1⁻¹ ∈ W.aux_sym_5849 y v.V.toSubring := fun a u => (aux_iff_lem_1181 m).2 ⟨_, by
    obtain ⟨b, e⟩ := u.exists_right_inv
    exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) ▸ b.2 : (ε a).1⁻¹ ∈ v.V), A.aux_decl_130 (t a) (u.map v.V.subtype).ne_zero⟩
  have z := ((A.reg y m i).1 n).1
  have h_step_46250 : IsUnit (ε N) := (map_natCast ε N).symm ▸ (v.V.valuation_eq_one_iff N).2 (aux_sym_6251 P)
  obtain ⟨a, r, b, e⟩ := A.aux_sym_5928 T hT i z
  let F : _ → W.aux_sym_5849 y v.V.toSubring := fun l => ⟨_, f l⟩
  let G : _ → W.aux_sym_5849 y v.V.toSubring := fun Q => ⟨_, aux_lem_80 k f Q⟩
  have e' : (N : W.aux_sym_5849 y v.V.toSubring) ^ a * (∏ l ∈ T, F l) ^ r = ∑ j, G (b j) * G (W.U j) := (Subring.subtype_injective _) (by
    simp only [map_mul, map_pow, map_natCast, map_prod, map_sum]
    simp only [eval₂_mul] at e
    exact e)
  have u := (h_step_46250.pow a).mul (((IsUnit.prod_iff (s := T) (f := fun l => ε (F l))).2 fun l c => (v.V.valuation_eq_one_iff _).2
    ((congrArg _ ((t (F l)).aux_lem_361 (A.aux_lem_22957 m n l))).trans (hu l c))).pow r)
  rw [← map_prod, ← map_pow, ← map_pow, ← map_mul, e', map_sum] at u
  obtain ⟨j, -, u⟩ := exists_of_isUnit_sum u
  rw [map_mul] at u
  have le := A.aux_eq_lem_11434.ge.trans (A.aux_le_lem_2897 (j' := j) aux_lem_5485 z k (aux_sym_1850 _ h_step_46250) f (aux_sym_1850 _ (isUnit_of_mul_isUnit_right u)))
  exact ⟨j, ε.comp (inclusion le), t.aux_sym_81 le⟩
theorem aux_sym_27 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_9403 : powerSeriesRingHomComplexDef) (pt : AuxNs189) (𝔪 : Ideal (W.S j)) [𝔪.IsMaximal] (h : ∀ a, aux_sym_9048 A v.V a ∈ maximalIdeal v.V → aux_sym_9174 A j a ∈ 𝔪) :
    ∃ (ε : W.S j →+* v.V) (y : _), W.aux_sym_3628 y (aux_sym_5049 v ε) ∧ RingHom.ker ((residue v.V).comp ε) = 𝔪 := by
  have := aux_decl_91 v.V
  have := (aux_sym_3403 _ _ _ (A.aux_sym_4369 j).1).2.1
  obtain ⟨x, rfl⟩ := aux_sym_240 𝔪 P.pr.1 (map_natCast (aux_sym_9174 A j) p ▸ h p ((map_natCast (aux_sym_9048 A v.V) p).symm ▸ aux_sym_8811 v)) (aux_eq_zero_lem_2080 v)
  choose τ hτ using fun b => residue_surjective (x ((W.P j).t b))
  have k : ∀ a, x (aux_sym_9174 A j a) = residue v.V (aux_sym_9048 A v.V a) := fun a => by
    obtain ⟨z, m⟩ := P.pr.2.2.2 _ (a : K).2 (aux_sym_9048 A v.V a).2
    have q : aux_sym_9048 A v.V (a - z) ∈ maximalIdeal v.V := by
      rw [show aux_sym_9048 A v.V (a - z) = p * ⟨_, m⟩ from Subtype.ext (by
        rw [map_sub, map_intCast]; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)]
      exact Ideal.mul_mem_right _ _ (aux_sym_8811 v)
    have aux_sym_1323 := RingHom.mem_ker.1 (h _ q)
    have aux_sym_1492 := (residue_eq_zero_iff _).2 q
    rw [map_sub, map_sub, map_intCast, map_intCast, sub_eq_zero] at aux_sym_1323 aux_sym_1492
    exact aux_sym_1323.trans aux_sym_1492.symm
  obtain ⟨ε, e1, e2⟩ := ((aux_sym_9403 _ _ _ ((A.aux_sym_4369 j).2.2.2.2 (aux_sym_9174 A j) fun _ => rfl)).1 v.V (eval₂Hom (aux_sym_9048 A v.V) τ) x (ringHom_ext
    (fun a => by simp only [RingHom.comp_apply, eval₂Hom_C, k]) fun b => by simp only [RingHom.comp_apply, eval₂Hom_X', hτ])).exists
  obtain ⟨y, t⟩ := ((pt D C s K W l H N A j).2.1 (aux_sym_5049 v ε)).1.2 fun b a e => by
    have := DFunLike.congr_fun e1 (.C a)
    rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, ← show b = aux_sym_9174 A j a from Subtype.ext e] at this
    exact congrArg Subtype.val this
  exact ⟨ε, y, t, by rw [e2]⟩
end aux_sym_6671.aux_sym_2206.aux_sym_9640
