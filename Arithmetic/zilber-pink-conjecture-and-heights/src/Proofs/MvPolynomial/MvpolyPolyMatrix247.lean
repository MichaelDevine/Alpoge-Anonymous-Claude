import Proofs.Polynomial.PolyPowerSeriesMatrixEq10
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing MvPolynomial
variable {Λ : AuxStruct24 l} {y y₀ : aux_sym_3583 n R} {t t' : Fin l → R} {g u : aux_sym_5046 n R} {w : auxDef_3015 l}

def aux_decl_179 (v : Fin l → ℤ) (t : Fin l → R) : R := (fun k => (v k : R)) ⬝ᵥ t
theorem aux_eq_lem_3225 (k) (t : Fin l → R) : aux_decl_179 (Pi.single k 1) t = t k := by simp [aux_decl_179, dotProduct, Pi.single_apply]
theorem aux_eq_lem_10361 {ω : aux_decl_845 l} (h : ∀ k, aux_decl_179 (ω (Pi.single k 1)) t = t' k) (v) : aux_decl_179 (ω v) t = aux_decl_179 v t' := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [aux_decl_179, dotProduct, ← h, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem Std.aux_lem_12791 (σ : Std H) : (aux_sym_1475 H Λ : Set (aux_decl_845 l)).Finite :=
  Set.Finite.of_injOn (f := fun (w : aux_decl_845 l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h b => (σ.aux_mem_lem_99 h).1 _ ⟨b, rfl⟩)
    (fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b) (Set.Finite.pi' fun _ => Set.finite_range _)
def aux_sym_3475 (s : Finset (aux_decl_845 l)) (t : Fin l → R) : MvPolynomial (Option (Fin l)) R :=
  ∏ ω ∈ s, (X none - ∑ k, C (aux_decl_179 (ω (Pi.single k 1)) t) * X (some k))
variable (H) in
def aux_sym_96 (y : aux_sym_3583 n R) (t : Fin l → R) : Prop :=
  ∃ g ∈ G H ⊤ (⊤ : Subring R), ∃ y₀ ∈ submoduleDef_96 H R {0}, g *ᵥ y - y₀ ∈ submoduleDef_96 H R (aux_sym_10112 1) ∧ ad H.L R y₀ = aux_sym_92 H t
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem aux_eq_lem_8367 (s) (t : Fin l → R) : map φ (aux_sym_3475 s t) = aux_sym_3475 s (φ ∘ t) := by simp [aux_sym_3475, aux_decl_179, dotProduct]
theorem aux_eq_lem_14421 (t : Fin l → R) : φ.mapMatrix (aux_sym_92 H t) = aux_sym_92 H (φ ∘ t) := by simp [aux_sym_92, diagonal_map, dotProduct]
theorem aux_sym_96.map (h2 : IsUnit (2 : R)) (h : aux_sym_96 H y t) : aux_sym_96 H (φ ∘ y) (φ ∘ t) :=
  let ⟨_, a, y₀, b, c, d⟩ := h
  ⟨_, aux_sym_6413 φ h2 a, _, aux_mem_lem_16 φ b, by rw [aux_eq_lem_724]; exact fun i e => (map_sub φ _ _).symm.trans (aux_mem_lem_16 φ c i e), by rw [← aux_eq_lem_10227, d, aux_eq_lem_14421]⟩
end
theorem Std.aux_eq_lem_12955 (σ : Std H) (h : aux_sym_92 H t = aux_sym_92 H t') : t = t' := funext fun k => by
  obtain ⟨b, e⟩ := σ.base.1 k
  rw [← aux_eq_lem_3225 k t, ← aux_eq_lem_3225 k t', ← e]; exact congrFun (diagonal_injective h) b
theorem Std.rep (σ : Std H) (hg : g ∈ G H ⊤ ⊤) (h : g *ᵥ y ∈ submoduleDef_96 H R (aux_sym_10149 (l := l) 1)) : ∃ t, aux_sym_96 H y t :=
  let ⟨p, a, b⟩ := aux_mem_lem_2461 (aux_sym_10.aux_sym_6287 σ) h; let ⟨t, c⟩ := σ.aux_eq_lem_10311 a; ⟨t, g, hg, p, a, b, c⟩
theorem aux_mem_lem_2112 (h : y ∈ submoduleDef_96 H R (aux_sym_10112 1)) : y ∈ submoduleDef_96 H R {0}ᶜ := fun a b => h a (by simp [show H.wt a = 0 from not_not.1 b, aux_sym_10112])
theorem AuxStruct77.aux_mem_lem_1694 (γ : AuxStruct77 H R) (hu : u ∈ aux_sym_10408 H Λ ⊤ 1) (h0 : y₀ ∈ submoduleDef_96 H R {0}) (h : y - y₀ ∈ submoduleDef_96 H R (aux_sym_10112 1)) : u *ᵥ y - y₀ ∈ submoduleDef_96 H R (aux_sym_10112 1) := by
  convert add_mem ((aux_mem_lem_1906 (γ.mem_of_subring_lem_8 hu)).1 _ h) (aux_sym_3569 (γ.aux_sym_2245.1 hu).2 h0 (by rintro v a _ rfl; rw [add_zero]; exact a.2)) using 1
  rw [mulVec_sub, sub_mulVec, one_mulVec, sub_add_sub_cancel]
theorem Std.aux_eq_lem_11000 (σ : Std H) {ω} (h : ω ∈ aux_sym_1475 H Λ) (e : ∀ v, aux_decl_179 (ω v) t = aux_decl_179 v t') : aux_sym_3475 (σ.aux_lem_12791 (Λ := Λ)).toFinset t' = aux_sym_3475 (σ.aux_lem_12791 (Λ := Λ)).toFinset t :=
  let ⟨ω', a, b, c⟩ := aux_le_lem_7429 h
  Finset.prod_nbij' (ω * ·) (ω' * ·) (fun _ f => by simpa using mul_mem h (by simpa using f)) (fun _ f => by simpa using mul_mem a (by simpa using f))
    (fun _ _ => by simp only [← mul_assoc, c, one_mul]) (fun _ _ => by simp only [← mul_assoc, b, one_mul]) fun _ _ => by
      simp only [Module.End.mul_apply, e]
theorem eq_of_finset_lem_347 [IsDomain R] {s : Finset (aux_decl_845 l)} (h : 1 ∈ s) (e : aux_sym_3475 s t = aux_sym_3475 s t') : ∃ ω ∈ s, ∀ v, aux_decl_179 (ω v) t = aux_decl_179 v t' := by
  have := congrArg (aeval fun o : Option (Fin l) => (o.elim (∑ k, C (t' k) * X k) X : MvPolynomial (Fin l) R)) e
  simp only [aux_sym_3475, map_prod] at this
  obtain ⟨ω, a, b⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero h (by simp [aux_eq_lem_3225])))
  exact ⟨ω, a, aux_eq_lem_10361 fun k => Eq.symm (by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single k 1)) b)⟩
theorem aux_sym_96.int {A : Type} [CommRing A] (φ : A →+* R) (γ : AuxStruct77 H R) {y : aux_sym_3583 n A} (h : aux_sym_96 H (φ ∘ y) t) (a) : φ.IsIntegralElem (aux_decl_179 (H.wt a) t) := by
  obtain ⟨g, g1, p, -, p2, aux_sym_838⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.aux_lem_3476 g1
  have h1 := aux_sym_3170 p2
  rw [aux_sym_6328, aux_sym_838] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L R (φ ∘ y)))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.aux_le_lem_5300 g1).1 (φ ∘ y)) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (aux_mem_lem_1163 h1 i a a (by simp [aux_sym_10112])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  refine ⟨_, charpoly_monic (ad H.L A y), ?_⟩
  rw [← Polynomial.eval_map, ← charpoly_map, ← φ.mapMatrix_apply, aux_eq_lem_10227, Polynomial.eval_eq_sum_range]
  exact h2
theorem aux_sym_96.val {K : Type} [Field K] {O : ValuationSubring K} (δ : AuxNs1249 H O) {y : aux_sym_3583 n O} {t} (h : aux_sym_96 H (O.subtype ∘ y) t) :
    ∃ t₀, O.subtype ∘ t₀ = t ∧ aux_sym_96 H y t₀ := by
  obtain ⟨g, g1, p, p1, p2, aux_sym_838⟩ := h
  obtain ⟨u, u1, _, r1, k, aux_sym_5336, aux_sym_5555⟩ := subring_eq_lem_11 δ g1
  obtain ⟨z, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 r1
  have h1 := (aux_mem_lem_1906 (aux_sym_5015 _ r1).2).1 _ ((δ.map O.subtype).aux_mem_lem_1694 u1 p1 p2)
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← aux_sym_5555, aux_eq_lem_724, show aux_sym_10.aux_sym_2003 H z *ᵥ p = p from funext fun a => by
    by_cases e : H.wt a = 0 <;> simp [aux_sym_10.aux_sym_2003, mulVec_diagonal, e, aux_sym_10.aux_eq_lem_6508, p1 a]] at h1
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := aux_mem_lem_2461 (aux_sym_10.aux_sym_6287 δ.aux_sym_8325) (aux_mem_lem_2034 _ O.subtype_injective (y := k *ᵥ y) (sub_add_cancel (O.subtype ∘ (k *ᵥ y)) p ▸
    add_mem (fun a b => h1 a fun c => b (le_of_lt c : 0 ≤ H.wt a ⬝ᵥ 1)) fun a b => p1 a fun c => b (c ▸ zero_mem (aux_sym_10149 (l := l) 1))))
  obtain ⟨t₀, aux_sym_4257⟩ := δ.aux_sym_8325.aux_eq_lem_10311 aux_sym_1323
  refine ⟨t₀, δ.aux_sym_8325.aux_eq_lem_12955 ?_, k, aux_sym_5336, q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩
  rw [← aux_eq_lem_14421, ← aux_sym_4257, aux_eq_lem_10227, ← aux_sym_838, sub_eq_zero.1 (aux_eq_zero_lem_980 (sub_mem (aux_mem_lem_16 O.subtype aux_sym_1323) p1) (aux_mem_lem_2112 ?_))]
  convert sub_mem h1 (aux_mem_lem_16 O.subtype aux_sym_1492) using 1
  ext; simp
theorem localization_ring_hom_eq_lem {A K : Type} [CommRing A] [IsDomain A] [Field K] [IsAlgClosed K] (f : A →+* K) (i : Function.Injective f) :
    ∃ e : AlgebraicClosure (FractionRing A) →+* K, e.comp (algebraMap A _) = f := by
  let _ := (IsFractionRing.lift i : FractionRing A →+* K).toAlgebra
  let e : AlgebraicClosure (FractionRing A) →ₐ[FractionRing A] K := IsAlgClosed.lift
  exact ⟨e.toRingHom, RingHom.ext fun a => (e.commutes (algebraMap A _ a)).trans (IsFractionRing.lift_algebraMap i a)⟩
theorem aux_sym_96.aux_lem_361 {k : Type} [Field k] (γ : aux_sym_8465 H k) {y : aux_sym_3583 n k} {t t'} (h : aux_sym_96 H y t) (h' : aux_sym_96 H y t') :
    aux_sym_3475 (γ.aux_sym_8325.aux_lem_12791 (Λ := ⊤)).toFinset t' = aux_sym_3475 (γ.aux_sym_8325.aux_lem_12791 (Λ := ⊤)).toFinset t := by
  obtain ⟨g, g1, p, p1, p2, aux_sym_838⟩ := h
  obtain ⟨f, f1, q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h'
  obtain ⟨f', f2, -, aux_sym_2616⟩ := γ.aux_lem_3476 f1
  obtain ⟨u, u1, s, ⟨s1, w, s2, aux_sym_7098⟩, v, v1, e⟩ := γ.aux_eq_lem_9023 (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) (mul_mem g1 f2)
  obtain ⟨u', aux_sym_8753, -, aux_sym_10939⟩ := γ.aux_lem_11867 u1
  have h1 := aux_mem_lem_2112 (γ.aux_mem_lem_1694 aux_sym_8753 p1 p2)
  rw [← mul_one g, ← aux_sym_2616, ← mul_assoc, e, mulVec_mulVec, mul_assoc u, mul_assoc u, ← mul_assoc u', aux_sym_10939, one_mul, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  have h2 := sub_mem h1 (aux_mem_lem_1849 (g := s) (S := {0}ᶜ) (fun a b c d => s2 a b fun z => d ((map_eq_zero_iff w w.injective).1 (z.symm.trans (not_not.1 c))))
    (aux_mem_lem_2112 (γ.aux_mem_lem_1694 v1 aux_sym_1323 aux_sym_1492)))
  rw [mulVec_sub s, sub_sub_sub_cancel_left] at h2
  have h3 := (γ.aux_le_lem_5300 s1).1 q
  rw [sub_eq_zero.1 (aux_eq_zero_lem_980 (sub_mem (aux_mem_lem_1849 (S := {0}) (S' := {0}) (fun a b c d => s2 a b fun z => c (z.trans ((congrArg w d).trans (map_zero w)))) aux_sym_1323) p1) h2),
    aux_sym_838, aux_sym_4257] at h3
  refine γ.aux_sym_8325.aux_eq_lem_11000 aux_sym_7098 (aux_eq_lem_10361 fun j => ?_)
  obtain ⟨b, hb⟩ := γ.aux_sym_8325.base.1 j
  obtain ⟨a, ha⟩ := aux_sym_10.aux_ne_zero_lem_562 (γ.aux_lem_3476 s1).choose_spec.2.1 b
  have := congrFun₂ h3 a b
  rw [aux_sym_92, aux_sym_92, mul_diagonal, diagonal_mul, mul_comm, not_not.1 (mt (s2 a b) ha), hb] at this
  exact (mul_right_cancel₀ ha this).symm.trans (aux_eq_lem_3225 j t')

theorem aux_lem_26548 (reg : auxDef_9754) : auxDef_10987 := fun n l H σ => by
  classical
  obtain ⟨c1, c0, h1⟩ := aux_le_lem_7946 reg σ
  obtain ⟨c2, -, h2⟩ := σ.aux_sym_9587
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : aux_sym_3583 n k, ∃ t, aux_sym_96 H y t := fun k _ _ u y =>
    let ⟨γ, δ, aux_sym_5923⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.subring_mem_lem_3 δ (aux_sym_5923 ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have h_step_18614 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom h_step_18614.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((aux_eq_lem_8367 _ _ _).trans (ht.aux_lem_361 h_step_18614 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := aux_eq_lem_8367 (integralClosure A K).val.toRingHom (σ.aux_lem_12791 (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact aux_eq_lem_3225 j t ▸ e ▸ ht.int _ h_step_18614.toAuxStruct77 b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : aux_sym_3583 n k) s, aux_sym_96 H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, aux_sym_8407, aux_sym_6691⟩ := aux_sym_10618 (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := localization_ring_hom_eq_lem (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (aux_sym_8407 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using aux_sym_6691 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := aux_sym_96.val δ (y := β' ∘ X) (by
      have := ht.map e h_step_18614.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have aux_sym_9222 := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at aux_sym_9222
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, aux_eq_lem_8367, aux_eq_lem_8367, t1]), aux_eq_lem_8367, aux_eq_lem_8367]
    exact (hs.map lam (h2 k u).1.two).aux_lem_361 (γ.map (residue O)) aux_sym_9222
  refine ⟨c1 + c2, by omega, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (aux_sym_6413 φ γ.two ((aux_sym_8422 γ.two).le hg)), by
      rwa [← mulVec_mulVec, aux_eq_lem_724]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.aux_eq_lem_10311 (y := y) a
  obtain ⟨s', hs'⟩ := σ.aux_eq_lem_10311 (y := y') a'
  obtain ⟨ω, aux_sym_9003, aux_sym_6212⟩ := eq_of_finset_lem_347 (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.subring_eq_lem_2 (Λ := ⊤) (by simpa using aux_sym_9003)
  obtain ⟨g', -, aux_sym_8244, -⟩ := γ.aux_lem_3476 g1
  refine ⟨g, γ.aux_mem_lem_1633 ⟨g1, w, g2, by simpa using aux_sym_9003⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [aux_sym_6328, (γ.aux_le_lem_5300 g1).1.aux_eq_lem_13733 aux_sym_8244, hs, hs', show g * aux_sym_92 H s = aux_sym_92 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, aux_sym_8244, mul_one, sub_self]
  rw [aux_sym_92, aux_sym_92, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (aux_sym_6212 _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]

end aux_sym_6671.aux_sym_5566
