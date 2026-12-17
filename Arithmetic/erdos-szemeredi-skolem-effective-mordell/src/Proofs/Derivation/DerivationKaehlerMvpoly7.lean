module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Derivation.DerivationKaehlerMvpolyLt

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype

variable {g M : ℕ}

def mvpolyIdealDef_47 (P : AuxNs3551 g M) (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.AuxNs73 k) :=
  P.aux_decl_323.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

def finsetDef_56 (P : AuxNs3551 g M) (f : Frame g M) : Finset P.AuxNs73 :=
  (Finset.univ.image fun i => (Sum.inl (f i) : P.AuxNs73))ᶜ

structure AuxNs2301 (P : AuxNs3551 g M) where
  c : ℕ
  aux_sym_5219 : 0 < c
  W : Frame g M → MvPolynomial P.AuxNs73 ℤ
  fld_2844 : ∀ f, (W f).IsWeightedHomogeneous P.aux_sym_257 (auxDef_4242 g)
  alg_hom_aeval_fld : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f)
  D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ
  fld_2192 : ∀ E, (D E).IsWeightedHomogeneous P.aux_sym_257 (g + 2)
  alg_hom_aeval_fld_2 : ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E)
  r : ℕ
  ch : Fin r → MvPolynomial P.AuxNs73 ℤ
  fld_1805 : ∀ k, (ch k).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g)
  fld_132 : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ, (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
    aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n)
  aeval_fld_6 : ∀ k, aeval P.auxDef_10981 (ch k) ≠ 0
  aux_sym_4035 : ∀ σ, auxDef_13019 σ → (prodDef_72 M σ).1 ≠ 0 → ∃ k,
    aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1
  k₁ : Fin r
  k₂ : Fin r
  a : ℤ
  a_ne_zero : a ≠ 0
  m : ℕ
  aux_sym_7565 : Fin m → Fin r × Frame g M × (Fin g → aux_sym_10374 g M)
  eqn : ∀ α, finsetDef_56 P (aux_sym_7565 α).2.1 → MvPolynomial P.AuxNs73 ℤ
  Δ : Fin m → MvPolynomial P.AuxNs73 ℤ
  aux_sym_4722 : ∀ α i, eqn α i ∈ P.aux_decl_323
  fld_2181 : ∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.aux_sym_257 e
  matrix_fld_6 : ∀ α, (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 =>
    pderiv (j : P.AuxNs73) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ P.aux_decl_323, Δ α * G ∈ Ideal.span (Set.range (eqn α))
  fld_2894 : ∀ α, W (aux_sym_7565 α).2.1 ∉ P.aux_decl_323 ∧ D (aux_sym_7565 α).2.2 ∉ P.aux_decl_323 ∧
    C a * (ch (aux_sym_7565 α).1 * D (aux_sym_7565 α).2.2 * W (aux_sym_7565 α).2.1) ∣ Δ α
  ideal_fld : ∀ k f E, C a * (ch k * D E * W f) ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range Δ)).radical
  etale : ∀ k f E, (aeval fun i : optionDef_95 g => algebraMap P.aux_decl_310
      (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f i)))) :
    MvPolynomial (optionDef_95 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D E * W f)))).toRingHom.Etale
  N₁ : ℕ
  fld_763 : 0 < N₁
  aux_sym_3634 : ∀ k, C (N₁ : ℤ) * ch k ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range W)).radical ∧
    C (N₁ : ℤ) * ch k ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range D)).radical
  Nf : ℕ
  fld_56 : 0 < Nf
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ Nf →
    ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
    ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (mvpolyIdealDef_47 P k ω).IsPrime ∧
      (∀ k', ch k' ∉ P.aux_decl_323 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ mvpolyIdealDef_47 P k ω) ∧
      (∀ f, W f ∉ P.aux_decl_323 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ mvpolyIdealDef_47 P k ω) ∧
      (∀ E, D E ∉ P.aux_decl_323 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ mvpolyIdealDef_47 P k ω) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial P.AuxNs73 k ⧸ mvpolyIdealDef_47 P k ω)
        [Ideal.Quotient.mk (mvpolyIdealDef_47 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
          Ideal.Quotient.mk (mvpolyIdealDef_47 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]

structure AuxNs2301.AuxNs302 {P : AuxNs3551 g M} (d : AuxNs2301 P) (S : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ S
  sized : auxDef_11311 S (Sum.elim (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) (algHomDef_256 M))
  weight : ∀ y, P.wt y ≤ S
  aux_sym_9480 : d.c ≤ S ∧ d.r ≤ S ∧ (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ S ∧ d.m ≤ S ∧
    d.a.natAbs * d.N₁ * d.Nf ∣ S.factorial
  aux_sym_4531 : (∀ f, aux_sym_388 S (d.W f)) ∧ (∀ E, aux_sym_388 S (d.D E)) ∧ (∀ k, aux_sym_388 S (d.ch k)) ∧
    aux_sym_388 S (X (Sum.inr P.root) : MvPolynomial P.AuxNs73 ℤ)
  aux_sym_10633 : ∃ f : Fin S → MvPolynomial P.AuxNs73 ℤ,
    (∀ j, f j ∈ P.aux_decl_323 ∧ aux_sym_388 S (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.aux_sym_257 e) ∧
    (∀ F ∈ P.aux_decl_323, ∃ a : ℕ, S.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧ AuxNs4315 S q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, d.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial P.AuxNs73 ℤ),
      (∃ a, n ∣ S.factorial ^ a) ∧ d.Δ α = n • Δ ∧ aux_sym_388 S Δ ∧
      (Matrix.of fun i j : finsetDef_56 P (d.aux_sym_7565 α).2.1 => pderiv (j : P.AuxNs73) (d.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (d.eqn α))

private theorem eq_of_mvpoly_ring_hom_lem_35 {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem mem_of_mvpoly_ideal_lem_5 {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem ideal_mem_of_mvpoly_lem_10 {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem ideal_localization_eq_lem {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem ne_zero_of_ideal_ring_hom_lem {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem mvpoly_localization_lem_5 {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := AuxNs5190.mvpoly_localization_of_ideal_lem_2 (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => eq_of_mvpoly_ring_hom_lem_35 _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem ideal_localization_nonempty_of_mvpoly_lem (P : AuxNs3551 g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    {Ψ : Type} (U : Ψ → P.aux_decl_310) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : optionDef_95 g => algebraMap P.aux_decl_310 (Localization.Away (U l))
      (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (fr l i)))) :
        MvPolynomial (optionDef_95 g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {aux_sym_5986 : MvPolynomial P.AuxNs73 ℤ} (h_step_6257 : aux_sym_5986 ∉ P.aux_decl_323)
    (ht : Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986 ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))]
    (f : Frame g M) (hf : W f ∉ P.aux_decl_323) {aux_sym_9965 : MvPolynomial P.AuxNs73 ℤ} (h_step_38913 : aux_sym_9965 ∉ P.aux_decl_323)
    (hfu : (aeval fun i : optionDef_95 g => algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_9965))
      (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f i)))) :
        MvPolynomial (optionDef_95 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_9965)).toRingHom.Etale) :
    Nonempty (AuxNs60.AuxNs1260 ℤ
      (fun s => algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
        (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f s)))))
      (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (Ideal.Quotient.mk P.aux_decl_323 (W f)))) := by
  classical
  have aux_sym_6822 : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) := inferInstance
  let ι : P.aux_decl_310 →+* aux_sym_10545 g := Ideal.Quotient.lift P.aux_decl_323 (aeval P.auxDef_10981).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.aux_decl_323 G) = aeval P.auxDef_10981 G := fun G => rfl
  have h_step_18950 : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have aux_sym_8036 : ∀ G, G ∉ P.aux_decl_323 → aeval P.auxDef_10981 G ≠ 0 := fun G hG h => hG ((P.aeval_iff_of_mvpoly_lem_2 G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) := (aux_sym_8036 aux_sym_5986 h_step_6257).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g)
      (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [h_step_18950 (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : optionDef_95 g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((aux_sym_2545 a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
  have hd : ∀ a r, d a (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) r) =
      aux_sym_2545 a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have aux_sym_6395 : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
        (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f' j)))))).det =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f') := by
    intro f'
    rw [show auxDef_10476 M f' = cardDef_99 fun s => aux_sym_3115 M (f' s) from rfl, ← matrix_det_lem_38]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have h_step_26873 : Submodule.span (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
        (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
          (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl a))))) = ⊤ := by
    have h := AuxNs5190.kaehler_submodule_eq_of_mvpoly_lem (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986) U ht
      (fun l i => Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have h_step_20053 : algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
      (Ideal.Quotient.mk P.aux_decl_323 aux_sym_9965) ≠ 0 := fun h => aux_sym_8036 aux_sym_9965 h_step_38913 (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f) ≠ 0 := fun h =>
    aux_sym_8036 _ hf (by rw [hW, h, mul_zero])
  refine aux_sym_5167.AuxStruct51.nonempty_of_derivation_kaehler_lem hinj _
    (fun f' => algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (Ideal.Quotient.mk P.aux_decl_323 (W f'))) d (c : aux_sym_10545 g) (fun f' => ?_) h_step_26873
    (fun ω hω => @AuxNs5190.eq_zero_of_derivation_mvpoly_lem_5 ℤ _ (aux_sym_10545 g) (optionDef_95 g) _ _ _ _ _ _ _ _
      aux_sym_6822 _ _ hinj _ _ h_step_20053 (mvpoly_localization_lem_5 _ _ _ hfu) d
      (by have h := aux_sym_6395 f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, aux_sym_6395]

private theorem poly_aeval_eq_zero_lem_6 (hM : 0 < M) :
    Polynomial.aeval (auxDef_11426 M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : auxDef_11426 M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [auxDef_11426, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem AuxNs2301.aux_exists_lem_575 {P : AuxNs3551 g M} (d : AuxNs2301 P) {S : ℕ} (hd : d.AuxNs302 S)
    (h_step_52168 : auxDef_2144 g M) : ∃ T : AuxNs4691 g M, AuxNs2363 T S := by
  classical
  obtain ⟨-, hM, -, hfin, aux_sym_6778, -, -, h_step_3470, -⟩ := h_step_52168
  have aux_sym_8036 : ∀ G, G ∉ P.aux_decl_323 ↔ aeval P.auxDef_10981 G ≠ 0 := fun G => (P.aeval_iff_of_mvpoly_lem_2 G).not
  obtain ⟨value, h_step_709⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, AuxNs1421 τ →
      ∀ (G : MvPolynomial P.AuxNs73 ℤ) (F : aux_sym_765 g), aeval P.auxDef_10981 G = algebraMap (aux_sym_765 g) (aux_sym_10545 g) F →
        ∀ x : aux_sym_1936 g, x.1 none = 1 → matrixDef_67 x.1 = τ →
          aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : AuxNs1421 τ then (P.aux_lem_593 h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.aux_lem_593 hτ).choose_spec⟩
  have h_step_38419 : 0 < d.a.natAbs * d.N₁ * d.Nf :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 d.a_ne_zero) d.fld_763) d.fld_56
  have haN : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → d.a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right d.a.natAbs d.N₁).mul_right d.Nf).trans h))
  have h_step_26125 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → (d.N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left d.N₁ d.a.natAbs).mul_right d.Nf).trans h)
  have h_step_35410 : d.Nf ∣ d.a.natAbs * d.N₁ * d.Nf := dvd_mul_left _ _
  have h_step_19740 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.aux_decl_323 (d.W f))).radical := fun N hN k =>
    ideal_mem_of_mvpoly_lem_10 _ _ (mem_of_mvpoly_ideal_lem_5 (h_step_26125 N hN) (d.aux_sym_3634 k).1)
  have h_step_12228 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.aux_decl_323 (d.D E))).radical := fun N hN k =>
    ideal_mem_of_mvpoly_lem_10 _ _ (mem_of_mvpoly_ideal_lem_5 (h_step_26125 N hN) (d.aux_sym_3634 k).2)
  have h_step_6361 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → aux_sym_10374 g M) =>
        Ideal.Quotient.mk P.aux_decl_323 (C d.a * (d.ch k * d.D p.2 * d.W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.aux_decl_323 (C d.a * d.ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have h_step_8670 : C (N : ℤ) * d.ch k = C b * (C d.a * d.ch k) := by rw [hb, C_mul]; ring
      rw [h_step_8670, map_mul (Ideal.Quotient.mk P.aux_decl_323) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.aux_decl_323 (C d.a * d.ch k)))
    have hmem : Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.aux_decl_323 (C d.a * d.ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.aux_decl_323 (d.W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.aux_decl_323 (d.D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, h_step_19740 N hN k⟩, h_step_12228 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨aux_sym_797, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * d.ch k))) :=
    fun N hN k => AuxNs5190.localization_of_ideal_lem_5 _ _ (h_step_6361 N hN k) fun p =>
      AuxNs5190.aux_sym_7436 _ (d.etale k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ) ∈ P.aux_decl_323 := by
    intro y
    obtain ⟨q, hq, aux_sym_2439⟩ := P.integral y
    refine ⟨q, hq, (P.aeval_iff_of_mvpoly_lem_2 _).2 ?_⟩
    have hφ : (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M) :=
      MvPolynomial.ringHom_ext (fun n => eq_of_mvpoly_ring_hom_lem_35 _ _ n)
        (fun a => by simp [AuxNs3551.auxDef_10981])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans aux_sym_2439
  refine ⟨{
      cone :=
        { θ := aux_sym_10374 g M, η := P.η, Φ := Frame g M, A := Fin d.m, wt := P.wt, «I» := P.aux_decl_323,
          aux_sym_6678 := fun G hG n => P.mem_of_mvpoly_lem_28 hG n, integral := hint,
          k₁ := auxDef_4242 g, W := d.W, fld_2844 := d.fld_2844,
          bound := fun α => finsetDef_56 P (d.aux_sym_7565 α).2.1,
          eqn := d.eqn, aux_sym_4722 := d.aux_sym_4722, Δ := d.Δ, fld_2181 := d.fld_2181,
          matrix_fld_6 := d.matrix_fld_6, span := d.span }
      aux_sym_7857 := Equiv.refl _, aux_sym_3847 := Equiv.refl _, value := value, c := d.c, aux_sym_5219 := d.aux_sym_5219, k₁_eq := rfl,
      aux_sym_2615 := ?_, ρ := (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g).toRingHom,
      ring_hom_fld_2 := rfl, alg_hom_fld_23 := fun a => aeval_X _ _, alg_hom_fld_18 := d.alg_hom_aeval_fld, D := d.D, fld_2192 := d.fld_2192,
      alg_hom_fld_6 := d.alg_hom_aeval_fld_2, root := X (Sum.inr P.root), fld_2856 := ?_,
      alg_hom_complex_fld_2 := (aeval_X _ _).trans P.aux_sym_1871,
      r := d.r, ch := d.ch, fld_1805 := d.fld_1805, fld_132 := ?_,
      fld_2481 := fun k => (aux_sym_8036 _).2 (d.aeval_fld_6 k),
      mvpoly_fld_3 := fun F hF => P.aeval_lem_21 hF, aux_sym_9397 := ?_,
      mvpoly_fld_8 := fun G d hG => P.aeval_of_mvpoly_lem_45 hG,
      N₀ := d.a.natAbs * d.N₁ * d.Nf, fld_1744 := h_step_38419, smooth := hsmooth,
      aux_sym_2451 := fun N hN k => ideal_localization_eq_lem _ (h_step_19740 N hN k),
      aux_sym_8416 := fun N hN k => ideal_localization_eq_lem _ (h_step_12228 N hN k), aux_sym_9004 := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, poly_fld_11 := Polynomial.cyclotomic.monic _ _,
      poly_aeval_fld := ?_, zmod_prime_fld := fun p hp h_step_13302 => (d.fibre p hp fun h => h_step_13302 (h.trans h_step_35410)).1,
      k₁ := d.k₁, k₂ := d.k₂, fibre := ?_, fld_2583 := ?_, aux_sym_3634 := ?_ },
    hd.level, ?_, hd.weight,
    ⟨hd.aux_sym_9480.1, hd.aux_sym_9480.2.1, hd.aux_sym_9480.2.2.1, (Fintype.card_fin d.m).trans_le hd.aux_sym_9480.2.2.2.1,
      hd.aux_sym_9480.2.2.2.2⟩, hd.aux_sym_4531, hd.aux_sym_10633⟩
  · intro τ hτ
    obtain ⟨x₀, h_step_39754, h_step_37370⟩ := eq_of_matrix_complex_lem_290 hτ 1
    have aux_sym_6589 : ∀ (G : MvPolynomial P.AuxNs73 ℤ) (F : aux_sym_765 g),
        aeval P.auxDef_10981 G = algebraMap (aux_sym_765 g) (aux_sym_10545 g) F →
        aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) G = aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ F :=
      fun G F h => h_step_709 τ hτ G F h x₀ h_step_37370 h_step_39754
    have aux_sym_5952 : ∀ f, aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (auxDef_10476 M f) = auxDef_8630 M τ f := fun f => by
      change (auxDef_10476 M f).1 x₀ = _
      rw [aux_eq_lem_10688, h_step_37370, h_step_39754, one_pow, one_mul]
    have hT : ∀ σ, aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (prodDef_72 M σ).1 = matrixComplexProdDef_3 M τ σ := by
      intro σ
      rw [prodDef_72, SubmonoidClass.coe_finsetProd, map_prod, matrixComplexProdDef_3]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (aux_sym_3115 M (σ s)).1 x₀ = _
      rw [aux_eq_lem_710, h_step_37370, h_step_39754, one_mul]
    have h_step_7449 : ∀ f, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (d.W f) =
        d.c * auxDef_8630 M τ f := fun f => by
      rw [aux_sym_6589 (d.W f) ((d.c : aux_sym_765 g) * auxDef_10476 M f) (by rw [map_mul, map_natCast]; exact d.alg_hom_aeval_fld f),
        map_mul, map_natCast, aux_sym_5952]
    have h_step_38058 : ∀ E, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (d.D E) =
        d.c * aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (matrixDetDef_33 M E) := fun E => by
      rw [aux_sym_6589 (d.D E) ((d.c : aux_sym_765 g) * matrixDetDef_33 M E) (by rw [map_mul, map_natCast]; exact d.alg_hom_aeval_fld_2 E),
        map_mul, map_natCast]
    have hI : ∀ G ∈ P.aux_decl_323, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) G = 0 := fun G hG =>
      (aux_sym_6589 G 0 (by rw [map_zero]; exact (P.aeval_iff_of_mvpoly_lem_2 G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := h_step_3470.2 τ hτ
    let φ : aux_sym_7552 g M →+* ℂ :=
      (aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀).toRingHom.comp (aux_sym_7552 g M).val.toRingHom
    have h_step_27194 : φ (prodDef_72 M σ) ≠ 0 := by
      change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (prodDef_72 M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := ne_zero_of_ideal_ring_hom_lem φ _ (h_step_3470.1 σ hσ).1 h_step_27194
    obtain ⟨E, hE⟩ := ne_zero_of_ideal_ring_hom_lem φ _ (h_step_3470.1 σ hσ).2 h_step_27194
    change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (auxDef_10476 M f) ≠ 0 at hf
    change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (matrixDetDef_33 M E) ≠ 0 at hE
    rw [aux_sym_5952] at hf
    have hc' : (d.c : ℂ) ≠ 0 := by exact_mod_cast d.aux_sym_5219.ne'
    change (∀ G ∈ P.aux_decl_323, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (d.Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (d.W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (d.W f) = d.c * auxDef_8630 M τ f
    refine ⟨hI, ?_, ⟨f, by rw [h_step_7449]; exact mul_ne_zero hc' hf⟩, h_step_7449⟩
    obtain ⟨h_step_49344, h_step_16452⟩ := d.aux_sym_4035 σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    let ψ : MvPolynomial P.AuxNs73 ℤ →+* ℂ :=
      (aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.aux_decl_323 ⊔ Ideal.span (Set.range d.Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact aux_sym_3246 α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (d.ideal_fld h_step_49344 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (C d.a * (d.ch h_step_49344 * d.D E * d.W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, aux_sym_6589 _ _ h_step_16452, hT, h_step_38058, h_step_7449] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using d.a_ne_zero
  · rw [← P.fld_2542]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.AuxNs73)
  · intro k
    obtain ⟨n, hn, e⟩ := d.fld_132 k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [sumDef_171, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := d.fld_132 k
    obtain ⟨hx, hxi⟩ := P.aeval_mem_of_mvpoly_lem_22 G
    obtain ⟨m', hm'⟩ := alg_hom_mem_lem_56 hfin aux_sym_6778 h_step_3470 hn hx hxi
    obtain ⟨F, hF, h_step_46593⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.auxDef_10981 G * aeval P.auxDef_10981 (d.ch k) ^ m' = _
    rw [e, ← h_step_46593]
    rfl
  · intro N hN k f hf
    change d.W f ∉ P.aux_decl_323 at hf
    by_cases ht : C (N : ℤ) * d.ch k ∈ P.aux_decl_323
    · have h0 : (0 : P.aux_decl_310) ∈ Submonoid.powers (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * d.ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * d.ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have h_step_45082 : aeval P.auxDef_10981 (d.ch k) ≠ 0 := fun h =>
        ht ((P.aeval_iff_of_mvpoly_lem_2 _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, d.D E ∉ P.aux_decl_323 := by
        by_contra aux_sym_3246
        push Not at aux_sym_3246
        obtain ⟨n, hn⟩ := h_step_12228 N hN k
        have h_step_49701 : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.aux_decl_323 (d.D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (aux_sym_3246 E))
        rw [h_step_49701, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.aeval_iff_of_mvpoly_lem_2, map_pow] at hn
        exact ht ((P.aeval_iff_of_mvpoly_lem_2 _).2 (pow_eq_zero_iff'.1 hn).1)
      have h_step_38913 : C d.a * (d.ch k * d.D E * d.W f) ∉ P.aux_decl_323 := by
        rw [aux_sym_8036, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero h_step_45082 ((aux_sym_8036 _).1 hE)) ((aux_sym_8036 _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (aux_sym_10545 g) := charZero_of_injective_algebraMap (algebraMap ℚ (aux_sym_10545 g)).injective
        exact_mod_cast d.a_ne_zero
      have := hsmooth N hN k
      exact ideal_localization_nonempty_of_mvpoly_lem P d.W d.alg_hom_aeval_fld
        (fun p : Frame g M × (Fin g → aux_sym_10374 g M) =>
          Ideal.Quotient.mk P.aux_decl_323 (C d.a * (d.ch k * d.D p.2 * d.W p.1)))
        Prod.fst (fun p => d.etale k p.1 p.2) ht (h_step_6361 N hN k) f hf h_step_38913 (d.etale k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.AuxNs73 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.aux_decl_323
    rw [P.aeval_iff_of_mvpoly_lem_2, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.aux_sym_1871, Polynomial.aeval_algebraMap_apply, poly_aeval_eq_zero_lem_6 hM, map_zero]
  · intro p hp h_step_13302 aux_sym_2730 _ _ ω hω
    exact (d.fibre p hp fun h => h_step_13302 (h.trans h_step_35410)).2 aux_sym_2730 ω hω
  · intro α
    exact ⟨(d.aux_sym_7565 α).1, (d.aux_sym_7565 α).2.1, (d.aux_sym_7565 α).2.2, (d.fld_2894 α).1, (d.fld_2894 α).2.1,
      (dvd_mul_left _ _).trans (d.fld_2894 α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN _ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (d.ideal_fld k f E)
    convert h using 1
    rw [hb, C_mul]
    ring
  · refine (congrArg (auxDef_11311 S) (funext fun x => ?_)).mpr hd.sized
    rcases x with l | c
    · exact congrArg (localizationRingHomDef_4 g) (aeval_X P.auxDef_10981 l)
    · rfl

end aux_sym_5167.aux_sym_6953.AuxNs5683
