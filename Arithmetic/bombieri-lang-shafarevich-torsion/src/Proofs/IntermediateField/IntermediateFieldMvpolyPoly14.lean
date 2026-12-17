import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq
import Proofs.MvPolynomial.MvpolyFinrankLinearMapEqZero

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5800
open aux_sym_9078.aux_sym_3096 MvPolynomial Filter Topology

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

def aux_sym_5629 (T : σ → L) : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom

@[simp] theorem aux_eq_lem_2813 (i : σ) : aux_sym_5629 T (X i) = T i := by simp [aux_sym_5629]

@[simp] theorem aux_eq_lem_15771 (q : ℚ) : aux_sym_5629 T (C q) = q := by simp [aux_sym_5629]

theorem mem_of_mvpoly_lem_2 {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h1 : ∀ i, T i ∈ A) (h2 : ∀ q : ℚ, (q : L) ∈ A)
    (f : MvPolynomial σ ℚ) : aux_sym_5629 T f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [aux_eq_lem_15771]; exact h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aux_eq_lem_2813]; exact mul_mem hp (h1 i)

theorem aux_iff_lem_106 {a : L} : a ∈ aux_sym_4464 T ↔ (aux_sym_5629 T).IsIntegralElem a := by
  rw [aux_iff_lem_386, aux_sym_10118]
  exact forall_congr' fun O => ⟨fun h hx => h (fun i => by simpa using hx (X i)) fun q => by simpa using hx (C q),
    fun h h1 h2 => h (mem_of_mvpoly_lem_2 O h1 h2)⟩

theorem aux_eq_lem_244 {R : Type} [CommRing R] {f g : MvPolynomial σ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (RingHom.ext_rat _ _) h

theorem of_ring_hom_lem_123 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} {i : A →+* B}
    (hi : Function.Injective i) {a : A} (h : (i.comp f).IsIntegralElem (i a)) : f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, hi (by rw [Polynomial.hom_eval₂, e, map_zero])⟩

theorem of_ring_hom_lem_82 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} (i : A →+* B)
    {a : A} (h : f.IsIntegralElem a) : (i.comp f).IsIntegralElem (i a) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, e, map_zero]⟩

def aux_sym_8124 (T : σ → L) : MvPolynomial σ ℚ →+* aux_sym_4464 T := (aux_sym_5629 T).codRestrict _ (mem_of_mvpoly_lem_2 _ (aux_sym_1568 T) (aux_mem_lem_207 T))

theorem aux_lem_11575 : (aux_sym_8124 T).IsIntegral := fun a =>
  of_ring_hom_lem_123 (i := (aux_sym_4464 T).subtype) Subtype.val_injective (aux_iff_lem_106.1 a.2)

theorem eq_of_ring_hom_lem_153 {F : Type} [Field F] [CharZero F] (φ : aux_sym_4464 T →+* F) :
    φ.comp (aux_sym_8124 T) = aux_sym_5629 fun i => val φ (T i) :=
  aux_eq_lem_244 fun i => by
    rw [aux_eq_lem_2813, aux_lem_9595 φ (aux_sym_1568 T i)]
    exact congrArg φ (Subtype.ext (aux_eq_lem_2813 i))

theorem eq_of_mvpoly_ring_hom_lem_27 {F : Type} [Field F] [CharZero F] (φ : aux_sym_4464 T →+* F) (f : MvPolynomial σ ℚ) :
    val φ (aux_sym_5629 T f) = aux_sym_5629 (fun i => val φ (T i)) f := by
  rw [← eq_of_ring_hom_lem_153]; exact aux_lem_9595 φ (aux_sym_8124 T f).2

theorem aux_sym_8601 {F : Type} [Field F] [CharZero F] (φ : aux_sym_4464 T →+* F) {a : L} (ha : a ∈ aux_sym_4464 T)
    {p : Polynomial (MvPolynomial σ ℚ)} (h : p.eval₂ (aux_sym_5629 T) a = 0) :
    p.eval₂ (aux_sym_5629 fun i => val φ (T i)) (val φ a) = 0 := by
  have : p.eval₂ (aux_sym_8124 T) ⟨a, ha⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ p (aux_sym_8124 T) (aux_sym_4464 T).subtype _).trans h)
  rw [← eq_of_ring_hom_lem_153, aux_lem_9595 φ ha, ← Polynomial.hom_eval₂, this, map_zero]

theorem aux_mem_lem_1384 {a : L} (h : IsAlgebraic ℚ a) : a ∈ aux_sym_4464 T := by
  obtain ⟨p, hp, e⟩ := h.isIntegral
  exact mem_of_poly_coeff_lem_13 (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact aux_mem_lem_207 T _)
    (by rwa [Polynomial.eval_map])

theorem injective_of_ring_hom_lem_6 {R B C : Type} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [CommRing C] {j : R →+* B}
    (hj : j.IsIntegral) (e : B →+* C) (h : Function.Injective (e.comp j)) : Function.Injective e := by
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨hj⟩
  rw [RingHom.injective_iff_ker_eq_bot] at h ⊢
  exact Ideal.eq_bot_of_comap_eq_bot (R := R) h

theorem aux_lem_20466 {F : Type} [Field F] [CharZero F] (hT : IsTranscendenceBasis ℚ T) (φ : aux_sym_4464 T →+* F)
    (hφ : AlgebraicIndependent ℚ fun i => val φ (T i)) : ∃ j : L →+* F, ∀ a ∈ aux_sym_4464 T, j a = val φ a := by
  have hinj : Function.Injective φ := injective_of_ring_hom_lem_6 aux_lem_11575 φ (by rw [eq_of_ring_hom_lem_153]; exact hφ)
  have hle : ∀ x : Algebra.adjoin ℚ (Set.range T), (x : L) ∈ aux_sym_4464 T := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (aux_sym_8124 T f).2
  haveI : IsFractionRing (aux_sym_4464 T) L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, p, hp, e⟩ := (hT.isAlgebraic.1 z).exists_integral_multiple
    refine ⟨⟨y • z, mem_of_poly_coeff_lem_13 (hp.map (algebraMap _ L)) (fun k => by rw [Polynomial.coeff_map]; exact hle _)
      (by rwa [Polynomial.eval_map])⟩, ⟨y, hle y⟩, ?_⟩
    have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
    show z = (y : L) * z / y
    field_simp
  exact ⟨IsFractionRing.lift hinj, fun a ha => by
    rw [aux_lem_9595 φ ha]; exact IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩⟩

theorem ring_hom_eq_lem_29 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C)
    (hj : Function.Injective j) (e : B →+* C) (h : ∀ b, ∃ a, j a = e b) : ∃ ι : B →+* A, ∀ b, j (ι b) = e b := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, hj (by simp [hf])⟩, fun a b => hj (by simp [hf])⟩, hj (by simp [hf]), fun a b => hj (by simp [hf])⟩, hf⟩

variable [IsAlgClosed L]

theorem eq_of_ring_hom_lem_156 {F : Type} [Field F] (j : L →+* F) {x : F} (h : (j.comp (aux_sym_5629 T)).IsIntegralElem x) :
    ∃ a ∈ aux_sym_4464 T, j a = x := by
  obtain ⟨p, hp, e⟩ := id h
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits (p.map (aux_sym_5629 T))).mem_range_of_isRoot (hp.map _).ne_zero (i := j) (x := x)
    (by rwa [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map])
  exact ⟨a, aux_iff_lem_106.2 (of_ring_hom_lem_123 j.injective h), rfl⟩

theorem aux_eq_lem_4319 {F : Type} [Field F] (hT : IsTranscendenceBasis ℚ T) (j j' : L →+* F)
    (h : ∀ i, j' (T i) = j (T i)) : ∃ g : L ≃ₐ[AuxNs187 T] L, ∀ a, j (g a) = j' a := by
  haveI := hT.isAlgebraic_field
  have hK : j'.comp (algebraMap (AuxNs187 T) L) = j.comp (algebraMap (AuxNs187 T) L) := by
    ext ⟨b, hb⟩
    show j' b = j b
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap q => exact DFunLike.congr_fun (RingHom.ext_rat (j'.comp (algebraMap ℚ L)) (j.comp (algebraMap ℚ L))) q
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨ι, hι⟩ := ring_hom_eq_lem_29 j j.injective j' fun b => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := AuxNs187 T) b).isIntegral
    exact (IsAlgClosed.splits (p.map (algebraMap (AuxNs187 T) L))).mem_range_of_isRoot (hp.map _).ne_zero
      (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hK, ← Polynomial.hom_eval₂, e, map_zero])
  let ι' : L →ₐ[AuxNs187 T] L := { ι with commutes' := fun b => j.injective ((hι _).trans (DFunLike.congr_fun hK b)) }
  exact ⟨AlgEquiv.ofBijective ι' (Algebra.IsAlgebraic.algHom_bijective ι'), hι⟩

theorem aux_lem_26030 (hE : auxDef_10730) {𝒜 : Type} [CommRing 𝒜] [IsDomain 𝒜] (hT : AlgebraicIndependent ℚ T)
    (aux_sym_5827 : MvPolynomial σ ℚ →+* 𝒜) (e₀ : 𝒜 →+* ℂ) (j : L →+* ℂ) (hj : e₀.comp aux_sym_5827 = j.comp (aux_sym_5629 T)) :
    (∀ b, aux_sym_5827.IsIntegralElem b → ∃ a ∈ aux_sym_4464 T, j a = e₀ b) ∧ ∀ e : 𝒜 →+* ℂ, ∃ ψ : aux_sym_4464 T →+* ℂ,
      ∀ b, aux_sym_5827.IsIntegralElem b → ∀ a, j a = e₀ b → val ψ a = e b := by
  have h1 : ∀ b, aux_sym_5827.IsIntegralElem b → ∃ a ∈ aux_sym_4464 T, j a = e₀ b := fun b hb => eq_of_ring_hom_lem_156 j (hj ▸ of_ring_hom_lem_82 e₀ hb)
  refine ⟨h1, fun e => ?_⟩
  letI := aux_sym_5827.toAlgebra
  let B := (integralClosure (MvPolynomial σ ℚ) 𝒜).toSubring
  let h_step_27093 : MvPolynomial σ ℚ →+* B := aux_sym_5827.codRestrict B fun f => aux_sym_5827.isIntegralElem_map
  have hB : h_step_27093.IsIntegral := fun b => of_ring_hom_lem_123 (i := B.subtype) Subtype.val_injective b.2
  have hinj : Function.Injective (e₀.comp B.subtype) := injective_of_ring_hom_lem_6 hB _ (by
    show Function.Injective (e₀.comp aux_sym_5827)
    rw [hj]; exact j.injective.comp hT)
  have hji : Function.Injective (j.comp (aux_sym_4464 T).subtype) := j.injective.comp Subtype.val_injective
  obtain ⟨ι, hι⟩ := ring_hom_eq_lem_29 _ hji (e₀.comp B.subtype) fun b =>
    let ⟨a, ha, e⟩ := h1 b b.2; ⟨⟨a, ha⟩, e⟩
  have hc : ι.comp h_step_27093 = aux_sym_8124 T := RingHom.ext fun f => hji ((hι _).trans (DFunLike.congr_fun hj f))
  obtain ⟨ψ, hψ⟩ := hE B (aux_sym_4464 T) ℂ ι (e.comp B.subtype) (RingHom.IsIntegral.tower_top h_step_27093 ι (hc ▸ aux_lem_11575)) fun b hb => by
    have : b = 0 := hinj (by rw [← hι, RingHom.mem_ker.1 hb, map_zero, map_zero])
    rw [this]; exact zero_mem _
  refine ⟨ψ, fun b hb a ha => ?_⟩
  have : a = ι ⟨b, hb⟩ := j.injective (ha.trans (hι ⟨b, hb⟩).symm)
  rw [this, aux_lem_9595 ψ (ι ⟨b, hb⟩).2]
  exact DFunLike.congr_fun hψ ⟨b, hb⟩

theorem of_ring_hom_sum_lem_2 {R 𝒜 ι κ : Type} [CommRing R] [CommRing 𝒜] [IsDomain 𝒜] [Fintype κ] (aux_sym_5827 : R →+* 𝒜)
    (u : ι → 𝒜) (hf : (Set.range u).Finite)
    (h : ∀ a, ∃ (c : κ → 𝒜) (b : κ → ι), (∀ m, aux_sym_5827.IsIntegralElem (c m)) ∧ u a ^ 4 = ∑ m, c m * u (b m)) (a : ι) :
    aux_sym_5827.IsIntegralElem (u a) := by
  let i := algebraMap 𝒜 (FractionRing 𝒜)
  refine of_ring_hom_lem_123 (i := i) (IsFractionRing.injective _ _) ((aux_sym_10118 _).2 fun O hO => ?_)
  obtain ⟨_, ⟨a₀, rfl⟩, hm⟩ := Set.exists_max_image _ (fun x => O.valuation (i x)) hf ⟨_, a, rfl⟩
  refine (O.valuation_le_one_iff _).1 ((hm _ ⟨a, rfl⟩).trans (not_lt.1 fun hlt => ?_))
  obtain ⟨c, b, hc, e⟩ := h a₀
  have h1 : O.valuation (i (u a₀)) ^ 4 ≤ O.valuation (i (u a₀)) ^ 1 := by
    rw [← map_pow, ← map_pow, e, map_sum, pow_one]
    refine O.valuation.map_sum_le fun m _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((aux_sym_10118 _).1 (of_ring_hom_lem_82 i (hc m)) O hO))).trans
      (hm _ ⟨_, rfl⟩)
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hlt (by norm_num)))

end aux_sym_9078.aux_sym_6091.aux_sym_5800
