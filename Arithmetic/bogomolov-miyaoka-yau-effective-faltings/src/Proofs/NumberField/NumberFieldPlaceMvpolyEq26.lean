import Proofs.General.AuxLemmas912

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.NumberFieldPlaceNs30
open AuxNs3968 AuxNs3968.AuxNs204

theorem aeval_lem_22 {σ R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : MvPolynomial σ R}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (f : σ → S) :
    aeval (fun i => r * f i) G = r ^ n * aeval f G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have aux_sym_8921 : ∑ i ∈ s.support, s i = n := by
    have := hG.degree_eq_sum_deg_support hs
    simpa [Finsupp.degree] using this.symm
  rw [Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [aux_sym_8921]
  ring

theorem aux_sym_4266 {σ τ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) : map φ (aeval f p) = aeval (fun i => map φ (f i)) (map φ p) := by
  rw [MvPolynomial.map_aeval, aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  ext r : 1
  simp [algebraMap_eq]

theorem aux_eq_lem_5541 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : AuxNs781 R) : aux_sym_42 Δ (map φ G) = φ (aux_sym_42 Δ G) := by
  simp only [aux_sym_42, coeff_map]
  exact (MvPolynomial.comp_aeval_apply (f := fun m => G.coeff m) φ.toIntAlgHom Δ).symm


def aux_decl_438 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

section aux_sym_9762
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

theorem aux_lem_19938 {a : F} : a ∈ aux_decl_438 w ↔ w a ≤ 1 := Iff.rfl

theorem aux_iff_lem_1311 {a : aux_decl_438 w} : IsUnit a ↔ w (a : F) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : aux_decl_438 w) : F) ≤ 1 := (u : aux_decl_438 w).2
    have h2 : w (((u⁻¹ : (aux_decl_438 w)ˣ) : aux_decl_438 w) : F) ≤ 1 := ((u⁻¹ : (aux_decl_438 w)ˣ) : aux_decl_438 w).2
    have h3 : w ((u : aux_decl_438 w) : F) * w (((u⁻¹ : (aux_decl_438 w)ˣ) : aux_decl_438 w) : F) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]
      simp
    nlinarith [apply_nonneg w ((u : aux_decl_438 w) : F), apply_nonneg w (((u⁻¹ : (aux_decl_438 w)ˣ) : aux_decl_438 w) : F)]
  · intro h
    have ha : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    let b : aux_decl_438 w := ⟨(a : F)⁻¹, by
      show w (a : F)⁻¹ ≤ 1
      rw [map_inv₀, h]
      simp⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, ha])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

theorem local_ring_lem_15 : IsLocalRing (aux_decl_438 w) := IsLocalRing.of_nonunits_add fun a b ha hb => by
  simp only [mem_nonunits_iff, aux_iff_lem_1311] at ha hb ⊢
  have ha' : w (a : F) < 1 := lt_of_le_of_ne a.2 ha
  have hb' : w (b : F) < 1 := lt_of_le_of_ne b.2 hb
  have := (w.add_le a b).trans_lt (max_lt ha' hb')
  push_cast
  exact this.ne

theorem aux_le_lem_86 (n : ℕ) : w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (by simp))

end aux_sym_9762

theorem aux_lem_22976 {δ : ℕ} (hδ : 3 ≤ δ) : (δ + 2).factorial ∣ small (aux_sym_2928 δ) := by
  unfold small
  apply Nat.factorial_dvd_factorial
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
  have h1 : k + 1 ≤ aux_sym_2928 (k + 3) := by
    simp only [aux_sym_2928, show k + 3 - 1 = k + 2 by omega, Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith
  calc k + 3 + 2 ≤ 4 * aux_sym_2928 (k + 3) + 2 := by omega
    _ ≤ (4 * aux_sym_2928 (k + 3) + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

theorem of_mvpoly_lem_390 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : mvpolyCoeffSumDef_32 δ Δ) {O : Type}
    [CommRing O] {G : AuxNs781 O} (hG : G.IsHomogeneous δ) (hu : IsUnit (aux_sym_42 Δ G)) : mvpolyDef_82 G := by
  intro L _ ρ y _ h_step_31858
  by_contra hy
  let ρ' : O →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp ρ
  have hz : ∃ z ≠ (0 : Fin 3 → AlgebraicClosure L), aux_sym_5438 (map ρ' G) z = 0 := by
    refine ⟨fun i => algebraMap L (AlgebraicClosure L) (y i), ?_, ?_⟩
    · intro h
      apply hy
      funext i
      have := congrFun h i
      simpa using this
    · funext i
      simp only [aux_sym_5438, pderiv_map, aeval_def, eval₂_map, Pi.zero_apply]
      rw [show (algebraMap (AlgebraicClosure L) (AlgebraicClosure L)).comp ρ' =
        (algebraMap L (AlgebraicClosure L)).comp ρ from rfl]
      have := MvPolynomial.eval₂_comp_left (algebraMap L (AlgebraicClosure L)) ρ y (pderiv i G)
      rw [h_step_31858 i, map_zero] at this
      exact this.symm
  have := (hΔ.2.2 (AlgebraicClosure L) (map ρ' G) (hG.map ρ')).2 hz
  rw [aux_eq_lem_5541] at this
  exact (hu.map ρ').ne_zero this

theorem aux_lem_17322 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : mvpolyCoeffSumDef_32 δ Δ) {R : Type}
    [CommRing R] : aux_sym_42 Δ (0 : AuxNs781 R) = 0 := by
  have h0 : Δ.coeff 0 = 0 := hΔ.1.coeff_eq_zero (by
    have : 0 < (δ - 1) ^ 2 := pow_pos (by omega) 2
    simp [Finsupp.degree]
    omega)
  have hc : (fun m => (0 : AuxNs781 R).coeff m) = (0 : (Fin 3 →₀ ℕ) → R) := by
    funext m
    simp
  rw [aux_sym_42, hc, aeval_zero, constantCoeff_eq, h0,
    map_zero]

theorem of_number_field_place_lem_22 (aux_sym_1831 : AuxNs1996) (position : auxDef_171) (aux_sym_2005 : numberFieldDef_222) {δ : ℕ}
    (aux_sym_5632 : ∀ {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : AuxNs781 O} {X₀ : Fin 3 → O⸨X⸩},
      laurentCoeffFinsuppDef δ G₀ X₀ → ∃ D : AuxStruct209 O (aux_sym_2928 δ), D.AuxNs91 ∧ D.AuxNs1743 (fun _ : Unit => 1) ∧
        ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = aux_decl_46 fun i => (X₀ i).map φ)
    {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : mvpolyCoeffSumDef_32 δ Δ) {F : Type} [Field F]
    [NumberField F] {G : AuxNs781 F} {x : Fin 3 → F} (hG : G.IsHomogeneous δ) (aux_sym_4595 : mvpolyDef_82 G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) {X : Fin 3 → F⸨X⸩} {ρ : F⸨X⸩} (hX : laurentDef_15 G x X ρ) (w : FinitePlace F) (a : F)
    (hw : w (small (aux_sym_2928 δ)) = 1) (ha : ∀ m, w (a * G.coeff m) ≤ 1) (h_step_43520 : w (aux_sym_42 Δ (C a * G)) = 1) :
    AuxNs919 (aux_sym_2928 δ) (aux_decl_46 X) w.1 := by
  classical
  have : IsLocalRing (aux_decl_438 w) := local_ring_lem_15 w
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, aux_lem_17322 hδ hΔ, map_zero] at h_step_43520
    exact zero_ne_one h_step_43520
  obtain ⟨G₁, hG₁⟩ : C a * G ∈ Set.range (MvPolynomial.map (aux_decl_438 w).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hb
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [aux_lem_19938]
    change w ((C a * G).coeff m) ≤ 1
    rw [coeff_C_mul]
    exact ha m
  have h_step_47807 : G₁.IsHomogeneous δ := by
    refine IsHomogeneous.of_map (f := (aux_decl_438 w).subtype) Subtype.val_injective ?_
    rw [show (MvPolynomial.map (aux_decl_438 w).subtype G₁) = C a * G from hG₁]
    simpa using hG.C_mul a
  have hu : IsUnit (aux_sym_42 Δ G₁) := by
    rw [aux_iff_lem_1311]
    have := aux_eq_lem_5541 (aux_decl_438 w).subtype Δ G₁
    rw [hG₁] at this
    rw [show ((aux_sym_42 Δ G₁ : aux_decl_438 w) : F) = (aux_decl_438 w).subtype (aux_sym_42 Δ G₁) from rfl, ← this, h_step_43520]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w (x j)) Finset.univ_nonempty
  have hxi : x i ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    intro h0
    have := hi j (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hj (by simpa using le_antisymm this (apply_nonneg w _))
  have hpos : 0 < w (x i) := FinitePlace.pos_iff.2 hxi
  let x₁ : Fin 3 → aux_decl_438 w := fun j => ⟨(x i)⁻¹ * x j, by
    rw [aux_lem_19938, map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hi j (Finset.mem_univ _)⟩
  have hx₁ : ∀ j, ((x₁ j : aux_decl_438 w) : F) = (x i)⁻¹ * x j := fun j => rfl
  have heval : eval x₁ G₁ = 0 := by
    apply Subtype.val_injective
    change (aux_decl_438 w).subtype (eval x₁ G₁) = 0
    rw [show eval x₁ G₁ = eval₂ (RingHom.id _) x₁ G₁ from rfl, hom_eval₂, RingHom.comp_id, ← eval_map, hG₁,
      eval_mul, eval_C]
    have := aeval_lem_22 hG (x i)⁻¹ x
    have h2 : eval (fun j => (x i)⁻¹ * x j) G = 0 := by
      have h3 : eval x G = aeval x G := rfl
      change aeval (fun j => (x i)⁻¹ * x j) G = 0
      rw [this, ← h3, hx, mul_zero]
    rw [show (fun j => (aux_decl_438 w).subtype (x₁ j)) = fun j => (x i)⁻¹ * x j from rfl, h2, mul_zero]
  have hunit : IsUnit (x₁ i) := by
    rw [aux_iff_lem_1311, hx₁, inv_mul_cancel₀ hxi, map_one]
  have hfac : IsUnit (((δ + 2).factorial : ℕ) : aux_decl_438 w) := by
    rw [aux_iff_lem_1311]
    obtain ⟨k, hk⟩ := aux_lem_22976 hδ
    rw [hk, Nat.cast_mul, map_mul] at hw
    have h1 := aux_le_lem_86 w (δ + 2).factorial
    have h2 := aux_le_lem_86 w k
    push_cast
    nlinarith [apply_nonneg w (((δ + 2).factorial : ℕ) : F), apply_nonneg w (k : F)]
  obtain ⟨M, c, X₁, h_step_388, h_step_22392⟩ := position δ (aux_decl_438 w) G₁ x₁ h_step_47807 (of_mvpoly_lem_390 hΔ h_step_47807 hu)
    heval ⟨i, hunit⟩ hfac
  obtain ⟨D, h_step_38058, h_step_16601, h_step_21353⟩ := aux_sym_5632 h_step_22392
  obtain ⟨ρ₁, hb₁⟩ := h_step_22392.2.2.2.2.2
  have hbF := ((aux_sym_1831 δ (aux_decl_438 w) _ h_step_22392.1).2 _ X₁ ρ₁ hb₁).2.1 F (aux_decl_438 w).subtype
  let M' : GL (Fin 3) F := Matrix.GeneralLinearGroup.map (aux_decl_438 w).subtype M
  have aux_sym_6395 : ((x i) • M'.1).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hxi) (Matrix.GeneralLinearGroup.det_ne_zero M')
  let N : GL (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero ((x i) • M'.1) aux_sym_6395
  have hc₂ : (c : F) * a * ((x i) ^ δ)⁻¹ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ha0) (inv_ne_zero (pow_ne_zero _ hxi))
    intro h0
    exact c.ne_zero (Subtype.val_injective h0)
  have h_step_55675 : (fun k => MvPolynomial.map (aux_decl_438 w).subtype
      (((M : Matrix (Fin 3) (Fin 3) (aux_decl_438 w)).map C *ᵥ MvPolynomial.X) k)) =
      (M'.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) := by
    funext k
    simp [M', mulVec, dotProduct]
  have hNX : (N.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) =
      fun k => C (x i) * (M'.1.map C *ᵥ MvPolynomial.X) k := by
    funext k
    simp [N, Matrix.GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have heq : MvPolynomial.map (aux_decl_438 w).subtype
      (C (c : aux_decl_438 w) * aeval ((M : Matrix (Fin 3) (Fin 3) (aux_decl_438 w)).map C *ᵥ MvPolynomial.X) G₁) =
      C ((Units.mk0 _ hc₂ : Fˣ) : F) * aeval (N.1.map C *ᵥ MvPolynomial.X) G := by
    rw [map_mul, map_C, aux_sym_4266, h_step_55675, hG₁, hNX, aeval_lem_22 hG, map_mul, aeval_C,
      algebraMap_eq, Units.val_mk0]
    simp only [← mul_assoc, ← C_pow, ← C_mul]
    congr 2
    field_simp
    rfl
  obtain ⟨hreg, ρ', hb'⟩ := ((aux_sym_1831 δ F _ (h_step_22392.1.map (aux_decl_438 w).subtype)).2 _ _ _ hbF).2.2.2.1 N
    (Units.mk0 _ hc₂) G heq
  have h_step_21100 : N.1 *ᵥ ((aux_decl_438 w).subtype ∘ ![0, 1, 0]) = x := by
    funext k
    have h1 := RingHom.map_mulVec (aux_decl_438 w).subtype (M : Matrix (Fin 3) (Fin 3) (aux_decl_438 w)) ![0, 1, 0] k
    rw [h_step_388] at h1
    have h2 : N.1 = (x i) • M'.1 := rfl
    rw [h2, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have h3 : M'.1 = (M : Matrix (Fin 3) (Fin 3) (aux_decl_438 w)).map (aux_decl_438 w).subtype := rfl
    rw [h3, ← h1]
    change x i * ((x i)⁻¹ * x k) = x k
    field_simp
  rw [h_step_21100] at hb'
  have h_step_31858 : aux_sym_5438 G x ≠ 0 := by
    intro h
    apply hx0
    refine aux_sym_4595 F (RingHom.id F) x hx fun k => ?_
    exact congrFun h k
  obtain ⟨μ, Φ, hΦ, aux_sym_5060⟩ := ((aux_sym_1831 δ F G hG).2 x X ρ hX).2.2.2.2 (Field.toIsField F) hx0 h_step_31858 _ ρ' hb'
  have hg : 0 < aux_sym_2928 δ := Nat.choose_pos (by omega)
  exact aux_sym_2005 F (aux_sym_2928 δ) (aux_decl_46 X) w (aux_decl_438 w) D μ Φ hg (fun _ => Iff.rfl) hw h_step_38058 h_step_16601 hΦ
    (aux_sym_5060.trans (hreg.trans (h_step_21353 F (aux_decl_438 w).subtype).symm))

end aux_sym_5167.aux_sym_7962.AuxNs1513.NumberFieldPlaceNs30
