module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Proofs.Derivation.DerivationMvpolyIdealMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.AuxNs695
open MvPolynomial

variable {K ι κ μ ν : Type} [Field K] [CharZero K] [Finite ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem of_mvpoly_ideal_lem_6 (w : ι → K) (z : κ → K) (F : μ → MvPolynomial (κ ⊕ ι) ℤ)
    (h : ν → MvPolynomial ι ℤ) (N n₁ N₀ : ℕ) (hN : N ≠ 0) (hn₁ : n₁ ∣ N) (hN₀ : N₀ ∣ N)
    (hF : ∀ j, F j ∈ aux_decl_31 (Sum.elim z w))
    (h_step_42471 : ∀ Q ∈ aux_decl_31 (Sum.elim z w), ∃ a : ℕ, n₁ ^ a • Q ∈ Ideal.span (Set.range F))
    (hh : ∀ i, h i ∈ aux_decl_31 w) (e : κ → μ → MvPolynomial (κ ⊕ ι) ℤ) (c : μ → μ → μ → MvPolynomial (κ ⊕ ι) ℤ)
    (d : μ → ν → MvPolynomial (κ ⊕ ι) ℤ)
    (aux_sym_8526 : ∀ j, N₀ • F j = ∑ t, pderiv (Sum.inl t) (F j) * ∑ k, e t k * F k +
      ∑ l, ∑ k, c j l k * (F l * F k) + ∑ i, d j i * rename Sum.inr (h i)) :
    Algebra.Smooth (subringDef_8 N w) (Algebra.adjoin (subringDef_8 N w) (Set.range z)) := by
  classical
  set A := subringDef_8 N w with h_step_53407
  have aux_sym_1206 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h_step_7920 : (N : K)⁻¹ ∈ A := Subring.subset_closure (Set.mem_insert _ _)
  have hw : ∀ i, w i ∈ A := fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  let h_step_20475 : ι → A := fun i => ⟨w i, hw i⟩
  have h_step_49244 : IsUnit (N : A) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(N : K)⁻¹, h_step_7920⟩, ?_⟩
    ext
    simp [aux_sym_1206]
  have hunit : ∀ m : ℕ, m ∣ N → IsUnit (m : A) := fun m hm =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast hm) h_step_49244
  have h_step_29645 : ∀ m : ℕ, m ∣ N → IsUnit (m : MvPolynomial κ A) := fun m hm => by
    rw [← map_natCast (C : A →+* MvPolynomial κ A)]
    exact (hunit m hm).map _
  set B := Algebra.adjoin A (Set.range z) with h_step_18648
  let aux_sym_3952 : κ → B := fun t => ⟨z t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
  let f : MvPolynomial κ A →ₐ[A] B := aeval aux_sym_3952
  have h_step_5558 : ∀ Q, ((f Q : B) : K) = aeval z Q := fun Q =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (f := aux_sym_3952) B.val) Q
  set I := RingHom.ker f.toRingHom with h_step_23368
  have h_step_39648 : ∀ Q, Q ∈ I ↔ aeval z Q = 0 := by
    intro Q
    rw [RingHom.mem_ker, ← h_step_5558]
    exact ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩
  let aux_sym_6737 : MvPolynomial ι ℤ →+* A := eval₂Hom (Int.castRingHom A) h_step_20475
  have h_step_22370 : ∀ P, (aux_sym_6737 P : K) = aeval w P := by
    intro P
    have : A.subtype.comp aux_sym_6737 = (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [aux_sym_6737]
      · intro i; simp [aux_sym_6737, h_step_20475]
    exact RingHom.congr_fun this P
  let ψ : MvPolynomial (κ ⊕ ι) ℤ →+* MvPolynomial κ A :=
    eval₂Hom (C.comp (Int.castRingHom A)) (Sum.elim X fun i => C (h_step_20475 i))
  have h_step_41002 : ∀ s, ψ (X (Sum.inl s)) = X s := fun s => by simp [ψ]
  have h_step_53318 : ∀ P, ψ (rename Sum.inr P) = C (aux_sym_6737 P) := by
    intro P
    have : ψ.comp (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom = C.comp aux_sym_6737 := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ, aux_sym_6737]
      · intro i; simp [ψ, aux_sym_6737]
    exact RingHom.congr_fun this P
  have h_step_30256 : ∀ Q, aeval z (ψ Q) = aeval (Sum.elim z w) Q := by
    intro Q
    have : (aeval z : MvPolynomial κ A →ₐ[A] K).toRingHom.comp ψ =
        (aeval (Sum.elim z w) : MvPolynomial (κ ⊕ ι) ℤ →ₐ[ℤ] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ]
      · intro i
        cases i with
        | inl s => simp [ψ]
        | inr i =>
          simp [ψ, h_step_20475]
          rfl
    exact RingHom.congr_fun this Q
  have h_step_40011 : ∀ t Q, ψ (pderiv (Sum.inl t) Q) = pderiv t (ψ Q) := fun t Q =>
    aux_sym_5167.AuxStruct51.mvpoly_eval_of_ring_hom_lem_3 (Int.castRingHom A) h_step_20475 t Q
  have h_step_31336 : ∀ i, ψ (rename Sum.inr (h i)) = 0 := by
    intro i
    rw [h_step_53318]
    have : aux_sym_6737 (h i) = 0 := Subtype.ext (by rw [h_step_22370]; exact hh i)
    rw [this, map_zero]
  have hFI : ∀ j, ψ (F j) ∈ I := fun j => (h_step_39648 _).mpr ((h_step_30256 _).trans (hF j))
  have h_step_45022 : ∀ x ∈ subringDef_8 N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * x = aeval w P := by
    intro x hx
    change x ∈ Subring.closure _ at hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact ⟨1, 1, by simp [aux_sym_1206]⟩
      · exact ⟨0, X i, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, (N : MvPolynomial ι ℤ) ^ l * P + (N : MvPolynomial ι ℤ) ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by simp only [map_neg, ← hP]; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      simp only [map_mul, ← hP, ← hQ]
      ring
  have hlift : ∀ Q : MvPolynomial κ A, ∃ (k : ℕ) (Q' : MvPolynomial (κ ⊕ ι) ℤ),
      (N : MvPolynomial κ A) ^ k * Q = ψ Q' := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨k, P, hP⟩ := h_step_45022 a a.2
      refine ⟨k, rename Sum.inr P, ?_⟩
      have ha : (N : A) ^ k * a = aux_sym_6737 P := Subtype.ext (by simp [h_step_22370, ← hP])
      rw [h_step_53318, ← ha, map_mul, map_pow, map_natCast]
    | add p q hp hq =>
      obtain ⟨k, P, hP⟩ := hp
      obtain ⟨l, Q, hQ⟩ := hq
      refine ⟨k + l, (N : MvPolynomial (κ ⊕ ι) ℤ) ^ l * P + (N : MvPolynomial (κ ⊕ ι) ℤ) ^ k * Q, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | mul_X p s hp =>
      obtain ⟨k, P, hP⟩ := hp
      refine ⟨k, P * X (Sum.inl s), ?_⟩
      rw [map_mul, ← hP, h_step_41002, mul_assoc]
  have h_step_29674 : I ≤ Ideal.span (Set.range fun j => ψ (F j)) := by
    intro Q hQ
    obtain ⟨k, Q', hQ'⟩ := hlift Q
    have hrel : Q' ∈ aux_decl_31 (Sum.elim z w) := by
      refine RingHom.mem_ker.mpr ?_
      rw [← h_step_30256, ← hQ', map_mul, (h_step_39648 Q).mp hQ, mul_zero]
    obtain ⟨a, ha⟩ := h_step_42471 Q' hrel
    have h1 : ψ (n₁ ^ a • Q') ∈ Ideal.span (Set.range fun j => ψ (F j)) := by
      have := Ideal.mem_map_of_mem ψ ha
      rwa [Ideal.map_span, ← Set.range_comp] at this
    rw [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, ← hQ', ← mul_assoc] at h1
    have hu : IsUnit ((n₁ : MvPolynomial κ A) ^ a * (N : MvPolynomial κ A) ^ k) :=
      ((h_step_29645 n₁ hn₁).pow a).mul ((h_step_29645 N dvd_rfl).pow k)
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h1
  let u₀ : A := ↑(hunit N₀ hN₀).unit⁻¹
  have h_step_22970 : u₀ * (N₀ : A) = 1 := (hunit N₀ hN₀).val_inv_mul
  let U : κ → MvPolynomial κ A := fun t => C u₀ * ∑ k, ψ (e t k) * ψ (F k)
  have hUI : ∀ t, U t ∈ I := fun t =>
    Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hFI k))
  have hsq : ∀ j, ψ (F j) - ∑ t, pderiv t (ψ (F j)) * U t ∈ I ^ 2 := by
    intro j
    have hj := congrArg ψ (aux_sym_8526 j)
    simp only [nsmul_eq_mul, map_mul, map_natCast, map_add, map_sum, h_step_31336, mul_zero,
      Finset.sum_const_zero, add_zero, h_step_40011] at hj
    have hR : ∑ l, ∑ k, ψ (c j l k) * (ψ (F l) * ψ (F k)) ∈ I ^ 2 :=
      Ideal.sum_mem _ fun l _ => Ideal.sum_mem _ fun k _ =>
        Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul (hFI l) (hFI k))
    have h1 : ∑ t, pderiv t (ψ (F j)) * U t =
        C u₀ * ∑ t, pderiv t (ψ (F j)) * ∑ k, ψ (e t k) * ψ (F k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by simp only [U]; ring
    have h2 : C u₀ * (N₀ : MvPolynomial κ A) = 1 := by
      rw [← map_natCast (C : A →+* MvPolynomial κ A), ← map_mul, h_step_22970, map_one]
    have h3 : ψ (F j) - ∑ t, pderiv t (ψ (F j)) * U t =
        C u₀ * ∑ l, ∑ k, ψ (c j l k) * (ψ (F l) * ψ (F k)) := by
      rw [h1]
      linear_combination (C u₀) * hj - ψ (F j) * h2
    rw [h3]
    exact Ideal.mul_mem_left _ _ hR
  have hUle : Ideal.span (Set.range U) ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hUI)
  have h_step_13214 : Ideal.span (Set.range U) ^ 2 ≤ I ^ 2 := by
    rw [pow_two, pow_two]; exact Ideal.mul_mono hUle hUle
  have h_step_19844 : ∀ j, aeval (fun t => X t - U t) (ψ (F j)) ∈ I ^ 2 := by
    intro j
    have := add_mem (h_step_13214 (aux_sym_5167.AuxStruct51.mvpoly_ideal_mem_lem_6 U (ψ (F j)))) (hsq j)
    rwa [sub_add_cancel] at this
  let s₀ : MvPolynomial κ A →ₐ[A] MvPolynomial κ A ⧸ I ^ 2 :=
    (Ideal.Quotient.mkₐ A (I ^ 2)).comp (aeval fun t => X t - U t)
  have aux_sym_5181 : I ≤ RingHom.ker s₀ := by
    refine le_trans h_step_29674 (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [s₀, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact h_step_19844 j
  have aux_sym_6822 : Function.Surjective f := by
    rintro ⟨b, hb⟩
    have hb' : b ∈ (aeval z : MvPolynomial κ A →ₐ[A] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact hb
    obtain ⟨Q, hQ⟩ := hb'
    exact ⟨Q, Subtype.ext ((h_step_5558 Q).trans hQ)⟩
  let eB : (MvPolynomial κ A ⧸ I) ≃ₐ[A] B :=
    (Ideal.quotientEquivAlgOfEq A (rfl : I = RingHom.ker f)).trans (Ideal.quotientKerAlgEquivOfSurjective aux_sym_6822)
  let g : B →ₐ[A] MvPolynomial κ A ⧸ I ^ 2 :=
    (Ideal.Quotient.liftₐ I s₀ fun Q hQ => RingHom.mem_ker.mp (aux_sym_5181 hQ)).comp (eB.symm : B →ₐ[A] MvPolynomial κ A ⧸ I)
  have hfU : ∀ t, f (X t - U t) = aux_sym_3952 t := by
    intro t
    have : f (U t) = 0 := RingHom.mem_ker.mp (hUI t)
    rw [map_sub, this, sub_zero]
    simp [f]
  have hg : f.kerSquareLift.comp g = AlgHom.id A B := by
    apply AlgHom.ext
    intro b
    obtain ⟨Q, rfl⟩ := aux_sym_6822 b
    have he : eB.symm (f Q) = Ideal.Quotient.mk _ Q := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    have h_step_16691 : g (f Q) = Ideal.Quotient.mk (I ^ 2) (aeval (fun t => X t - U t) Q) := by
      change Ideal.Quotient.liftₐ I s₀ (fun Q hQ => RingHom.mem_ker.mp (aux_sym_5181 hQ)) (eB.symm (f Q)) = _
      rw [he]
      rfl
    rw [AlgHom.comp_apply, h_step_16691, AlgHom.kerSquareLift_mk, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [hfU, AlgHom.id_apply]
    rfl
  have : IsNoetherianRing A := by
    let φ : MvPolynomial (Option ι) ℤ →+* A :=
      eval₂Hom (Int.castRingHom A) fun o => o.elim ⟨(N : K)⁻¹, h_step_7920⟩ h_step_20475
    refine isNoetherianRing_of_surjective _ _ φ ?_
    rintro ⟨y, hy⟩
    have hle : subringDef_8 N w ≤ (φ.range).map A.subtype := by
      refine (Subring.closure_le (t := (φ.range).map A.subtype)).mpr ?_
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨(N : K)⁻¹, h_step_7920⟩, ⟨X none, by simp [φ]⟩, rfl⟩
      · exact ⟨h_step_20475 i, ⟨X (some i), by simp [φ]⟩, rfl⟩
    obtain ⟨x, ⟨P, rfl⟩, hx⟩ := hle hy
    exact ⟨P, Subtype.ext hx⟩
  have aux_sym_4595 : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_split f g hg
  have hft : Algebra.FiniteType A B := Algebra.FiniteType.of_surjective f aux_sym_6822
  exact ⟨aux_sym_4595, Algebra.FinitePresentation.of_finiteType.mp hft⟩

end aux_sym_5167.AuxNs2876.AuxNs695
