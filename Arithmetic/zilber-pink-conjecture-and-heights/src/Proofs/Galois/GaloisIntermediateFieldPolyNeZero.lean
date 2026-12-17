import Proofs.Galois.GaloisPolyMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.AuxNs4111
open Matrix Complex Polynomial aux_sym_6671.L aux_sym_6671.H aux_sym_6671.H.AuxNs3977
open aux_sym_6671.N.AuxNs2693 (aux_sym_2788 complex_lem_267)
open aux_sym_4729 (A aux_sym_6058)
open aux_sym_4729.AuxNs4961 (up aux_sym_7269 aux_sym_2745 aux_le_lem_8047)
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}

set_option maxHeartbeats 800000 in
theorem ring_hom_prime_ne_zero_of_galois_lem (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (kf : aux_sym_4729.aux_sym_7103.aux_sym_2803) (aux_sym_9431 : aux_sym_4729.aux_sym_7103.auxDef_9964) {R N₀ : ℕ} (sd : aux_sym_4729.aux_sym_2788 D R) (aux_sym_1371 : aux_sym_4729.aux_sym_6445.aux_sym_1951 D R y) (aux_sym_3759 : 0 < N₀)
    (h_step_1023 : N₀ ≤ R) {K : AuxStruct297} [FiniteDimensional ℚ K] [IsGalois ℚ K] (rk : Module.finrank ℚ K ≤ A 9 R) (aux_sym_2360 : I ∈ K)
    (aux_sym_5653 : ∀ i, aux_sym_135 y i ∈ K) (θ : K) (t0 : aux_sym_4729.aux_sym_1701 (A 1 R) θ) (t1 : IsIntegral ℤ θ)
    (t2 : Function.Injective fun τ : K ≃ₐ[ℚ] K => (τ θ : ℂ)) : ∃ c ≤ A 60 R, ∀ Z N : ℕ, 2 ≤ Z →
    0 < N → N ≤ 2 ^ Z → ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧
      O.valuation (l : ℂ) < 1 ∧ O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, aux_sym_4596 D q g ∧ aux_sym_192 D g y = y ∧
        (∀ i j, aux_sym_2788 K q (aux_decl_38 g i j)) ∧ (∀ v, (∀ σ : ℂ ≃+* ℂ, aux_sym_2591 D y (σ ∘ v)) → ∃ l, aux_sym_2788 K q l ∧ aux_decl_38 g *ᵥ v = l • v) ∧
        Commute (aux_decl_38 g) (D.aux_sym_905 y) ∧
        Module.End.IsSemisimple (toLinAlgEquiv' (aux_decl_38 g)) ∧ ∃ π, ∃ H ∈ aux_decl_68 _ O.toSubring, ∃ H' ∈ aux_decl_68 _ O.toSubring, π ≠ 0 ∧
          O.valuation (σ π) < 1 ∧ H * H' = 1 ∧ aux_decl_38 g = H * (aux_sym_255 D y π).map σ ∧ aux_decl_38 g⁻¹ = (aux_sym_255 D y π⁻¹).map σ * H' ∧
          (D.aux_sym_68 y).map σ ∈ aux_decl_68 _ O.toSubring ∧ (D.pm y).map σ ∈ aux_decl_68 _ O.toSubring := by
  have c := aux_sym_1371.1
  have aux_sym_8675 := sd.1
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨s, sl, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_lem_17342 aux_sym_1524 c K aux_sym_2360 aux_sym_5653
  replace sl := sl.trans rk
  have aux_sym_4713 := alg_hom_eq_of_galois_ring_hom_lem_2 K
  have aux_sym_3042 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t1
  have aux_sym_6612 : ∀ τ : K ≃ₐ[ℚ] K, IsIntegral ℤ (τ θ : ℂ) ∧ aeval (τ θ : ℂ) (minpoly ℤ θ) = 0 := fun τ =>
    ⟨t1.map ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ), (aeval_algHom_apply
      ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ) θ _).trans (by rw [minpoly.aeval, map_zero])⟩
  have r1 : ∀ (O : ValuationSubring ℂ) (a : ℤ), O.valuation ((minpoly ℤ θ).eval a : ℤ) < 1 →
      ∃ τ : K ≃ₐ[ℚ] K, O.valuation (a - τ θ) < 1 := fun O a h => by
    by_contra! k
    have e := congrArg (fun z : K => O.valuation z) ((Normal.splits inferInstance θ).eval_eq_prod_roots_of_monic
      ((minpoly.monic (t1.tower_top (A := ℚ))).map (algebraMap ℚ K)) a)
    refine h.not_ge (le_of_le_of_eq ?_ (e.symm.trans (congrArg O.valuation ?_)))
    · refine Multiset.prod_induction (fun z : K => 1 ≤ O.valuation z) _ (fun a b p q => (one_le_mul p q).trans_eq
        (map_mul _ _ _).symm) (map_one _).ge (Multiset.forall_mem_map_iff.2 fun r m => ?_)
      obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
        ((eval_map_algebraMap _ r).symm.trans (isRoot_of_mem_roots m))
      exact k τ
    · rw [aux_sym_3042, Polynomial.map_map, eval_intCast_map, eq_intCast]
      rfl
  obtain ⟨fd, aux_sym_5026⟩ : (minpoly ℤ θ).natDegree ≤ A 1 R ∧ ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → aux_sym_4729.aux_sym_1701 (A 1 R) z := by
    obtain ⟨P, P0, aux_sym_918, aux_sym_3199, aux_sym_7320⟩ := t0
    have aux_sym_3308 := minpoly.isIntegrallyClosed_dvd t1 aux_sym_7320
    exact ⟨(natDegree_le_of_dvd aux_sym_3308 P0).trans aux_sym_918, fun z e => ⟨P, P0, aux_sym_918, aux_sym_3199, aeval_eq_zero_of_dvd_aeval_eq_zero aux_sym_3308 e⟩⟩
  have aux_sym_1403 := minpoly.monic t1
  have aux_sym_6979 := minpoly.natDegree_pos t1
  clear aux_sym_3042
  generalize minpoly ℤ θ = f at aux_sym_6612 r1 fd aux_sym_5026 aux_sym_1403 aux_sym_6979
  obtain ⟨c₁, c1, h1⟩ := aux_sym_9431 (A 4 R) f (aux_sym_7269 aux_sym_8675) (up fd) (aux_decl_78 aux_sym_8675 aux_sym_1403 fd aux_sym_5026) aux_sym_1403 aux_sym_6979
  replace c1 : c₁ ≤ A 34 R := c1.trans_eq aux_sym_4729.AuxNs4961.aux_eq_lem_6854
  obtain ⟨T, aux_sym_3388, aux_sym_3610, aux_sym_3081, aux_sym_8370⟩ : ∃ T ≤ A 4 R, f.natDegree ≤ T ∧ (∀ i, |f.coeff i| ≤ T) ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ + 1 ≤ T :=
    ⟨_, le_rfl, up fd, aux_decl_78 aux_sym_8675 aux_sym_1403 fd aux_sym_5026, fun z e => by
      have u := (aux_sym_4729.K.AuxNs366.aux_sym_1298 _ z (aux_sym_5026 z e)).1
      have v : ((A 1 R + 2 : ℕ) : ℝ) ≤ A 4 R := Nat.cast_le.2 (up (aux_sym_4729.AuxNs4961.ad aux_sym_8675 le_rfl (aux_sym_2745 aux_sym_8675 (by decide))))
      push_cast at v
      linarith⟩
  obtain ⟨N₁, N2, aux_sym_10678, sk⟩ : ∃ N₁ ≤ A 4 R, 0 < N₁ ∧ ∀ z ∈ K, aux_sym_4729.aux_sym_1701 (A 2 R) z → aux_sym_2788 K N₁ z :=
    ⟨_, aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 (aux_sym_4729.AuxNs4961.ad aux_sym_8675 le_rfl (aux_sym_2745 aux_sym_8675 (by decide))), Nat.factorial_pos (A 2 R + 1),
      fun z m h => ⟨m, ((kf _ (aux_sym_7269 aux_sym_8675)).2.2.1 z h).2⟩⟩
  have h2 := fun i j => And.intro (sk _ (aux_sym_5336 i j).1 (aux_sym_4729.aux_sym_7103.aux_sym_2017 sd aux_sym_1371.2 i j).1) (sk _ (aux_sym_5336 i j).2 (aux_sym_4729.aux_sym_7103.aux_sym_2017 sd aux_sym_1371.2 i j).2)
  have h3 := fun τ τ' : K ≃ₐ[ℚ] K => (sk _ (inv_mem (sub_mem (τ θ).2 (τ' θ).2))
    (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_4729.aux_sym_7103.aux_sym_859 aux_sym_8675 (aux_sym_5026 _ (aux_sym_6612 τ).2) (aux_sym_5026 _ (aux_sym_6612 τ').2)))).2.1
  obtain ⟨e₀, aux_sym_5432, he₀⟩ : ∃ e ≤ A 35 R, (1 + N₀ * N₁ + 1) * c₁ = e := ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, rfl⟩
  obtain ⟨e₂, E2, he₂⟩ : ∃ e ≤ A 40 R, e₀ + ((T + 1) * T + e₀ * T + (T + e₀ + 1)) + 1 = e := ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, rfl⟩
  refine ⟨((T + 1) * T + e₂ * T + (2 + e₂) + 2 + N₁ + 2 + 2 + (D.n + 1)) * s.length, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun Z N z n0 n1 => ?_⟩
  have aux_sym_8407 : N₀ * N₁ < 2 ^ (N₀ * N₁) := Nat.lt_two_pow_self
  obtain ⟨l, a₀, l1, aux_sym_1247, aux_sym_2187, a1, a2, a3⟩ := h1 (Z + N₀ * N₁) (N * (N₀ * N₁) : ℕ) (by omega) (by positivity) (by
    rw [Nat.abs_cast, pow_add]; exact_mod_cast Nat.mul_le_mul n1 aux_sym_8407.le)
  rw [Int.natCast_dvd_natCast] at aux_sym_2187
  obtain ⟨a, aux_sym_6784, aux_sym_6438, aux_sym_6135⟩ := aux_decl_967 aux_sym_3610 aux_sym_3081 z (e := e₀) (x := a₀) (by
    rw [← Int.natCast_natAbs] at a1
    rw [← he₀, pow_mul]
    exact le_trans (by exact_mod_cast a1) (Nat.pow_le_pow_left (aux_decl_77 z (pow_one Z).ge (aux_sym_8905 z (N₀ * N₁))) c₁)) a2
  rw [he₂] at aux_sym_6438
  replace a3 := a3.trans aux_sym_6135
  have hs : ∀ w : ℂ, aeval w f = 0 → 1 ≤ ‖a - w‖ ∧ ‖a - w‖ ≤ (2 * a.natAbs : ℕ) := fun w e => by
    have u := aux_sym_8370 w e
    have v : (T : ℝ) ≤ a.natAbs := Nat.cast_le.2 aux_sym_6784
    have x : ‖(a : ℂ)‖ = a.natAbs := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith [norm_sub_norm_le (a : ℂ) w], by linarith [norm_sub_le (a : ℂ) w]⟩
  replace a2 : f.eval a ≠ 0 := fun e => by
    have := (hs a ((aeval_algebraMap_apply_eq_algebraMap_eval a f).trans (by rw [e, map_zero]))).1
    rw [sub_self, norm_zero] at this
    exact this.not_gt one_pos
  clear a1 aux_sym_6135
  obtain ⟨m₀, hm⟩ : ∃ m₀, (f.eval a).natAbs * (2 * a.natAbs) = m₀ := ⟨_, rfl⟩
  have m0 : 0 < m₀ := hm ▸ mul_pos (Int.natAbs_pos.2 a2) (by omega)
  obtain ⟨O, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := aux_sym_734 l1
  have v1 := aux_sym_6212 N₁ fun d => aux_sym_2187 ((d.mul_left _).mul_left _)
  have io : ∀ (σ : ℂ ≃+* ℂ) (x : ℂ), IsIntegral ℤ (N₁ * x) → σ x ∈ O := fun σ x h => (O.valuation_le_one_iff _).1 (by
    simpa [v1] using (O.valuation_le_one_iff _).2 (aux_sym_2337 _ (h.map σ.toRingHom.toIntAlgHom)))
  have aux_sym_6886 : ∀ σ : ℂ ≃+* ℂ, D.aux_sym_68 y ∈ aux_decl_68 _ (O.toSubring.comap σ.toRingHom) ∧ D.pm y ∈ aux_decl_68 _ (O.toSubring.comap σ.toRingHom) :=
    fun σ => ⟨iff_of_subring_complex_lem_2.2 fun i j => io σ _ (h2 i j).1.2.1, iff_of_subring_complex_lem_2.2 fun i j => io σ _ (h2 i j).2.2.1⟩
  obtain ⟨τ₀, h0⟩ := r1 O a (by
    obtain ⟨b, e⟩ := a3
    rw [e, Int.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (intCast_mem _ b))).trans_lt aux_sym_9003)
  have q0 : 0 < m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := by positivity
  have aux_sym_3558 : m₀ ∣ m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := ⟨2 * N₁ * 2 * 2 * (D.n + 1), by ring⟩
  refine ⟨l, (m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length, O, l1, by have := mul_pos aux_sym_3759 aux_sym_10678; omega, fun d => aux_sym_2187 (d.mul_right _),
    dvd_pow ((hm ▸ (Int.natCast_dvd.1 a3).mul_right _ : l ∣ m₀).trans aux_sym_3558) (aux_sym_5555 1).exists.choose.pos.ne', pow_pos q0 _,
    (Nat.pow_le_pow_left (aux_decl_220 (aux_decl_220 (aux_decl_220 (aux_decl_220 (aux_decl_220 (hm.ge.trans (aux_decl_220 (aux_lem_24334 aux_sym_3610 aux_sym_3081 z aux_sym_6438) (aux_decl_220 (aux_sym_8905 z 2) aux_sym_6438))) (aux_sym_8905 z 2)) (aux_sym_8905 z _)) (aux_sym_8905 z 2))
      (aux_sym_8905 z 2)) (aux_sym_8905 z _)) _).trans_eq (pow_mul ..).symm, aux_sym_9003,
    aux_sym_6212 _ fun d => aux_sym_2187 ((d.mul_right _).mul_left _), fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := aux_sym_4713 σ
  obtain ⟨i₀, aux_sym_7635, aux_sym_4725⟩ := aux_sym_5555 τ
  obtain ⟨π, hπ⟩ : ∃ π : ℂ, π = a - (τ⁻¹ * τ₀) θ := ⟨_, rfl⟩
  have p1 : π ∈ K := hπ ▸ sub_mem (intCast_mem _ a) (SetLike.coe_mem _)
  have p2 : IsIntegral ℤ π := hπ ▸ (isIntegral_intCast a).sub (aux_sym_6612 _).1
  obtain ⟨ρ, aux_sym_838, aux_sym_2364⟩ : ∃ ρ : ℂ, IsIntegral ℤ ρ ∧ ((f.eval a).natAbs : ℂ) = π * ρ := by
    obtain ⟨ρ, e⟩ := sub_dvd_eval_sub (a : integralClosure ℤ ℂ) ⟨_, (aux_sym_6612 (τ⁻¹ * τ₀)).1⟩ (f.map (Int.castRingHom _))
    obtain ⟨u, hu⟩ := Int.dvd_natAbs.2 (dvd_refl (f.eval a))
    have z : eval (⟨_, (aux_sym_6612 (τ⁻¹ * τ₀)).1⟩ : integralClosure ℤ ℂ) (f.map (Int.castRingHom _)) = 0 :=
      (eval_map_algebraMap f _).trans (Subtype.ext ((aeval_algHom_apply (integralClosure ℤ ℂ).val _ f).symm.trans (aux_sym_6612 _).2))
    rw [eval_intCast_map, z, sub_zero] at e
    exact ⟨ρ * u, ρ.2.mul (isIntegral_intCast u), by
      rw [← Int.cast_natCast, hu, Int.cast_mul, ← mul_assoc, hπ]; exact congrArg (· * _) (congrArg Subtype.val e)⟩
  have h_step_47251 : π ≠ 0 := left_ne_zero_of_mul (aux_sym_2364 ▸ Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 a2))
  have aux_sym_4629 : ∀ (σ' : ℂ ≃+* ℂ) (τ' : K ≃ₐ[ℚ] K), (∀ a : K, σ' a = τ' a) → σ' π = a - (τ' * (τ⁻¹ * τ₀)) θ := fun σ' τ' h => by
    rw [hπ, map_sub, map_intCast, h]; rfl
  have h_step_33640 : aux_sym_2788 K m₀ π ∧ aux_sym_2788 K m₀ π⁻¹ := by
    have hh : ∀ σ' : ℂ ≃+* ℂ, 1 ≤ ‖σ' π‖ ∧ ‖σ' π‖ ≤ (2 * a.natAbs : ℕ) := fun σ' => (aux_sym_4713 σ').elim fun τ' h => by
      rw [aux_sym_4629 σ' τ' h]
      exact hs _ (aux_sym_6612 _).2
    refine ⟨aux_sym_2788.up ⟨p1, (complex_lem_267 _).mul p2, fun σ' => (hh σ').2⟩ (hm ▸ dvd_mul_left _ _) m0,
      aux_sym_2788.up (D := (f.eval a).natAbs) ⟨inv_mem p1, by rwa [aux_sym_2364, mul_right_comm, mul_inv_cancel₀ h_step_47251, one_mul], fun σ' => ?_⟩
        (hm ▸ dvd_mul_right _ _) m0⟩
    rw [map_inv₀, norm_inv]
    exact (inv_le_one_of_one_le₀ (hh σ').1).trans (Nat.one_le_cast.2 (Int.natAbs_pos.2 a2))
  have cc' : ∀ a b (σ σ' : ℂ ≃+* ℂ), Commute ((aux_sym_255 D y a).map σ) ((aux_sym_255 D y b).map σ') := fun a b σ σ' =>
    (congrArg (Commute · _) (Matrix.ext fun i j => σ'.apply_symm_apply _)).mp
      ((of_complex_lem_771 b (aux_lem_13713 c (σ.trans σ'.symm) a)).map σ'.mapMatrix)
  have aux_sym_1850 := aux_sym_6499 (cc' π π⁻¹) fun σ => (map_mul σ.mapMatrix _ _).symm.trans (by rw [(aux_lem_7313 c.1 h_step_47251).2, map_one])
  have aux_sym_10871 : ∀ b, b = π ∨ b = π⁻¹ → ∃ g, (aux_sym_8996 D ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) g ∧
      ∀ i j, aux_sym_2788 K ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) (aux_decl_38 g i j)) ∧ aux_sym_192 D g y = y ∧
      aux_decl_38 g = (s.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y b).map σ).prod ∧ ∀ H, H = ((s.eraseIdx i₀).map fun σ : ℂ ≃+* ℂ =>
        (aux_sym_255 D y b).map σ).prod → H ∈ aux_decl_68 _ O.toSubring ∧ aux_decl_38 g = (aux_sym_255 D y b).map σ * H := fun b hb => by
    have aux_sym_4960 : ∀ P : ℂ → Prop, P π → P π⁻¹ → P b ∧ P b⁻¹ := fun P p q => by
      obtain rfl | rfl := hb
      exacts [⟨p, q⟩, ⟨q, (inv_inv π).symm ▸ p⟩]
    have aux_sym_9925 := aux_sym_4960 (· ∈ K) p1 (inv_mem p1)
    obtain ⟨g, g1, g2, aux_sym_8244⟩ := aux_sym_3657 b aux_sym_9925.1 (aux_sym_4960 (· ≠ 0) h_step_47251 (inv_ne_zero h_step_47251)).1
    have aux_sym_9270 := aux_sym_4960 (aux_sym_2788 K m₀) h_step_33640.1 h_step_33640.2
    have m1 := prod_of_complex_list_lem (s.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y b).map σ)
      (List.forall_mem_map.2 fun σ' _ i j => of_galois_ring_hom_lem σ' (aux_lem_7059 aux_sym_9270.1 aux_sym_9270.2 h2 m0 aux_sym_10678 i j))
    rw [List.length_map, ← aux_sym_8244] at m1
    refine ⟨g, ⟨⟨g1, fun i j => (aux_le_lem_557 (pow_pos q0 _) (m1 i j)).1⟩, m1⟩, g2, aux_sym_8244,
      fun H e => ⟨e ▸ list_prod_mem (List.forall_mem_map.2 fun σ' m => ?_), ?_⟩⟩
    · obtain ⟨i, p, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      obtain ⟨τ', h'⟩ := aux_sym_4713 s[i]
      have d : (τ₀ θ : ℂ) - (τ' * (τ⁻¹ * τ₀)) θ ≠ 0 := fun e => ne (congrArg Fin.val (aux_sym_4725 ⟨i, p⟩ (by
        rwa [show τ = τ' from mul_right_cancel ((mul_inv_cancel_left τ τ₀).trans (t2 (sub_eq_zero.1 e)))])))
      have u : O.valuation (s[i] π) = 1 := by
        have u1 := (O.valuation_le_one_iff _).2 (io (.refl ℂ) _ (h3 τ₀ (τ' * (τ⁻¹ * τ₀))))
        have aux_sym_8753 := ((O.valuation_le_one_iff _).2 (aux_sym_2337 _ ((aux_sym_6612 τ₀).1.sub (aux_sym_6612 (τ' * (τ⁻¹ * τ₀))).1))).antisymm
          ((inv_le_one₀ (O.valuation.pos_iff.2 d)).1 ((map_inv₀ _ _).symm.trans_le u1))
        rw [aux_sym_4629 _ _ h', ← sub_add_sub_cancel _ (τ₀ θ : ℂ), O.valuation.map_add_eq_of_lt_right (h0.trans_eq aux_sym_8753.symm), aux_sym_8753]
      have w := aux_sym_4960 (· ∈ O.toSubring.comap s[i].toRingHom) ((O.valuation_le_one_iff _).1 u.le)
        ((O.valuation_le_one_iff _).1 ((congrArg _ (map_inv₀ s[i] π)).trans_le (by rw [map_inv₀, u, inv_one])))
      exact iff_of_subring_complex_lem_2.2 fun i j => (iff_of_subring_complex_lem_2.1 (mem_of_subring_complex_lem_5 w.1 w.2 (aux_sym_6886 _).1 (aux_sym_6886 _).2) i j :)
    · rw [aux_decl_38, aux_sym_8244, e, ← (((List.getElem_cons_eraseIdx_perm i₀.2).map _).prod_eq' (List.pairwise_map.2
        (List.pairwise_of_forall (cc' b b)))), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Matrix.ext fun i j => (aux_sym_7635 ⟨_, iff_of_subring_complex_lem_2.1 (mem_of_subring_complex_lem_5 (S := K.toSubring) aux_sym_9925.1 aux_sym_9925.2
        (iff_of_subring_complex_lem_2.2 fun i j => (aux_sym_5336 i j).1) (iff_of_subring_complex_lem_2.2 fun i j => (aux_sym_5336 i j).2)) i j⟩).trans (hτ _).symm)
  obtain ⟨g, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_sym_10871 π (.inl rfl)
  obtain ⟨g', f1, -, aux_sym_2616, aux_sym_9157⟩ := aux_sym_10871 π⁻¹ (.inr rfl)
  obtain rfl : g⁻¹ = g' := inv_eq_right_inv (map_injective (Rat.cast_injective (α := ℂ)) (((map_mul
    (Rat.castHom ℂ).mapMatrix g g').trans ((congrArg₂ _ aux_sym_8244 aux_sym_2616).trans (aux_sym_1850 s))).trans (map_one (Rat.castHom ℂ).mapMatrix).symm))
  refine ⟨g, ⟨g1.1, f1.1, fun t h => funext fun i => Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_mulVec g t i).trans
    (congrFun (?_ : aux_decl_38 g *ᵥ _ = Rat.castHom ℂ ∘ t) i))⟩, g2, g1.2, fun v u => aux_sym_8244 ▸ ring_hom_complex_eq_of_galois_lem q0 (h_step_33640.1.up aux_sym_3558 q0) (h_step_33640.2.up aux_sym_3558 q0) u s,
      aux_sym_8244 ▸ Commute.list_prod_left _ _ (List.forall_mem_map.2 fun σ' _ => aux_lem_13713 c σ' π), ?_, π, _, (aux_sym_10718 _ rfl).1, _, (aux_sym_9157 _ rfl).1, h_step_47251, by
      rwa [aux_sym_4629 σ τ hτ, mul_inv_cancel_left], aux_sym_1850 _, (aux_sym_10718 _ rfl).2.trans (Commute.list_prod_right _ _
        (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).eq, (aux_sym_9157 _ rfl).2, iff_of_subring_complex_lem_2.2 fun i j => (iff_of_subring_complex_lem_2.1 (aux_sym_6886 σ).1 i j :),
          iff_of_subring_complex_lem_2.2 fun i j => (iff_of_subring_complex_lem_2.1 (aux_sym_6886 σ).2 i j :)⟩
  · have z : aux_sym_255 D y π *ᵥ (Rat.castHom ℂ ∘ t) = Rat.castHom ℂ ∘ t := by
      rw [eq_of_complex_lem_237 π (s := 0) (by
        rw [aux_decl_427, smul_mulVec, show Rat.castHom ℂ ∘ t = aux_sym_135 (aux_sym_8218 t) from funext fun i => (ofReal_ratCast _).symm, complex_eq_lem_106,
          ← eq_of_matrix_lem_759, h y c.1, zero_smul]
        exact funext fun _ => mul_zero _)]
      simp [aux_sym_78]
    rw [aux_sym_8244]
    refine List.prod_induction (fun M => M *ᵥ _ = Rat.castHom ℂ ∘ t) (fun M M' p q => by rw [← mulVec_mulVec, q, p])
      (one_mulVec _) (List.forall_mem_map.2 fun σ _ => funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (aux_sym_255 D y π) (Rat.castHom ℂ ∘ t) i
    rw [z, show σ.toRingHom ∘ Rat.castHom ℂ ∘ t = Rat.castHom ℂ ∘ t from funext fun j => map_ratCast σ _] at this
    exact this.symm.trans (map_ratCast σ _)
  · rw [aux_sym_8244]
    generalize s = s'
    induction s' with
    | nil => exact (congrArg _ (map_one _)).mpr Module.End.isSemisimple_id
    | cons σ s' ih =>
      rw [List.map_cons, List.prod_cons, map_mul]
      exact .mul_of_commute ((Commute.list_prod_right _ _ (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).map _)
        (of_ring_hom_complex_lem_52 c.1 π σ) ih

theorem aux_lem_28085 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (kf : aux_sym_4729.aux_sym_7103.aux_sym_2803) (aux_sym_9431 : aux_sym_4729.aux_sym_7103.auxDef_9964) : aux_sym_4729.aux_sym_7103.auxDef_768 := fun D R y N₀ sd aux_sym_1371 aux_sym_3759 h_step_1023 => by
  have aux_sym_8675 := sd.1
  have c := aux_sym_1371.1
  obtain ⟨⟨_, rk, -⟩, _, -, θ, t0, t1, t2⟩ := kf R aux_sym_8675
  have aux_sym_10772 : θ ∈ aux_sym_4729.aux_sym_7103.aux_sym_9700 R := t2 ▸ IntermediateField.mem_adjoin_simple_self ℚ θ
  obtain ⟨c₀, c0, h⟩ := ring_hom_prime_ne_zero_of_galois_lem aux_sym_1524 kf aux_sym_9431 sd aux_sym_1371 aux_sym_3759 h_step_1023 rk (IntermediateField.subset_adjoin _ _ (aux_lem_19261 aux_sym_8675))
    (fun i => IntermediateField.subset_adjoin _ _ (aux_sym_4729.K.P.aux_sym_2284 ofRealHom (aux_sym_1371.2 (i, ())))) ⟨θ, aux_sym_10772⟩
    (aux_sym_4729.K.P.aux_sym_7484 (algebraMap _ ℂ) t0) ((isIntegral_algebraMap_iff (B := ℂ)).1 t1) fun τ τ' e => AlgEquiv.coe_algHom_injective
      (IntermediateField.algHom_ext_of_eq_adjoin ℚ t2.symm fun x m => by obtain rfl := m; exact Subtype.ext e)
  obtain ⟨-, q, O, -, -, -, -, q0, aux_sym_1323, -, -, h'⟩ := h 2 1 le_rfl one_pos (by norm_num)
  obtain ⟨α, g1, g2, aux_sym_8244, -, aux_sym_1654, s, π, H, h1, H', h2, h_step_47251, p1 : O.valuation π < 1, i, e : _ = H * aux_sym_255 D y π, -⟩ := h' (.refl ℂ)
  have aux_sym_1492 : q ≤ A 61 R := aux_sym_1323.trans (aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 (aux_sym_2745 aux_sym_8675 (by decide)) c0)
  have dg : ∀ v (μ : ℂ), aux_decl_38 α *ᵥ v = μ • v → ∀ σ : ℂ ≃+* ℂ, aux_sym_2591 D y (σ ∘ v) := fun v μ b σ =>
    aux_lem_276 c.1 h1 h2 i e aux_sym_1654 h_step_47251 p1 (μ := σ μ) (funext fun j => by
      have := σ.toRingHom.map_mulVec (aux_decl_38 α) v j
      rw [b, show (aux_decl_38 α).map σ.toRingHom = aux_decl_38 α from Matrix.ext fun i j => map_ratCast σ _] at this
      exact this.symm.trans (map_mul σ _ _))
  refine ⟨α, ⟨q, up aux_sym_1492, q0, g1⟩, fun i j => aux_sym_4729.AuxNs924.aux_sym_8505 ((aux_le_lem_557 q0 (aux_sym_8244 i j)).2 aux_sym_8675 aux_sym_1492) (aux_le_lem_8047 (by decide)),
    ⟨g1.1.1, g2, s.iSup_eigenspace_eq_top, O, _, (one_lt_inv₀ (O.valuation.pos_iff.2 h_step_47251)).2 p1, fun v μ v0 a b =>
      (aux_sym_2124 h1 h2 i v0 (inv_ne_zero h_step_47251) (by rw [← congrArg (aux_sym_255 D y π *ᵥ ·) a, mulVec_mulVec, (eq_of_complex_lem_446 c.1 π).2.1, smul_mulVec, a])
        (e ▸ b)).trans (map_inv₀ _ _)⟩, c₀, up c0, fun Z N z n0 n1 => ?_⟩
  obtain ⟨l, q, O, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, h⟩ := h Z N z n0 n1
  refine ⟨l, q, O, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, fun σ => ?_⟩
  obtain ⟨g, g1, g2, -, aux_sym_10718, -, -, π, H, h1, H', h2, -, p1, -, e1, e2, p, q⟩ := h σ
  have aux_sym_10448 : ∀ (b : ℂ) (M : aux_sym_5046 D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
    Matrix.ext fun i j => map_mul σ _ _
  have aux_sym_5336 := congrArg σ.mapMatrix (eq_of_complex_lem_446 c.1 π).1
  have aux_sym_5555 := congrArg σ.mapMatrix (eq_of_complex_lem_446 c.1 π⁻¹).2.2
  simp only [map_mul, map_add, map_sub, map_one, aux_sym_10448, inv_inv] at aux_sym_5336 aux_sym_5555
  simp only [RingEquiv.mapMatrix_apply] at aux_sym_5336 aux_sym_5555
  refine ⟨g, g1, ⟨g2, fun v μ b => aux_sym_10718 v (dg v μ b)⟩, fun i j => ⟨?_, ?_⟩⟩
  · rw [e1, mul_assoc, aux_sym_5336, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (iff_of_subring_complex_lem_2.1 (mul_mem h1 p) i j))).trans_lt p1
  · rw [e2, ← mul_assoc, aux_sym_5555]
    exact iff_of_subring_complex_lem_2.1 (mul_mem (add_mem (mem_of_subring_complex_lem_3 ((O.valuation_le_one_iff _).1 p1.le) q)
      (sub_mem (sub_mem (one_mem _) p) q)) h2) i j

end aux_sym_6671.aux_sym_7103.AuxNs4111
