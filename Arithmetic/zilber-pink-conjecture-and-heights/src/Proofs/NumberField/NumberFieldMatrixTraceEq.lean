import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq11
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.X
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 NumberField
open AuxNs6498 (aux_sym_10430 Eqv aux_sym_3395 aux_decl_38)
open AuxNs465 (AuxNs231 aux_lem_17201)
variable {r m : ℕ} (K : aux_sym_6424) [FiniteDimensional ℚ K]

theorem aux_sym_81 (p : r.Prime) (z : 0 < m) : ∃ (F : Type) (_ : Finite F) (c : ℂ → F), ∀ x ∈ K, ∀ y ∈ K, x ∈ AuxNs231 ℂ r → y ∈ AuxNs231 ℂ r → c x = c y →
    (x - y) / m ∈ AuxNs231 ℂ r := by
  haveI : NumberField K := {}
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  choose! t h using fun x (a : x ∈ K ∧ x ∈ AuxNs231 ℂ r) => show ∃ t : 𝓞 K, (x - (t : K)) / m ∈ AuxNs231 ℂ r by
    obtain ⟨a, k, b⟩ := a
    obtain ⟨e, s, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' r p.one_lt.ne'
    obtain ⟨u, v, w⟩ := (Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 q)).pow_left (m := k)
    refine ⟨⟨⟨_, mul_mem (intCast_mem K u) (mul_mem (pow_mem (natCast_mem K r) k) a)⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
      Subtype.val_injective).1 ((isIntegral_intCast u).mul b)⟩, k + e, ?_⟩
    convert (isIntegral_intCast v).mul b using 1
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [← mul_div_assoc, div_eq_iff m0]
    change _ * (x - u * (r ^ k * x)) = _
    simp at w ⊢
    linear_combination -r ^ (k + e) * x * w
  refine ⟨_, Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simp [z.ne']), fun x => Ideal.Quotient.mk _ (t x),
    fun x a y b a' b' e => ?_⟩
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have e := congrArg (fun t : 𝓞 K => ((t : K) : ℂ)) e
  convert add_mem (sub_mem (h x ⟨a, a'⟩) (h y ⟨b, b'⟩)) (show ((s : K) : ℂ) ∈ AuxNs231 ℂ r from ⟨0, by
    simpa using map_isIntegral_int K.val s.isIntegral_coe⟩) using 1
  simp at e
  field_simp; linear_combination e
theorem aux_sym_138 : ∃ τ : (K →ₐ[ℚ] ℂ) → ℂ →+* ℂ, ∀ x ∈ K, (∀ ι, τ ι x = x) → ∃ q, Rat.castHom ℂ q = x := by
  haveI : NumberField K := {}
  choose τ h using fun ι : K →ₐ[ℚ] ℂ => aux_sym_9078.aux_sym_6397.aux_lem_11536 aux_sym_9078.F.aux_lem_3728 K.toSubfield (aux_sym_9078.aux_sym_6397.of_subfield_complex_lem_3 _ fun _ => aux_sym_9078.aux_sym_6397.of_complex_lem_325 K) ι.toRingHom
  refine ⟨fun ι => τ ι, fun x a e => ⟨Algebra.trace ℚ K ⟨x, a⟩ / Fintype.card (K →ₐ[ℚ] ℂ), ?_⟩⟩
  rw [map_div₀, show Rat.castHom ℂ _ = _ from trace_eq_sum_embeddings ℂ, Finset.sum_congr rfl fun ι _ => show ι ⟨x, a⟩ = x from (h ι ⟨x, a⟩).symm.trans (e ι)]
  simp [Module.finrank_pos.ne']

theorem ext (aux_sym_8154 : auxDef_1136) (aux_sym_3644 : complexDef_81) (aux_sym_1168 : aux_sym_10087) : auxDef_10730 := by
  intro D c 𝔱 U D₁ h_step_7904 φ z r M f p q M0
  obtain ⟨K, d, _, d0, h⟩ := complex_lt_of_prime_lem f aux_sym_8154 aux_sym_3644 p q
  choose! g g1 g2 aux_sym_8244 aux_sym_10718 using h
  obtain ⟨F, _, cl, hc⟩ := aux_sym_81 K p (mul_pos M0 (mul_pos d0 d0))
  obtain ⟨τ, hτ⟩ := aux_sym_138 K
  obtain ⟨-, -, e, -, he⟩ := aux_sym_1168 D c 𝔱 f.one.2.1
  have i := fun α a => (det_complex_mem_lem (g1 α a)).2.1
  have st := complex_lem_18 (W := aux_sym_13 U) fun v a x b => Submodule.subset_span ⟨_, f.one.2.2.1.1.2.1 x b v a, rfl⟩
  have aux_sym_4826 := complex_lem_18 (W := aux_sym_13 U) fun v a x b => Submodule.subset_span ⟨_, (aux_eq_lem_10312 x v).symm ▸ neg_mem (f.one.2.2.2.1 v a x b), rfl⟩
  have aux_sym_7426 := fun ι α a => aux_lem_13577 (g1 α a) (τ ι) fun x m => by
    obtain ⟨x, rfl⟩ := aux_sym_4391 f ▸ m
    exact aux_sym_4391 f ▸ ⟨τ ι ∘ x, .trans (by simp [Function.comp_def]) (aux_sym_192 (τ ι) (φ.map Int.cast) x)⟩
  let cs := fun α => (fun ι => (g α)⁻¹ * (g α).map (τ ι), fun i j => cl (d * g α i j))
  have fin : (cs '' {α | aux_sym_9512 D₁ r 3 α}).Finite := ((Set.Finite.pi' fun _ => aux_lem_21075 (L := D.L) (W := aux_sym_6671.aux_sym_13 U) e).prod Set.finite_univ).subset (by
    rintro _ ⟨α, a, rfl⟩
    refine ⟨fun ι => ?_, trivial⟩
    have m := mul_mem (det_complex_mem_lem (g1 α a)).2.2.1 (aux_sym_7426 ι α a)
    have u : (g α)⁻¹ * (g α).map (τ ι) * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) := by
      have := congrArg (·.map (τ ι)) (g2 α a)
      simp only [Matrix.map_mul, map_map, Function.comp_def, map_intCast, map_ratCast] at this
      rw [Matrix.mul_assoc, this, ← g2 α a, nonsing_inv_mul_cancel_left _ _ (i α a)]
    dsimp only [cs]
    generalize (g α)⁻¹ * (g α).map (τ ι) = w at m u
    have u' : ∀ x ∈ aux_sym_6671.aux_sym_13 U, w *ᵥ x = x := fun x m => by
      obtain ⟨x, rfl⟩ := aux_sym_4391 f ▸ m
      exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) u)
    refine ⟨m, u', fun j => (he j).2 w (det_complex_mem_lem m).1 fun y k => ?_⟩
    obtain ⟨v, b⟩ := aux_sym_4391 f ▸ aux_lem_1662 m st y (aux_sym_4826 y k)
    rw [← sub_eq_zero, ← b, aux_eq_zero_lem_300 D₁.mem (x := v) (mulVec_injective (funext fun x => eq_zero_of_mulVec_eq_zero
      (M := (Int.castRingHom ℂ).mapMatrix (φᴴ * φ)) (fun o => ?_) ?_ |>.trans (zero_mulVec x).symm)), map_zero]
    · obtain ⟨v, v0, o⟩ := exists_mulVec_eq_zero_iff.2 (Int.cast_eq_zero.1 ((RingHom.map_det _ _).trans o))
      exact v0 (f.aux_sym_4565.2.1 (((conjTranspose_mul_self_mulVec_eq_zero φ v).1 o).trans (mulVec_zero _).symm))
    have k' : φ.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ aux_sym_6671.aux_sym_13 U := aux_sym_4391 f ▸ ⟨x, rfl⟩
    have := (det_complex_mem_lem m).1.aux_sym_1028 y (φ.map Int.cast *ᵥ x)
    rw [u' _ k', u' _ ((aux_eq_lem_10312 y _).symm ▸ neg_mem (aux_sym_4826 y k _ k')), eq_comm, ← sub_eq_zero, ← sub_mulVec, ← aux_sym_6328, ← b, mulVec_mulVec,
      mulVecLin_apply, ← aux_decl_27 f, ← mulVec_mulVec] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← mulVec_mulVec, Int.coe_castRingHom, this, mulVec_zero])
  have key : ∀ s t, aux_sym_9512 D₁ r 3 s → aux_sym_9512 D₁ r 3 t → cs s = cs t → ∃ α : aux_sym_5046 D.n ℚ, α.map (Rat.castHom ℂ) = g s * (g t)⁻¹ ∧
      g s * (g t)⁻¹ ∈ AuxNs465.aux_sym_4990 D.L ℂ (D.aux_sym_5619 U) r M ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s ∧
      (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ β, α * β = 1 → D.Hom D α := fun s t a b u => by
    obtain ⟨u, u'⟩ := Prod.ext_iff.1 u
    have m := mul_mem (g1 s a) (det_complex_mem_lem (g1 t b)).2.2.1
    choose α hα using fun x y => hτ _ (show (g s * (g t)⁻¹) x y ∈ K by simpa using mul_mem (aux_sym_8244 s a).1 (aux_sym_8244 t b).2 x y) fun ι => aux_sym_261
      (show (g s * (g t)⁻¹).map (τ ι) = _ from ((isUnit_iff_isUnit_det _).2 (det_complex_mem_lem (aux_sym_7426 ι t b)).2.1).mul_right_cancel (by
        rw [← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (i t b), mul_assoc, ← show _ * _ = (g t)⁻¹ * _ from congrFun u ι,
          mul_nonsing_inv_cancel_left _ _ (i s a)])) x y
    replace hα : (of α).map (Rat.castHom ℂ) = _ := Matrix.ext hα
    generalize of α = α at hα
    have w : α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s := map_injective (Rat.castHom ℂ).injective (by
      simp only [Matrix.map_mul, hα, map_map, Function.comp_def, map_intCast]
      erw [Matrix.mul_assoc, ← g2 t b, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (i t b), g2 s a]; rfl)
    have k := fun α a x y => mul_mem (natCast_mem K d) (show g α x y ∈ K by simpa using (aux_sym_8244 α a).1 x y)
    refine ⟨α, hα, ⟨(det_complex_mem_lem m).1, fun x n => aux_eq_lem_5959 m _ (Submodule.subset_span ⟨x, n, complex_eq_lem_441 x⟩), _, ?_, mem_of_matrix_lem_42 (A := ((M * (d * d) : ℕ) : ℂ)⁻¹ •
      (d : ℂ) • (g s - g t)) (fun x y => ?_) (aux_sym_10718 t b).2⟩, w, fun x n => ?_, fun β o => ?_⟩
    · rw [smul_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show (_ * _ : ℂ) = 1 by
        have := Nat.cast_ne_zero (R := ℂ).2 M0.ne'; have := Nat.cast_ne_zero (R := ℂ).2 d0.ne'; push_cast; field_simp, one_smul, sub_mul,
        mul_nonsing_inv _ (i t b), add_sub_cancel]
    · convert hc _ (k s a x y) _ (k t b x y) ((aux_sym_10718 s a).1 x y) ((aux_sym_10718 t b).1 x y) (congrFun₂ u' x y) using 1
      simp [div_eq_inv_mul, mul_sub]
    · obtain ⟨π, o⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := aux_mem_lem_1231 m st _ (Submodule.subset_span ⟨x, n, complex_eq_lem_441 x⟩)
      rw [← hα, aux_sym_192] at this
      convert aux_lem_3956.1 this π using 1
      exact funext fun j => (LinearMap.congr_fun o _).symm
    have hm := aux_sym_2902.PolyMatrixNs23.aux_lem_29620 _ (hα ▸ (det_complex_mem_lem m).1)
    have y : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
    refine ⟨hm, fun _ => aux_sym_2962.AuxNs4467.aux_decl_445 (aux_lem_17201 (Rat.castHom ℝ) hm) ((aux_eq_lem_15563 α β).symm.trans ((congrArg aux_sym_4062 o).trans aux_eq_lem_4667))
      (f.aux_sym_4565.1.mem _ (b.1.choose_spec.2.1.2 _ y)) (Set.mem_of_eq_of_mem ?_ (f.aux_sym_4565.1.mem _ (a.1.choose_spec.2.1.2 _ y)))⟩
    have : aux_sym_135 (aux_sym_4062 α *ᵥ z) = aux_sym_135 z := (eq_of_matrix_lem_759 _ _).trans ((congrArg (· *ᵥ aux_sym_135 z) ((Matrix.ext fun _ _ => Complex.ofReal_ratCast _).trans hα)).trans
      (sub_eq_zero.1 (aux_lem_1662 (W' := ⊥) m (by simp) _ fun x n => by
        obtain ⟨x, rfl⟩ := aux_sym_4391 f ▸ n
        have := congrArg (·.map Complex.ofRealHom) f.aux_sym_4565.1.aux_sym_5619.1
        simp only [Matrix.map_mul, aux_sym_4062, map_map, Function.comp_def, map_intCast, Rat.cast_intCast, Matrix.map_zero _ (map_zero _)] at this
        erw [aux_eq_lem_10312, mulVec_mulVec, complex_eq_lem_106, this, zero_mulVec, neg_zero]; rfl)))
    change aux_sym_4062 α *ᵥ (_ *ᵥ aux_sym_4062 t *ᵥ _ + z) = _ *ᵥ aux_sym_4062 s *ᵥ _ + z
    rw [mulVec_add, show aux_sym_4062 α *ᵥ z = z from funext fun j => Complex.ofReal_injective (congrFun this j), mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← aux_eq_lem_15563, ← aux_eq_lem_15563, ← aux_eq_lem_15563, w]
  refine ⟨_, fin.image (Function.invFunOn cs {α | aux_sym_9512 D₁ r 3 α}), fun s a => ⟨_, ⟨_, ⟨s, a, rfl⟩, rfl⟩, ?_⟩⟩
  obtain ⟨b, u⟩ := Function.invFunOn_pos (f := cs) (s := {α | aux_sym_9512 D₁ r 3 α}) ⟨s, a, rfl⟩
  obtain ⟨α, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := key _ _ a b u.symm
  obtain ⟨β, aux_sym_8407, aux_sym_6691, -, -, aux_sym_7089⟩ := key _ _ b a u
  have aux_sym_1850 : α * β = 1 := map_injective (Rat.castHom ℂ).injective (by
    simp only [Matrix.map_mul, a1, aux_sym_8407, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (i _ b), mul_nonsing_inv _ (i _ a)])
  have aux_sym_795 := mul_eq_one_comm.1 aux_sym_1850
  obtain ⟨-, c2, aux_sym_10146⟩ := AuxNs465.eventually_filter_eq_lem_14 M0 (a1 ▸ a2)
  obtain ⟨j, ⟨A, aux_sym_10146, aux_sym_10046⟩, -, -, aux_sym_5663⟩ := (aux_sym_10146.and (AuxNs465.eventually_filter_eq_lem_14 M0 (aux_sym_8407 ▸ aux_sym_6691)).2.2).exists
  exact ⟨b, α, ⟨⟨⟨j, pow_pos p.pos j, aux_sym_6135 _ aux_sym_1850, β, aux_sym_7089 _ aux_sym_795, aux_sym_795, aux_sym_1850, fun x y => ⟨aux_sym_10046 x y, aux_sym_5663 y x⟩⟩, j, A, aux_sym_10146⟩, aux_sym_6438, c2⟩, a3⟩

end aux_sym_6671.aux_sym_3000.X
