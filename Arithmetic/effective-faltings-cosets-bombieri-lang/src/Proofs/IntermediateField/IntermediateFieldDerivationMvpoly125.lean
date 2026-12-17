module

public import Proofs.Polynomial.PolyAlgHomPrimeEq2
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq53
public import Proofs.Polynomial.PolyLocalizationRingHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace aux_sym_280

def derivationRingHomDef_2 {K : Type} [Field K] [CharZero K] (Ψ : K →+* TrivSqZeroExt K K)
    (h : ∀ z, (Ψ z).fst = z) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := fun z => (Ψ z).snd
      map_add' := fun z w => by simp
      map_smul' := fun q z => by
        have hq : Ψ (q : K) = TrivSqZeroExt.inl (q : K) :=
          RingHom.congr_fun (Subsingleton.elim (Ψ.comp (Rat.castHom K))
            ((TrivSqZeroExt.inlHom K K).comp (Rat.castHom K))) q
        simp [Rat.smul_def, map_mul, hq, TrivSqZeroExt.snd_mul] }
    (fun z w => by
      simp [map_mul, TrivSqZeroExt.snd_mul, h, mul_comm])

theorem eq_of_ring_hom_lem_234 {K : Type} [Field K] [CharZero K] (Ψ : K →+* TrivSqZeroExt K K)
    (h : ∀ z, (Ψ z).fst = z) (z : K) : derivationRingHomDef_2 Ψ h z = (Ψ z).snd := rfl

theorem mvpoly_aeval_eq_zero_of_poly_lem {K : Type} [Field K] [CharZero K] (f : aux_sym_3199) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (h_step_26873 : ∀ z : K, ∃ r : E[X], r.degree < 3 ∧ z = r.eval₂ φ s)
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0)
    (Ψ : K → K → K →+* TrivSqZeroExt K K) (hΨ : ∀ α β z, (Ψ α β z).fst = z)
    (h_step_30419 : ∀ α β, (Ψ α β (φ (ι (C X)))).snd = α) (h_step_6933 : ∀ α β, (Ψ α β (φ (ι X))).snd = β) :
    ∃ (P : AuxNs1909 K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
      FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.aux_sym_262 f - b) = P.aux_sym_262 f - a ∧ ∀ (F : Type) [Field F]
        [CharZero F] (p : Fin 3 → F),
          p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
          ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
            MvPolynomial.aeval p R = 0 := by
  classical
  set x := φ (ι (C X)) with hx
  set y := φ (ι X) with hy
  have aux_sym_398 : ∀ g : aux_sym_3199, aevalAeval x y g = φ (ι g) := fun g =>
    RingHom.congr_fun (eq_of_ring_hom_lem_6 (g := (aevalAeval x y : aux_sym_3199 →ₐ[ℚ] K).toRingHom)
      (h := φ.comp (algebraMap aux_sym_3199 E)) (by simp [hx, ι]) (by simp [hy, ι])) g
  set L := ℚ⟮x, y⟯ with hL
  have hxL : x ∈ L := subset_adjoin ℚ _ (by simp)
  have hyL : y ∈ L := subset_adjoin ℚ _ (by simp)
  have h_step_19462 : ∀ g : aux_sym_3199, φ (ι g) ∈ L := by
    intro g
    have : L.val.toRingHom.comp (aevalAeval (⟨x, hxL⟩ : L) ⟨y, hyL⟩ : aux_sym_3199 →ₐ[ℚ] L).toRingHom =
        φ.comp (algebraMap aux_sym_3199 E) := eq_of_ring_hom_lem_6 (by simp [hx, ι]) (by simp [hy, ι])
    rw [show φ (ι g) = (φ.comp (algebraMap aux_sym_3199 E)) g from rfl, ← this]
    exact SetLike.coe_mem _
  have h_step_48323 : ∀ e : E, φ e ∈ L := by
    intro e
    obtain ⟨m, n, -, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_3199) e
    rw [map_div₀]
    exact div_mem (h_step_19462 m) (h_step_19462 n)
  have hsum : ∀ z : K, ∃ c : ℕ → E, z = ∑ i ∈ Finset.range 3, φ (c i) * s ^ i := by
    intro z
    obtain ⟨r, hr, rfl⟩ := h_step_26873 z
    exact ⟨r.coeff, finset_coeff_eq_of_poly_lem_3 φ s r hr⟩
  have hfin : FiniteDimensional L K := by
    refine Module.Finite.of_fg_top ⟨(Finset.range 3).image (s ^ ·), ?_⟩
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨c, rfl⟩ := hsum z
    refine Submodule.sum_mem _ fun i hi => ?_
    have : φ (c i) * s ^ i = (⟨φ (c i), h_step_48323 (c i)⟩ : L) • s ^ i := rfl
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i, by simpa using hi, rfl⟩
  have hindep : AlgebraicIndependent ℚ ![x, y] := by
    have h0 : AlgebraicIndependent ℚ ((Bivariate.equivMvPolynomial (R := ℚ)).symm ∘ MvPolynomial.X :
        Fin 2 → aux_sym_3199) := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
          (Bivariate.equivMvPolynomial (R := ℚ)).symm.injective
    have hinj : Function.Injective ((φ.comp (algebraMap aux_sym_3199 E)).toRatAlgHom : aux_sym_3199 →ₐ[ℚ] K) :=
      fun u v huv => IsFractionRing.injective aux_sym_3199 E (φ.injective huv)
    convert h0.map' hinj using 1
    funext i
    fin_cases i <;> simp [Bivariate.equivMvPolynomial, hx, hy, ι]
  refine ⟨⟨x, y, derivationRingHomDef_2 (Ψ 1 0) (hΨ 1 0), derivationRingHomDef_2 (Ψ 0 1) (hΨ 0 1), hindep,
    fun z => (Algebra.IsAlgebraic.of_finite L K).isAlgebraic z, ?_⟩, s, ?_, hfin, ?_, ?_⟩
  · simp [eq_of_ring_hom_lem_234, h_step_30419, h_step_6933]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨c, rfl⟩ := hsum z
    have h_step_36174 : L ≤ ℚ⟮x, y, s⟯ := adjoin.mono ℚ _ _ (by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    have hs' : s ∈ ℚ⟮x, y, s⟯ := subset_adjoin ℚ _ (by simp)
    exact sum_mem fun i _ => mul_mem (h_step_36174 (h_step_48323 (c i))) (pow_mem hs' i)
  · have hc : ∀ q : ℚ, φ (algebraMap aux_sym_3199 E (C (C q))) = (q : K) := fun q =>
      eq_ratCast ((φ.comp (algebraMap aux_sym_3199 E)).comp (C.comp C)) q
    simp only [AuxNs1909.aux_sym_262, aux_sym_398]
    simpa only [ι, map_sub, hc] using hs
  · intro F _ _ p hp R hR
    exact aux_sym_282 f a b hab φ s hs hind F p hp R hR

end aux_sym_280

theorem AuxNs334 : aux_sym_280 := by
  intro f a b hm hd hab hs
  have aux_sym_989 : ι (f - C (C b)) ≠ 0 := by
    intro h
    have h' : f - C (C b) = 0 := IsFractionRing.injective aux_sym_3199 E (by simpa [ι] using h)
    rw [sub_eq_zero] at h'
    rw [h', natDegree_C] at hd
    omega
  set u : E := ι (f - C (C a)) / ι (f - C (C b)) with hu
  set g : E[X] := X ^ 3 - C u with hg
  have h_step_16576 : g.Monic := monic_X_pow_sub_C u (by norm_num)
  have aux_sym_8921 : g.degree = 3 := degree_X_pow_sub_C (by norm_num) u
  have : Fact (Irreducible g) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_three
    (aux_sym_280.aux_ne_lem_132 f a b hm hd hab hs)⟩
  have aux_sym_398 : ∀ r : E[X], r.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = AdjoinRoot.mk g r := by
    intro r
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
  have aux_sym_5102 : AdjoinRoot.root g ^ 3 - AdjoinRoot.of g u = 0 := by
    calc AdjoinRoot.root g ^ 3 - AdjoinRoot.of g u
        = g.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) := by simp [hg]
      _ = 0 := AdjoinRoot.eval₂_root g
  have hs' : AdjoinRoot.root g ^ 3 * AdjoinRoot.of g (ι (f - C (C b))) =
      AdjoinRoot.of g (ι (f - C (C a))) := by
    have hb' : AdjoinRoot.of g (ι (f - C (C b))) ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_989
    rw [sub_eq_zero.1 aux_sym_5102, hu, map_div₀, div_mul_cancel₀ _ hb']
  obtain ⟨Ψ, hΨ, h_step_30419, h_step_6933⟩ := aux_sym_280.of_poly_lem_241 f a b hm hd g hg
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, ?_⟩
  refine aux_sym_280.mvpoly_aeval_eq_zero_of_poly_lem f a b hab (AdjoinRoot.of g) (AdjoinRoot.root g) hs' (fun z => ?_)
    (fun r hr h => ?_) Ψ hΨ h_step_30419 h_step_6933
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      refine ⟨p %ₘ g, aux_sym_8921 ▸ degree_modByMonic_lt p h_step_16576, ?_⟩
      rw [aux_sym_398, AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div p g, sub_sub_cancel]
      exact dvd_mul_right _ _
  · rw [aux_sym_398, AdjoinRoot.mk_eq_zero] at h
    exact eq_zero_of_dvd_of_degree_lt h (aux_sym_8921 ▸ hr)

end aux_sym_5167.AuxNs288.AuxNs2543
