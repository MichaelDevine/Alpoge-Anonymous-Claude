module
public import Proofs.WittSubspace.Arithmetic2WittPrime26

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville NumberField Polynomial

namespace CombinatoricsGraphNs974

theorem combinatorics_graph_eq_lem_2268 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (a : A) (f : ℤ[X]) : aeval (φ a) f = φ (aeval a f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eq_intCast]

theorem witt_coeff_eq_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)).coeff 0 = (n : MatrixLinearNs370.AlgClosureLoc6 p) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) n

theorem witt_prop_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (n : ℤ) (h : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [witt_coeff_eq_of_prime_lem_6]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p n).1 h0)

theorem witt_eq_of_prime_lem_6 (p : ℕ) [Fact p.Prime] : CharZero (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Nat.Prime.ne_one Fact.out)
  have hp0 : (p : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) ≠ 0 := fun h => by
    have h1 := WittVector.coeff_p_one p (MatrixLinearNs370.AlgClosureLoc6 p)
    rw [h] at h1
    simp at h1
  have h_eq_hyp_9392 : IsUnit (m : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
    have := witt_prop_of_prime_lem_10 p (m : ℤ) (by exact_mod_cast hm)
    exact_mod_cast this
  push_cast at hn
  rw [h_eq_hyp_9392.mul_left_eq_zero] at hn
  exact hp0 (pow_eq_zero_iff'.1 hn).1

end CombinatoricsGraphNs974

namespace CombinatoricsGraphNs974

theorem deriv_inj_ne_zero_of_prime_lem {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : PolyStruct14 F d θ f Δ co) (p : ℕ) [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ Δ) :
    ∃ a : Fin d → MatrixLinearNs370.AlgClosureLoc6 p, Function.Injective a ∧
      ∀ i, aeval (a i) f = 0 ∧ aeval (a i) (derivative f) ≠ 0 := by
  classical
  have h_ne_zero_hyp_1428 : (Δ : MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := fun h0 =>
    hΔ ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p Δ).1 h0)
  obtain ⟨A, B, hAB⟩ := hT.artin_galois_eq_lem_1140
  have diff_deriv_eq_lem_12 : ∀ a : MatrixLinearNs370.AlgClosureLoc6 p, aeval a f = 0 → aeval a (derivative f) ≠ 0 := by
    intro a ha hd
    have h1 := congrArg (aeval a) hAB
    have h2 : (Δ : MatrixLinearNs370.AlgClosureLoc6 p) = 0 := by simpa [ha, hd] using h1.symm
    exact h_ne_zero_hyp_1428 h2
  set fb := f.map (algebraMap ℤ (MatrixLinearNs370.AlgClosureLoc6 p)) with hfb
  have h_step_hyp_18768 : fb.Monic := hT.monic.map _
  have IsPolyCoeffNatDegLePred6 : fb.natDegree = d := by rw [hfb, hT.monic.natDegree_map]; exact hT.nat_deg_fld
  have hcard : fb.roots.card = d := by
    rw [← IsPolyCoeffNatDegLePred6]; exact splits_iff_card_roots.1 (IsAlgClosed.splits fb)
  have hsep : fb.Separable := by
    rw [Polynomial.separable_def]
    have h1 := congrArg (Polynomial.map (algebraMap ℤ (MatrixLinearNs370.AlgClosureLoc6 p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      ← hfb] at h1
    have hu : C (Δ : MatrixLinearNs370.AlgClosureLoc6 p)⁻¹ * C (algebraMap ℤ (MatrixLinearNs370.AlgClosureLoc6 p) Δ) = 1 := by
      rw [← C_mul, eq_intCast, inv_mul_cancel₀ h_ne_zero_hyp_1428, C_1]
    refine ⟨C (Δ : MatrixLinearNs370.AlgClosureLoc6 p)⁻¹ * A.map (algebraMap ℤ (MatrixLinearNs370.AlgClosureLoc6 p)),
      C (Δ : MatrixLinearNs370.AlgClosureLoc6 p)⁻¹ * B.map (algebraMap ℤ (MatrixLinearNs370.AlgClosureLoc6 p)), ?_⟩
    linear_combination (C (Δ : MatrixLinearNs370.AlgClosureLoc6 p)⁻¹) * h1 + hu
  have hnd : fb.roots.Nodup := Polynomial.nodup_roots hsep
  have hs : fb.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have key : ∀ b ∈ fb.roots.toFinset, aeval b f = 0 := fun b hb => by
    rw [Multiset.mem_toFinset, mem_roots h_step_hyp_18768.ne_zero, IsRoot, hfb, eval_map_algebraMap] at hb
    exact hb
  let e := fb.roots.toFinset.equivFinOfCardEq hs
  refine ⟨fun i => ((e.symm i : fb.roots.toFinset) : MatrixLinearNs370.AlgClosureLoc6 p),
    fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_⟩
  have hm := key _ (e.symm i).2
  exact ⟨hm, diff_deriv_eq_lem_12 _ hm⟩

theorem combinatorics_graph_eq_zero_lem_4 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : PolyStruct14 F d θ f Δ co) {R : Type*} [CommRing R] (β : R)
    (hβ : aeval β f = 0) (h : ℤ[X]) (hh : aeval θ h = 0) : aeval β h = 0 := by
  have hf1 : f ≠ 1 := by
    intro h1
    have hd : 0 < d := hT.rank ▸ Module.finrank_pos
    have := hT.nat_deg_fld
    rw [h1, natDegree_one] at this
    omega
  have hlt : (h %ₘ f).natDegree < d := hT.nat_deg_fld ▸ natDegree_modByMonic_lt h hT.monic hf1
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.root, hh, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.indep (fun i => (h %ₘ f).coeff i) hsum.symm
  have hr0 : h %ₘ f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr0, map_zero]

def mvpolyPolyDef_630 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)

theorem combinatorics_graph_eq_zero_lem_496 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) :
    mvpolyPolyDef_630 co 0 = 0 := by simp [mvpolyPolyDef_630]

theorem matrix_linear_eq_of_mvpoly_poly_lem_354 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x y : 𝓞 F) :
    mvpolyPolyDef_630 co (x + y) = mvpolyPolyDef_630 co x + mvpolyPolyDef_630 co y := by
  simp [mvpolyPolyDef_630, Finset.sum_add_distrib, add_mul]

theorem combinatorics_graph_prop_of_sum_lem_12 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {R : Type*}
    [CommRing R] (β : R) (x : 𝓞 F) : aeval β (mvpolyPolyDef_630 co x) = ∑ a : Fin d, (co x a : R) * β ^ (a : ℕ) := by
  simp [mvpolyPolyDef_630]

theorem combinatorics_graph_eq_lem_3996 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : PolyStruct14 F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (mvpolyPolyDef_630 co x) = (Δ : 𝓞 F) * x := by
  rw [combinatorics_graph_prop_of_sum_lem_12, hT.coord]
  simp [zsmul_eq_mul]

def combinatoricsGraphDef_648 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type} [CommRing W]
    (u β : W) (h1 : u * aeval β (mvpolyPolyDef_630 co 1) = 1)
    (hm : ∀ x y, u * aeval β (mvpolyPolyDef_630 co (x * y)) = u * aeval β (mvpolyPolyDef_630 co x) * (u * aeval β (mvpolyPolyDef_630 co y))) :
    𝓞 F →+* W where
  toFun x := u * aeval β (mvpolyPolyDef_630 co x)
  map_one' := h1
  map_mul' := hm
  map_zero' := by simp [combinatorics_graph_eq_zero_lem_496]
  map_add' x y := by simp [matrix_linear_eq_of_mvpoly_poly_lem_354, mul_add]

theorem combinatorics_graph_eq_lem_6400 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type}
    [CommRing W] (u β : W) (h1 hm) (x : 𝓞 F) : combinatoricsGraphDef_648 co u β h1 hm x = u * aeval β (mvpolyPolyDef_630 co x) := rfl

end CombinatoricsGraphNs974

namespace CombinatoricsGraphNs974

theorem combinatorics_graph_eq_lem_5014 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : PolyStruct14 F d θ f Δ co) {L : Type} [Field L] [Algebra ℚ L]
    (τ τ' : F →ₐ[ℚ] L) (h : τ (θ : F) = τ' (θ : F)) : τ = τ' := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hT.indep.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 hinj)
    simpa [Function.comp_def] using this
  have hli : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
  have hd : 0 < d := hT.rank ▸ Module.finrank_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hT.rank])
  have hB : τ.toLinearMap = τ'.toLinearMap := B.ext fun a => by
    simp [B, h]
  exact AlgHom.ext fun y => LinearMap.congr_fun hB y

end CombinatoricsGraphNs974

open CombinatoricsGraphNs974 in
theorem combinatorics_graph_eq_lem_4200 : IsWittSubspaceEqPred1386 := by
  intro hH F _ _ d θ f Δ co hT p _ hΔ
  obtain ⟨a, h_step_hyp_51676, ha⟩ := deriv_inj_ne_zero_of_prime_lem hT p hΔ
  choose α hα using fun i => hH p f (a i) hT.monic (ha i).1 (ha i).2
  have h_inj_hyp_348 : Function.Injective α := fun i j h => h_step_hyp_51676 (by rw [← (hα i).2, ← (hα j).2, h])
  have hu : IsUnit (Δ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := witt_prop_of_prime_lem_10 p Δ hΔ
  set u : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) := ↑hu.unit⁻¹
  have h_step_hyp_58170 : u * Δ = 1 := hu.val_inv_mul
  have hrel : ∀ i x y, (Δ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) * aeval (α i) (mvpolyPolyDef_630 co (x * y)) =
      aeval (α i) (mvpolyPolyDef_630 co x) * aeval (α i) (mvpolyPolyDef_630 co y) := by
    intro i x y
    have := combinatorics_graph_eq_zero_lem_4 hT (α i) (hα i).1 (C Δ * mvpolyPolyDef_630 co (x * y) - mvpolyPolyDef_630 co x * mvpolyPolyDef_630 co y) (by
      simp only [map_sub, map_mul, aeval_C, combinatorics_graph_eq_lem_3996 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, map_mul, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  have matrix_linear_le_lem_796 : ∀ i, aeval (α i) (mvpolyPolyDef_630 co 1) = (Δ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
    intro i
    have := combinatorics_graph_eq_zero_lem_4 hT (α i) (hα i).1 (mvpolyPolyDef_630 co 1 - C Δ) (by
      simp only [map_sub, aeval_C, combinatorics_graph_eq_lem_3996 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  let σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := fun i =>
    combinatoricsGraphDef_648 co u (α i) (by rw [matrix_linear_le_lem_796]; exact h_step_hyp_58170) (fun x y => by
      linear_combination (u * u) * hrel i x y - (u * aeval (α i) (mvpolyPolyDef_630 co (x * y))) * h_step_hyp_58170)
  refine ⟨σ, fun x => ?_⟩
  haveI := witt_eq_of_prime_lem_6 p
  let ι : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) →+*
      AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) :=
    (algebraMap (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
      (AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))))).comp
      (algebraMap (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
      (AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))))).injective.comp
      (IsFractionRing.injective _ _)
  haveI : CharZero (AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))) :=
    charZero_of_inj_zero fun n hn => by
      have h' : (n : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) = 0 := hι (by rw [map_natCast, map_zero]; exact hn)
      exact_mod_cast h'
  have h_witt_ne_zero_hyp : (Δ : AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))) ≠ 0 := by
    exact_mod_cast hT.ne
  have hex : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
      ∃ i, τ (θ : F) = ι (α i) := by
    classical
    intro τ
    by_contra hno
    push_neg at hno
    set fL := f.map (algebraMap ℤ (AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))))
      with h_le_hyp_8228
    have h_ne_zero_hyp_1308 : fL ≠ 0 := (hT.monic.map _).ne_zero
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ β, aeval β f = 0 → β ∈ fL.roots.toFinset := fun β hβ => by
      rw [Multiset.mem_toFinset, mem_roots h_ne_zero_hyp_1308, IsRoot, h_le_hyp_8228, eval_map_algebraMap]
      exact hβ
    have hτ : aeval (τ (θ : F)) f = 0 := by
      have := combinatorics_graph_eq_lem_2268 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ f
      rw [hT.root, map_zero] at this
      exact this
    have hα' : ∀ i, aeval (ι (α i)) f = 0 := fun i => by rw [combinatorics_graph_eq_lem_2268, (hα i).1, map_zero]
    have hsub : insert (τ (θ : F)) (Finset.univ.image fun i => ι (α i)) ⊆ fL.roots.toFinset := by
      intro β hβ
      rw [Finset.mem_insert, Finset.mem_image] at hβ
      rcases hβ with rfl | ⟨i, -, rfl⟩
      · exact witt_subspace_prop_of_mvpoly_poly_lem_138 _ hτ
      · exact witt_subspace_prop_of_mvpoly_poly_lem_138 _ (hα' i)
    have hnot : τ (θ : F) ∉ Finset.univ.image fun i => ι (α i) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hno i h.symm
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' fL))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (show Function.Injective (fun i => ι (α i)) from hι.comp h_inj_hyp_348),
      Finset.card_univ, Fintype.card_fin, h_le_hyp_8228, hT.monic.natDegree_map, hT.nat_deg_fld] at hc
    omega
  choose Φ hΦ using hex
  have h_inj_hyp_246 : Function.Injective Φ := fun τ τ' h =>
    combinatorics_graph_eq_lem_5014 hT τ τ' (by rw [hΦ τ, hΦ τ', h])
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨h_inj_hyp_246, ?_⟩
    rw [AlgHom.card, hT.rank, Fintype.card_fin]
  have matrix_linear_exists_lem_288 : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
      τ (x : F) = ι (σ (Φ τ) x) := by
    intro τ
    have e1 := combinatorics_graph_eq_lem_2268 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ (mvpolyPolyDef_630 co x)
    have e2 := combinatorics_graph_eq_lem_2268 ι (α (Φ τ)) (mvpolyPolyDef_630 co x)
    have matrix_linear_eq_lem_9940 : (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ = ι (α (Φ τ)) := hΦ τ
    rw [matrix_linear_eq_lem_9940, e2, combinatorics_graph_eq_lem_3996 hT] at e1
    have matrix_linear_eq_lem_662 : aeval (α (Φ τ)) (mvpolyPolyDef_630 co x) = (Δ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) * σ (Φ τ) x := by
      simp only [σ, combinatorics_graph_eq_lem_6400]
      rw [← mul_assoc, mul_comm (Δ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) u, h_step_hyp_58170, one_mul]
    rw [matrix_linear_eq_lem_662, map_mul, map_mul, map_intCast, map_intCast] at e1
    exact (mul_left_cancel₀ h_witt_ne_zero_hyp e1).symm
  apply hι
  rw [map_prod]
  have hN := Algebra.norm_eq_prod_embeddings ℚ
    (AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))) (x : F)
  rw [← Algebra.coe_norm_int x] at hN
  calc ∏ i, ι (σ i x) = ∏ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
        τ (x : F) :=
        (Fintype.prod_bijective Φ hbij (fun τ => τ (x : F)) (fun i => ι (σ i x)) matrix_linear_exists_lem_288).symm
    _ = _ := hN.symm
    _ = ι ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
        rw [map_intCast, map_intCast]

end Arithmetic2
