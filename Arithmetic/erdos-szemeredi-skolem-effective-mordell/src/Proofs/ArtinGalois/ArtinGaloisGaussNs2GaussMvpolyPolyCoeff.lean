module

public import Proofs.PolynomialRings.ArtinGaloisNs54ArtinGaloisGauss
public import Proofs.ArtinGalois.ArtinGaloisNs1256PolynomialRingsMvpoly
public import Proofs.LinearRecurrence.ArtinGaloisNs1256LinearRecurrenceEq
public import Proofs.PolynomialRings.ArtinGaloisNs1256BoundedMvpolyPolyLe
public import Proofs.ArtinGalois.ArtinGaloisNs1256MvpolyPolySubmodule

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54.ArtinGaloisGaussNs2

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Arithmetic2.ArtinGaloisNs1256 MatrixLinearNs158

section Gauss
variable {σ : Type}

theorem mvpoly_poly_coeff_ne_lem (n : ℕ) : ∀ (q b d : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ),
    map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b → map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c →
    0 < n → (∀ k, 0 < k → k < n → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c) → ∀ m, (n : ℤ) ∣ q.coeff m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q b d c hqc hd hn artin_galois_exists_of_submodule_matrix_lem m
  by_cases h1 : n = 1
  · subst h1; simp
  have hp : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨n', hn'⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac with h_step_hyp_616
  have h_lt_hyp_634 : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, mul_zero] at hn'; omega
    · exact h
  have h_lt_hyp_2174 : n' < n := by rw [hn']; nlinarith [hp.two_le]
  haveI := Fact.mk hp
  have hinj : Function.Injective (map (algebraMap ℤ ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :=
    MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  have h_step_hyp_9328 : q * d = (n : MvPolynomial σ ℤ) * b := hinj (by
    rw [map_mul, map_mul, hd, map_natCast, ← hqc]; ring)
  have hφ : ∀ r' : ℤ, Int.castRingHom (ZMod p) r' = 0 ↔ (p : ℤ) ∣ r' := fun r' => by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r' p
  have mvpoly_poly_tot_deg_le_lem_206 : map (Int.castRingHom (ZMod p)) q * map (Int.castRingHom (ZMod p)) d = 0 := by
    have hp0 : ((p : MvPolynomial σ (ZMod p))) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial σ (ZMod p)), ZMod.natCast_self, map_zero]
    rw [← map_mul, h_step_hyp_9328, map_mul, map_natCast, hn', Nat.cast_mul, hp0, zero_mul, zero_mul]
  have h_lt_hyp_808 : map (algebraMap ℤ ℚ) (C (p : ℤ) : MvPolynomial σ ℤ) = (p : MvPolynomial σ ℚ) := by simp
  rcases mul_eq_zero.mp mvpoly_poly_tot_deg_le_lem_206 with polynomial_rings_eq_lem_1442 | core_arithmetic_exists_lem_828
  · obtain ⟨q', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ q).mpr polynomial_rings_eq_lem_1442
    have hc' : map (algebraMap ℤ ℚ) q' * ((p : MvPolynomial σ ℚ) * c) = map (algebraMap ℤ ℚ) b := by
      rw [← hqc, map_mul, h_lt_hyp_808]; ring
    have hd' : map (algebraMap ℤ ℚ) d = (n' : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      rw [hd, hn', Nat.cast_mul]; ring
    have h_eventually_hyp_196 : ∀ k, 0 < k → k < n' → ∀ d' : MvPolynomial σ ℤ,
        map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      intro k hk matrix_linear_eq_lem_14132 d' h
      exact artin_galois_exists_of_submodule_matrix_lem (k * p) (Nat.mul_pos hk hp.pos) (by rw [hn']; nlinarith [hp.pos]) d'
        (by rw [h, Nat.cast_mul]; ring)
    have := ih n' h_lt_hyp_2174 q' b d _ hc' hd' h_lt_hyp_634 h_eventually_hyp_196 m
    rw [coeff_C_mul, hn', Nat.cast_mul]
    exact mul_dvd_mul_left _ this
  · obtain ⟨d', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ d).mpr core_arithmetic_exists_lem_828
    refine absurd ?_ (artin_galois_exists_of_submodule_matrix_lem n' h_lt_hyp_634 h_lt_hyp_2174 d')
    have hp0 : (p : MvPolynomial σ ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [← h_lt_hyp_808, ← map_mul, hd, hn', Nat.cast_mul, h_lt_hyp_808]; ring

theorem mvpoly_poly_eq_lem_2212 (q b : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ)
    (h : map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b) {m : σ →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (q.coeff m).natAbs ∧
      ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c := by
    obtain ⟨N, hN, d, hd⟩ := mvpoly_poly_eq_lem_442 c
    exact ⟨N, Nat.pos_of_ne_zero hN, d, hd⟩
  obtain ⟨hn, d, hd⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ k, 0 < k → k < Nat.find hex → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c :=
    fun k hk matrix_linear_eq_lem_14132 d' h' => Nat.find_min hex matrix_linear_eq_lem_14132 ⟨hk, d', h'⟩
  have hdvd := mvpoly_poly_coeff_ne_lem (Nat.find hex) q b d c h hd hn artin_galois_exists_of_submodule_matrix_lem m
  refine ⟨Nat.find hex, hn, Nat.le_of_dvd (Int.natAbs_pos.mpr hm) ?_, d, hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hdvd

end Gauss

section ConvexMeasureNs2232
variable {σ τ : Type}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 h f

theorem artin_galois_prop_of_mvpoly_poly_lem_376 {g : ℕ} (f : σ → τ) {q : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsNs1488 g q) :
    PolynomialRingsNs1488 g (q.map (rename f).toRingHom) :=
  ⟨(Polynomial.natDegree_map_le).trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 f (h.2 k)⟩

end ConvexMeasureNs2232

private theorem artin_galois_prop_lem_1040 {K : Type} [Field K] {k k' : Type} [CommRing k] [CommRing k']
    [Algebra k K] [Algebra k' K] (A : Subalgebra k K) (B : Subalgebra k' K) (hAB : ∀ z ∈ A, z ∈ B)
    {x : K} (h : IsIntegral A x) : IsIntegral B x := by
  let φ : A →+* B :=
    { toFun := fun z => ⟨z, hAB z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem artin_galois_prop_lem_230 {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) {x : K}
    (h : IsIntegral (matrixLinearDef_1596 u) x) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x :=
  artin_galois_prop_lem_1040 _ _ (fun z hz => by
    have hle : matrixLinearDef_1596 u ≤ (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hz) h

section Model
variable (E : ArtinGaloisNs758)

def mvpolyPolyDef_822 : Fin (card E.τ) → E.K := E.y ∘ (equivFin E.τ).symm

def mvpolyPolyDef_440 : MvPolynomial E.τ ℤ →+* MvPolynomial (Fin (card E.τ)) ℤ := (rename (equivFin E.τ)).toRingHom

def mvpolyPolyDef_918 : MvPolynomial (Fin (card E.τ)) ℤ →+* MvPolynomial E.τ ℤ := (rename (equivFin E.τ).symm).toRingHom

variable {E}

theorem artin_galois_eq_of_mvpoly_poly_lem_226 (p : MvPolynomial E.τ ℤ) : aeval (mvpolyPolyDef_822 E) (mvpolyPolyDef_440 E p) = aeval E.y p := by
  have h : mvpolyPolyDef_822 E ∘ equivFin E.τ = E.y := by funext i; simp [mvpolyPolyDef_822]
  simp only [mvpolyPolyDef_440, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h]

theorem mvpoly_poly_eq_lem_1422 (p : MvPolynomial (Fin (card E.τ)) ℤ) : aeval E.y (mvpolyPolyDef_918 E p) = aeval (mvpolyPolyDef_822 E) p := by
  simp only [mvpolyPolyDef_918, mvpolyPolyDef_822, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]

theorem artin_galois_eq_of_mvpoly_poly_lem_58 (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) (v : E.K) :
    (q.map (mvpolyPolyDef_918 E)).eval₂ (aeval E.y).toRingHom v = q.eval₂ (aeval (mvpolyPolyDef_822 E)).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => mvpoly_poly_eq_lem_1422 p

theorem artin_galois_eq_of_mvpoly_poly_lem_276 (q : Polynomial (MvPolynomial E.τ ℤ)) (v : E.K) :
    (q.map (mvpolyPolyDef_440 E)).eval₂ (aeval (mvpolyPolyDef_822 E)).toRingHom v = q.eval₂ (aeval E.y).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => artin_galois_eq_of_mvpoly_poly_lem_226 p

theorem mvpoly_poly_eq_lem_668 (p : MvPolynomial E.τ ℤ) : mvpolyPolyDef_918 E (mvpolyPolyDef_440 E p) = p := by
  simp [mvpolyPolyDef_918, mvpolyPolyDef_440, rename_rename]

theorem mvpoly_poly_eq_lem_1702 (p : MvPolynomial (Fin (card E.τ)) ℤ) : mvpolyPolyDef_440 E (mvpolyPolyDef_918 E p) = p := by
  simp [mvpolyPolyDef_918, mvpolyPolyDef_440, rename_rename]

theorem mvpoly_poly_eq_lem_2392 (q : Polynomial (MvPolynomial E.τ ℤ)) : (q.map (mvpolyPolyDef_440 E)).map (mvpolyPolyDef_918 E) = q := by
  rw [Polynomial.map_map, show (mvpolyPolyDef_918 E).comp (mvpolyPolyDef_440 E) = RingHom.id _ from RingHom.ext mvpoly_poly_eq_lem_668,
    Polynomial.map_id]

theorem artin_galois_eq_of_mvpoly_poly_lem_156 (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    (q.map (mvpolyPolyDef_918 E)).map (mvpolyPolyDef_440 E) = q := by
  rw [Polynomial.map_map, show (mvpolyPolyDef_440 E).comp (mvpolyPolyDef_918 E) = RingHom.id _ from RingHom.ext mvpoly_poly_eq_lem_1702,
    Polynomial.map_id]

theorem artin_galois_iff_of_mvpoly_poly_lem_24 {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K}
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)
    (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    q.eval₂ (aeval (mvpolyPolyDef_822 E)).toRingHom Y = 0 ↔ F.map (mvpolyPolyDef_440 E) ∣ q := by
  rw [← artin_galois_eq_of_mvpoly_poly_lem_58, hF]
  constructor
  · intro h
    have := Polynomial.map_dvd (mvpolyPolyDef_440 E) h
    rwa [artin_galois_eq_of_mvpoly_poly_lem_156] at this
  · intro h
    have := Polynomial.map_dvd (mvpolyPolyDef_918 E) h
    rwa [mvpoly_poly_eq_lem_2392] at this

def mvpolyPolyDef_544 (E : ArtinGaloisNs758) : Fin (card E.τ) → MvPolynomial (Option E.τ) ℤ :=
  fun k => X (some ((equivFin E.τ).symm k))

theorem artin_galois_eq_of_mvpoly_poly_lem_36 (Y : E.K) (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ))
    (v : MvPolynomial (Option E.τ) ℤ) :
    aeval (fun o : Option E.τ => o.elim Y E.y) (q.eval₂ (aeval (mvpolyPolyDef_544 E)).toRingHom v) =
      q.eval₂ (aeval (mvpolyPolyDef_822 E)).toRingHom (aeval (fun o : Option E.τ => o.elim Y E.y) v) := by
  have h := Polynomial.hom_eval₂ q (aeval (R := ℤ) (mvpolyPolyDef_544 E)).toRingHom
    (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom v
  have hc : (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom.comp
      (aeval (R := ℤ) (mvpolyPolyDef_544 E)).toRingHom = (aeval (R := ℤ) (mvpolyPolyDef_822 E)).toRingHom := by
    have h2 := MvPolynomial.comp_aeval (R := ℤ) (f := mvpolyPolyDef_544 E)
      (φ := aeval (R := ℤ) fun o : Option E.τ => o.elim Y E.y)
    have h3 : (fun i => aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y) (mvpolyPolyDef_544 E i)) = mvpolyPolyDef_822 E := by
      funext i; simp [mvpolyPolyDef_544, mvpolyPolyDef_822]
    rw [h3] at h2
    exact congrArg AlgHom.toRingHom h2
  rw [hc] at h
  exact h

end Model


section Model
variable {E : ArtinGaloisNs758}

theorem mvpoly_poly_prop_lem_354 (i : Fin (card E.τ)) :
    PolynomialRingsNs1488 1 (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using (combinatorics_graph_eq_lem_6106 (Fin (card E.τ)) (Fin (card E.τ)) 1 1 (X i : MvPolynomial (Fin (card E.τ)) ℤ) 0).2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 i)
  · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_poly_le_lem_90 (σ := Fin (card E.τ)) 1

theorem mvpoly_poly_nat_deg_eq_lem_20 : PolynomialRingsNs1488 1 (Polynomial.X : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using mvpoly_poly_le_lem_90 (σ := Fin (card E.τ)) 1
  · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X] using mvpoly_poly_le_lem_90 (σ := Fin (card E.τ)) 1

theorem mvpoly_poly_prop_lem_182 (i : Fin (card E.τ)) :
    PolynomialRingsNs1488 1 (Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨by simp, fun k => ?_⟩
  rcases k with _ | k
  · simpa using mvpoly_poly_inj_le_lem_8 i
  · simpa [Polynomial.coeff_C] using mvpoly_poly_le_lem_90 (σ := Fin (card E.τ)) 1

def mvpolyPolyDef_62 (s : ℕ) (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (hτ : card E.τ ≤ s) (h_eq_hyp_1120 : F.Monic)
    (h_step_hyp_11026 : PolynomialRingsNs1488 s F)
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) :
    ArtinGaloisNs80 (s + 1) (fun o : Option E.τ => o.elim Y E.y) where
  dim := card E.τ
  base := mvpolyPolyDef_544 E
  prim := X none
  lead := 1
  eqn o := o.elim (F.map (mvpolyPolyDef_440 E)) fun j => Polynomial.X - Polynomial.C (X (equivFin E.τ j))
  minimal := F.map (mvpolyPolyDef_440 E)
  den := 1
  num o := o.elim Polynomial.X fun j => Polynomial.C (X (equivFin E.τ j))
  size := by
    have hF' : PolynomialRingsNs1488 (s + 1) (F.map (mvpolyPolyDef_440 E)) :=
      artin_galois_prop_of_mvpoly_poly_lem_438 (Nat.le_succ s) (artin_galois_prop_of_mvpoly_poly_lem_376 _ h_step_hyp_11026)
    have h1 : 1 ≤ s + 1 := by omega
    refine ⟨by omega, h1, fun k => mvpoly_poly_le_lem_296 h1 (mvpoly_poly_inj_le_lem_8 _),
      mvpoly_poly_le_lem_296 h1 (mvpoly_poly_inj_le_lem_8 _), fun o => ?_, hF', mvpoly_poly_le_lem_296 h1 ?_⟩
    · cases o with
      | none => exact ⟨hF', artin_galois_prop_of_mvpoly_poly_lem_438 h1 mvpoly_poly_nat_deg_eq_lem_20⟩
      | some j => exact ⟨artin_galois_prop_of_mvpoly_poly_lem_438 h1 (mvpoly_poly_prop_lem_354 _), artin_galois_prop_of_mvpoly_poly_lem_438 h1 (mvpoly_poly_prop_lem_182 _)⟩
    · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  indep := by
    have h := E.indep.comp _ (equivFin E.τ).symm.injective
    convert h using 1
    funext k; simp [mvpolyPolyDef_544]
  val_fld_2552 := Nat.one_pos
  prop_fld_388 o := by
    cases o with
    | none => exact h_eq_hyp_1120.map _
    | some j => exact Polynomial.monic_X_sub_C _
  mvpoly_poly_mem_fld o := by
    rw [primePrimeDef, RingHom.mem_ker]
    erw [artin_galois_eq_of_mvpoly_poly_lem_36]
    cases o with
    | none =>
      simp only [Option.elim, one_smul, aeval_X]
      rw [artin_galois_eq_of_mvpoly_poly_lem_276]
      exact (hF F).mpr dvd_rfl
    | some j => simp [mvpolyPolyDef_822]
  val_fld_4892 := h_eq_hyp_1120.map _
  mvpoly_poly_fld_12 q := by
    rw [primePrimeDef, RingHom.mem_ker]
    erw [artin_galois_eq_of_mvpoly_poly_lem_36]
    simp only [aeval_X, Option.elim]
    exact artin_galois_iff_of_mvpoly_poly_lem_24 hF q
  den_ne_zero := one_ne_zero
  den_mul o := by
    cases o <;> simp [mvpolyPolyDef_544]

end Model


section Model
variable {E : ArtinGaloisNs758} {s : ℕ} {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K} (hτ : card E.τ ≤ s) (h_eq_hyp_1120 : F.Monic)
  (h_step_hyp_11026 : PolynomialRingsNs1488 s F)
  (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)

theorem artin_galois_lt_lem_812 : (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).artinGaloisDef_538 = mvpolyPolyDef_822 E := by
  funext k; simp [ArtinGaloisNs80.artinGaloisDef_538, mvpolyPolyDef_62, mvpolyPolyDef_544, mvpolyPolyDef_822] <;> rfl

theorem deriv_nat_deg_eq_lem_8 : (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).artinGaloisDef_148 = Y := by
  simp [ArtinGaloisNs80.artinGaloisDef_148, mvpolyPolyDef_62]

theorem deriv_nat_deg_eq_lem_2 :
    (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).matrix_linear_eq_lem_10600 = mvpolyPolyDef_440 E (F.resultant F.derivative F.natDegree (F.natDegree - 1)) := by
  show (F.map (mvpolyPolyDef_440 E)).resultant (F.map (mvpolyPolyDef_440 E)).derivative (F.map (mvpolyPolyDef_440 E)).natDegree
    ((F.map (mvpolyPolyDef_440 E)).natDegree - 1) = _
  rw [Polynomial.derivative_map, h_eq_hyp_1120.natDegree_map, Polynomial.resultant_map_map]

end Model

section SchemesCurvesNs798
variable {E : ArtinGaloisNs758} {ι : Type} {w : ι → E.K} {g : ℕ} (M : ArtinGaloisNs80 g w)

attribute [local instance] ArtinGaloisNs80.mvpolyPolyDef_1236 ArtinGaloisNs80.mvpolyPolyDef_1294

theorem mvpoly_poly_nat_deg_eq_lem_24 (z : gen w) (hz : IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) (z : E.K)) :
    ∃ c : Fin M.minimal.natDegree → MvPolynomial (Fin M.dim) ℚ,
      aeval M.artinGaloisDef_538 (map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600) * z = ∑ j, aeval M.artinGaloisDef_538 (c j) * M.artinGaloisDef_148 ^ (j : ℕ) := by
  have h : map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600 • z ∈ Subalgebra.toSubmodule M.order :=
    M.linear_recurrence_mem_of_mvpoly_poly_lem_2 (M.mvpoly_poly_prop_lem_228 hz)
  rw [M.mvpoly_poly_submodule_eq_lem_8] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  have hd := M.mvpoly_poly_nat_deg_eq_lem
  refine ⟨fun j => c (Fin.cast hd.symm j), ?_⟩
  have hc' := congrArg (fun v : gen w => (v : E.K)) hc
  simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, M.mvpoly_poly_eq_lem_24,
    PowerBasis.coe_basis, M.mvpoly_poly_eq_lem_2, IntermediateField.coe_pow, M.artin_galois_eq_lem_8714] at hc'
  rw [← hc']
  exact Fintype.sum_equiv (finCongr hd) _ _ fun j => rfl

end SchemesCurvesNs798

section h_step_hyp_15162
variable {σ : Type}

theorem artin_galois_mem_of_mvpoly_poly_lem_112 {K : Type} [Field K] [CharZero K] (u : σ → K) (p : MvPolynomial σ ℚ) : aeval u p ∈ gen u :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)

theorem artin_galois_eq_of_mvpoly_poly_lem_382 {K : Type} [Field K] [CharZero K] (u : σ → K) {d : MvPolynomial σ ℤ}
    {c : MvPolynomial σ ℚ} {N : ℕ} (h : map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c) :
    aeval u d = N * aeval u c := by
  rw [← aeval_map_algebraMap ℚ, h, map_mul, map_natCast]

theorem poly_sum_prop_of_mvpoly_lem_8 {g m : ℕ} (D : Fin m → MvPolynomial σ ℤ) (hD : ∀ j, Bounded2 g (D j))
    (hm : m ≤ g) : PolynomialRingsNs1488 g (∑ j, Polynomial.C (D j) * Polynomial.X ^ (j : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega), fun k => ?_⟩
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'.symm))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    exact hD _
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h' => hk (by rw [h']; exact b.2)]
    exact mvpoly_poly_le_lem_90 g

theorem artin_galois_prop_of_mvpoly_poly_lem_396 {g g' : ℕ} (W : Polynomial (MvPolynomial σ ℤ)) (n : ℕ) (hW : PolynomialRingsNs1488 g W)
    (hn : ∀ k ≤ W.natDegree, n ^ k ≤ 2 ^ g') : PolynomialRingsNs1488 (g + g') (W.scaleRoots (C (n : ℤ))) := by
  refine ⟨(Polynomial.natDegree_scaleRoots W _).le.trans (hW.1.trans (Nat.le_add_right g g')), fun k => ?_⟩
  rw [Polynomial.coeff_scaleRoots, ← map_pow]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hW.2 k) (mvpoly_poly_tot_deg_le_lem_60 _ (by rw [← Nat.cast_pow, Int.natAbs_natCast]; exact hn _ (Nat.sub_le _ _)))

end h_step_hyp_15162

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54.ArtinGaloisGaussNs2
