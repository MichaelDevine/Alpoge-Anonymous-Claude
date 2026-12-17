module

public import Proofs.MvPolynomial.MvpolyPolyCard
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly67
public import Proofs.MvPolynomial.MvpolyPolyFinrankEq
public import Proofs.MvPolynomial.MvpolyPolyMatrix18
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly8

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268.AuxNs5278

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype aux_sym_5167.AuxNs2876 AuxNs523

section Gauss
variable {σ : Type}

theorem mvpoly_alg_hom_lt_lem_4 (n : ℕ) : ∀ (q b d : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ),
    map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b → map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c →
    0 < n → (∀ k, 0 < k → k < n → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c) → ∀ m, (n : ℤ) ∣ q.coeff m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q b d c hqc hd hn aux_sym_2099 m
  by_cases h1 : n = 1
  · subst h1; simp
  have hp : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨n', hn'⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac with h_step_493
  have h_step_16502 : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, mul_zero] at hn'; omega
    · exact h
  have h_step_53219 : n' < n := by rw [hn']; nlinarith [hp.two_le]
  haveI := Fact.mk hp
  have hinj : Function.Injective (map (algebraMap ℤ ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :=
    MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  have h_step_8192 : q * d = (n : MvPolynomial σ ℤ) * b := hinj (by
    rw [map_mul, map_mul, hd, map_natCast, ← hqc]; ring)
  have hφ : ∀ r' : ℤ, Int.castRingHom (ZMod p) r' = 0 ↔ (p : ℤ) ∣ r' := fun r' => by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r' p
  have aux_sym_8200 : map (Int.castRingHom (ZMod p)) q * map (Int.castRingHom (ZMod p)) d = 0 := by
    have hp0 : ((p : MvPolynomial σ (ZMod p))) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial σ (ZMod p)), ZMod.natCast_self, map_zero]
    rw [← map_mul, h_step_8192, map_mul, map_natCast, hn', Nat.cast_mul, hp0, zero_mul, zero_mul]
  have h_step_20161 : map (algebraMap ℤ ℚ) (C (p : ℤ) : MvPolynomial σ ℤ) = (p : MvPolynomial σ ℚ) := by simp
  rcases mul_eq_zero.mp aux_sym_8200 with aux_sym_2439 | aux_sym_6653
  · obtain ⟨q', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ q).mpr aux_sym_2439
    have hc' : map (algebraMap ℤ ℚ) q' * ((p : MvPolynomial σ ℚ) * c) = map (algebraMap ℤ ℚ) b := by
      rw [← hqc, map_mul, h_step_20161]; ring
    have hd' : map (algebraMap ℤ ℚ) d = (n' : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      rw [hd, hn', Nat.cast_mul]; ring
    have h_step_48220 : ∀ k, 0 < k → k < n' → ∀ d' : MvPolynomial σ ℤ,
        map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      intro k hk aux_sym_11025 d' h
      exact aux_sym_2099 (k * p) (Nat.mul_pos hk hp.pos) (by rw [hn']; nlinarith [hp.pos]) d'
        (by rw [h, Nat.cast_mul]; ring)
    have := ih n' h_step_53219 q' b d _ hc' hd' h_step_16502 h_step_48220 m
    rw [coeff_C_mul, hn', Nat.cast_mul]
    exact mul_dvd_mul_left _ this
  · obtain ⟨d', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ d).mpr aux_sym_6653
    refine absurd ?_ (aux_sym_2099 n' h_step_16502 h_step_53219 d')
    have hp0 : (p : MvPolynomial σ ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [← h_step_20161, ← map_mul, hd, hn', Nat.cast_mul, h_step_20161]; ring

theorem mvpoly_lem_267 (q b : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ)
    (h : map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b) {m : σ →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (q.coeff m).natAbs ∧
      ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c := by
    obtain ⟨N, hN, d, hd⟩ := mvpoly_alg_hom_ne_zero_lem_3 c
    exact ⟨N, Nat.pos_of_ne_zero hN, d, hd⟩
  obtain ⟨hn, d, hd⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ k, 0 < k → k < Nat.find hex → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c :=
    fun k hk aux_sym_11025 d' h' => Nat.find_min hex aux_sym_11025 ⟨hk, d', h'⟩
  have hdvd := mvpoly_alg_hom_lt_lem_4 (Nat.find hex) q b d c h hd hn aux_sym_2099 m
  refine ⟨Nat.find hex, hn, Nat.le_of_dvd (Int.natAbs_pos.mpr hm) ?_, d, hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hdvd

end Gauss

section AuxNs6858
variable {σ τ : Type}

theorem aux_sym_10023 {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 h f

theorem of_mvpoly_poly_lem_100 {g : ℕ} (f : σ → τ) {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 g q) :
    AuxNs4315 g (q.map (rename f).toRingHom) :=
  ⟨(Polynomial.natDegree_map_le).trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact aux_sym_10023 f (h.2 k)⟩

end AuxNs6858

private theorem of_subalgebra_lem_24 {K : Type} [Field K] {k k' : Type} [CommRing k] [CommRing k']
    [Algebra k K] [Algebra k' K] (A : Subalgebra k K) (B : Subalgebra k' K) (hAB : ∀ z ∈ A, z ∈ B)
    {x : K} (h : IsIntegral A x) : IsIntegral B x := by
  let φ : A →+* B :=
    { toFun := fun z => ⟨z, hAB z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem aux_lem_2606 {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) {x : K}
    (h : IsIntegral (subalgebraDef_35 u) x) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x :=
  of_subalgebra_lem_24 _ _ (fun z hz => by
    have hle : subalgebraDef_35 u ≤ (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hz) h

section Model
variable (E : AuxNs1828)

def auxDef_7830 : Fin (card E.τ) → E.K := E.y ∘ (equivFin E.τ).symm

def mvpolyRingHomCardDef : MvPolynomial E.τ ℤ →+* MvPolynomial (Fin (card E.τ)) ℤ := (rename (equivFin E.τ)).toRingHom

def mvpolyRingHomCardDef_2 : MvPolynomial (Fin (card E.τ)) ℤ →+* MvPolynomial E.τ ℤ := (rename (equivFin E.τ).symm).toRingHom

variable {E}

theorem aeval_eq_of_mvpoly_lem_129 (p : MvPolynomial E.τ ℤ) : aeval (auxDef_7830 E) (mvpolyRingHomCardDef E p) = aeval E.y p := by
  have h : auxDef_7830 E ∘ equivFin E.τ = E.y := by funext i; simp [auxDef_7830]
  simp only [mvpolyRingHomCardDef, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h]

theorem aeval_eq_of_mvpoly_card_lem (p : MvPolynomial (Fin (card E.τ)) ℤ) : aeval E.y (mvpolyRingHomCardDef_2 E p) = aeval (auxDef_7830 E) p := by
  simp only [mvpolyRingHomCardDef_2, auxDef_7830, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]

theorem aeval_eval_eq_of_mvpoly_lem_12 (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) (v : E.K) :
    (q.map (mvpolyRingHomCardDef_2 E)).eval₂ (aeval E.y).toRingHom v = q.eval₂ (aeval (auxDef_7830 E)).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aeval_eq_of_mvpoly_card_lem p

theorem aeval_eval_eq_of_mvpoly_lem_54 (q : Polynomial (MvPolynomial E.τ ℤ)) (v : E.K) :
    (q.map (mvpolyRingHomCardDef E)).eval₂ (aeval (auxDef_7830 E)).toRingHom v = q.eval₂ (aeval E.y).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aeval_eq_of_mvpoly_lem_129 p

theorem eq_of_mvpoly_lem_72 (p : MvPolynomial E.τ ℤ) : mvpolyRingHomCardDef_2 E (mvpolyRingHomCardDef E p) = p := by
  simp [mvpolyRingHomCardDef_2, mvpolyRingHomCardDef, rename_rename]

theorem eq_of_mvpoly_card_lem (p : MvPolynomial (Fin (card E.τ)) ℤ) : mvpolyRingHomCardDef E (mvpolyRingHomCardDef_2 E p) = p := by
  simp [mvpolyRingHomCardDef_2, mvpolyRingHomCardDef, rename_rename]

theorem eq_of_mvpoly_poly_lem_54 (q : Polynomial (MvPolynomial E.τ ℤ)) : (q.map (mvpolyRingHomCardDef E)).map (mvpolyRingHomCardDef_2 E) = q := by
  rw [Polynomial.map_map, show (mvpolyRingHomCardDef_2 E).comp (mvpolyRingHomCardDef E) = RingHom.id _ from RingHom.ext eq_of_mvpoly_lem_72,
    Polynomial.map_id]

theorem eq_of_mvpoly_poly_lem_21 (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    (q.map (mvpolyRingHomCardDef_2 E)).map (mvpolyRingHomCardDef E) = q := by
  rw [Polynomial.map_map, show (mvpolyRingHomCardDef E).comp (mvpolyRingHomCardDef_2 E) = RingHom.id _ from RingHom.ext eq_of_mvpoly_card_lem,
    Polynomial.map_id]

theorem aeval_eval_iff_of_mvpoly_lem {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K}
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)
    (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    q.eval₂ (aeval (auxDef_7830 E)).toRingHom Y = 0 ↔ F.map (mvpolyRingHomCardDef E) ∣ q := by
  rw [← aeval_eval_eq_of_mvpoly_lem_12, hF]
  constructor
  · intro h
    have := Polynomial.map_dvd (mvpolyRingHomCardDef E) h
    rwa [eq_of_mvpoly_poly_lem_21] at this
  · intro h
    have := Polynomial.map_dvd (mvpolyRingHomCardDef_2 E) h
    rwa [eq_of_mvpoly_poly_lem_54] at this

def mvpolyCardOptionDef (E : AuxNs1828) : Fin (card E.τ) → MvPolynomial (Option E.τ) ℤ :=
  fun k => X (some ((equivFin E.τ).symm k))

theorem option_aeval_of_mvpoly_lem_3 (Y : E.K) (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ))
    (v : MvPolynomial (Option E.τ) ℤ) :
    aeval (fun o : Option E.τ => o.elim Y E.y) (q.eval₂ (aeval (mvpolyCardOptionDef E)).toRingHom v) =
      q.eval₂ (aeval (auxDef_7830 E)).toRingHom (aeval (fun o : Option E.τ => o.elim Y E.y) v) := by
  have h := Polynomial.hom_eval₂ q (aeval (R := ℤ) (mvpolyCardOptionDef E)).toRingHom
    (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom v
  have hc : (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom.comp
      (aeval (R := ℤ) (mvpolyCardOptionDef E)).toRingHom = (aeval (R := ℤ) (auxDef_7830 E)).toRingHom := by
    have h2 := MvPolynomial.comp_aeval (R := ℤ) (f := mvpolyCardOptionDef E)
      (φ := aeval (R := ℤ) fun o : Option E.τ => o.elim Y E.y)
    have h3 : (fun i => aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y) (mvpolyCardOptionDef E i)) = auxDef_7830 E := by
      funext i; simp [mvpolyCardOptionDef, auxDef_7830]
    rw [h3] at h2
    exact congrArg AlgHom.toRingHom h2
  rw [hc] at h
  exact h

end Model


section Model
variable {E : AuxNs1828}

theorem poly_lem_150 (i : Fin (card E.τ)) :
    AuxNs4315 1 (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using (aux_lem_31905 (Fin (card E.τ)) (Fin (card E.τ)) 1 1 (X i : MvPolynomial (Fin (card E.τ)) ℤ) 0).2.2.2.2.1 (mvpoly_lem_226 i)
  · simpa using mvpoly_lem_66 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_lem_83 (σ := Fin (card E.τ)) 1

theorem mvpoly_poly_lem_39 : AuxNs4315 1 (Polynomial.X : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using mvpoly_lem_83 (σ := Fin (card E.τ)) 1
  · simpa using mvpoly_lem_66 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X] using mvpoly_lem_83 (σ := Fin (card E.τ)) 1

theorem mvpoly_poly_lem_34 (i : Fin (card E.τ)) :
    AuxNs4315 1 (Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨by simp, fun k => ?_⟩
  rcases k with _ | k
  · simpa using mvpoly_lem_226 i
  · simpa [Polynomial.coeff_C] using mvpoly_lem_83 (σ := Fin (card E.τ)) 1

def auxDef_417 (s : ℕ) (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (hτ : card E.τ ≤ s) (h_step_6425 : F.Monic)
    (h_step_9688 : AuxNs4315 s F)
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) :
    AuxNs400 (s + 1) (fun o : Option E.τ => o.elim Y E.y) where
  dim := card E.τ
  base := mvpolyCardOptionDef E
  prim := X none
  lead := 1
  eqn o := o.elim (F.map (mvpolyRingHomCardDef E)) fun j => Polynomial.X - Polynomial.C (X (equivFin E.τ j))
  minimal := F.map (mvpolyRingHomCardDef E)
  den := 1
  num o := o.elim Polynomial.X fun j => Polynomial.C (X (equivFin E.τ j))
  size := by
    have hF' : AuxNs4315 (s + 1) (F.map (mvpolyRingHomCardDef E)) :=
      of_mvpoly_poly_lem_116 (Nat.le_succ s) (of_mvpoly_poly_lem_100 _ h_step_9688)
    have h1 : 1 ≤ s + 1 := by omega
    refine ⟨by omega, h1, fun k => aux_lem_27466 h1 (mvpoly_lem_226 _),
      aux_lem_27466 h1 (mvpoly_lem_226 _), fun o => ?_, hF', aux_lem_27466 h1 ?_⟩
    · cases o with
      | none => exact ⟨hF', of_mvpoly_poly_lem_116 h1 mvpoly_poly_lem_39⟩
      | some j => exact ⟨of_mvpoly_poly_lem_116 h1 (poly_lem_150 _), of_mvpoly_poly_lem_116 h1 (mvpoly_poly_lem_34 _)⟩
    · simpa using mvpoly_lem_66 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  indep := by
    have h := E.indep.comp _ (equivFin E.τ).symm.injective
    convert h using 1
    funext k; simp [mvpolyCardOptionDef]
  fld_1134 := Nat.one_pos
  poly_fld_4 o := by
    cases o with
    | none => exact h_step_6425.map _
    | some j => exact Polynomial.monic_X_sub_C _
  aeval_eval_fld_3 o := by
    rw [aux_decl_31, RingHom.mem_ker]
    erw [option_aeval_of_mvpoly_lem_3]
    cases o with
    | none =>
      simp only [Option.elim, one_smul, aeval_X]
      rw [aeval_eval_eq_of_mvpoly_lem_54]
      exact (hF F).mpr dvd_rfl
    | some j => simp [auxDef_7830]
  poly_fld_13 := h_step_6425.map _
  mvpoly_poly_fld q := by
    rw [aux_decl_31, RingHom.mem_ker]
    erw [option_aeval_of_mvpoly_lem_3]
    simp only [aeval_X, Option.elim]
    exact aeval_eval_iff_of_mvpoly_lem hF q
  den_ne_zero := one_ne_zero
  den_mul o := by
    cases o <;> simp [mvpolyCardOptionDef]

end Model


section Model
variable {E : AuxNs1828} {s : ℕ} {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K} (hτ : card E.τ ≤ s) (h_step_6425 : F.Monic)
  (h_step_9688 : AuxNs4315 s F)
  (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)

theorem aux_eq_lem_14615 : (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).auxDef_4476 = auxDef_7830 E := by
  funext k; simp [AuxNs400.auxDef_4476, auxDef_417, mvpolyCardOptionDef, auxDef_7830] <;> rfl

theorem aux_eq_lem_3279 : (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).aevalDef_3 = Y := by
  simp [AuxNs400.aevalDef_3, auxDef_417]

theorem poly_eq_lem_9 :
    (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).aux_sym_8326 = mvpolyRingHomCardDef E (F.resultant F.derivative F.natDegree (F.natDegree - 1)) := by
  show (F.map (mvpolyRingHomCardDef E)).resultant (F.map (mvpolyRingHomCardDef E)).derivative (F.map (mvpolyRingHomCardDef E)).natDegree
    ((F.map (mvpolyRingHomCardDef E)).natDegree - 1) = _
  rw [Polynomial.derivative_map, h_step_6425.natDegree_map, Polynomial.resultant_map_map]

end Model

section AuxNs5668
variable {E : AuxNs1828} {ι : Type} {w : ι → E.K} {g : ℕ} (M : AuxNs400 g w)

attribute [local instance] AuxNs400.mvpolyAevalDef_96 AuxNs400.mvpolyLocalizationDef_7

theorem mvpoly_poly_eq_lem_50 (z : gen w) (hz : IsIntegral (subalgebraDef_35 M.auxDef_4476) (z : E.K)) :
    ∃ c : Fin M.minimal.natDegree → MvPolynomial (Fin M.dim) ℚ,
      aeval M.auxDef_4476 (map (algebraMap ℤ ℚ) M.aux_sym_8326) * z = ∑ j, aeval M.auxDef_4476 (c j) * M.aevalDef_3 ^ (j : ℕ) := by
  have h : map (algebraMap ℤ ℚ) M.aux_sym_8326 • z ∈ Subalgebra.toSubmodule M.order :=
    M.alg_hom_mem_of_mvpoly_lem_2 (M.mvpoly_lem_184 hz)
  rw [M.mvpoly_submodule_lem_2] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  have hd := M.poly_eq_lem
  refine ⟨fun j => c (Fin.cast hd.symm j), ?_⟩
  have hc' := congrArg (fun v : gen w => (v : E.K)) hc
  simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, M.alg_hom_aeval_eq_lem,
    PowerBasis.coe_basis, M.aux_eq_lem_39, IntermediateField.coe_pow, M.aux_eq_lem_13692] at hc'
  rw [← hc']
  exact Fintype.sum_equiv (finCongr hd) _ _ fun j => rfl

end AuxNs5668

section h_step_13393
variable {σ : Type}

theorem aeval_mem_lem_26 {K : Type} [Field K] [CharZero K] (u : σ → K) (p : MvPolynomial σ ℚ) : aeval u p ∈ gen u :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)

theorem aeval_eq_of_mvpoly_alg_hom_lem_22 {K : Type} [Field K] [CharZero K] (u : σ → K) {d : MvPolynomial σ ℤ}
    {c : MvPolynomial σ ℚ} {N : ℕ} (h : map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c) :
    aeval u d = N * aeval u c := by
  rw [← aeval_map_algebraMap ℚ, h, map_mul, map_natCast]

theorem poly_sum_of_mvpoly_lem_5 {g m : ℕ} (D : Fin m → MvPolynomial σ ℤ) (hD : ∀ j, aux_sym_388 g (D j))
    (hm : m ≤ g) : AuxNs4315 g (∑ j, Polynomial.C (D j) * Polynomial.X ^ (j : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega), fun k => ?_⟩
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'.symm))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    exact hD _
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h' => hk (by rw [h']; exact b.2)]
    exact mvpoly_lem_83 g

theorem of_mvpoly_poly_lem_110 {g g' : ℕ} (W : Polynomial (MvPolynomial σ ℤ)) (n : ℕ) (hW : AuxNs4315 g W)
    (hn : ∀ k ≤ W.natDegree, n ^ k ≤ 2 ^ g') : AuxNs4315 (g + g') (W.scaleRoots (C (n : ℤ))) := by
  refine ⟨(Polynomial.natDegree_scaleRoots W _).le.trans (hW.1.trans (Nat.le_add_right g g')), fun k => ?_⟩
  rw [Polynomial.coeff_scaleRoots, ← map_pow]
  exact aux_lem_8754 (hW.2 k) (mvpoly_lem_66 _ (by rw [← Nat.cast_pow, Int.natAbs_natCast]; exact hn _ (Nat.sub_le _ _)))

end h_step_13393

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268.AuxNs5278
