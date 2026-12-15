module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.PolynomialRings.PolynomialRingsLiftNsLiftPolynomialRingsLift

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
namespace PolynomialRingsMainNs

open Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsLiftNs
open scoped Nat

section Weighted
variable {σ k : Type*} [Field k]

def mvpolyPolySuppDef_28 (w : ℕ) : Polynomial (MvPolynomial σ k) →+* MvPolynomial (Option σ) k :=
  Polynomial.eval₂RingHom (MvPolynomial.rename some).toRingHom (MvPolynomial.X none ^ w)

theorem mvpoly_poly_supp_mem_lem_42 (w : ℕ) (P : Polynomial (MvPolynomial σ k)) :
    mvpolyPolySuppDef_28 w P = ∑ i ∈ P.support,
        MvPolynomial.rename some (P.coeff i) * MvPolynomial.X none ^ (w * i) := by
  simp [mvpolyPolySuppDef_28, Polynomial.eval₂_eq_sum, Polynomial.sum_def, pow_mul]

theorem coeff_eq_of_mvpoly_poly_lem_76 {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ) (m : σ →₀
    ℕ) :
    (mvpolyPolySuppDef_28 w P).coeff (m.mapDomain some + Finsupp.single none (w * j)) = (P.coeff j).coeff m :=
        by
  classical
  have hnone : ∀ u : σ →₀ ℕ, u.mapDomain some none = 0 := fun u =>
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [mvpoly_poly_supp_mem_lem_42, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', mul_one]
  rw [Finset.sum_eq_single j]
  · simp only [le_add_self, ↓reduceIte]
    rw [add_tsub_cancel_right,
      MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective _)]
  · intro i _ hij
    split_ifs with hle
    · apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      have h1 := congrArg (fun d : Option σ →₀ ℕ => d none) hu
      have h2 := hle none
      simp [hnone] at h1 h2
      exact absurd (Nat.eq_of_mul_eq_mul_left hw (by omega)) hij
    · rfl
  · intro hj
    rw [Polynomial.notMem_support_iff.1 hj]
    simp

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_18 {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ)
    (hj : P.coeff j ≠ 0) : (P.coeff j).totalDegree + w * j ≤ (mvpolyPolySuppDef_28 w P).totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (P.coeff j).support
    (MvPolynomial.support_nonempty.2 hj) (fun s => s.sum fun _ e => e)
  have hmem : m.mapDomain some + Finsupp.single none (w * j) ∈ (mvpolyPolySuppDef_28 w P).support := by
    rw [MvPolynomial.mem_support_iff, coeff_eq_of_mvpoly_poly_lem_76 hw]
    exact MvPolynomial.mem_support_iff.1 hm
  have := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  rw [MvPolynomial.totalDegree, hmax]
  exact this

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_48 {w : ℕ} (hw : 0 < w) {P : Polynomial (MvPolynomial σ k)} {j : ℕ} (hj :
    P.coeff j = 1) :
    mvpolyPolySuppDef_28 w P ≠ 0 := by
  intro h
  have := coeff_eq_of_mvpoly_poly_lem_76 hw P j 0
  rw [h, hj] at this
  simp at this

theorem tot_deg_le_of_mvpoly_poly_lem_308 {w c : ℕ} (P : Polynomial (MvPolynomial σ k))
    (h : ∀ i ≤ P.natDegree,
        (P.coeff i).totalDegree + w * i ≤ c) : (mvpolyPolySuppDef_28 w P).totalDegree ≤ c := by
  rw [mvpoly_poly_supp_mem_lem_42]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add
      (MvPolynomial.totalDegree_rename_le _ _)
    ?_).trans (h i (Polynomial.le_natDegree_of_mem_supp i hi)))
  rw [MvPolynomial.totalDegree_X_pow]

theorem coeff_nat_deg_le_of_mvpoly_poly_lem_2 {w : ℕ} (hw : 0 < w) {A B P : Polynomial (MvPolynomial σ k)} (hA :
    A.Monic)
    (hB : B.Monic) (hAB : A * B = P)
    (hP : ∀ i ≤ P.natDegree, (P.coeff i).totalDegree + w * i ≤ w * P.natDegree) (j : ℕ) :
    (A.coeff j).totalDegree ≤ w * A.natDegree := by
  have h_ne_zero_hyp_1368 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_48 (w := w) hw hA.coeff_natDegree
  have hB0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_48 (w := w) hw hB.coeff_natDegree
  have h_coeff_nat_deg_eq_hyp := coeff_tot_deg_le_of_mvpoly_poly_lem_18 hw A _ (by rw [hA.coeff_natDegree]; exact one_ne_zero)
  have h_coeff_nat_deg_eq_hyp_2 := coeff_tot_deg_le_of_mvpoly_poly_lem_18 hw B _ (by rw [hB.coeff_natDegree]; exact one_ne_zero)
  rw [hA.coeff_natDegree, MvPolynomial.totalDegree_one] at h_coeff_nat_deg_eq_hyp
  rw [hB.coeff_natDegree, MvPolynomial.totalDegree_one] at h_coeff_nat_deg_eq_hyp_2
  have h_val_hyp_196 := tot_deg_le_of_mvpoly_poly_lem_308 (w := w) P hP
  rw [← hAB, map_mul, MvPolynomial.totalDegree_mul_of_isDomain h_ne_zero_hyp_1368 hB0, hA.natDegree_mul hB] at h_val_hyp_196
  have h_not_hyp_8 : (mvpolyPolySuppDef_28 w A).totalDegree ≤ w * A.natDegree := by nlinarith
  by_cases hj : A.coeff j = 0
  · rw [hj, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) ((coeff_tot_deg_le_of_mvpoly_poly_lem_18 hw A j hj).trans h_not_hyp_8)

end Weighted

section IsSumExistsPred46
variable {R : Type*} [CommRing R] [IsDomain R]

theorem poly_nat_deg_eq_zero_of_irred_lem {P : Polynomial R} (hP : P.Monic) (h : ¬Irreducible P) :
    ∃ A B : Polynomial R, A.Monic ∧ B.Monic ∧ A * B = P ∧
      ((0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) := by
  rw [hP.irreducible_iff_natDegree] at h
  push Not at h
  by_cases h1 : P = 1
  · exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by rw [h1, mul_one], Or.inr (by simp)⟩
  · obtain ⟨A, B, hA, hB, hAB, h_ne_zero_hyp_1368, hB0⟩ := h h1
    exact ⟨A, B, hA, hB, hAB, Or.inl ⟨Nat.pos_of_ne_zero h_ne_zero_hyp_1368, Nat.pos_of_ne_zero hB0⟩⟩

theorem irred_not_of_poly_nat_deg_lem {P A B : Polynomial R} (hA : A.Monic) (hB : B.Monic) (hAB : A *
    B = P)
    (h : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) : ¬Irreducible P := by
  have hP : P.Monic := hAB ▸ hA.mul hB
  rw [hP.irreducible_iff_natDegree]
  rintro ⟨h1, h2⟩
  rcases h with ⟨ha, hb⟩ | h
  · rcases h2 A B hA hB hAB with h | h <;> omega
  · exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hP (by rw [← hAB, hA.natDegree_mul hB, h]))

end IsSumExistsPred46

section ArtinGaloisNs1996
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {D : ℕ}

def mono (e : σ → Fin (D + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => (e s : ℕ)

omit [DecidableEq σ] in
theorem mvpoly_poly_inj_le_lem_2 : Function.Injective (mono : (σ → Fin (D + 1)) → σ →₀ ℕ) := fun e e' h =>
  funext fun s => Fin.ext (by simpa [mono] using congrArg (fun d : σ →₀ ℕ => d s) h)

theorem mvpoly_poly_coeff_eq_lem_130 {T : Type*} [CommRing T] (P : MvPolynomial σ T) (hP : P.totalDegree ≤ D) :
    ∑ e : σ → Fin (D + 1), MvPolynomial.monomial (mono e) (P.coeff (mono e)) = P := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : ∀ s, m s ≤ D
  · have h_step_hyp_3144 : mono (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1))) = m := by
      ext s; simp [mono]
    rw [Finset.sum_eq_single (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1)))]
    · rw [h_step_hyp_3144]; simp
    · intro e _ he
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (mvpoly_poly_inj_le_lem_2 (h.trans h_step_hyp_3144.symm)) he
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hm
    obtain ⟨s, hs⟩ := hm
    have h0 : P.coeff m = 0 := by
      by_contra h
      have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
      have h2 : m s ≤ m.sum fun _ e => e := by
        by_cases polynomial_rings_eq_of_mvpoly_poly_lem_560 : s ∈ m.support
        · exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) polynomial_rings_eq_of_mvpoly_poly_lem_560
        · rw [Finsupp.notMem_support_iff.1 polynomial_rings_eq_of_mvpoly_poly_lem_560]; exact Nat.zero_le _
      omega
    rw [h0]
    exact Finset.sum_eq_zero fun e _ => by split_ifs with h <;> simp [h, h0]

def generic {T : Type*} [CommRing T] (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → T) :
    Polynomial (MvPolynomial σ T) :=
  Polynomial.X ^ d + ∑ j : Fin d,
    Polynomial.C (∑ e : σ → Fin (D + 1),
        MvPolynomial.monomial (mono e) (c j e)) * Polynomial.X ^ (j : ℕ)

theorem mvpoly_poly_eq_lem_230 {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (d : ℕ)
    (c : Fin d → (σ → Fin (D + 1)) → T) :
    (generic d c).map (MvPolynomial.map f) = generic d fun j e => f (c j e) := by
  simp [generic, Polynomial.map_sum, MvPolynomial.map_monomial]

theorem nat_deg_eq_lem_122 {T : Type*} [CommRing T] [Nontrivial T] (d : ℕ) (c : Fin d → (σ → Fin (D +
    1)) → T) :
    (generic d c).Monic ∧ (generic d c).natDegree = d := by
  have hlt := Polynomial.degree_sum_fin_lt fun j : Fin d => ∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (c j e)
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [generic, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1376 {T : Type*} [CommRing T] {A : Polynomial (MvPolynomial σ T)} (hA : A.Monic)
    (hD : ∀ j, (A.coeff j).totalDegree ≤ D) :
    A = generic (D := D) A.natDegree fun j e => (A.coeff j).coeff (mono e) := by
  conv_lhs => rw [hA.as_sum]
  rw [generic, Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (∑ e : σ → Fin (D + 1),
    MvPolynomial.monomial (mono e) ((A.coeff j).coeff (mono e))) * Polynomial.X ^ j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mvpoly_poly_coeff_eq_lem_130 _ (hD j)]

end ArtinGaloisNs1996

abbrev spec (σ : Type*) {k : Type*} [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+*
    MvPolynomial σ k :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C ω) (MvPolynomial.X : σ →
      MvPolynomial σ k)).toRingHom

section System
variable (σ : Type) [Fintype σ] [DecidableEq σ] (D a b : ℕ)

abbrev MvpolyPolyStruct332 : Type := Option ((Fin a × (σ → Fin (D + 1))) ⊕ (Fin b × (σ → Fin (D + 1))))

def mvpolyPolyDef_412 : Polynomial (MvPolynomial σ (MvPolynomial (MvpolyPolyStruct332 σ D a b) ℤ)) :=
  generic a fun j e => MvPolynomial.X (some (Sum.inl (j, e)))

def mvpolyPolyDef_1286 : Polynomial (MvPolynomial σ (MvPolynomial (MvpolyPolyStruct332 σ D a b) ℤ)) :=
  generic b fun j e => MvPolynomial.X (some (Sum.inr (j, e)))

variable {σ D a b}

abbrev mvpolyPolyDef_1156 : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ (MvPolynomial (MvpolyPolyStruct332 σ D a b) ℤ) :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C (MvPolynomial.X none))
      MvPolynomial.X).toRingHom

def defect (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Polynomial (MvPolynomial σ (MvPolynomial
    (MvpolyPolyStruct332 σ D a b) ℤ)) :=
  W.map mvpolyPolyDef_1156 - mvpolyPolyDef_412 σ D a b * mvpolyPolyDef_1286 σ D a b

def mvpolyPolyDef_754 (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Finset (Σ _ : ℕ, σ →₀ ℕ) :=
  let Δ := defect (D := D) (a := a) (b := b) W
  Δ.support.sigma fun i => (Δ.coeff i).support

def eqns (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    Option (mvpolyPolyDef_754 (D := D) (a := a) (b := b) W) → MvPolynomial (MvpolyPolyStruct332 σ D a b) ℤ
  | none => Polynomial.aeval (MvPolynomial.X none) Φ
  | some x => ((defect W).coeff x.1.1).coeff x.1.2

theorem mvpoly_poly_iff_lem_162 {L : Type*} [CommRing L] (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial
    (Option σ) ℤ))
    (y : MvpolyPolyStruct332 σ D a b → L) :
    (∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0) ↔ Polynomial.aeval (y none) Φ = 0 ∧
      W.map (spec σ (y none)) = generic a (fun j e => y (some (Sum.inl (j, e)))) *
        generic b (fun j e => y (some (Sum.inr (j, e)))) := by
  classical
  set P := generic (D := D) a (fun j e => y (some (Sum.inl (j, e)))) *
    generic (D := D) b (fun j e => y (some (Sum.inr (j, e))))
  have mvpoly_poly_coeff_eq_lem_106 : (defect (D := D) (a := a) (b := b) W).map (MvPolynomial.map (MvPolynomial.aeval
      y).toRingHom) =
      W.map (spec σ (y none)) - P := by
    have e : (MvPolynomial.map (MvPolynomial.aeval y).toRingHom).comp mvpolyPolyDef_1156 = spec σ (y none) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun o => by cases o <;> simp)
    rw [defect, Polynomial.map_sub, Polynomial.map_mul, mvpolyPolyDef_412, mvpolyPolyDef_1286, mvpoly_poly_eq_lem_230, mvpoly_poly_eq_lem_230,
      Polynomial.map_map, e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, P]
  have h_step_hyp_40776 : ∀ i m,
      MvPolynomial.aeval y (((defect (D := D) (a := a) (b := b) W).coeff i).coeff m) =
      ((W.map (spec σ (y none)) - P).coeff i).coeff m := by
    intro i m
    rw [← mvpoly_poly_coeff_eq_lem_106, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  have hΦ : MvPolynomial.aeval y (eqns (D := D) (a := a) (b := b) Φ W none) = Polynomial.aeval (y
      none) Φ := by
    change MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X none) Φ) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  constructor
  · intro h
    refine ⟨hΦ ▸ h none, ?_⟩
    rw [← sub_eq_zero]
    ext i m
    suffices MvPolynomial.aeval y (((defect (D := D) (a := a) (b := b) W).coeff i).coeff m) = 0 by
      rw [h_step_hyp_40776] at this; simpa using this
    by_cases hx : (⟨i, m⟩ : Σ _ : ℕ, σ →₀ ℕ) ∈ mvpolyPolyDef_754 (D := D) (a := a) (b := b) W
    · exact h (some ⟨_, hx⟩)
    · have h0 : ((defect (D := D) (a := a) (b := b) W).coeff i).coeff m = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        apply hx
        rw [mvpolyPolyDef_754, Finset.mem_sigma]
        exact ⟨Polynomial.mem_support_iff.2 fun h => coeff_ne_zero_of_val_lem (by rw [h]; simp),
            MvPolynomial.mem_support_iff.2 coeff_ne_zero_of_val_lem⟩
      rw [h0, map_zero]
  · rintro ⟨h1, h2⟩ (_ | ⟨⟨i, m⟩, _⟩)
    · rw [hΦ, h1]
    · change MvPolynomial.aeval y (((defect W).coeff i).coeff m) = 0
      rw [h_step_hyp_40776, h2, sub_self]
      simp

end System

section ConvexMeasureNs2232
variable {σ : Type} {U : Type*}

theorem mvpoly_poly_supp_le_lem_76 (u : U) (P : MvPolynomial (Option σ) ℤ) :
    mvpolyPolySuppDef_6 (mvpolyPolySuppDef_6 Int.natAbs) (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      ∑ d ∈ P.support, (P.coeff d).natAbs := by
  have h1 := mvpoly_poly_tot_deg_eq_lem_4.matrix_linear_eq_lem_120 (σ := U)
  refine (h1.matrix_linear_eq_lem_120 (σ := σ)).mvpoly_poly_supp_le_lem_80 _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (mvpoly_poly_le_lem_128 h1.zero _).trans (mvpoly_poly_le_lem_38 rfl (by simp) u)
    | some s => exact mvpoly_poly_le_lem_38 h1.zero h1.one_le s
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact (mvpoly_poly_le_lem_128 h1.zero _).trans (mvpoly_poly_le_lem_128 rfl c)

theorem mvpoly_poly_tot_deg_le_lem_92 (u : U) (P : MvPolynomial (Option σ) ℤ) :
    polySuppCoeffDef MvPolynomial.totalDegree (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      P.totalDegree := by
  have d1 := mvpoly_poly_tot_deg_eq_lem_26 (R := ℤ) (σ := U)
  refine (d1.matrix_linear_eq_lem_120 (σ := σ)).mvpoly_poly_supp_le_lem_80 _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (mvpoly_poly_eq_zero_lem_214 d1.zero _).trans ((MvPolynomial.totalDegree_X u).le)
    | some s => exact (mvpoly_poly_le_lem_26 d1.zero d1.one s).trans (Nat.zero_le _)
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact Nat.le_zero.1 ((mvpoly_poly_eq_zero_lem_214 d1.zero _).trans (MvPolynomial.totalDegree_C c).le)

theorem mvpoly_poly_nat_deg_le_lem_8 {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    PolynomialRingsNs1488 g W) :
    polySuppCoeffDef_2 (mvpolyPolySuppDef_6 (mvpolyPolySuppDef_6 Int.natAbs)) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤
      (W.natDegree + 1) * 2 ^ g := by
  have h2 := (mvpoly_poly_tot_deg_eq_lem_4.matrix_linear_eq_lem_120 (σ := U)).matrix_linear_eq_lem_120 (σ := σ)
  rw [coeff_sum_mem_of_poly_supp_lem_2 h2.zero ((Polynomial.support_map_subset _ _).trans
    Polynomial.supp_subset_range_natDegree_succ)]
  calc _ ≤ ∑ i ∈ Finset.range (W.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => by
        rw [Polynomial.coeff_map]; exact (mvpoly_poly_supp_le_lem_76 u _).trans (hW.2 i).2
    _ = (W.natDegree + 1) * 2 ^ g := by simp

theorem mvpoly_poly_tot_deg_le_lem_56 {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    PolynomialRingsNs1488 g W) :
    mvpolyPolySuppDef_68 (polySuppCoeffDef MvPolynomial.totalDegree) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤ g := by
  have d2 := (mvpoly_poly_tot_deg_eq_lem_26 (R := ℤ) (σ := U)).matrix_linear_eq_lem_120 (σ := σ)
  refine (coeff_iff_of_poly_lem_4 d2.zero).2 fun i => ?_
  rw [Polynomial.coeff_map]
  exact (mvpoly_poly_tot_deg_le_lem_92 u _).trans (hW.2 i).1

variable [Fintype σ] [DecidableEq σ] {D : ℕ}

theorem polynomial_rings_prop_lem_1790 (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    polySuppCoeffDef_2 (mvpolyPolySuppDef_6 (mvpolyPolySuppDef_6 Int.natAbs)) (generic (D := D) d fun j e => (MvPolynomial.X (c j e) :
        MvPolynomial U ℤ)) ≤
      1 + d * (D + 1) ^ Fintype.card σ := by
  have h1 := mvpoly_poly_tot_deg_eq_lem_4.matrix_linear_eq_lem_120 (σ := U)
  have h2 := h1.matrix_linear_eq_lem_120 (σ := σ)
  have h3 := h2.witt_subspace_eq_of_mvpoly_poly_lem
  have h_le_hyp_15196 : ∀ n, polySuppCoeffDef_2 (mvpolyPolySuppDef_6 (mvpolyPolySuppDef_6 Int.natAbs))
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 1 := fun n =>
    (h3.artin_galois_le_of_nat_deg_lem _ n).trans (pow_le_one₀ (Nat.zero_le _) (poly_le_lem_4 h2.zero h2.one_le))
  have h_step_hyp_40776 : ∀ j, mvpolyPolySuppDef_6 (mvpolyPolySuppDef_6 Int.natAbs) (∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ (D + 1) ^
          Fintype.card σ := by
    intro j
    refine (h2.log_card_sum_le_lem_2 _ _).trans ?_
    calc _ ≤ ∑ _e : σ → Fin (D + 1), 1 := Finset.sum_le_sum fun e _ =>
          (mvpoly_poly_le_lem_152 h1.zero _ _).trans (mvpoly_poly_le_lem_38 rfl (by simp) _)
      _ = (D + 1) ^ Fintype.card σ := by simp
  rw [generic]
  refine (h3.add_le _ _).trans (Nat.add_le_add (h_le_hyp_15196 d) ((h3.log_card_sum_le_lem_2 _ _).trans ?_))
  calc _ ≤ ∑ _j : Fin d, (D + 1) ^ Fintype.card σ := Finset.sum_le_sum fun j _ =>
        (h3.mul_le _ _).trans ((Nat.mul_le_mul ((poly_eq_zero_lem_22 h2.zero _).trans (h_step_hyp_40776 j)) (h_le_hyp_15196
            _)).trans
          (by rw [mul_one]))
    _ = d * (D + 1) ^ Fintype.card σ := by simp

theorem mvpoly_poly_tot_deg_prop_lem_2 (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    mvpolyPolySuppDef_68 (polySuppCoeffDef MvPolynomial.totalDegree)
      (generic (D := D) d fun j e => (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ 1 := by
  have d1 := mvpoly_poly_tot_deg_eq_lem_26 (R := ℤ) (σ := U)
  have d2 := d1.matrix_linear_eq_lem_120 (σ := σ)
  have d3 := d2.witt_subspace_eq_of_mvpoly_poly_lem
  have h_le_hyp_15196 : ∀ n, mvpolyPolySuppDef_68 (polySuppCoeffDef MvPolynomial.totalDegree)
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 0 := fun n =>
    (d3.artin_galois_le_of_nat_deg_lem _ n).trans (by rw [Nat.le_zero.1 (poly_le_lem_30 d2.zero d2.one), mul_zero])
  rw [generic]
  refine (d3.add_le _ _).trans (max_le ((h_le_hyp_15196 d).trans (Nat.zero_le _)) (d3.log_card_sum_le_lem_2 _ _ fun j _ =>
      ?_))
  refine (d3.mul_le _ _).trans ?_
  rw [Nat.le_zero.1 (h_le_hyp_15196 _), Nat.add_zero]
  exact (poly_eq_zero_lem_16 d2.zero _).trans (d2.log_card_sum_le_lem_2 _ _ fun e _ =>
    (mvpoly_poly_le_lem_118 d1.zero _ _).trans (MvPolynomial.totalDegree_X _).le)

end ConvexMeasureNs2232

section h_step_hyp_1932
variable {σ : Type} [Fintype σ] [DecidableEq σ] {D a b : ℕ}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_640 {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : PolynomialRingsNs1488 g W) :
    polySuppCoeffDef_2 (mvpolyPolySuppDef_6 (mvpolyPolySuppDef_6 Int.natAbs)) (defect (D := D) (a := a) (b := b) W) ≤ (W.natDegree +
        1) * 2 ^ g +
      (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h3 := ((mvpoly_poly_tot_deg_eq_lem_4.matrix_linear_eq_lem_120 (σ := MvpolyPolyStruct332 σ D a b)).matrix_linear_eq_lem_120 (σ := σ)).witt_subspace_eq_of_mvpoly_poly_lem
  rw [defect]
  exact (h3.combinatorics_graph_le_lem_32 _ _).trans (Nat.add_le_add (mvpoly_poly_nat_deg_le_lem_8 _ W hW)
    ((h3.mul_le _ _).trans (Nat.mul_le_mul (polynomial_rings_prop_lem_1790 _ _) (polynomial_rings_prop_lem_1790 _ _))))

theorem mvpoly_poly_tot_deg_prop_lem {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : PolynomialRingsNs1488 g W) :
    mvpolyPolySuppDef_68 (polySuppCoeffDef MvPolynomial.totalDegree) (defect (D := D) (a := a) (b := b) W) ≤ g + 2 := by
  have d3 := ((mvpoly_poly_tot_deg_eq_lem_26 (R := ℤ) (σ := MvpolyPolyStruct332 σ D a b)).matrix_linear_eq_lem_120 (σ := σ)).witt_subspace_eq_of_mvpoly_poly_lem
  rw [defect]
  refine (d3.combinatorics_graph_le_lem_32 _ _).trans (max_le ((mvpoly_poly_tot_deg_le_lem_56 _ W hW).trans (Nat.le_add_right _ _)) ?_)
  exact (d3.mul_le _ _).trans ((Nat.add_le_add (mvpoly_poly_tot_deg_prop_lem_2 _ _) (mvpoly_poly_tot_deg_prop_lem_2 _ _)).trans (by
      omega))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_28 (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    (mvpolyPolyDef_754 (D := D) (a := a) (b := b) W).card ≤
      polySuppCoeffDef_2 (mvpolyPolySuppDef_6 (mvpolyPolySuppDef_6 Int.natAbs)) (defect (D := D) (a := a) (b := b) W) := by
  have hpos : ∀ x : MvPolynomial (MvpolyPolyStruct332 σ D a b) ℤ,
      x ≠ 0 → 1 ≤ mvpolyPolySuppDef_6 Int.natAbs x := fun x hx =>
    (Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hx)).trans_le
      (card_supp_le_of_mvpoly_poly_lem_36 (fun c hc => Int.natAbs_pos.2 hc) x)
  rw [mvpolyPolyDef_754, Finset.card_sigma, polySuppCoeffDef_2]
  exact Finset.sum_le_sum fun i _ => card_supp_le_of_mvpoly_poly_lem_36 hpos _

theorem polynomial_rings_prop_of_mvpoly_poly_lem_424 {g : ℕ} (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    PolynomialRingsNs1488 g W)
    (h_step_hyp_29972 : Φ.natDegree ≤ g) (h_cont_hyp_42 : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) (x) :
    (eqns (D := D) (a := a) (b := b) Φ W x).totalDegree ≤ g + 2 ∧
      mvpolyPolySuppDef_6 Int.natAbs (eqns (D := D) (a := a) (b := b) Φ W x) ≤ (g + 1) * 2 ^ g +
        (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h1 := mvpoly_poly_tot_deg_eq_lem_4.matrix_linear_eq_lem_120 (σ := MvpolyPolyStruct332 σ D a b)
  have d1 := mvpoly_poly_tot_deg_eq_lem_26 (R := ℤ) (σ := MvpolyPolyStruct332 σ D a b)
  have e : ∀ c : ℤ,
      algebraMap ℤ (MvPolynomial (MvpolyPolyStruct332 σ D a b) ℤ) c = MvPolynomial.C c := fun c => by
    rw [eq_intCast]; simp
  have hc : ∀ c : ℤ,
      mvpolyPolySuppDef_6 Int.natAbs (algebraMap ℤ (MvPolynomial (MvpolyPolyStruct332 σ D a b) ℤ) c) ≤ c.natAbs := fun c =>
      by
    rw [e]; exact mvpoly_poly_le_lem_128 rfl c
  rcases x with _ | ⟨⟨i, m⟩, _⟩
  · refine ⟨(d1.poly_coeff_nat_deg_le_lem_14 _ (MvPolynomial.totalDegree_X _).le (fun c => by
      rw [eq_intCast, show ((c : MvPolynomial (MvpolyPolyStruct332 σ D a b) ℤ)) = MvPolynomial.C c by simp,
        MvPolynomial.totalDegree_C]) Φ).trans (by omega), ?_⟩
    refine (h1.poly_coeff_nat_deg_le_lem_14 _ (mvpoly_poly_le_lem_38 rfl (by simp) _) hc Φ).trans (le_trans ?_
        (Nat.le_add_right _ _))
    calc _ ≤ ∑ _i ∈ Finset.range (Φ.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => h_cont_hyp_42 i
      _ = (Φ.natDegree + 1) * 2 ^ g := by simp
      _ ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  · have d2 := d1.matrix_linear_eq_lem_120 (σ := σ)
    have hn := hW.1
    refine ⟨le_trans ((coeff_iff_of_mvpoly_poly_lem_4 d1.zero).1 ((coeff_iff_of_poly_lem_4 d2.zero).1 (mvpoly_poly_tot_deg_prop_lem W hW) i)
        m) le_rfl, ?_⟩
    refine (coeff_le_of_mvpoly_poly_lem_54 h1.zero _ m).trans ((supp_coeff_le_of_poly_lem_8 h1.matrix_linear_eq_lem_120.zero _ i).trans ((polynomial_rings_prop_of_mvpoly_poly_lem_640 W
        hW).trans ?_))
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end h_step_hyp_1932

end PolynomialRingsMainNs
end Arithmetic2.ArtinGaloisNs1256
