module
public import Proofs.MvPolynomial.MvpolyPolyIdealEq2
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6193

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

section AuxNs6858
variable {σ τ : Type}

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ g g 0 0).2.1

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_lem_66 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 m h

theorem aux_lem_16499 {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.1 h

theorem aux_lem_33424 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) :=
  (aux_lem_31905 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem aux_sym_10023 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem aeval_of_mvpoly_lem_47 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) :=
  (aux_lem_31905 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

theorem of_mvpoly_poly_lem_7 {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : AuxNs4315 g p) (h : g ≤ g') :
    AuxNs4315 g' p :=
  ⟨hp.1.trans h, fun k => aux_sym_6714 h (hp.2 k)⟩

theorem poly_lem_107 {g : ℕ} {a : MvPolynomial σ ℤ} (h : aux_sym_388 g a) : AuxNs4315 g (Polynomial.C a) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h
  · exact mvpoly_lem_83 g

theorem poly_lem_150 {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    AuxNs4315 g (Polynomial.X - Polynomial.C (X i : MvPolynomial σ ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hg, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using aux_sym_6714 hg (aux_lem_16499 (mvpoly_lem_226 (σ := σ) i))
  · simpa using mvpoly_lem_66 (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega),
      sub_zero]
    exact mvpoly_lem_83 g

theorem aux_le_lem_1316 (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

end AuxNs6858

variable {n : ℕ}

theorem aux_lem_31890 {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {P : MvPolynomial (Fin (n + 2)) ℤ} (hP : aux_sym_388 g P) : aux_sym_388 (g + g * (2 * g + 1)) (shift ℤ c P) := by
  refine aeval_of_mvpoly_lem_47 hP _ fun i => ?_
  have h1 : aux_sym_388 (g + g) (X i : MvPolynomial (Fin (n + 2)) ℤ) := aux_sym_6714 (by omega) (mvpoly_lem_226 i)
  have h2 : aux_sym_388 (g + g) (C ((c i : ℤ) : ℤ) * X 0 : MvPolynomial (Fin (n + 2)) ℤ) :=
    aux_lem_8754 (mvpoly_lem_66 _ (by simpa using hc i)) (aux_sym_6714 hg (mvpoly_lem_226 0))
  have h3 := aux_lem_33424 h1 h2
  rwa [← two_mul] at h3

theorem of_mvpoly_poly_lem_57 {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} (hp : AuxNs4315 g p) :
    AuxNs4315 (g + g * (2 * g + 1)) (p.map (shift ℤ c).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_map]
    exact aux_lem_31890 hg c hc (hp.2 k)⟩

theorem iff_of_mvpoly_poly_lem (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {F P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} :
    F.map (shift ℤ c).toRingHom ∣ P ↔ F ∣ P.map (shift ℤ (-c)).toRingHom := by
  have h1 : ∀ Q, shift ℤ c (shift ℤ (-c) Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, alg_hom_eq_lem_53 c hc, AlgHom.id_apply]
  have h2 : ∀ Q, shift ℤ (-c) (shift ℤ c Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, alg_hom_eq_lem_184 c hc, AlgHom.id_apply]
  have e1 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ (-c)).toRingHom).map (shift ℤ c).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h1]
  have e2 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ c).toRingHom).map (shift ℤ (-c)).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h2]
  constructor
  · intro h
    have := Polynomial.map_dvd (shift ℤ (-c)).toRingHom h
    rwa [e2] at this
  · intro h
    have := Polynomial.map_dvd (shift ℤ c).toRingHom h
    rwa [e1] at this

theorem aeval_eval_eq_of_mvpoly_lem_67 {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S)
    (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (y : S) :
    P.eval₂ (aeval (move c t)).toRingHom y = (P.map (shift ℤ (-c)).toRingHom).eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun Q => by simp [aeval_eq_of_mvpoly_lem_142]

section Field
variable {L : Type} [Field L] [CharZero L]

theorem aeval_ne_zero_lem_27 {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) {P : MvPolynomial (Fin (n + 2)) ℤ}
    (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h0
  apply hP
  have h1 : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial (Fin (n + 2)) ℚ) := by
    rw [aeval_map_algebraMap, h0, map_zero]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective
  exact MvPolynomial.map_injective (f := algebraMap ℤ ℚ) hinj ((h h1).trans (map_zero _).symm)

theorem aux_lem_15691 (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) :
    AlgebraicIndependent ℚ (move c t) := by
  rw [algebraicIndependent_iff_injective_aeval] at h ⊢
  have e : (aeval (move c t) : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] L) = (aeval t).comp (shift ℚ (-c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aeval_eq_of_mvpoly_lem_142]
  rw [e]
  exact h.comp (aux_injective_lem_318 (R := ℚ) (-c) (by simp [hc]))

end Field

section Change
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

def auxDef_2799 (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) : Fin (n + 2) → β × α × α → ℤ :=
  fun j q => ℓ j q - c j * ℓ 0 q

theorem eq_of_option_lem_35 (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) {S : Type} [CommRing S]
    (x : Option ι → S) : aux_sym_4531 (auxDef_2799 c ℓ) ρ θ u x = move c (aux_sym_4531 ℓ ρ θ u x) := by
  funext j
  simp only [aux_sym_4531, auxDef_2799, move]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  funext q
  ring

def mvpolyPolyDef_10 (M : AuxNs400 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.aux_sym_1281 k).map (shift ℤ c).toRingHom) fun j => Polynomial.C (shift ℤ c M.Δ * X j)

def mvpolyPolyDef (M : AuxNs400 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.eqn k).map (shift ℤ c).toRingHom) fun j => Polynomial.X - Polynomial.C (X j)

def aux_sym_378 (M : AuxNs400 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (j : Fin (n + 2)) : MvPolynomial (Fin M.N) ℤ :=
  X (M.base j) - C (c j) * X (M.base 0)

def mvpolyDef_178 (M : AuxNs400 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (i : ℕ) : MvPolynomial (Fin (M.N + (n + 2))) ℤ :=
  if h : i < n + 2 then X (Fin.natAdd M.N ⟨i, h⟩) - rename (Fin.castAdd (n + 2)) (aux_sym_378 M c ⟨i, h⟩)
  else rename (Fin.castAdd (n + 2)) (M.rel (i - (n + 2)))

theorem aux_eq_lem_5531 (M : AuxNs400 s ρ w θ u v T n) (j : Fin (n + 2)) :
    M.aux_sym_42 (M.base j) = aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w) j := by
  have hΔ := aeval_ne_zero_lem_27 M.indep M.ne_zero.2.2.1
  rw [AuxNs400.aux_sym_42, M.aeval_eval_fld_4.1 j, mul_div_cancel_left₀ _ hΔ]

theorem aeval_eval_lem_2 (M : AuxNs400 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) :
    (fun k => (mvpolyPolyDef_10 M c k).eval₂ (aeval (aux_sym_4531 (auxDef_2799 c M.ℓ) ρ θ u (aux_sym_2772 T w))).toRingHom M.y /
      aeval (aux_sym_4531 (auxDef_2799 c M.ℓ) ρ θ u (aux_sym_2772 T w)) (shift ℤ c M.Δ)) =
      aux_sym_383 M.aux_sym_42 fun j => map (Int.castRingHom ℚ) (aux_sym_378 M c j) := by
  have hΔ := aeval_ne_zero_lem_27 M.indep M.ne_zero.2.2.1
  funext k
  rw [eq_of_option_lem_35, aeval_eq_of_mvpoly_lem_37 c hc]
  induction k using Fin.addCases with
  | left k =>
    rw [eq_of_mvpoly_lem_52]
    simp only [mvpolyPolyDef_10, Fin.addCases_left]
    rw [aeval_eval_of_mvpoly_lem_5 c hc]
    rfl
  | right j =>
    rw [aeval_eq_of_mvpoly_lem_15, ← algebraMap_int_eq, aeval_map_algebraMap]
    simp only [mvpolyPolyDef_10, Fin.addCases_right, Polynomial.eval₂_C]
    simp [aux_sym_378, move, aeval_eq_of_mvpoly_lem_37 c hc, aux_eq_lem_5531, hΔ]

def change (M : AuxNs400 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) (hcs : ∀ j, (c j).natAbs ≤ s)
    (s' : ℕ) (hs' : s + s * (2 * s + 1) + 4 ≤ s') : AuxNs400 s' ρ w θ u v T n where
  wt := M.wt
  F := M.F.map (shift ℤ c).toRingHom
  Δ := shift ℤ c M.Δ
  num o := (M.num o).map (shift ℤ c).toRingHom
  ℓ := auxDef_2799 c M.ℓ
  lead := M.lead
  N := M.N + (n + 2)
  aux_sym_1281 := mvpolyPolyDef_10 M c
  eqn := mvpolyPolyDef M c
  base j := Fin.natAdd M.N j
  product q := Fin.castAdd (n + 2) (M.product q)
  rel := mvpolyDef_178 M c
  off := M.off
  y := M.y
  size := by
    obtain ⟨hs1, hF, hΔ, hnum, hℓ, hoff, hN, aux_sym_1561, hrel, h_step_28110⟩ := M.size
    have hs0 : 1 ≤ s := by have := M.ne_zero.1; omega
    have hss : s ≤ s * (2 * s + 1) := Nat.le_mul_of_pos_right s (by omega)
    have hsq : s * s ≤ s * (2 * s + 1) := Nat.mul_le_mul_left s (by omega)
    have h2 : ∀ j, (c j).natAbs ≤ 2 ^ s := fun j => (hcs j).trans (aux_le_lem_1316 s)
    have hB : s + s * (2 * s + 1) ≤ s' := by omega
    have h_step_49070 := aux_lem_31890 hs0 c h2 hΔ
    have aux_sym_8385 : ∀ j, aux_sym_388 (s + 2) (aux_sym_378 M c j) := fun j => by
      rw [aux_sym_378, sub_eq_add_neg]
      exact aux_lem_33424 (aux_sym_6714 (by omega) (mvpoly_lem_226 _))
        (aux_lem_16499 (aux_lem_8754 (mvpoly_lem_66 _ (h2 j)) (mvpoly_lem_226 _)))
    refine ⟨by omega, of_mvpoly_poly_lem_7 (of_mvpoly_poly_lem_57 hs0 c h2 hF) hB, aux_sym_6714 hB h_step_49070,
      fun o => of_mvpoly_poly_lem_7 (of_mvpoly_poly_lem_57 hs0 c h2 (hnum o)) hB, fun j q => ?_,
      aux_sym_6714 (by omega) hoff, by omega, fun k => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [auxDef_2799]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul]
      have := Nat.mul_le_mul (hcs j) (hℓ 0 q)
      have := hℓ j q
      omega
    · induction k using Fin.addCases with
      | left k =>
        simp only [mvpolyPolyDef_10, mvpolyPolyDef, Fin.addCases_left]
        exact ⟨of_mvpoly_poly_lem_7 (of_mvpoly_poly_lem_57 hs0 c h2 (aux_sym_1561 k).1) hB,
          of_mvpoly_poly_lem_7 (of_mvpoly_poly_lem_57 hs0 c h2 (aux_sym_1561 k).2) hB⟩
      | right j =>
        simp only [mvpolyPolyDef_10, mvpolyPolyDef, Fin.addCases_right]
        exact ⟨poly_lem_107 (aux_sym_6714 (by omega) (aux_lem_8754 h_step_49070 (mvpoly_lem_226 j))),
          poly_lem_150 (by omega) j⟩
    · simp only [mvpolyDef_178]
      split_ifs with h
      · rw [sub_eq_add_neg]
        exact aux_sym_6714 (by omega) (aux_lem_33424 (aux_sym_6714 (by omega) (mvpoly_lem_226 _))
          (aux_lem_16499 (aux_sym_10023 (aux_sym_8385 _) _)))
      · exact aux_sym_6714 (by omega) (aux_sym_10023 (hrel _) _)
    · simp only [mvpolyDef_178]
      rw [dif_neg (by omega), h_step_28110 _ (by omega), map_zero]
  ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1,
    fun h => M.ne_zero.2.2.1 (aux_injective_lem_318 c hc (h.trans (map_zero _).symm)), M.ne_zero.2.2.2⟩
  monic := by
    refine ⟨M.monic.1.map _, fun k => ?_⟩
    induction k using Fin.addCases with
    | left k => simp only [mvpolyPolyDef, Fin.addCases_left]; exact (M.monic.2 k).map _
    | right j => simp only [mvpolyPolyDef, Fin.addCases_right]; exact Polynomial.monic_X_sub_C _
  homogeneous := by
    have hd : (shift ℤ c M.Δ).totalDegree = M.Δ.totalDegree := (of_mvpoly_lem_47 c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (aux_injective_lem_318 c hc (h.trans (map_zero _).symm))
    have hinj : Function.Injective (shift ℤ c).toRingHom := aux_injective_lem_318 c hc
    refine ⟨by rw [hd]; exact of_mvpoly_lem_47 c M.homogeneous.1, fun i hi => ?_, fun o i => ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hinj] at hi ⊢
      rw [Polynomial.coeff_map]
      exact of_mvpoly_lem_47 c (M.homogeneous.2.1 i hi)
    · rw [Polynomial.coeff_map, hd]
      rcases M.homogeneous.2.2 o i with h | ⟨d, aux_sym_1538, aux_sym_5488⟩
      · left
        rw [h, map_zero]
      · exact Or.inr ⟨d, aux_sym_1538, of_mvpoly_lem_47 c aux_sym_5488⟩
  separable := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom (shift ℤ c).toRingHom) M.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C] at this
    rwa [← Polynomial.derivative_map] at this
  indep := by
    rw [eq_of_option_lem_35]
    exact aux_lem_15691 c hc M.indep
  minimal := fun P => by
    rw [eq_of_option_lem_35, aeval_eval_eq_of_mvpoly_lem_67, M.minimal, iff_of_mvpoly_poly_lem c hc]
  aux_sym_5693 := fun o => by
    rw [eq_of_option_lem_35, aeval_eval_of_mvpoly_lem_5 c hc, aeval_eq_of_mvpoly_lem_37 c hc]
    exact M.aux_sym_5693 o
  unit := by
    obtain ⟨i, j, a, k, h⟩ := M.unit
    refine ⟨i, j, a.map (shift ℤ c).toRingHom, k, ?_⟩
    rw [eq_of_option_lem_35, aeval_eval_of_mvpoly_lem_5 c hc, aeval_eq_of_mvpoly_lem_37 c hc]
    exact h
  aeval_eval_fld_4 := by
    refine ⟨fun j => ?_, fun q => ?_⟩
    · simp only [mvpolyPolyDef_10, Fin.addCases_right, Polynomial.eval₂_C]
      rw [eq_of_option_lem_35]
      simp [aeval_eq_of_mvpoly_lem_37 c hc]
    · simp only [mvpolyPolyDef_10, Fin.addCases_left]
      rw [eq_of_option_lem_35, aeval_eval_of_mvpoly_lem_5 c hc, aeval_eq_of_mvpoly_lem_37 c hc]
      exact M.aeval_eval_fld_4.2 q
  aeval_eval_fld_3 := by
    have hΔ := aeval_ne_zero_lem_27 M.indep M.ne_zero.2.2.1
    intro k
    rw [eq_of_option_lem_35]
    induction k using Fin.addCases with
    | left k =>
      simp only [mvpolyPolyDef, mvpolyPolyDef_10, Fin.addCases_left]
      rw [aeval_eval_of_mvpoly_lem_5 c hc, aeval_eval_of_mvpoly_lem_5 c hc, aeval_eq_of_mvpoly_lem_37 c hc]
      exact M.aeval_eval_fld_3 k
    | right j =>
      simp only [mvpolyPolyDef, mvpolyPolyDef_10, Fin.addCases_right]
      simp [aeval_eq_of_mvpoly_lem_37 c hc, hΔ]
  relations := by
    rw [aeval_eval_lem_2 M c hc]
    refine ideal_ring_hom_eq_of_mvpoly_lem_3 _ _ (fun i => map (Int.castRingHom ℚ) (M.rel i)) M.relations _ (fun j => ?_) (fun i => ?_)
    · simp [mvpolyDef_178, j.isLt, map_rename]
    · have : ¬ (n + 2 + i < n + 2) := by omega
      simp [mvpolyDef_178, this, map_rename]
  closed := by
    rw [aeval_eval_lem_2 M c hc]
    show IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (aux_sym_383 M.aux_sym_42 _)))
    rw [eq_of_mvpoly_lem_209]
    exact M.closed
  aux_sym_1139 := by
    intro L' _ x hs hoff
    obtain ⟨t, y, h1, h2, h3⟩ := M.aux_sym_1139 L' x hs hoff
    refine ⟨move c t, y, ?_, ?_, fun o => ?_⟩
    · rw [aeval_eq_of_mvpoly_lem_37 c hc]
      exact h1
    · rw [aeval_eval_of_mvpoly_lem_5 c hc]
      exact h2
    · rw [aeval_eval_of_mvpoly_lem_5 c hc, aeval_eq_of_mvpoly_lem_37 c hc]
      exact h3 o

end Change

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6193

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6193

public theorem aux_decl_985 : AuxNs5803.AuxNs6193 := by
  intro G hG s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M
  obtain ⟨b, hb, aux_sym_989⟩ := eval_ne_zero_of_mvpoly_lem_5 M.homogeneous.1 M.ne_zero.2.2.1
  have aux_sym_8921 : M.Δ.totalDegree ≤ s := M.size.2.2.1.1
  set c : Fin (n + 2) → ℤ := Fin.cons 0 fun i => (b i : ℤ)
  have hc : c 0 = 0 := rfl
  have hcs : ∀ j, (c j).natAbs ≤ s := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [c]
    · simp only [c, Fin.cons_succ, Int.natAbs_natCast]
      exact (hb i).trans aux_sym_8921
  have hs0 : 1 ≤ s := by have := M.size.1; have := M.ne_zero.1; omega
  have h4 : s + s * (2 * s + 1) + 4 ≤ (s + 2) ^ 3 := by nlinarith [Nat.zero_le (s * s * s)]
  have hs' : s + s * (2 * s + 1) + 4 ≤ G^[99 ^ 2] s := by
    have h1 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
    have h3 : G^[1] s ≤ G^[99 ^ 2] s := hG.aux_sym_3857 (by norm_num) le_rfl
    simp only [Function.iterate_one] at h3
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨change M c hc hcs _ hs', ?_⟩
  show (shift ℤ c M.Δ).coeff (Finsupp.single 0 (shift ℤ c M.Δ).totalDegree) ≠ 0
  rw [(of_mvpoly_lem_47 c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (aux_injective_lem_318 c hc (h.trans (map_zero _).symm)),
    aux_lem_10760 M.homogeneous.1]
  exact aux_sym_989

end aux_sym_5167.aux_sym_6953.AuxNs6656
