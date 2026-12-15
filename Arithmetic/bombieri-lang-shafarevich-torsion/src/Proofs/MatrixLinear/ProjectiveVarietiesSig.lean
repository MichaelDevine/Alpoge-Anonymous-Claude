import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8

noncomputable section

open MvPolynomial
open scoped Matrix

namespace ProjectiveVarieties

namespace MatrixLinearNs224

variable {N : ℕ} {A : Type} [CommRing A]

def sig (M : Matrix (Fin N) (Fin N) A) : CombinatoricsGraphNs8 N A →+* CombinatoricsGraphNs8 N A :=
  (aeval (fun i => ∑ j, C (M i j) * X j) : CombinatoricsGraphNs8 N A →ₐ[A] CombinatoricsGraphNs8 N A).toRingHom

lemma matrix_eq_lem_568 (M : Matrix (Fin N) (Fin N) A) (F : CombinatoricsGraphNs8 N A) : sig M F = SmoothHypersurfaces.subst M F := rfl

lemma matrix_sum_eq_lem_40 (M : Matrix (Fin N) (Fin N) A) (a : A) : sig M (C a) = C a := by
  rw [matrix_eq_lem_568, SmoothHypersurfaces.subst, aeval_C]
  rfl

lemma sum_eq_of_matrix_lem_4 (M : Matrix (Fin N) (Fin N) A) (l : Fin N) :
    SmoothHypersurfaces.subst M (X l : CombinatoricsGraphNs8 N A) = ∑ j, C (M l j) * X j := by
  simp [SmoothHypersurfaces.subst]

lemma matrix_eq_of_ideal_lem_6 (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) : move g I = I.map (sig g.val) := rfl

lemma comp (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (M M' : Matrix (Fin N) (Fin N) A) (F : CombinatoricsGraphNs8 N A) :
    SmoothHypersurfaces.subst M' (SmoothHypersurfaces.subst M F) = SmoothHypersurfaces.subst (M * M') F := (artin_galois_le_lem_2234 N A F).2.1 M M'

lemma matrix_linear_eq_lem_4378 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (F : CombinatoricsGraphNs8 N A) :
    SmoothHypersurfaces.subst g⁻¹.val (SmoothHypersurfaces.subst g.val F) = F := by
  rw [comp artin_galois_le_lem_2234, Units.mul_inv, (artin_galois_le_lem_2234 N A F).1]

lemma matrix_linear_eq_lem_148 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (F : CombinatoricsGraphNs8 N A) :
    SmoothHypersurfaces.subst g.val (SmoothHypersurfaces.subst g⁻¹.val F) = F := by
  rw [comp artin_galois_le_lem_2234, Units.inv_mul, (artin_galois_le_lem_2234 N A F).1]

lemma matrix_linear_iff_of_ideal_lem_20 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) (f : CombinatoricsGraphNs8 N A) :
    f ∈ move g I ↔ SmoothHypersurfaces.subst g⁻¹.val f ∈ I := by
  rw [matrix_eq_of_ideal_lem_6]
  constructor
  · intro hf
    have hle : I.map (sig g.val) ≤ I.comap (sig g⁻¹.val) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, matrix_eq_lem_568, matrix_eq_lem_568, matrix_linear_eq_lem_4378 artin_galois_le_lem_2234]
      exact hp
    have h2 := hle hf
    rwa [Ideal.mem_comap, matrix_eq_lem_568] at h2
  · intro hf
    have h2 := Ideal.mem_map_of_mem (sig g.val) hf
    rwa [matrix_eq_lem_568, matrix_linear_eq_lem_148 artin_galois_le_lem_2234] at h2

lemma matrix_linear_iff_of_ideal_lem_18 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) (f : CombinatoricsGraphNs8 N A) :
    SmoothHypersurfaces.subst g.val f ∈ move g I ↔ f ∈ I := by
  rw [matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, matrix_linear_eq_lem_4378 artin_galois_le_lem_2234]

lemma ideal_eq_lem_112 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (I : Ideal (CombinatoricsGraphNs8 N A)) : move 1 I = I := by
  ext f
  rw [matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, inv_one, Units.val_one, (artin_galois_le_lem_2234 N A f).1]

lemma matrix_linear_eq_of_ideal_lem_94 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g h : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) :
    move h (move g I) = move (g * h) I := by
  ext f
  rw [matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, comp artin_galois_le_lem_2234, mul_inv_rev, Units.val_mul]

def suppSumDef {R : Type} [CommRing R] (I : Ideal R) (F : R) : Ideal R where
  carrier := {p | p * F ∈ I}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * F ∈ I
    rw [add_mul]
    exact I.add_mem ha hb
  zero_mem' := by
    show (0 : R) * F ∈ I
    rw [zero_mul]
    exact I.zero_mem
  smul_mem' := fun c p hp => by
    show c • p * F ∈ I
    rw [smul_eq_mul, mul_assoc]
    exact I.mul_mem_left c hp

lemma sum_mem_of_ideal_lem_10 {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (F : R) (y a : ι → R)
    (hy : ∀ j, ∃ e : ℕ, y j ^ e * F ∈ I) : ∃ e : ℕ, (∑ j, a j * y j) ^ e * F ∈ I := by
  have hr : (∑ j, a j * y j) ∈ (suppSumDef I F).radical := by
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    obtain ⟨e, he⟩ := hy j
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical (show y j ^ e ∈ suppSumDef I F from he))
  obtain ⟨e, he⟩ : ∃ e : ℕ, (∑ j, a j * y j) ^ e ∈ suppSumDef I F := hr
  exact ⟨e, he⟩

lemma sum_eq_lem_60 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (l : Fin N) :
    (X l : CombinatoricsGraphNs8 N A) = ∑ j, C (g.val l j) * SmoothHypersurfaces.subst g⁻¹.val (X j) := by
  calc (X l : CombinatoricsGraphNs8 N A) = SmoothHypersurfaces.subst g⁻¹.val (SmoothHypersurfaces.subst g.val (X l)) := (matrix_linear_eq_lem_4378 artin_galois_le_lem_2234 g _).symm
    _ = _ := by
      rw [sum_eq_of_matrix_lem_4]
      simp only [← matrix_eq_lem_568, map_sum, map_mul, matrix_sum_eq_lem_40]

lemma matrix_linear_eq_of_ideal_lem_16 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) :
    IsAbsExistsPred10 (move g I) = move g (IsAbsExistsPred10 I) := by
  ext f
  rw [matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234 g (IsAbsExistsPred10 I)]
  have key : ∀ (l : Fin N) (e : ℕ), X l ^ e * f ∈ move g I ↔
      SmoothHypersurfaces.subst g⁻¹.val (X l) ^ e * SmoothHypersurfaces.subst g⁻¹.val f ∈ I := by
    intro l e
    simp only [matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, ← matrix_eq_lem_568, map_mul, map_pow]
  show (∀ l, ∃ e : ℕ, X l ^ e * f ∈ move g I) ↔ ∀ l, ∃ e : ℕ, X l ^ e * SmoothHypersurfaces.subst g⁻¹.val f ∈ I
  simp only [key]
  constructor
  · intro h l
    rw [sum_eq_lem_60 artin_galois_le_lem_2234 g l]
    exact sum_mem_of_ideal_lem_10 I _ (fun j => SmoothHypersurfaces.subst g⁻¹.val (X j)) (fun j => C (g.val l j)) h
  · intro h l
    rw [sum_eq_of_matrix_lem_4]
    exact sum_mem_of_ideal_lem_10 I _ X (fun j => C (g⁻¹.val l j)) h

lemma matrix_linear_eq_lem_6146 (g : GL (Fin N) A) {J : Type} (G : J → CombinatoricsGraphNs8 N A) :
    gen (fun j => SmoothHypersurfaces.subst g.val (G j)) = move g (gen G) := by
  unfold gen
  rw [matrix_eq_of_ideal_lem_6, Ideal.map_span, ← Set.range_comp]
  try rfl

lemma matrix_eq_of_ideal_lem (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) {B : Type} [CommRing B]
    (ψ : A →+* B) : (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ)) := by
  rw [matrix_eq_of_ideal_lem_6, matrix_eq_of_ideal_lem_6, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun F => ((artin_galois_le_lem_2234 N A F).2.2.2.2.2.1 B ψ).1 g.val

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1238 {k : Type} [CommRing k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A) (x : Fin N → k)
    (F : CombinatoricsGraphNs8 N A) : eval₂ φ x (SmoothHypersurfaces.subst M F) = eval₂ φ ((M.map φ) *ᵥ x) F := by
  have h : (eval₂Hom φ x).comp (sig M) = eval₂Hom φ ((M.map φ) *ᵥ x) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [matrix_sum_eq_lem_40]
    · simp [matrix_eq_lem_568, sum_eq_of_matrix_lem_4, Matrix.mulVec, dotProduct]
  exact congrArg (fun r : CombinatoricsGraphNs8 N A →+* k => r F) h

lemma abelian_heights_ne_zero_of_matrix_lem {k : Type} [CommRing k] (u : GL (Fin N) k) (x : Fin N → k) :
    u.val *ᵥ x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    exact h (by rw [hx, Matrix.mulVec_zero])
  · intro h hx
    apply h
    have : u⁻¹.val *ᵥ (u.val *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← this, hx, Matrix.mulVec_zero]

lemma matrix_linear_iff_of_ideal_lem_2 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) {k : Type} [Field k]
    (φ : A →+* k) (x : Fin N → k) : ArtinGaloisNs2186 (move g I) φ x ↔ ArtinGaloisNs2186 I φ ((g.val.map φ) *ᵥ x) := by
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  unfold ArtinGaloisNs2186
  rw [← hu, abelian_heights_ne_zero_of_matrix_lem]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h _ ((matrix_linear_iff_of_ideal_lem_18 artin_galois_le_lem_2234 g I f).2 hf)
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1238, ← hu] at this
  · rw [← matrix_linear_eq_lem_148 artin_galois_le_lem_2234 g f, polynomial_rings_eq_of_mvpoly_poly_lem_1238, ← hu]
    exact h _ ((matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234 g I f).1 hf)

lemma log_card_sum_le_lem (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) {k : Type} [Field k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A)
    (x w : Fin N → k) (F : CombinatoricsGraphNs8 N A) : ∑ i, eval₂ φ x (pderiv i (SmoothHypersurfaces.subst M F)) * w i =
      ∑ i, eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) * ((M.map φ) *ᵥ w) i := by
  have h1 : ∀ j, eval₂ φ x (pderiv j (SmoothHypersurfaces.subst M F)) =
      ∑ i, M.map φ i j * eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) := by
    intro j
    have := (artin_galois_le_lem_2234 N k (map φ F)).2.2.2.2.2.2.2.1 (M.map φ) x j
    rw [← ((artin_galois_le_lem_2234 N A F).2.2.2.2.2.1 k φ).1 M] at this
    simpa only [pderiv_map, eval_map] using this
  simp only [h1, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma matrix_linear_iff_of_ideal_lem_4 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) {k : Type} [Field k]
    (φ : A →+* k) (x w : Fin N → k) : w ∈ tangent_2 (move g I) φ x ↔
      (g.val.map φ) *ᵥ w ∈ tangent_2 I φ ((g.val.map φ) *ᵥ x) := by
  simp only [tangent_2, Set.mem_ofPred_eq]
  constructor
  · intro h f hf
    have := h _ ((matrix_linear_iff_of_ideal_lem_18 artin_galois_le_lem_2234 g I f).2 hf)
    rwa [log_card_sum_le_lem artin_galois_le_lem_2234] at this
  · intro h f hf
    rw [← matrix_linear_eq_lem_148 artin_galois_le_lem_2234 g f, log_card_sum_le_lem artin_galois_le_lem_2234]
    exact h _ ((matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234 g I f).1 hf)

lemma matrix_linear_prop_of_ideal_lem_54 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) (hI : CoreArithmeticNs2844 I) :
    CoreArithmeticNs2844 (move g I) := by
  intro k _ _ φ l hl
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  have h2 : l ᵥ* u⁻¹.val = 0 := by
    refine hI k φ _ fun y hy => ?_
    have hx : ArtinGaloisNs2186 (move g I) φ (u⁻¹.val *ᵥ y) := by
      rw [matrix_linear_iff_of_ideal_lem_2 artin_galois_le_lem_2234, ← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact hy
    have h3 := hl _ hx
    change l ⬝ᵥ (u⁻¹.val *ᵥ y) = 0 at h3
    change (l ᵥ* u⁻¹.val) ⬝ᵥ y = 0
    rwa [Matrix.dotProduct_mulVec] at h3
  calc l = (l ᵥ* u⁻¹.val) ᵥ* u.val := by
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    _ = 0 := by rw [h2, Matrix.zero_vecMul]

lemma matrix_linear_eq_of_mvpoly_poly_lem_232 (c q : CombinatoricsGraphNs8 N A) (e D : ℕ) (hq : q.IsHomogeneous e) :
    homogeneousComponent (D + e) (c * q) = homogeneousComponent D c * q := by
  have step : ∀ i, homogeneousComponent (D + e) (homogeneousComponent i c * q) =
      if D = i then homogeneousComponent i c * q else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (m := D + e) (n := i + e) (p := homogeneousComponent i c * q)
      ((homogeneousComponent_isHomogeneous i c).mul hq)]
    by_cases h : D = i
    · simp [h]
    · simp [h]
  conv_lhs => rw [← sum_homogeneousComponent (φ := c), Finset.sum_mul, map_sum]
  simp only [step, Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : D < c.totalDegree + 1
  · rw [if_pos h]
  · rw [if_neg h, homogeneousComponent_eq_zero (n := D) (φ := c) (by omega), zero_mul]

lemma matrix_linear_prop_of_ideal_lem_16 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (g : GL (Fin N) A) (I : Ideal (CombinatoricsGraphNs8 N A)) (hs : IsAbsExistsPred10 I = I)
    (hI : IsMvpolyPolyIdealExistsPred192 I) : IsMvpolyPolyIdealExistsPred192 (move g I) := by
  intro e gg hgg hcomp
  obtain ⟨y, hy⟩ : ∃ y : Fin N → CombinatoricsGraphNs8 N A, ∀ l, y l = SmoothHypersurfaces.subst g⁻¹.val (X l) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin N → CombinatoricsGraphNs8 N A, ∀ l, h l = SmoothHypersurfaces.subst g⁻¹.val (gg l) := ⟨_, fun _ => rfl⟩
  have hyh : ∀ l, (y l ^ e).IsHomogeneous e := fun l => by
    have := ((artin_galois_le_lem_2234 N A (X l)).2.2.1 g⁻¹.val 1 (isHomogeneous_X (R := A) l)).pow e
    rw [hy l]
    simpa only [one_mul] using this
  have h_step_hyp_32114 : ∀ l, (h l).IsHomogeneous (e + 1) := fun l => by
    rw [hh l]
    exact (artin_galois_le_lem_2234 N A (gg l)).2.2.1 g⁻¹.val (e + 1) (hgg l)
  have h_step_hyp_11366 : ∀ m, (X m : CombinatoricsGraphNs8 N A) = ∑ l, C (g.val m l) * y l := fun m => by
    simp only [hy]
    exact sum_eq_lem_60 artin_galois_le_lem_2234 g m
  have norm_le_lem_26 : ∀ l l', y l' ^ e * h l - y l ^ e * h l' ∈ I := fun l l' => by
    have := (matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234 g I _).1 (hcomp l l')
    simp only [hy, hh]
    simpa only [← matrix_eq_lem_568, map_sub, map_mul, map_pow] using this
  have hK : ∀ m, ∃ PolynomialRingsNs1206 : ℕ, (X m : CombinatoricsGraphNs8 N A) ^ PolynomialRingsNs1206 ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    obtain ⟨PolynomialRingsNs1206, h0⟩ := sum_mem_of_ideal_lem_10 (Ideal.span (Set.range fun l => y l ^ e)) 1 y (fun l => C (g.val m l))
      (fun j => ⟨e, by rw [mul_one]; exact Ideal.subset_span ⟨j, rfl⟩⟩)
    exact ⟨PolynomialRingsNs1206, by rw [h_step_hyp_11366 m]; simpa only [mul_one] using h0⟩
  choose PolynomialRingsNs1206 h_step_hyp_4904 using hK
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = e + ∑ m, PolynomialRingsNs1206 m := ⟨_, rfl⟩
  have heE : e ≤ E := by omega
  have h_step_hyp_9670 : ∀ m, (X m : CombinatoricsGraphNs8 N A) ^ E ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    have h1 : PolynomialRingsNs1206 m ≤ E := by
      rw [hE]
      exact Nat.le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (PolynomialRingsNs1206 i)) (Finset.mem_univ m))
        (Nat.le_add_left _ _)
    rw [← Nat.sub_add_cancel h1, pow_add]
    exact Ideal.mul_mem_left _ _ (h_step_hyp_4904 m)
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun (R := CombinatoricsGraphNs8 N A)).1 (h_step_hyp_9670 m)
  obtain ⟨c', h_step_hyp_55558⟩ : ∃ c' : Fin N → Fin N → CombinatoricsGraphNs8 N A,
      ∀ m l, c' m l = homogeneousComponent (E - e) (c m l) := ⟨_, fun _ _ => rfl⟩
  have hc' : ∀ m, (X m : CombinatoricsGraphNs8 N A) ^ E = ∑ l, c' m l * y l ^ e := fun m => by
    have h1 := congrArg (fun p => homogeneousComponent E p) (hc m)
    try dsimp only at h1
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow (R := A) m E), map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have key := matrix_linear_eq_of_mvpoly_poly_lem_232 (c m l) (y l ^ e) e (E - e) (hyh l)
    rw [Nat.sub_add_cancel heE] at key
    rw [smul_eq_mul, key, h_step_hyp_55558]
  obtain ⟨G', hG'⟩ : ∃ G' : Fin N → CombinatoricsGraphNs8 N A, ∀ m, G' m = ∑ l, c' m l * h l := ⟨_, fun _ => rfl⟩
  have hG : ∀ m, (G' m).IsHomogeneous (E + 1) := fun m => by
    have := IsHomogeneous.sum Finset.univ (fun l => c' m l * h l) (E - e + (e + 1))
      (fun l _ => by rw [h_step_hyp_55558]; exact (homogeneousComponent_isHomogeneous _ _).mul (h_step_hyp_32114 l))
    rw [hG' m]
    rwa [show E - e + (e + 1) = E + 1 by omega] at this
  have hU : ∀ m l, ∑ l', c' m l' * (y l' ^ e * h l - y l ^ e * h l') =
      X m ^ E * h l - y l ^ e * G' m := by
    intro m l
    rw [hc' m, hG' m, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hUI : ∀ m l, X m ^ E * h l - y l ^ e * G' m ∈ I := fun m l => by
    rw [← hU m l]
    exact sum_mem fun l' _ => I.mul_mem_left _ (norm_le_lem_26 l l')
  have compat : ∀ m m', X m' ^ E * G' m - X m ^ E * G' m' ∈ I := fun m m' => by
    have eq : X m' ^ E * G' m - X m ^ E * G' m' =
        ∑ l, c' m l * (X m' ^ E * h l - y l ^ e * G' m') := by
      rw [hc' m, hG' m, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_mem fun l _ => I.mul_mem_left _ (hUI m' l)
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46, h_step_hyp_51744⟩ := hI E G' hG compat
  have hl : ∀ l, h l - y l ^ e * linear_recurrence_eq_lem_96 ∈ I := fun l => by
    rw [← hs]
    show ∀ m, ∃ u : ℕ, X m ^ u * (h l - y l ^ e * linear_recurrence_eq_lem_96) ∈ I
    intro m
    refine ⟨E, ?_⟩
    have eq : X m ^ E * (h l - y l ^ e * linear_recurrence_eq_lem_96) =
        (X m ^ E * h l - y l ^ e * G' m) + y l ^ e * (G' m - X m ^ E * linear_recurrence_eq_lem_96) := by ring
    rw [eq]
    exact I.add_mem (hUI m l) (I.mul_mem_left _ (h_step_hyp_51744 m))
  refine ⟨SmoothHypersurfaces.subst g.val linear_recurrence_eq_lem_96, (artin_galois_le_lem_2234 N A linear_recurrence_eq_lem_96).2.2.1 g.val 1 core_arithmetic_eq_zero_lem_46, fun l => ?_⟩
  have e1 : SmoothHypersurfaces.subst g⁻¹.val (gg l - X l ^ e * SmoothHypersurfaces.subst g.val linear_recurrence_eq_lem_96) = h l - y l ^ e * linear_recurrence_eq_lem_96 := by
    rw [hh l, hy l]
    conv_rhs => rw [← matrix_linear_eq_lem_4378 artin_galois_le_lem_2234 g linear_recurrence_eq_lem_96]
    simp only [← matrix_eq_lem_568, map_sub, map_mul, map_pow]
  rw [matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, e1]
  exact hl l

end MatrixLinearNs224

theorem matrix_linear_eq_lem_6590 : SmoothHypersurfaces.IsMvpolyPolyEqPred100 → IsIdealMatrixIffPred := by
  intro artin_galois_le_lem_2234
  unfold IsIdealMatrixIffPred
  intro N A _ I g
  exact ⟨MatrixLinearNs224.ideal_eq_lem_112 artin_galois_le_lem_2234 I, fun f => MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_18 artin_galois_le_lem_2234 g I f, fun h => MatrixLinearNs224.matrix_linear_eq_of_ideal_lem_94 artin_galois_le_lem_2234 g h I,
    MatrixLinearNs224.matrix_linear_eq_of_ideal_lem_16 artin_galois_le_lem_2234 g I, fun J G => MatrixLinearNs224.matrix_linear_eq_lem_6146 g G, fun B _ ψ => MatrixLinearNs224.matrix_eq_of_ideal_lem artin_galois_le_lem_2234 g I ψ,
    fun k _ φ x => ⟨MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_2 artin_galois_le_lem_2234 g I φ x, fun w => MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_4 artin_galois_le_lem_2234 g I φ x w⟩,
    MatrixLinearNs224.matrix_linear_prop_of_ideal_lem_54 artin_galois_le_lem_2234 g I, fun hs hI => MatrixLinearNs224.matrix_linear_prop_of_ideal_lem_16 artin_galois_le_lem_2234 g I hs hI⟩

end ProjectiveVarieties
