import Proofs.MvPolynomial.MvpolyMatrixDet128

noncomputable section

open MvPolynomial
open scoped Matrix

namespace aux_sym_7646

namespace aux_sym_705

variable {N : ℕ} {A : Type} [CommRing A]

def sig (M : Matrix (Fin N) (Fin N) A) : aux_sym_123 N A →+* aux_sym_123 N A :=
  (aeval (fun i => ∑ j, C (M i j) * X j) : aux_sym_123 N A →ₐ[A] aux_sym_123 N A).toRingHom

lemma eq_of_matrix_lem_179 (M : Matrix (Fin N) (Fin N) A) (F : aux_sym_123 N A) : sig M F = aux_sym_4033.subst M F := rfl

lemma eq_of_matrix_lem_228 (M : Matrix (Fin N) (Fin N) A) (a : A) : sig M (C a) = C a := by
  rw [eq_of_matrix_lem_179, aux_sym_4033.subst, aeval_C]
  rfl

lemma aux_eq_lem_246 (M : Matrix (Fin N) (Fin N) A) (l : Fin N) :
    aux_sym_4033.subst M (X l : aux_sym_123 N A) = ∑ j, C (M l j) * X j := by
  simp [aux_sym_4033.subst]

lemma eq_of_ideal_lem_89 (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) : move g I = I.map (sig g.val) := rfl

lemma comp (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (M M' : Matrix (Fin N) (Fin N) A) (F : aux_sym_123 N A) :
    aux_sym_4033.subst M' (aux_sym_4033.subst M F) = aux_sym_4033.subst (M * M') F := (aux_sym_6682 N A F).2.1 M M'

lemma aux_eq_lem_5231 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (F : aux_sym_123 N A) :
    aux_sym_4033.subst g⁻¹.val (aux_sym_4033.subst g.val F) = F := by
  rw [comp aux_sym_6682, Units.mul_inv, (aux_sym_6682 N A F).1]

lemma aux_eq_lem_173 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (F : aux_sym_123 N A) :
    aux_sym_4033.subst g.val (aux_sym_4033.subst g⁻¹.val F) = F := by
  rw [comp aux_sym_6682, Units.inv_mul, (aux_sym_6682 N A F).1]

lemma iff_of_ideal_lem_31 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) (f : aux_sym_123 N A) :
    f ∈ move g I ↔ aux_sym_4033.subst g⁻¹.val f ∈ I := by
  rw [eq_of_ideal_lem_89]
  constructor
  · intro hf
    have hle : I.map (sig g.val) ≤ I.comap (sig g⁻¹.val) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, eq_of_matrix_lem_179, eq_of_matrix_lem_179, aux_eq_lem_5231 aux_sym_6682]
      exact hp
    have h2 := hle hf
    rwa [Ideal.mem_comap, eq_of_matrix_lem_179] at h2
  · intro hf
    have h2 := Ideal.mem_map_of_mem (sig g.val) hf
    rwa [eq_of_matrix_lem_179, aux_eq_lem_173 aux_sym_6682] at h2

lemma iff_of_ideal_lem_20 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) (f : aux_sym_123 N A) :
    aux_sym_4033.subst g.val f ∈ move g I ↔ f ∈ I := by
  rw [iff_of_ideal_lem_31 aux_sym_6682, aux_eq_lem_5231 aux_sym_6682]

lemma aux_eq_lem_3549 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (I : Ideal (aux_sym_123 N A)) : move 1 I = I := by
  ext f
  rw [iff_of_ideal_lem_31 aux_sym_6682, inv_one, Units.val_one, (aux_sym_6682 N A f).1]

lemma eq_of_ideal_lem_102 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g h : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) :
    move h (move g I) = move (g * h) I := by
  ext f
  rw [iff_of_ideal_lem_31 aux_sym_6682, iff_of_ideal_lem_31 aux_sym_6682, iff_of_ideal_lem_31 aux_sym_6682, comp aux_sym_6682, mul_inv_rev, Units.val_mul]

def aux_sym_139 {R : Type} [CommRing R] (I : Ideal R) (F : R) : Ideal R where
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

lemma aux_sym_6549 {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (F : R) (y a : ι → R)
    (hy : ∀ j, ∃ e : ℕ, y j ^ e * F ∈ I) : ∃ e : ℕ, (∑ j, a j * y j) ^ e * F ∈ I := by
  have hr : (∑ j, a j * y j) ∈ (aux_sym_139 I F).radical := by
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    obtain ⟨e, he⟩ := hy j
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical (show y j ^ e ∈ aux_sym_139 I F from he))
  obtain ⟨e, he⟩ : ∃ e : ℕ, (∑ j, a j * y j) ^ e ∈ aux_sym_139 I F := hr
  exact ⟨e, he⟩

lemma aux_eq_lem_251 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (l : Fin N) :
    (X l : aux_sym_123 N A) = ∑ j, C (g.val l j) * aux_sym_4033.subst g⁻¹.val (X j) := by
  calc (X l : aux_sym_123 N A) = aux_sym_4033.subst g⁻¹.val (aux_sym_4033.subst g.val (X l)) := (aux_eq_lem_5231 aux_sym_6682 g _).symm
    _ = _ := by
      rw [aux_eq_lem_246]
      simp only [← eq_of_matrix_lem_179, map_sum, map_mul, eq_of_matrix_lem_228]

lemma eq_of_ideal_lem_14 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) :
    aux_decl_279 (move g I) = move g (aux_decl_279 I) := by
  ext f
  rw [iff_of_ideal_lem_31 aux_sym_6682 g (aux_decl_279 I)]
  have key : ∀ (l : Fin N) (e : ℕ), X l ^ e * f ∈ move g I ↔
      aux_sym_4033.subst g⁻¹.val (X l) ^ e * aux_sym_4033.subst g⁻¹.val f ∈ I := by
    intro l e
    simp only [iff_of_ideal_lem_31 aux_sym_6682, ← eq_of_matrix_lem_179, map_mul, map_pow]
  show (∀ l, ∃ e : ℕ, X l ^ e * f ∈ move g I) ↔ ∀ l, ∃ e : ℕ, X l ^ e * aux_sym_4033.subst g⁻¹.val f ∈ I
  simp only [key]
  constructor
  · intro h l
    rw [aux_eq_lem_251 aux_sym_6682 g l]
    exact aux_sym_6549 I _ (fun j => aux_sym_4033.subst g⁻¹.val (X j)) (fun j => C (g.val l j)) h
  · intro h l
    rw [aux_eq_lem_246]
    exact aux_sym_6549 I _ X (fun j => C (g⁻¹.val l j)) h

lemma aux_eq_lem_7199 (g : GL (Fin N) A) {J : Type} (G : J → aux_sym_123 N A) :
    gen (fun j => aux_sym_4033.subst g.val (G j)) = move g (gen G) := by
  unfold gen
  rw [eq_of_ideal_lem_89, Ideal.map_span, ← Set.range_comp]
  try rfl

lemma matrix_eq_of_ideal_ring_hom_lem (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) {B : Type} [CommRing B]
    (ψ : A →+* B) : (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ)) := by
  rw [eq_of_ideal_lem_89, eq_of_ideal_lem_89, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun F => ((aux_sym_6682 N A F).2.2.2.2.2.1 B ψ).1 g.val

lemma eval_lem_30 {k : Type} [CommRing k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A) (x : Fin N → k)
    (F : aux_sym_123 N A) : eval₂ φ x (aux_sym_4033.subst M F) = eval₂ φ ((M.map φ) *ᵥ x) F := by
  have h : (eval₂Hom φ x).comp (sig M) = eval₂Hom φ ((M.map φ) *ᵥ x) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [eq_of_matrix_lem_228]
    · simp [eq_of_matrix_lem_179, aux_eq_lem_246, Matrix.mulVec, dotProduct]
  exact congrArg (fun r : aux_sym_123 N A →+* k => r F) h

lemma aux_lem_16109 {k : Type} [CommRing k] (u : GL (Fin N) k) (x : Fin N → k) :
    u.val *ᵥ x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    exact h (by rw [hx, Matrix.mulVec_zero])
  · intro h hx
    apply h
    have : u⁻¹.val *ᵥ (u.val *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← this, hx, Matrix.mulVec_zero]

lemma aux_iff_lem_163 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) {k : Type} [Field k]
    (φ : A →+* k) (x : Fin N → k) : aux_sym_7508 (move g I) φ x ↔ aux_sym_7508 I φ ((g.val.map φ) *ᵥ x) := by
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  unfold aux_sym_7508
  rw [← hu, aux_lem_16109]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h _ ((iff_of_ideal_lem_20 aux_sym_6682 g I f).2 hf)
    rwa [eval_lem_30, ← hu] at this
  · rw [← aux_eq_lem_173 aux_sym_6682 g f, eval_lem_30, ← hu]
    exact h _ ((iff_of_ideal_lem_31 aux_sym_6682 g I f).1 hf)

lemma aux_decl_49 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) {k : Type} [Field k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A)
    (x w : Fin N → k) (F : aux_sym_123 N A) : ∑ i, eval₂ φ x (pderiv i (aux_sym_4033.subst M F)) * w i =
      ∑ i, eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) * ((M.map φ) *ᵥ w) i := by
  have h1 : ∀ j, eval₂ φ x (pderiv j (aux_sym_4033.subst M F)) =
      ∑ i, M.map φ i j * eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) := by
    intro j
    have := (aux_sym_6682 N k (map φ F)).2.2.2.2.2.2.2.1 (M.map φ) x j
    rw [← ((aux_sym_6682 N A F).2.2.2.2.2.1 k φ).1 M] at this
    simpa only [pderiv_map, eval_map] using this
  simp only [h1, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma iff_of_ideal_ring_hom_lem_2 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) {k : Type} [Field k]
    (φ : A →+* k) (x w : Fin N → k) : w ∈ aux_decl_207 (move g I) φ x ↔
      (g.val.map φ) *ᵥ w ∈ aux_decl_207 I φ ((g.val.map φ) *ᵥ x) := by
  simp only [aux_decl_207, Set.mem_ofPred_eq]
  constructor
  · intro h f hf
    have := h _ ((iff_of_ideal_lem_20 aux_sym_6682 g I f).2 hf)
    rwa [aux_decl_49 aux_sym_6682] at this
  · intro h f hf
    rw [← aux_eq_lem_173 aux_sym_6682 g f, aux_decl_49 aux_sym_6682]
    exact h _ ((iff_of_ideal_lem_31 aux_sym_6682 g I f).1 hf)

lemma of_ideal_lem_109 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) (hI : AuxNs4866 I) :
    AuxNs4866 (move g I) := by
  intro k _ _ φ l hl
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  have h2 : l ᵥ* u⁻¹.val = 0 := by
    refine hI k φ _ fun y hy => ?_
    have hx : aux_sym_7508 (move g I) φ (u⁻¹.val *ᵥ y) := by
      rw [aux_iff_lem_163 aux_sym_6682, ← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact hy
    have h3 := hl _ hx
    change l ⬝ᵥ (u⁻¹.val *ᵥ y) = 0 at h3
    change (l ᵥ* u⁻¹.val) ⬝ᵥ y = 0
    rwa [Matrix.dotProduct_mulVec] at h3
  calc l = (l ᵥ* u⁻¹.val) ᵥ* u.val := by
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    _ = 0 := by rw [h2, Matrix.zero_vecMul]

lemma aux_eq_lem_6519 (c q : aux_sym_123 N A) (e D : ℕ) (hq : q.IsHomogeneous e) :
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

lemma of_ideal_lem_43 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (g : GL (Fin N) A) (I : Ideal (aux_sym_123 N A)) (hs : aux_decl_279 I = I)
    (hI : mvpolyIdealDef_45 I) : mvpolyIdealDef_45 (move g I) := by
  intro e gg hgg hcomp
  obtain ⟨y, hy⟩ : ∃ y : Fin N → aux_sym_123 N A, ∀ l, y l = aux_sym_4033.subst g⁻¹.val (X l) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin N → aux_sym_123 N A, ∀ l, h l = aux_sym_4033.subst g⁻¹.val (gg l) := ⟨_, fun _ => rfl⟩
  have hyh : ∀ l, (y l ^ e).IsHomogeneous e := fun l => by
    have := ((aux_sym_6682 N A (X l)).2.2.1 g⁻¹.val 1 (isHomogeneous_X (R := A) l)).pow e
    rw [hy l]
    simpa only [one_mul] using this
  have h_step_28323 : ∀ l, (h l).IsHomogeneous (e + 1) := fun l => by
    rw [hh l]
    exact (aux_sym_6682 N A (gg l)).2.2.1 g⁻¹.val (e + 1) (hgg l)
  have h_step_9984 : ∀ m, (X m : aux_sym_123 N A) = ∑ l, C (g.val m l) * y l := fun m => by
    simp only [hy]
    exact aux_eq_lem_251 aux_sym_6682 g m
  have aux_sym_514 : ∀ l l', y l' ^ e * h l - y l ^ e * h l' ∈ I := fun l l' => by
    have := (iff_of_ideal_lem_31 aux_sym_6682 g I _).1 (hcomp l l')
    simp only [hy, hh]
    simpa only [← eq_of_matrix_lem_179, map_sub, map_mul, map_pow] using this
  have hK : ∀ m, ∃ aux_sym_5432 : ℕ, (X m : aux_sym_123 N A) ^ aux_sym_5432 ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    obtain ⟨aux_sym_5432, h0⟩ := aux_sym_6549 (Ideal.span (Set.range fun l => y l ^ e)) 1 y (fun l => C (g.val m l))
      (fun j => ⟨e, by rw [mul_one]; exact Ideal.subset_span ⟨j, rfl⟩⟩)
    exact ⟨aux_sym_5432, by rw [h_step_9984 m]; simpa only [mul_one] using h0⟩
  choose aux_sym_5432 h_step_4308 using hK
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = e + ∑ m, aux_sym_5432 m := ⟨_, rfl⟩
  have heE : e ≤ E := by omega
  have h_step_8498 : ∀ m, (X m : aux_sym_123 N A) ^ E ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    have h1 : aux_sym_5432 m ≤ E := by
      rw [hE]
      exact Nat.le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (aux_sym_5432 i)) (Finset.mem_univ m))
        (Nat.le_add_left _ _)
    rw [← Nat.sub_add_cancel h1, pow_add]
    exact Ideal.mul_mem_left _ _ (h_step_4308 m)
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun (R := aux_sym_123 N A)).1 (h_step_8498 m)
  obtain ⟨c', h_step_49190⟩ : ∃ c' : Fin N → Fin N → aux_sym_123 N A,
      ∀ m l, c' m l = homogeneousComponent (E - e) (c m l) := ⟨_, fun _ _ => rfl⟩
  have hc' : ∀ m, (X m : aux_sym_123 N A) ^ E = ∑ l, c' m l * y l ^ e := fun m => by
    have h1 := congrArg (fun p => homogeneousComponent E p) (hc m)
    try dsimp only at h1
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow (R := A) m E), map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have key := aux_eq_lem_6519 (c m l) (y l ^ e) e (E - e) (hyh l)
    rw [Nat.sub_add_cancel heE] at key
    rw [smul_eq_mul, key, h_step_49190]
  obtain ⟨G', hG'⟩ : ∃ G' : Fin N → aux_sym_123 N A, ∀ m, G' m = ∑ l, c' m l * h l := ⟨_, fun _ => rfl⟩
  have hG : ∀ m, (G' m).IsHomogeneous (E + 1) := fun m => by
    have := IsHomogeneous.sum Finset.univ (fun l => c' m l * h l) (E - e + (e + 1))
      (fun l _ => by rw [h_step_49190]; exact (homogeneousComponent_isHomogeneous _ _).mul (h_step_28323 l))
    rw [hG' m]
    rwa [show E - e + (e + 1) = E + 1 by omega] at this
  have hU : ∀ m l, ∑ l', c' m l' * (y l' ^ e * h l - y l ^ e * h l') =
      X m ^ E * h l - y l ^ e * G' m := by
    intro m l
    rw [hc' m, hG' m, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hUI : ∀ m l, X m ^ E * h l - y l ^ e * G' m ∈ I := fun m l => by
    rw [← hU m l]
    exact sum_mem fun l' _ => I.mul_mem_left _ (aux_sym_514 l l')
  have compat : ∀ m m', X m' ^ E * G' m - X m ^ E * G' m' ∈ I := fun m m' => by
    have eq : X m' ^ E * G' m - X m ^ E * G' m' =
        ∑ l, c' m l * (X m' ^ E * h l - y l ^ e * G' m') := by
      rw [hc' m, hG' m, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_mem fun l _ => I.mul_mem_left _ (hUI m' l)
  obtain ⟨aux_sym_1305, aux_sym_706, h_step_45812⟩ := hI E G' hG compat
  have hl : ∀ l, h l - y l ^ e * aux_sym_1305 ∈ I := fun l => by
    rw [← hs]
    show ∀ m, ∃ u : ℕ, X m ^ u * (h l - y l ^ e * aux_sym_1305) ∈ I
    intro m
    refine ⟨E, ?_⟩
    have eq : X m ^ E * (h l - y l ^ e * aux_sym_1305) =
        (X m ^ E * h l - y l ^ e * G' m) + y l ^ e * (G' m - X m ^ E * aux_sym_1305) := by ring
    rw [eq]
    exact I.add_mem (hUI m l) (I.mul_mem_left _ (h_step_45812 m))
  refine ⟨aux_sym_4033.subst g.val aux_sym_1305, (aux_sym_6682 N A aux_sym_1305).2.2.1 g.val 1 aux_sym_706, fun l => ?_⟩
  have e1 : aux_sym_4033.subst g⁻¹.val (gg l - X l ^ e * aux_sym_4033.subst g.val aux_sym_1305) = h l - y l ^ e * aux_sym_1305 := by
    rw [hh l, hy l]
    conv_rhs => rw [← aux_eq_lem_5231 aux_sym_6682 g aux_sym_1305]
    simp only [← eq_of_matrix_lem_179, map_sub, map_mul, map_pow]
  rw [iff_of_ideal_lem_31 aux_sym_6682, e1]
  exact hl l

end aux_sym_705

theorem aux_lem_15528 : aux_sym_4033.derivationMvpolyMatrixDef_4 → matrixIdealRingHomDef_3 := by
  intro aux_sym_6682
  unfold matrixIdealRingHomDef_3
  intro N A _ I g
  exact ⟨aux_sym_705.aux_eq_lem_3549 aux_sym_6682 I, fun f => aux_sym_705.iff_of_ideal_lem_20 aux_sym_6682 g I f, fun h => aux_sym_705.eq_of_ideal_lem_102 aux_sym_6682 g h I,
    aux_sym_705.eq_of_ideal_lem_14 aux_sym_6682 g I, fun J G => aux_sym_705.aux_eq_lem_7199 g G, fun B _ ψ => aux_sym_705.matrix_eq_of_ideal_ring_hom_lem aux_sym_6682 g I ψ,
    fun k _ φ x => ⟨aux_sym_705.aux_iff_lem_163 aux_sym_6682 g I φ x, fun w => aux_sym_705.iff_of_ideal_ring_hom_lem_2 aux_sym_6682 g I φ x w⟩,
    aux_sym_705.of_ideal_lem_109 aux_sym_6682 g I, fun hs hI => aux_sym_705.of_ideal_lem_43 aux_sym_6682 g I hs hI⟩

end aux_sym_7646
