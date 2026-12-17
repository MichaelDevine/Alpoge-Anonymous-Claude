module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private lemma aux_lem_7501 {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private lemma aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma aux_sym_10023 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private lemma mvpoly_lem_307 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : aux_sym_388 g P) : aux_sym_388 (2 * g) (pderiv i P) := by
  classical
  have hmem : ∀ m ∈ (pderiv i P).support, m + Finsupp.single i 1 ∈ P.support := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
  have aux_sym_8921 : ∀ m ∈ (pderiv i P).support, m i + 1 ≤ g := fun m hm ↦ by
    have h := (monomial_le_degreeOf i (hmem m hm)).trans
      ((degreeOf_le_totalDegree P i).trans hP.1)
    simpa using h
  refine ⟨Finset.sup_le fun m hm ↦ ?_, ?_⟩
  · have h := le_totalDegree (hmem m hm)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl] at h
    have := hP.1
    change (m.sum fun _ e ↦ e) ≤ 2 * g
    omega
  · calc ∑ m ∈ (pderiv i P).support, ((pderiv i P).coeff m).natAbs
        ≤ ∑ m ∈ (pderiv i P).support, g * (P.coeff (m + Finsupp.single i 1)).natAbs := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hc : ((m i : ℤ) + 1).natAbs = m i + 1 := by omega
          rw [coeff_pderiv, Int.natAbs_mul, hc, mul_comm]
          exact Nat.mul_le_mul_right _ (aux_sym_8921 m hm)
      _ = g * ∑ m ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff m).natAbs := by
          rw [Finset.mul_sum, Finset.sum_image fun a _ b _ h ↦ add_right_cancel h]
      _ ≤ g * 2 ^ g := by
          refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset fun m hm ↦ ?_).trans hP.2)
          obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hm
          exact hmem m' hm'
      _ ≤ 2 ^ (2 * g) := by
          rw [two_mul, pow_add]
          exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

private lemma aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma aux_sym_3857 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j a b : ℕ} (hij : i ≤ j) (hab : a ≤ b) :
    G^[i] a ≤ G^[j] b :=
  (Function.monotone_iterate_of_id_le (aux_sym_5016 hG) hij a).trans (hG.1.iterate j hab)

private lemma aux_le_lem_4340 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b x y : ℕ} (hij : i < j)
    (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[j] b ∧ x * y ≤ G^[j] b := by
  suffices h : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b from
    ⟨h.1.trans (aux_sym_3857 hG hij le_rfl), h.2.trans (aux_sym_3857 hG hij le_rfl)⟩
  rw [Function.iterate_succ_apply']
  have h1 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 (G^[i] b)
  have h3 := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private lemma of_finset_lem_119 {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {a b : ℕ}
    {s t : Finset K} (hs : AuxNs1384 a y s) (ht : AuxNs1384 b y t) : AuxNs1384 (a + b) y (s ∪ t) :=
  ⟨(Finset.card_union_le s t).trans (Nat.add_le_add hs.1 ht.1), fun x hx ↦
    (Finset.mem_union.1 hx).elim (fun h ↦ aux_sym_10705 (Nat.le_add_right a b) (hs.2 x h))
      fun h ↦ aux_sym_10705 (Nat.le_add_left b a) (ht.2 x h)⟩

private lemma finset_of_card_lem_3 {τ ι K : Type} [Field K] [DecidableEq K] [Fintype ι] {y : τ → K} {a : ℕ}
    (f : ι → K) (hf : ∀ i, aux_sym_9536 a y (f i)) (hc : card ι ≤ a) :
    AuxNs1384 a y (Finset.univ.image f) :=
  ⟨Finset.card_image_le.trans (by simpa using hc), by simpa using hf⟩

private lemma aux_lem_8730 {τ K : Type} [Field K] {y : τ → K} {a b : ℕ} {s : Finset K} (h : a ≤ b)
    (hs : AuxNs1384 a y s) : AuxNs1384 b y s :=
  ⟨hs.1.trans h, fun x hx ↦ aux_sym_10705 h (hs.2 x hx)⟩

private lemma aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

private lemma aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem z.A)]
  exact map_one z.φ

private lemma aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma aux_sym_63 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := aux_lem_585 z hy hi
  rw [mul_inv_cancel₀ h0, aux_lem_319] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma sum_lem_4 {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : AuxStruct13 K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [aux_sym_6400 z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (aux_sym_6400 z (hf i)).symm

private lemma aux_sym_10227 {ι K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_step_20475 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_step_20475 P : K) = aeval w P := comp_aeval_apply h_step_20475 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_step_20475 P) = aeval (fun l ↦ z.φ (h_step_20475 l)) P :=
    comp_aeval_apply h_step_20475 z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval h_step_20475 P).2, ?_⟩
  rw [← h1, aux_sym_6400 z (aeval h_step_20475 P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (aux_sym_6400 z (hw l)).symm))

private lemma det_eq_of_matrix_lem_29 {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : AuxStruct13 K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set aux_sym_10643 : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (aux_sym_10643.det : K) = M.det :=
    (RingHom.map_det z.A.subtype aux_sym_10643).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, aux_sym_6400 z aux_sym_10643.det.2]
  refine (RingHom.map_det z.φ aux_sym_10643).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (aux_sym_6400 z (hM i j)).symm)

private lemma aeval_eq_of_derivation_lem_3 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma aux_sym_6610 {e : ℕ → ℕ} {aux_sym_2745 : ℕ → ℕ → ℕ} (hF : numberFieldSumDef_15 e aux_sym_2745) (P : Pair)
    (T : Fin P.n → Fin (P.M + 1)) (hD : auxDef_5423 P T) {B : Type} [Fintype B]
    (u : B → Fin P.n → P.K) (aux_sym_7951 : B × Fin P.n → MvPolynomial (Option (Fin P.n)) ℤ) (aux_sym_7356 : ℕ)
    (hcard : P.n + card B * P.n ≤ aux_sym_7356) (hb : ∀ p, aux_sym_388 aux_sym_7356 (aux_sym_7951 p))
    (h0 : ∀ p, aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (aux_sym_7951 p) = 0)
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) (hxA : ∀ t, P.x (T t) ∈ z.A)
    (h_step_33724 : ∀ β i, u β i ∈ z.A) (h_step_9321 : ∀ β i, (u β i)⁻¹ ∈ z.A)
    (h_step_8017 : ∀ s β i, P.aux_sym_1508 s (u β i) ∈ z.A) (aux_sym_5952 : ∀ β, z.val (P.aux_sym_10671 (u β)) ≠ 0)
    (hq : ∀ p, z.val (aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (aux_sym_7951 p))) ≠ 0) :
    aux_sym_6190 (e aux_sym_7356) (fun i ↦ z.val (P.x (T i))) ∨ ∀ a b,
      aux_sym_5267 (fun β ↦ z.val (P.aux_sym_10671 (u β))) (fun β i ↦ z.val (u β i)) a b ≤
        (1 / (aux_sym_7356 + 1) : ℝ) * (∑ t, logHeight₁ (z.val (P.x (T t))) +
          ∑ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2))) +
        aux_sym_2745 aux_sym_7356 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ aux_sym_5952 β (by
    have h' : P.aux_sym_10671 (u β) = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h]
    rw [h', aux_sym_290])
  set Y : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t ↦ P.x (T t)) fun p ↦ u p.1 p.2 with hY
  have h_step_20285 : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr p => exact h_step_33724 _ _
  have h_step_3358 : ∀ s l, P.aux_sym_1508 s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t =>
      change P.aux_sym_1508 s (P.x (T t)) ∈ z.A
      rw [hD t s]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | inr p => exact h_step_8017 s p.1 p.2
  let emb : B × Fin P.n → Option (Fin P.n) → Fin P.n ⊕ B × Fin P.n := fun p o ↦
    o.elim (.inr p) .inl
  have h_step_13798 : ∀ p, Function.Injective (emb p) := by
    intro p a b h
    cases a <;> cases b <;> simp_all [emb]
  have h_step_20093 : ∀ p, Y ∘ emb p = fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T) := fun p ↦
    funext fun o ↦ by cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p ↦ rename (emb p) (aux_sym_7951 p)
  have h_step_22640 : ∀ p, aeval Y (ρ p) = 0 := fun p ↦ by
    change aeval Y (rename (emb p) (aux_sym_7951 p)) = 0
    rw [aeval_rename, h_step_20093]
    exact h0 p
  let X : Fin P.n ⊕ B × Fin P.n → F := fun l ↦ z.val (Y l)
  let v : Fin P.n → Fin P.n ⊕ B × Fin P.n → F := fun s l ↦ z.val (P.aux_sym_1508 s (Y l))
  have htan : AuxNs332 ρ X v := by
    refine ⟨fun p ↦ ?_, ?_, fun s t ↦ ?_, fun s p ↦ ?_⟩
    · exact (aux_sym_10227 z Y h_step_20285 (ρ p)).2.symm.trans (by rw [h_step_22640, aux_sym_290])
    · have hdiag : (Matrix.of fun p p' ↦ aeval X (pderiv (Sum.inr p') (ρ p))) =
          Matrix.diagonal fun p ↦
            z.val (aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (aux_sym_7951 p))) := by
        ext p p'
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval X (pderiv (emb p none) (rename (emb p) (aux_sym_7951 p))) = _
          rw [pderiv_rename (h_step_13798 p)]
          exact (aux_sym_10227 z Y h_step_20285 _).2.symm.trans (congrArg z.val (by rw [aeval_rename, h_step_20093]))
        · have h' : Sum.inr p' ∉ (rename (emb p) (aux_sym_7951 p)).vars := fun aux_sym_6589 ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ aux_sym_6589)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval X (pderiv (Sum.inr p') (rename (emb p) (aux_sym_7951 p))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun p _ ↦ hq p
    · change z.val (P.aux_sym_1508 s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [aux_lem_319]
      · simp [h, Ne.symm h, aux_sym_290]
    · have hch := aeval_eq_of_derivation_lem_3 (P.aux_sym_1508 s) Y (ρ p)
      rw [h_step_22640, map_zero] at hch
      rw [← aux_sym_290 z, hch, sum_lem_4 z _ fun l ↦ mul_mem (aux_sym_10227 z Y h_step_20285 _).1 (h_step_3358 s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [aux_lem_585 z (aux_sym_10227 z Y h_step_20285 _).1 (h_step_3358 s l), (aux_sym_10227 z Y h_step_20285 _).2]
      exact mul_comm _ _
  have h_step_4656 : ∀ β, matrixDetDef_2 X v (fun s ↦ Sum.inr (β, s)) = z.val (P.aux_sym_10671 (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.aux_sym_1508 s (u β t)) / z.val (u β t)).det = _
    rw [Pair.aux_sym_10671, det_eq_of_matrix_lem_29 z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, aux_lem_585 z (h_step_8017 s β t) (h_step_9321 β t),
        (aux_sym_63 z (h_step_33724 β t) (h_step_9321 β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_step_8017 j β i) (h_step_9321 β i)
  have hsum : ∑ l, logHeight₁ (X l) = ∑ t, logHeight₁ (z.val (P.x (T t))) +
      ∑ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2)) := Fintype.sum_sum_type _
  rcases hF aux_sym_7356 (Fin P.n) (B × Fin P.n) ρ (by simpa using hcard)
    (fun p ↦ aux_sym_10023 (h_step_13798 p) (hb p)) F X v htan with hex | aux_sym_7472
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := aux_sym_7472 (fun w s ↦ Sum.inr (a w, s)) (fun w s ↦ Sum.inr (b w, s))
      (fun w ↦ by rw [h_step_4656]; exact aux_sym_5952 _) (fun w ↦ by rw [h_step_4656]; exact aux_sym_5952 _)
    have aux_sym_6822 : aux_sym_5267 (matrixDetDef_2 X v) (fun I s ↦ X (I s)) (fun w s ↦ Sum.inr (a w, s))
        (fun w s ↦ Sum.inr (b w, s)) =
        aux_sym_5267 (fun β ↦ z.val (P.aux_sym_10671 (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [aux_sym_5267, h_step_4656]
      rfl
    rw [← aux_sym_6822, ← hsum]
    exact h

private lemma aux_sym_3638 {σ ι : Type} [Fintype σ] [Fintype ι] (a : σ → ℝ) (b : ι → ℝ)
    {H d c m L C D : ℝ} {g aux_sym_7356 : ℕ} (ha : ∀ t, a t ≤ H) (hb : ∀ p, b p ≤ c * (d + m * H))
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hc : 0 ≤ c) (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hK : (card σ + card ι * c * m) * (g + 1) ≤ aux_sym_7356 + 1) (hC : d + C ≤ D) :
    (1 / (aux_sym_7356 + 1) : ℝ) * (∑ t, a t + ∑ p, b p) + C * (1 + L) ≤
      (1 / (g + 1) : ℝ) * H + D * (1 + L) := by
  have h1 : ∑ t, a t ≤ card σ * H := by
    calc ∑ t, a t ≤ ∑ _t : σ, H := Finset.sum_le_sum fun t _ ↦ ha t
      _ = card σ * H := by simp
  have h2 : ∑ p, b p ≤ card ι * (c * m * (d + H)) := by
    calc ∑ p, b p ≤ ∑ _p : ι, c * m * (d + H) := Finset.sum_le_sum fun p _ ↦ (hb p).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hc hd),
            mul_le_mul_of_nonneg_left hm (mul_nonneg hc hH)])
      _ = card ι * (c * m * (d + H)) := by simp
  have hS : ∑ t, a t + ∑ p, b p ≤ (card σ + card ι * c * m) * (d + H) := by
    have : (card σ : ℝ) * H ≤ card σ * (d + H) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    nlinarith
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hgs : (0 : ℝ) < aux_sym_7356 + 1 := by positivity
  have h3 : (1 / (aux_sym_7356 + 1) : ℝ) * (∑ t, a t + ∑ p, b p) ≤ (1 / (g + 1) : ℝ) * (d + H) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
    have h_step_39596 : 0 ≤ d + H := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hK h_step_39596]
  have h4 : (1 / (g + 1) : ℝ) * d ≤ d * (1 + L) := by
    rw [one_div_mul_eq_div]
    exact (div_le_self hd (by linarith)).trans (by nlinarith)
  have h5 : (d + C) * (1 + L) ≤ D * (1 + L) := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

theorem aux_lem_8044 : AuxNs5156 := by
  classical
  intro G G' hL hS hR hF g P T B _ u hP hD hB hu aux_sym_5952
  obtain ⟨h_step_32240, h_step_30107, -, -, -, -, h_step_38964, h_step_41706, -⟩ := hS
  have hG := hL.1
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_step_47354 : g + 1 ≤ G g := by
    have h1 : (g + 2) ^ 1 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    simp only [pow_one] at h1
    omega
  have hM : P.M + 1 ≤ G^[1] g := by have := hP.1; change _ ≤ G g; omega
  have hn1 : P.n ≤ G^[1] g := hn.trans hM
  have hB1 : card B ≤ G^[1] g := hB.trans (aux_sym_5016 hG g)
  have hg1 : g + 1 ≤ G^[1] g := h_step_47354
  have lv : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h ↦ aux_sym_3857 hG h le_rfl
  have hx : ∀ b, aux_sym_9536 g E.y (P.x b) := hP.2.2.1
  obtain ⟨-, -, -, -, -, h_step_34580⟩ := h_step_32240 E g (P.x 0) (P.x 0) (hx 0) (hx 0)
  have hu1 : ∀ β i, aux_sym_9536 (G g) E.y (u β i) := fun β i ↦
    (h_step_30107 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hdy : ∀ s t, aux_sym_9536 (G g) E.y (P.aux_sym_1508 s (E.y t)) := fun s t ↦ by
    change aux_sym_9536 (G g) E.y (P.aux_sym_1508 s (P.x (T t)))
    rw [hD t s]
    split_ifs
    · simpa using h_step_34580 1 (by simpa using Nat.one_le_two_pow)
    · simpa using h_step_34580 0 (by simp)
  have hdu : ∀ s β i, aux_sym_9536 (G (G g)) E.y (P.aux_sym_1508 s (u β i)) := fun s β i ↦
    h_step_41706 E (G g) (P.aux_sym_1508 s) (u β i) ⟨by change card (Fin P.n) ≤ G g; simpa using hn1,
      by change card (Fin P.n) ≤ G g; simpa using hn1, hdy s⟩ (hu1 β i)
  have hui : ∀ β i, aux_sym_9536 (G (G g)) E.y (u β i)⁻¹ := fun β i ↦
    (h_step_32240 E (G g) _ _ (hu1 β i) (hu1 β i)).2.2.2.1
  have h_step_1308 : ∀ β i s, aux_sym_9536 (G (G (G g))) E.y (P.aux_sym_1508 s (u β i) / u β i) := fun β i s ↦ by
    rw [div_eq_mul_inv]
    exact (h_step_32240 E (G (G g)) _ _ (hdu s β i) (hui β i)).2.1
  have hJs : ∀ β, aux_sym_9536 (G (G (G (G g)))) E.y (P.aux_sym_10671 (u β)) := fun β ↦
    (h_step_30107 E (G (G (G g))) (Fin P.n)).2 _ (by simpa using hn1.trans (lv (by norm_num : 1 ≤ 3)))
      fun i s ↦ h_step_1308 β i s
  have hJi : ∀ β, aux_sym_9536 (G (G (G (G (G g))))) E.y (P.aux_sym_10671 (u β))⁻¹ := fun β ↦
    (h_step_32240 E _ _ _ (hJs β) (hJs β)).2.2.2.1
  choose aux_sym_7951 hPb hP0 h_step_8840 using fun p : B × Fin P.n ↦ h_step_38964 E (G g) (u p.1 p.2) (hu1 p.1 p.2)
  set q : B × Fin P.n → P.K := fun p ↦
    aeval (fun o : Option (Fin P.n) ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (aux_sym_7951 p)) with hq
  have hqs : ∀ p, aux_sym_9536 (G (G (G (G g)))) E.y (q p) := by
    intro p
    have hw : ∀ o : Option (Fin P.n),
        aux_sym_9536 (G (G (G g))) E.y (o.elim (u p.1 p.2) (P.x ∘ T)) := by
      intro o
      have h13 := aux_sym_3857 hG (by norm_num : 1 ≤ 3) (le_refl g)
      cases o with
      | none => exact aux_sym_10705 h13 (hu1 p.1 p.2)
      | some t =>
        exact aux_sym_10705 h13 ((h_step_32240 E g (P.x 0) (P.x 0) (hx 0) (hx 0)).2.2.2.2.1 t)
    refine (h_step_30107 E _ (Option (Fin P.n))).1 _ (q p) hw ⟨pderiv none (aux_sym_7951 p), 1, ?_, aux_sym_413 _,
      by simp, by simp [hq]⟩
    refine aux_sym_6714 ?_ (mvpoly_lem_307 none (hPb p))
    have h := (aux_le_lem_4340 hG (i := 2) (j := 3) (b := g) (by norm_num) le_rfl le_rfl).1
    change 2 * G^[2] g ≤ G^[3] g
    omega
  have h_step_42409 : ∀ p, aux_sym_9536 (G (G (G (G (G g))))) E.y (q p)⁻¹ := fun p ↦
    (h_step_32240 E _ _ _ (hqs p) (hqs p)).2.2.2.1
  have h_step_30259 : card B * P.n ≤ G^[1] g := by
    change _ ≤ G g
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 g
    have h3 := Nat.mul_le_mul hB (hn.trans (show P.M + 1 ≤ g + 1 by have := hP.1; omega))
    nlinarith
  obtain ⟨h_step_4515, h_step_953, hH⟩ := hR E (G g) (Fin (P.M + 1)) P.x
    (Finset.univ.image fun p : B × Fin P.n ↦ u p.1 p.2)
    ⟨by change card (Fin P.n) ≤ G g; simpa using hn1, by simpa using hM,
      fun l ↦ aux_sym_10705 (aux_sym_5016 hG g) (hx l)⟩
    (finset_of_card_lem_3 _ (fun p ↦ hu1 p.1 p.2) (by simpa using h_step_30259))
    (fun f _ ↦ by rw [show gen P.x = ⊤ from P.intermediate_field_fld_3]; exact IntermediateField.mem_top)
  let extra : Fin (P.M + 1) ⊕ (B × Fin P.n) ⊕ (B × Fin P.n) ⊕ (Fin P.n × B × Fin P.n) ⊕ B ⊕ B ⊕
      (B × Fin P.n) ⊕ (B × Fin P.n) → P.K :=
    Sum.elim P.x <| Sum.elim (fun p ↦ u p.1 p.2) <| Sum.elim (fun p ↦ (u p.1 p.2)⁻¹) <|
      Sum.elim (fun p ↦ P.aux_sym_1508 p.1 (u p.2.1 p.2.2)) <| Sum.elim (fun β ↦ P.aux_sym_10671 (u β)) <|
      Sum.elim (fun β ↦ (P.aux_sym_10671 (u β))⁻¹) <| Sum.elim q fun p ↦ (q p)⁻¹
  have hN : ∀ k ≤ 5, G^[k] g ≤ G^[5] g := fun k hk ↦ lv hk
  have aux_sym_9549 : ∀ k, aux_sym_9536 (G^[5] g) E.y (extra k) := by
    rintro (b | p | p | p | β | β | p | p)
    · exact aux_sym_10705 ((aux_sym_5016 hG g).trans (hN 1 (by norm_num))) (hx b)
    · exact aux_sym_10705 (hN 1 (by norm_num)) (hu1 p.1 p.2)
    · exact aux_sym_10705 (hN 2 (by norm_num)) (hui p.1 p.2)
    · exact aux_sym_10705 (hN 2 (by norm_num)) (hdu p.1 p.2.1 p.2.2)
    · exact aux_sym_10705 (hN 4 (by norm_num)) (hJs β)
    · exact hJi β
    · exact aux_sym_10705 (hN 4 (by norm_num)) (hqs p)
    · exact h_step_42409 p
  have hcard : card (Fin (P.M + 1) ⊕ (B × Fin P.n) ⊕ (B × Fin P.n) ⊕ (Fin P.n × B × Fin P.n) ⊕ B ⊕
      B ⊕ (B × Fin P.n) ⊕ (B × Fin P.n)) ≤ G^[5] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h_step_21241 : 8 ≤ G^[2] g := by
      have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := hG.2 (G g)
      change 8 ≤ G (G g)
      nlinarith
    have h2 : card B * P.n ≤ G^[2] g := h_step_30259.trans (lv (i := 1) (j := 2) (by norm_num))
    have h3 : P.n * (card B * P.n) ≤ G^[2] g :=
      (aux_le_lem_4340 hG (i := 1) (j := 2) (by norm_num) hn1 h_step_30259).2
    have h4 := (aux_le_lem_4340 hG (i := 2) (j := 3) (by norm_num) h_step_21241 (le_refl (G^[2] g))).2
    have h5 : P.M + 1 ≤ G^[2] g := hM.trans (lv (by norm_num))
    have aux_sym_10106 : card B ≤ G^[2] g := hB1.trans (lv (by norm_num))
    have h7 := hN 3 (by norm_num)
    omega
  refine ⟨h_step_4515 ∪ Finset.univ.image extra, aux_lem_8730 ?_ (of_finset_lem_119 (aux_lem_8730 (hN 2 (by norm_num)) h_step_953)
    (finset_of_card_lem_3 extra aux_sym_9549 hcard)), ?_⟩
  · exact (aux_le_lem_4340 hG (i := 5) (j := 6) (by norm_num) le_rfl le_rfl).1.trans
      ((lv (by norm_num : 6 ≤ 99)).trans (hL.2 g))
  intro F _ _ z hz
  have hE : ∀ k, extra k ∈ z.A := fun k ↦
    hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ hE (.inl b)
  have h_step_46070 : ∀ β, P.aux_sym_10671 (u β) ∈ z.A := fun β ↦ hE (.inr (.inr (.inr (.inr (.inl β)))))
  have h_step_45786 : ∀ β, (P.aux_sym_10671 (u β))⁻¹ ∈ z.A := fun β ↦
    hE (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  have h_step_290 : ∀ p, q p ∈ z.A := fun p ↦ hE (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
  have h_step_45316 : ∀ p, (q p)⁻¹ ∈ z.A := fun p ↦
    hE (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))
  have hx1 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
    intro b
    have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
      ext k
      fin_cases k
      · rfl
      · simp [P.x_zero, aux_lem_319]
    rw [logHeight₁_eq_logHeight, h]
    exact logHeight_comp_le _ _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hu2 : ∀ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2)) ≤
      G (G g) * (finrank ℚ F + ((P.M + 1 : ℕ) : ℝ) * logHeight fun i ↦ z.val (P.x i)) := by
    intro p
    have h := hH F z (fun f hf ↦ hz f (Finset.mem_union_left _ hf)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have hs : ∑ l, ht (z.val (P.x l)) ≤
        ((P.M + 1 : ℕ) : ℝ) * ((logHeight fun i ↦ z.val (P.x i)) / finrank ℚ F) := by
      calc ∑ l, ht (z.val (P.x l))
          ≤ ∑ _l : Fin (P.M + 1), (logHeight fun i ↦ z.val (P.x i)) / finrank ℚ F :=
            Finset.sum_le_sum fun l _ ↦ div_le_div_of_nonneg_right (hx1 l) hd.le
        _ = _ := by simp
    have e1 : logHeight₁ (z.val (u p.1 p.2)) = ht (z.val (u p.1 p.2)) * finrank ℚ F := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [e1]
    calc ht (z.val (u p.1 p.2)) * finrank ℚ F
        ≤ G (G g) * (1 + ((P.M + 1 : ℕ) : ℝ) * ((logHeight fun i ↦ z.val (P.x i)) /
            finrank ℚ F)) * finrank ℚ F :=
          mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left (by linarith)
            (Nat.cast_nonneg _))) hd.le
      _ = _ := by field_simp
  have h_step_14704 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hK : (P.n + card B * P.n * G (G g) * (P.M + 1)) * (g + 1) ≤ G^[6] g := by
    have h1 := (aux_le_lem_4340 hG (i := 2) (j := 3) (by norm_num)
      (h_step_30259.trans (lv (by norm_num : 1 ≤ 2))) (le_refl (G^[2] g))).2
    have h2 := (aux_le_lem_4340 hG (i := 3) (j := 4) (by norm_num) h1
      (hM.trans (lv (by norm_num : 1 ≤ 3)))).2
    have h3 := (aux_le_lem_4340 hG (i := 4) (j := 5) (by norm_num)
      (hn1.trans (lv (by norm_num : 1 ≤ 4))) h2).1
    have h4 := (aux_le_lem_4340 hG (i := 5) (j := 6) (by norm_num) h3
      (hg1.trans (lv (by norm_num : 1 ≤ 5)))).2
    exact h4
  have hcs : P.n + card B * P.n ≤ G^[6] g := by
    have := (aux_le_lem_4340 hG (i := 1) (j := 6) (by norm_num) hn1 h_step_30259).1
    exact this
  have hC : ∀ d, d + auxDef_4561 G (G^[6] g) d ≤ G' (g + d) := by
    intro d
    have h1 : G^[6] g + d ≤ G^[7] (g + d) := (aux_le_lem_4340 hG (i := 6) (j := 7) (by norm_num)
      (aux_sym_3857 hG le_rfl (by omega)) (aux_sym_3857 hG (Nat.zero_le 6) (by omega))).1
    have h2 : G (G^[6] g + d) ≤ G^[8] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h1
    have h3 := (aux_le_lem_4340 hG (i := 8) (j := 9) (by norm_num)
      (aux_sym_3857 hG (a := d) (Nat.zero_le 8) (by omega)) h2).1
    exact h3.trans ((aux_sym_3857 hG (by norm_num : 9 ≤ 99) le_rfl).trans (hL.2 _))
  rcases aux_sym_6610 hF P T hD u aux_sym_7951 (G^[6] g) hcs
    (fun p ↦ aux_sym_6714 (lv (by norm_num : 2 ≤ 6)) (hPb p)) hP0 z (fun t ↦ hxA _)
    (fun β i ↦ hE (.inr (.inl (β, i)))) (fun β i ↦ hE (.inr (.inr (.inl (β, i)))))
    (fun s β i ↦ hE (.inr (.inr (.inr (.inl (s, β, i))))))
    (fun β ↦ (aux_sym_63 z (h_step_46070 β) (h_step_45786 β) (aux_sym_5952 β)).1)
    (fun p ↦ (aux_sym_63 z (h_step_290 p) (h_step_45316 p) (h_step_8840 p)).1) with hex | aux_sym_7472
  · refine Or.inl (aux_lem_7501 ?_ hex)
    rw [← Function.iterate_succ_apply' G 6 g]
    exact (lv (by norm_num : 7 ≤ 99)).trans (hL.2 g)
  · refine Or.inr fun a b ↦ (aux_sym_7472 a b).trans ?_
    refine aux_sym_3638 _ _ (fun t ↦ hx1 _) hu2 (logHeight_nonneg _) hd.le (Nat.cast_nonneg _)
      (by norm_num) h_step_14704 ?_ (by exact_mod_cast hC (finrank ℚ F))
    simp only [Fintype.card_fin, Fintype.card_prod]
    exact_mod_cast hK.trans (Nat.le_succ _)

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
