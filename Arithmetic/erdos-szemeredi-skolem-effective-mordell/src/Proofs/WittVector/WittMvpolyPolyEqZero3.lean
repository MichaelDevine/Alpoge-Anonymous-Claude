import Proofs.WittVector.WittMvpolyPoly42
import Proofs.WittVector.WittDerivationMvpoly4

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem coeff_eval_eq_zero_of_witt_lem (x : WittVector p R) :
    eval₂Hom (Int.castRingHom R) ![x.coeff 0, 0] (aux_sym_5167.D.wittMvpolyAevalDef p) = 0 := by
  have h := aux_sym_5167.D.coeff_eq_of_witt_lem_5 p x 0
  simp only [add_zero, WittVector.zero_coeff] at h
  linear_combination -h

private theorem witt_coeff_eq_of_poly_lem [CharP R p] (P : Polynomial (WittVector p R))
    (θ : WittVector p R) :
    (P.eval θ).coeff 1 = (P.eval (WittVector.teichmuller p (θ.coeff 0))).coeff 1 +
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ : ∃ e, e = WittVector.teichmuller p (θ.coeff 0) := ⟨_, rfl⟩
  rw [← he]
  have he0 : e.coeff 0 = θ.coeff 0 := by rw [he, WittVector.teichmuller_coeff_zero]
  have he1 : e.coeff 1 = 0 := by rw [he, WittVector.teichmuller_coeff_pos p _ 1 one_pos]
  have aux_sym_8602 : (θ - e).coeff 0 = 0 := by
    simp only [← WittVector.constantCoeff_apply, map_sub]
    simp only [WittVector.constantCoeff_apply, he0, sub_self]
  have h_step_23650 : (θ - e).coeff 1 = θ.coeff 1 := by
    have h := aux_sym_5167.D.coeff_eq_of_witt_lem_5 p e (θ - e)
    rw [add_sub_cancel, aux_sym_8602, coeff_eval_eq_zero_of_witt_lem, he1] at h
    linear_combination -h
  have hd : (P.derivative.eval e).coeff 0 = (P.derivative.eval θ).coeff 0 := by
    simp only [← WittVector.constantCoeff_apply, ← Polynomial.eval₂_at_apply]
    simp only [WittVector.constantCoeff_apply, he0]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P e (θ - e)
  rw [add_sub_cancel] at hk
  have aux_sym_989 : (P.derivative.eval e * (θ - e)).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, aux_sym_8602, mul_zero]
  have hb1 : (P.derivative.eval e * (θ - e)).coeff 1 =
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
    rw [aux_sym_5167.D.coeff_lem_2, aux_sym_8602, h_step_23650, hd, zero_pow hp0, zero_mul, add_zero]
  have aux_sym_6142 : (k * (θ - e) ^ 2).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, pow_two, WittVector.mul_coeff_zero, aux_sym_8602, zero_mul, mul_zero]
  have aux_sym_6640 : (k * (θ - e) ^ 2).coeff 1 = 0 := by
    rw [aux_sym_5167.D.coeff_lem_2, pow_two, aux_sym_5167.D.coeff_lem_2, WittVector.mul_coeff_zero, aux_sym_8602]
    simp [hp0]
  rw [hk, aux_sym_5167.D.coeff_eq_of_witt_lem_5, aux_sym_6640, aux_sym_6142, coeff_eval_eq_zero_of_witt_lem, aux_sym_5167.D.coeff_eq_of_witt_lem_5, aux_sym_989,
    coeff_eval_eq_zero_of_witt_lem, hb1]
  ring

variable {L : Type} (A : Subring R)

private theorem aeval_mem_of_mvpoly_lem_35 {x : L → R} (hx : ∀ l, x l ∈ A) (F : MvPolynomial L ℤ) :
    aeval x F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using A.add_mem hf hg
  | mul_X f l hf => simpa using A.mul_mem hf (hx l)

private theorem coeff_aeval_mem_of_witt_lem_2 {x : L → WittVector p R} (hx : ∀ l j, (x l).coeff j ∈ A)
    (F : MvPolynomial L ℤ) (j : ℕ) : (aeval x F).coeff j ∈ A := by
  let y : L → WittVector p A := fun l ↦ WittVector.mk p fun j ↦ ⟨(x l).coeff j, hx l j⟩
  have hy : x = fun l ↦ WittVector.map A.subtype (y l) := by
    funext l
    ext j
    simp [y, WittVector.map_coeff]
  have h : aeval x F = WittVector.map A.subtype (aeval y F) := by
    rw [hy]
    exact (DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) A.subtype).toIntAlgHom) F).symm
  rw [h, WittVector.map_coeff]
  exact ((aeval y F).coeff j).2

private theorem witt_coeff_mem_lem_3 {t : R} (ht : t ∈ A) (j : ℕ) :
    (WittVector.teichmuller p t).coeff j ∈ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p t j hj]
    exact A.zero_mem

private theorem coeff_aeval_eq_of_mvpoly_lem_19 (x : L → WittVector p R) (F : MvPolynomial L ℤ) :
    (aeval x F).coeff 0 = aeval (fun l ↦ (x l).coeff 0) F := by
  rw [← WittVector.constantCoeff_apply]
  exact DFunLike.congr_fun (comp_aeval x (WittVector.constantCoeff (p := p) (R := R)).toIntAlgHom) F

end Witt


section AuxStruct121
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

private def finsetDef_148 (T : Finset ι) : Set (aux_sym_384 fun _ : ι ↦ 2) := {v | v.1.1 ∈ T ∨ v.1.2 = 0}

omit [Fact p.Prime] in
private theorem coeff_lem_88 (l : ι) (j : ℕ) (hj : j < 2) :
    (aux_sym_3790 p (fun _ : ι ↦ 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  rw [aux_sym_3790, WittVector.coeff_mk, dite_eq_left_of_eq_true (eq_true hj)]

omit [Fact p.Prime] in
private theorem coeff_mem_of_finset_lem {T : Finset ι} {l : ι} (hl : l ∈ T) (j : ℕ) :
    (aux_sym_3790 p (fun _ : ι ↦ 2) K l).coeff j ∈ supported K (finsetDef_148 T) := by
  rw [aux_sym_3790, WittVector.coeff_mk]
  split_ifs
  · exact X_mem_supported.2 (Or.inl hl)
  · exact zero_mem _

private theorem aeval_of_mvpoly_poly_lem_4 {T : Finset ι} {R : Type} [CommRing R] (x : ι → R) (l : ι)
    (q : Polynomial (MvPolynomial T ℤ)) :
    aeval x (mvpolyPolyAlgHomDef_9 (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q) =
      (q.map (aeval fun i : T ↦ x i.1).toRingHom).eval (x l) := by
  rw [mvpolyPolyAlgHomDef_9, Polynomial.eval_map]
  change (aeval x).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun F ↦ by
      induction F using MvPolynomial.induction_on <;> simp_all
  · exact aeval_X _ _

private theorem aux_sym_4029 (T : Finset ι) (f : MvPolynomial ι ℤ) :
    aux_sym_9980 p K f ∈ supported K (finsetDef_148 T) := by
  rw [aux_sym_9980, wittMvpolyAevalDef_2, coeff_aeval_eq_of_mvpoly_lem_19]
  refine Subalgebra.pow_mem _ (aeval_mem_of_mvpoly_lem_35 (supported K _).toSubring (fun l ↦ ?_) f) p
  rw [coeff_lem_88 p K l 0 two_pos]
  exact X_mem_supported.2 (Or.inr rfl)

private theorem poly_coeff_mem_lem [CharP K p] (𝒟 : AuxNs385 ι)
    (v : aux_sym_384 fun _ : ι ↦ 2) (aux_sym_6589 : v.1.1 ∉ 𝒟.T) (h1 : v.1.2 = 1) :
    (wittMvpolyAevalDef_2 p K (𝒟.rel ⟨v.1.1, aux_sym_6589⟩)).coeff 1 - aux_sym_9980 p K (mvpolyPolyAlgHomDef_9
      (fun i : 𝒟.T ↦ X i.1) (X v.1.1) (Polynomial.derivative (𝒟.ν ⟨v.1.1, aux_sym_6589⟩))) * X v ∈
      supported K (finsetDef_148 𝒟.T) := by
  classical
  obtain ⟨⟨l, j⟩, hj⟩ := v
  dsimp only at aux_sym_6589 h1 ⊢
  subst h1
  have hrel : wittMvpolyAevalDef_2 p K (𝒟.rel ⟨l, aux_sym_6589⟩) = ((𝒟.ν ⟨l, aux_sym_6589⟩).map
      (aeval fun i : 𝒟.T ↦ aux_sym_3790 p (fun _ : ι ↦ 2) K i.1).toRingHom).eval
        (aux_sym_3790 p (fun _ : ι ↦ 2) K l) := aeval_of_mvpoly_poly_lem_4 _ _ _
  rw [hrel, aux_sym_9980, wittMvpolyAevalDef_2, aeval_of_mvpoly_poly_lem_4, ← Polynomial.derivative_map,
    ← coeff_lem_88 p K l 1 one_lt_two, witt_coeff_eq_of_poly_lem, add_sub_cancel_right]
  set t := WittVector.teichmuller p ((aux_sym_3790 p (fun _ : ι ↦ 2) K l).coeff 0)
  let y : ι → WittVector p (AuxNs536 K 2 ι) := fun i ↦
    if i = l then t else if i ∈ 𝒟.T then aux_sym_3790 p (fun _ : ι ↦ 2) K i else 0
  have hT : (fun i : 𝒟.T ↦ y i.1) = fun i ↦ aux_sym_3790 p (fun _ : ι ↦ 2) K i.1 :=
    funext fun i ↦ by simp [y, ne_of_mem_of_not_mem i.2 aux_sym_6589, i.2]
  have hy : ((𝒟.ν ⟨l, aux_sym_6589⟩).map (aeval fun i : 𝒟.T ↦ aux_sym_3790 p (fun _ : ι ↦ 2) K i.1).toRingHom).eval t =
      aeval y (𝒟.rel ⟨l, aux_sym_6589⟩) := by
    rw [AuxNs385.rel, aeval_of_mvpoly_poly_lem_4, hT]
    simp [y]
  rw [hy]
  refine coeff_aeval_mem_of_witt_lem_2 (supported K _).toSubring (fun i k ↦ ?_) _ 1
  simp only [y]
  split_ifs with hl hT'
  · refine witt_coeff_mem_lem_3 _ ?_ k
    rw [coeff_lem_88 p K l 0 two_pos]
    exact X_mem_supported.2 (Or.inr rfl)
  · exact coeff_mem_of_finset_lem p K hT' k
  · simp

end AuxStruct121


section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private theorem mvpoly_le_of_poly_finset_lem {T : Finset ι} (l : ι) {q : Polynomial (MvPolynomial T ℤ)}
    {g : ℕ} (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (mvpolyPolyAlgHomDef_9 (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q).totalDegree ≤ 2 * g := by
  rw [mvpolyPolyAlgHomDef_9, Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk : k ≤ g := by have := Finset.mem_range.1 hk; omega
  have h1 : ((aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom (q.coeff k)).totalDegree ≤
      g := by
    have e (F : MvPolynomial T ℤ) : (aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom F =
        rename Subtype.val F := by
      induction F using MvPolynomial.induction_on <;> simp_all
    rw [e]
    exact (totalDegree_rename_le _ _).trans (hc k)
  have h2 : ((X l : MvPolynomial ι ℤ) ^ k).totalDegree ≤ k :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ g + k := add_le_add h1 h2
    _ ≤ 2 * g := by omega

private theorem mvpoly_poly_le_lem_6 {T : Type} {q : Polynomial (MvPolynomial T ℤ)} {g : ℕ}
    (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (Polynomial.derivative q).natDegree ≤ g ∧
      ∀ k, ((Polynomial.derivative q).coeff k).totalDegree ≤ g := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by omega), fun k ↦ ?_⟩
  rw [Polynomial.coeff_derivative]
  have h : ((k : MvPolynomial T ℤ) + 1).totalDegree = 0 := by
    rw [show ((k : MvPolynomial T ℤ) + 1) = C ((k : ℤ) + 1) by simp]
    exact totalDegree_C _
  exact (totalDegree_mul _ _).trans (by rw [h, add_zero]; exact hc _)

variable (p K) in
private theorem mem_of_mvpoly_lem_83 [CharP K p] (hC : mvpolyPrimeCoeffDef_20) {f : MvPolynomial ι ℤ} {c : ℕ}
    (hf : f.totalDegree ≤ c) :
    aux_sym_9980 p K f ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 c ∧
      (wittMvpolyAevalDef_2 p K f).coeff 1 ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 c := by
  obtain ⟨h0, h1⟩ := (hC p K ι f).1 c 1 1 hf zero_le_one fun _ ↦ le_rfl
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := aux_mem_lem_1507 h0 p
  rw [show (p : ℝ) * (c * 1 / p) = c by field_simp] at h
  exact ⟨h, by simpa using h1⟩

private theorem aux_sym_6652 {Q : AuxNs536 K 2 ι} {a b : ℝ} (h : Q ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 a)
    (hab : a ≤ b) : Q ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 b :=
  aux_sym_6919.2 fun m hm ↦ (aux_sym_6919.1 h m hm).trans hab

private theorem aux_mem_lem_241 (m : aux_sym_87 fun _ : ι ↦ 2) :
    (monomial m 1 : AuxNs536 K 2 ι) ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (aux_sym_377 p 1 m) :=
  aux_sym_6919.2 fun a ha ↦ by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem prod_mem_lem_31 {β : Type} (s : Finset β) (f : β → AuxNs536 K 2 ι) {c : ℝ}
    (h : ∀ b ∈ s, f b ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 c) :
    ∏ b ∈ s, f b ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (s.card * c) := by
  induction s using Finset.cons_induction with
  | empty => simpa [aux_sym_377] using aux_mem_lem_241 (p := p) (K := K) (0 : aux_sym_87 fun _ : ι ↦ 2)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    convert aux_sym_3570 (h a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb)) using 2
    push_cast
    ring

private theorem of_submodule_lem_3 (H : Submodule K (AuxNs536 K 2 ι)) {r r' : ℝ} (h : r ≤ r') :
    H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 r ≤ H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 r' :=
  mul_le_mul' le_rfl fun _ hx ↦ aux_sym_6652 hx h

private theorem mem_of_submodule_lem_61 {H : Submodule K (AuxNs536 K 2 ι)} {x y : AuxNs536 K 2 ι} {r k : ℝ}
    (hx : x ∈ H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 r) (hy : y ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 k) :
    x * y ∈ H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (r + k) := by
  have h : H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 r * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 k ≤
      H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (r + k) := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ aux_sym_3570 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

end Degrees


section Substitution
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def finsuppDef_42 (D : aux_sym_384 (fun _ : ι ↦ 2) → Prop) [DecidablePred D] (m : aux_sym_87 fun _ : ι ↦ 2) :
    ℕ :=
  Finsupp.weight (fun v ↦ if D v then 1 else 0) m

variable (p) in
private def submoduleAevalDef (H : Submodule K (AuxNs536 K 2 ι)) (D : aux_sym_384 (fun _ : ι ↦ 2) → Prop)
    [DecidablePred D] (b : AuxNs536 K 2 ι) (s : aux_sym_384 (fun _ : ι ↦ 2) → AuxNs536 K 2 ι) (β : ℝ)
    (m : aux_sym_87 fun _ : ι ↦ 2) : Prop :=
  (finsuppDef_42 D m : ℝ) ≤ aux_sym_377 p 1 m ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) =
      b ^ finsuppDef_42 D m * monomial m 1 ∧
    aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (aux_sym_377 p 1 m + β * finsuppDef_42 D m) ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) -
        aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (aux_sym_377 p 1 m + β * finsuppDef_42 D m)

variable {H : Submodule K (AuxNs536 K 2 ι)} {D : aux_sym_384 (fun _ : ι ↦ 2) → Prop} [DecidablePred D]
  {b : AuxNs536 K 2 ι} {s : aux_sym_384 (fun _ : ι ↦ 2) → AuxNs536 K 2 ι} {β : ℝ}

private theorem aux_lem_7154 : submoduleAevalDef p H D b s β 0 := by
  refine ⟨by simp [finsuppDef_42, aux_sym_377], by simp [finsuppDef_42], ?_, by simp⟩
  simpa [aux_sym_377, finsuppDef_42] using aux_mem_lem_241 (p := p) (K := K) (0 : aux_sym_87 fun _ : ι ↦ 2)

private theorem aux_lem_22850 (hb : b ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 β)
    {m₁ m₂ : aux_sym_87 fun _ : ι ↦ 2} (h₁ : submoduleAevalDef p H D b s β m₁)
    (h₂ : submoduleAevalDef p H D b s β m₂) : submoduleAevalDef p H D b s β (m₁ + m₂) := by
  obtain ⟨c₁, e₁, d₁, r₁⟩ := h₁
  obtain ⟨c₂, e₂, d₂, r₂⟩ := h₂
  have hn : finsuppDef_42 D (m₁ + m₂) = finsuppDef_42 D m₁ + finsuppDef_42 D m₂ := map_add _ _ _
  have hg : aux_sym_377 p 1 (m₁ + m₂) = aux_sym_377 p 1 m₁ + aux_sym_377 p 1 m₂ := map_add _ _ _
  have hr : aux_sym_377 p 1 (m₁ + m₂) + β * (finsuppDef_42 D (m₁ + m₂) : ℝ) =
      aux_sym_377 p 1 m₁ + β * finsuppDef_42 D m₁ + (aux_sym_377 p 1 m₂ + β * finsuppDef_42 D m₂) := by
    rw [hg, hn]
    push_cast
    ring
  have hm : (monomial (m₁ + m₂) (1 : K) : AuxNs536 K 2 ι) = monomial m₁ 1 * monomial m₂ 1 := by
    rw [monomial_mul_monomial, one_mul]
  have hΦ : aeval (fun v ↦ if D v then b * X v else X v) (monomial m₂ (1 : K)) ∈
      submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (aux_sym_377 p 1 m₂ + β * finsuppDef_42 D m₂) := by
    rw [e₂]
    exact aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1507 hb _) (aux_mem_lem_241 m₂)) (le_of_eq (by ring))
  refine ⟨by rw [hn, hg]; push_cast; linarith, by rw [hm, map_mul, e₁, e₂, hn]; ring, ?_, ?_⟩
  · rw [hm, map_mul, hr]
    exact aux_sym_3570 d₁ d₂
  · rw [hm, map_mul, map_mul, hr]
    have key : ∀ x y z w : AuxNs536 K 2 ι, x * y - z * w = (x - z) * y + (y - w) * z := fun _ _ _ _ ↦ by
      ring
    rw [key]
    refine add_mem (mem_of_submodule_lem_61 r₁ hΦ) ?_
    exact of_submodule_lem_3 H (le_of_eq (by ring)) (mem_of_submodule_lem_61 r₂ d₁)

private theorem finsupp_lem_39 (hD : ∀ v, D v → v.1.2 = 1)
    (hs : ∀ v, D v → s v ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (v : aux_sym_384 fun _ : ι ↦ 2) : submoduleAevalDef p H D b s β (Finsupp.single v 1) := by
  have hX : (monomial (Finsupp.single v 1) (1 : K) : AuxNs536 K 2 ι) = X v := rfl
  have aux_sym_8921 : aux_sym_377 p 1 (Finsupp.single v 1) = aux_sym_3308 p v := by simp [aux_sym_377, Finsupp.weight_single]
  have hn : finsuppDef_42 D (Finsupp.single v 1) = if D v then 1 else 0 := by
    simp [finsuppDef_42, Finsupp.weight_single]
  have hX' := aux_mem_lem_241 (p := p) (K := K) (Finsupp.single v 1)
  rw [hX, aux_sym_8921] at hX'
  by_cases h : D v
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : aux_sym_3308 p v = 1 := by simp [aux_sym_3308, hD v h, hp]
    have hr : 1 + β =
        aux_sym_377 p 1 (Finsupp.single v 1) + β * (finsuppDef_42 D (Finsupp.single v 1) : ℝ) := by
      simp [aux_sym_8921, hn, h, h1]
    refine ⟨by simp [hn, aux_sym_8921, h, h1], ?_, ?_, ?_⟩
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_one]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hs v h
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hd v h
  · have hr : aux_sym_377 p 1 (Finsupp.single v 1) =
        aux_sym_377 p 1 (Finsupp.single v 1) + β * (finsuppDef_42 D (Finsupp.single v 1) : ℝ) := by
      simp [hn, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [aux_sym_8921, hn]
      simp only [h, ↓reduceIte, Nat.cast_zero]
      unfold aux_sym_3308
      positivity
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_zero, one_mul]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr, aux_sym_8921]
      exact hX'
    · simp only [hX, aeval_X, h, ↓reduceIte, sub_self]
      exact zero_mem _

private theorem aux_lem_28817 (hb : b ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 β)
    (hD : ∀ v, D v → v.1.2 = 1) (hs : ∀ v, D v → s v ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (m : aux_sym_87 fun _ : ι ↦ 2) : submoduleAevalDef p H D b s β m := by
  induction m using Finsupp.induction_linear with
  | zero => exact aux_lem_7154
  | add m₁ m₂ h₁ h₂ => exact aux_lem_22850 hb h₁ h₂
  | single v k =>
    induction k with
    | zero =>
      rw [Finsupp.single_zero]
      exact aux_lem_7154
    | succ k ih =>
      rw [Finsupp.single_add]
      exact aux_lem_22850 hb ih (finsupp_lem_39 hD hs hd v)

end Substitution


section Bounds

private theorem aux_le_lem_10040 (g : ℕ) : g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ 4 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_7902 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g + (2 * g * g + 2 * g) * g ≤ G' g := by
  have hG (b : ℕ) : b ≤ G b :=
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hL.1.2 b)
  have aux_sym_6565 (n : ℕ) : ∀ b, b ≤ G^[n] b := by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (hG b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  calc _ ≤ (g + 2) ^ (g + 2) := aux_le_lem_10040 g
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := aux_sym_6565 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

private theorem eq_zero_of_mvpoly_lem_9 {σ K : Type} [Field K] {s : Set σ}
    {Q : MvPolynomial σ K} (hQ : Q ∈ supported K s) {v : σ} (aux_sym_6589 : v ∉ s) : Q.degreeOf v = 0 := by
  by_contra h
  exact aux_sym_6589 (mem_supported.1 hQ (Finset.mem_coe.2 (mem_vars_iff_degreeOf_ne_zero.2 h)))

end Bounds

theorem aux_lem_4271 : auxDef_3475 := by
  intro hC G G' hL _ ι _ _ 𝒟 g hs p _ K _ _ A hA
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let D (l : {l // l ∉ 𝒟.T}) : AuxNs536 K 2 ι := aux_sym_9980 p K (mvpolyPolyAlgHomDef_9 (fun i : 𝒟.T ↦
    (X i.1 : MvPolynomial ι ℤ)) (X l.1) (Polynomial.derivative (𝒟.ν l)))
  let R (l : {l // l ∉ 𝒟.T}) : AuxNs536 K 2 ι := (wittMvpolyAevalDef_2 p K (𝒟.rel l)).coeff 1
  let E (l : {l // l ∉ 𝒟.T}) : AuxNs536 K 2 ι := ∏ m ∈ Finset.univ.erase l, D m
  have h_step_4656 : aux_sym_9980 p K 𝒟.aux_sym_211 = ∏ l, D l := by
    simp only [D, AuxNs385.aux_sym_211, aux_sym_9980, wittMvpolyAevalDef_2, map_prod, ← WittVector.constantCoeff_apply,
      Finset.prod_pow]
  have hDE (l) : aux_sym_9980 p K 𝒟.aux_sym_211 = D l * E l := by
    rw [h_step_4656, Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have hcard : Fintype.card {l // l ∉ 𝒟.T} ≤ g :=
    (Fintype.card_subtype_le _).trans hs.card_le
  have hD (l) : D l ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    obtain ⟨h_step_48525, h2'⟩ := mvpoly_poly_le_lem_6 h1 fun k ↦ (h2 k).1
    exact_mod_cast (mem_of_mvpoly_lem_83 p K hC (mvpoly_le_of_poly_finset_lem l.1 h_step_48525 h2')).1
  have hR (l) : R l ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    exact_mod_cast (mem_of_mvpoly_lem_83 p K hC (mvpoly_le_of_poly_finset_lem l.1 h1 fun k ↦ (h2 k).1)).2
  have aux_sym_8200 (s : Finset {l // l ∉ 𝒟.T}) :
      ∏ l ∈ s, D l ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (2 * g * g) := by
    refine aux_sym_6652 (prod_mem_lem_31 s D fun l _ ↦ hD l) ?_
    have : (s.card : ℝ) ≤ g := by exact_mod_cast (Finset.card_le_univ s).trans hcard
    nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * g * g + 2 * g := ⟨_, rfl⟩
  have h_step_37572 : aux_sym_9980 p K 𝒟.aux_sym_211 ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 β :=
    aux_sym_6652 (h_step_4656 ▸ aux_sym_8200 Finset.univ) (by linarith)
  have hX (v : aux_sym_384 fun _ : ι ↦ 2) (h : v.1.2 = 1) : X v ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 1 := by
    refine aux_sym_6919.2 fun a ha ↦ ?_
    rw [support_X, Finset.mem_singleton] at ha
    subst ha
    simp [aux_sym_377, Finsupp.weight_single, aux_sym_3308, h, hp]
  let aux_sym_4569 (v : aux_sym_384 fun _ : ι ↦ 2) : Prop := v.1.1 ∉ 𝒟.T ∧ v.1.2 = 1
  let s (v : aux_sym_384 fun _ : ι ↦ 2) : AuxNs536 K 2 ι := if h : v.1.1 ∈ 𝒟.T then 0 else
    aux_sym_9980 p K 𝒟.aux_sym_211 * X v - E ⟨v.1.1, h⟩ * R ⟨v.1.1, h⟩
  let H : Submodule K (AuxNs536 K 2 ι) :=
    Submodule.span K {a | ∃ i, ∃ j < 2, a = (wittMvpolyAevalDef_2 p K (𝒟.rel i)).coeff j}
  have hs' (v) (h : aux_sym_4569 v) : s v ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    simp only [s, h.1, ↓reduceDIte]
    refine sub_mem (aux_sym_6652 (aux_sym_3570 h_step_37572 (hX v h.2)) (by linarith)) ?_
    exact aux_sym_6652 (aux_sym_3570 (aux_sym_8200 _) (hR _)) (by linarith)
  have hd (v) (h : aux_sym_4569 v) :
      aux_sym_9980 p K 𝒟.aux_sym_211 * X v - s v ∈ H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    have hmem : R ⟨v.1.1, h.1⟩ ∈ H := Submodule.subset_span (R := K)
      (s := {a | ∃ i, ∃ j < 2, a = (wittMvpolyAevalDef_2 p K (𝒟.rel i)).coeff j})
      ⟨⟨v.1.1, h.1⟩, 1, one_lt_two, rfl⟩
    have hE : E ⟨v.1.1, h.1⟩ ∈ submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (1 + β) :=
      aux_sym_6652 (aux_sym_8200 _) (by linarith)
    simp only [s, h.1, ↓reduceDIte, sub_sub_cancel]
    rw [show E ⟨v.1.1, h.1⟩ * R ⟨v.1.1, h.1⟩ = R ⟨v.1.1, h.1⟩ * E ⟨v.1.1, h.1⟩ from mul_comm _ _]
    exact Submodule.mul_mem_mul hmem hE
  have key := aux_lem_28817 h_step_37572 (fun v h ↦ h.2) hs' hd
  let ψ : AuxNs536 K 2 ι →ₐ[K] AuxNs536 K 2 ι := aeval (fun v ↦ if aux_sym_4569 v then s v else X v)
  have hψ (Q : AuxNs536 K 2 ι) : ψ Q ∈ supported K (finsetDef_148 𝒟.T) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [ψ] using Subalgebra.algebraMap_mem (supported K _) a
    | add f₁ f₂ hf₁ hf₂ => simpa [ψ] using add_mem hf₁ hf₂
    | mul_X f v hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      by_cases h : aux_sym_4569 v
      · have aux_sym_6589 := poly_coeff_mem_lem p K 𝒟 v h.1 h.2
        have hE : E ⟨v.1.1, h.1⟩ ∈ supported K (finsetDef_148 𝒟.T) :=
          Subalgebra.prod_mem _ fun l _ ↦ aux_sym_4029 p K _ _
        have he : s v = -(E ⟨v.1.1, h.1⟩ * (R ⟨v.1.1, h.1⟩ - D ⟨v.1.1, h.1⟩ * X v)) := by
          simp only [s, h.1, ↓reduceDIte, hDE ⟨v.1.1, h.1⟩]
          ring
        simp only [ψ, aeval_X, h, ↓reduceIte, he]
        exact neg_mem (mul_mem hE aux_sym_6589)
      · simp only [ψ, aeval_X, h, ↓reduceIte]
        refine X_mem_supported.2 ?_
        have aux_sym_3543 : v.1.2 < 2 := v.2
        simp only [aux_sym_4569, not_and] at h
        by_cases hT : v.1.1 ∈ 𝒟.T
        · exact Or.inl hT
        · exact Or.inr (by have := h hT; omega)
  have hG : (g : ℝ) + β * g ≤ G' g := by
    have := aux_le_lem_7902 hL g
    rw [hβ]
    exact_mod_cast this
  have h_step_45916 : 0 ≤ β := by rw [hβ]; positivity
  have h_step_16576 (m) (hm : m ∈ A.support) :
      aux_sym_377 p 1 m ≤ g ∧ finsuppDef_42 aux_sym_4569 m ≤ g := by
    have h := aux_sym_6919.1 hA m hm
    exact ⟨h, by exact_mod_cast (key m).1.trans h⟩
  refine ⟨∑ m ∈ A.support, A.coeff m •
    (aux_sym_9980 p K 𝒟.aux_sym_211 ^ (g - finsuppDef_42 aux_sym_4569 m) * ψ (monomial m 1)), ?_, fun l hl ↦ ?_, ?_⟩
  · refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, aux_sym_3668⟩ := h_step_16576 m hm
    refine aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1507 h_step_37572 _) (key m).2.2.1) ?_
    rw [Nat.cast_sub aux_sym_3668]
    nlinarith
  · refine eq_zero_of_mvpoly_lem_9 (Subalgebra.sum_mem _ fun m _ ↦
      Subalgebra.smul_mem _ (mul_mem (pow_mem (aux_sym_4029 p K _ _) _) (hψ _)) _) ?_
    rintro (h | h)
    · exact hl h
    · exact one_ne_zero h
  · change _ ∈ H * submoduleDef_45 p (fun _ : ι ↦ 2) K 1 (G' g)
    nth_rw 1 [A.as_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    obtain ⟨hm1, aux_sym_3668⟩ := h_step_16576 m hm
    obtain ⟨-, he, -, hr⟩ := key m
    have hsplit : aux_sym_9980 p K 𝒟.aux_sym_211 ^ g * monomial m (A.coeff m) -
        A.coeff m • (aux_sym_9980 p K 𝒟.aux_sym_211 ^ (g - finsuppDef_42 aux_sym_4569 m) * ψ (monomial m 1)) =
        A.coeff m • ((aeval fun v ↦ if aux_sym_4569 v then aux_sym_9980 p K 𝒟.aux_sym_211 * X v else X v)
          (monomial m (1 : K)) - ψ (monomial m 1)) * aux_sym_9980 p K 𝒟.aux_sym_211 ^ (g - finsuppDef_42 aux_sym_4569 m) := by
      have aux_sym_2239 : (monomial m (A.coeff m) : AuxNs536 K 2 ι) = A.coeff m • monomial m (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [aux_sym_2239, he, ← pow_sub_mul_pow _ aux_sym_3668]
      simp only [smul_eq_C_mul]
      ring
    rw [hsplit, Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ (of_submodule_lem_3 H ?_ (mem_of_submodule_lem_61 hr (aux_mem_lem_1507 h_step_37572 _)))
    rw [Nat.cast_sub aux_sym_3668]
    nlinarith

end aux_sym_5167.aux_sym_3096.aux_sym_7037
