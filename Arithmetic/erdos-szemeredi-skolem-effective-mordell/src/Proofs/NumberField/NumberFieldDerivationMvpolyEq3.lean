module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.NumberField.NumberFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)

namespace NumberFieldDerivationNs2

theorem aux_sym_9093 {γ ι S : Type} [CommRing S] [Algebra ℚ S] (c : γ → ℚ) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_636 (algebraMap ℚ S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aux_sym_636, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [aux_sym_636, subst] at hp ⊢ <;> rw [hp]

theorem eq_zero_of_mvpoly_alg_hom_lem_3 {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} (hT : AlgebraicIndependent ℚ T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : aux_sym_636 (algebraMap ℚ K ∘ c) T f = 0) : aux_sym_636 (algebraMap ℚ S ∘ c) t f = 0 := by
  rw [aux_sym_9093] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem eq_zero_of_mvpoly_poly_lem_14 {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, aux_sym_636 c t (P.coeff k) = 0) : mvpolyPolyEvalDef_14 c t θ P = 0 := by
  rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

theorem alg_hom_eq_zero_of_mvpoly_poly_lem {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hT : AlgebraicIndependent ℚ T) (hW : W.Monic)
    (aux_sym_2099 : aux_sym_5167.V.AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ c) T ϑ W) (h_step_30850 : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T ϑ W = 0)
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T ϑ P = 0) (t : ι → S) (θ : S)
    (hθ : mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c) t θ W = 0) : mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c) t θ P = 0 := by
  have hsplit := Polynomial.modByMonic_add_div P W
  have aux_sym_398 : ∀ {R : Type} [CommRing R] (c' : γ → R) (t' : ι → R) (θ' : R), mvpolyPolyEvalDef_14 c' t' θ' W = 0 →
      mvpolyPolyEvalDef_14 c' t' θ' P = mvpolyPolyEvalDef_14 c' t' θ' (P %ₘ W) := by
    intro R _ c' t' θ' h0
    conv_lhs => rw [← hsplit]
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
    rw [h0, zero_mul, add_zero]
  have hR := aux_sym_2099 (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW) (by rw [← aux_sym_398 _ _ _ h_step_30850]; exact hP)
  rw [aux_sym_398 _ _ _ hθ]
  exact eq_zero_of_mvpoly_poly_lem_14 _ _ _ _ fun k => eq_zero_of_mvpoly_alg_hom_lem_3 c hT t (hR k)

theorem mvpoly_le_lem_333 {γ ι F : Type} [CommRing F] (c : γ → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c q).totalDegree ≤ q.totalDegree := by
  have hf : ∀ i, (Sum.elim (fun k => C (c k)) X i : MvPolynomial ι F).totalDegree ≤ 1 := by
    rintro (k | k)
    · simp
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  unfold subst
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι F)) (q.coeff m) = C ((q.coeff m : F)) by simp, totalDegree_C, zero_add,
    Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (Sum.elim (fun k => C (c k)) X i ^ m i : MvPolynomial ι F).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ = m.degree := rfl
    _ ≤ q.totalDegree := le_totalDegree hm

open aux_sym_5167.V.AuxNs1934.AuxNs47.AuxNs1589 in
theorem sum_of_mvpoly_alg_hom_lem_2 {γ K : Type} {s : ℕ} [Fintype γ] [Field K] [Algebra ℚ K] {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G)
    (c : γ → ℚ) {T : Fin s → K} {q : MvPolynomial (γ ⊕ Fin s) ℤ} {N : ℕ} (hq : aux_sym_388 N q)
    (hgen : aux_sym_636 (algebraMap ℚ K ∘ c) T q ≠ 0) {t : Fin s → ℚ} (hz : aux_sym_636 c t q = 0) :
    mvpolyDef_257 N (G N * (1 + ∑ k, ht (c k))) t := by
  refine ⟨subst c q, fun h => hgen ?_, (mvpoly_le_lem_333 c q).trans hq.1, fun α => ?_, ?_⟩
  · rw [aux_sym_9093, h, map_zero]
  · rw [coeff_aeval_eq_of_mvpoly_lem]
    refine hQ N ℚ γ c _ ⟨_, 1, coeff_of_mvpoly_lem_15 hq α, ?_, by simp, by simp⟩
    exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩
  · have := aux_sym_9093 (S := ℚ) c t q
    rw [← hz, ← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm

def aux_decl_544 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (f : MvPolynomial ι ℤ) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  ∑ α ∈ f.support, Polynomial.C (MvPolynomial.C (f.coeff α)) * (∏ l ∈ α.support, A l ^ α l) *
    B ^ (f.totalDegree - α.degree)

theorem mvpoly_aeval_lem_29 {γ ι S : Type} {s : ℕ} [Field S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : mvpolyPolyEvalDef_14 c t θ B ≠ 0) :
    mvpolyPolyEvalDef_14 c t θ (aux_decl_544 B A f) =
      mvpolyPolyEvalDef_14 c t θ B ^ f.totalDegree * aeval (fun l => mvpolyPolyEvalDef_14 c t θ (A l) / mvpolyPolyEvalDef_14 c t θ B) f := by
  simp only [aux_decl_544, mvpolyPolyEvalDef_14, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    div_pow, Finset.prod_div_distrib]
  simp only [mvpolyPolyEvalDef_14] at hB
  rw [pow_sub₀ _ hB hle]
  simp only [aux_sym_636, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp
  rw [Finset.prod_pow_eq_pow_sum]
  change _ = _ / _ ^ α.degree
  ring

theorem of_mvpoly_alg_hom_lem_7 {γ σ K : Type} [Fintype σ] [DecidableEq σ] {s r : ℕ} [Field K] [Algebra ℚ K]
    (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (x' : σ ⊕ Fin r → K) (h_step_43419 : K) (hT : AlgebraicIndependent ℚ fun j => x' (.inl (e j)))
    (aux_sym_2099 : aux_sym_5167.V.AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.W)
    (h_step_30850 : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.W = 0)
    (hB : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.B ≠ 0)
    (hA : ∀ l, mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.B * x' l =
      mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 (𝒮.A l))
    (hρ : ∀ i, aeval x' (ρ i) = 0) : 𝒮.AuxNs91 ρ c e := by
  intro S' _ _ t ϑ hreg
  obtain ⟨hW, -, aux_sym_8036⟩ := hreg
  have hBs : ∀ l, mvpolyPolyEvalDef_14 (algebraMap ℚ S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    aux_sym_8036 l (by rw [AuxNs1544.aux_sym_271, h, div_zero])
  have hx' : (fun l => mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 (𝒮.A l) /
      mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 (aux_decl_544 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [mvpoly_aeval_lem_29 _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := alg_hom_eq_zero_of_mvpoly_poly_lem c hT 𝒮.monic aux_sym_2099 h_step_30850 hgen t ϑ hW
    rw [mvpoly_aeval_lem_29 _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_step_43419
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [aux_sym_636]
    have h := alg_hom_eq_zero_of_mvpoly_poly_lem c hT 𝒮.monic aux_sym_2099 h_step_30850 hgen t ϑ hW
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [AuxNs1544.aux_sym_271, div_eq_iff (hBs (.inl (e j))), mvpolyPolyEvalDef_14, mvpolyPolyEvalDef_14, sub_eq_zero.1 h]
    simp [aux_sym_636, mul_comm]

theorem of_mvpoly_lem_168 {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : f (aux_sym_636 c t P) = aux_sym_636 (f ∘ c) (f ∘ t) P := by
  have h : f.comp (aux_sym_636 c t) = aux_sym_636 (f ∘ c) (f ∘ t) :=
    MvPolynomial.ringHom_ext (fun a => by simp [aux_sym_636]) (by rintro (k | k) <;> simp [aux_sym_636])
  exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* S => φ P) h

theorem eq_of_mvpoly_poly_lem_26 {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R) (θ : R)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : f (mvpolyPolyEvalDef_14 c t θ P) = mvpolyPolyEvalDef_14 (f ∘ c) (f ∘ t) (f θ) P := by
  rw [mvpolyPolyEvalDef_14, mvpolyPolyEvalDef_14, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => of_mvpoly_lem_168 f c t P

theorem aux_sym_3468 {γ ι F : Type} [CommRing F] (c : γ → F) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (pderiv (.inr l) P) = pderiv l (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k
    · simp [subst, Derivation.leibniz, hp, mul_comm]
    · simp only [subst] at *
      simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, aeval_X, Sum.elim_inr]
      by_cases h : k = l
      · subst h; simpa [mul_comm] using hp
      · simpa [h, Ne.symm h, mul_comm] using hp


theorem of_mvpoly_ring_hom_lem_23 {γ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Algebra ℚ K] (A : Subring K)
    (φ : A →+* ℚ) (c : γ → ℚ) (aux_sym_10311 : γ → A) (h_step_54585 : ∀ k, (aux_sym_10311 k : K) = algebraMap ℚ K (c k)) (hφc : ∀ k, φ (aux_sym_10311 k) = c k)
    (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → ℚ) (h_step_46656 : ∀ l, φ (xA l) = x l)
    (aux_sym_6647 : ∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0)
    (hx : mvpolyFinsetAevalDef_14 T (fun i => subst c (ρ i)) x) : mvpolyFinsetAevalDef_14 T (fun i => subst c (ρ i)) fun l => (xA l : K) := by
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => aux_sym_636 aux_sym_10311 xA (pderiv (.inr l.1) (ρ i.1))
  have aux_sym_1515 : ∀ {S : Type} [Field S] [Algebra ℚ S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = aux_sym_636 (algebraMap ℚ S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [aux_sym_9093, aux_sym_3468]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [aux_sym_1515, of_mvpoly_lem_168]
    have e1 : (A.subtype ∘ aux_sym_10311) = algebraMap ℚ K ∘ c := funext h_step_54585
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [aux_sym_1515, of_mvpoly_lem_168]
    have e1 : (φ ∘ aux_sym_10311) = algebraMap ℚ ℚ ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext h_step_46656
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → ℚ) (a : ι → ℚ),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have h_step_1697 : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a h_step_37996
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [h_step_37996 i i.2, zero_mul]), zero_add]
  have aux_sym_6395 : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, aux_sym_6589, h_step_19878⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have aux_sym_10642 := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun h_step_19878 ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply aux_sym_6589; funext l
    simpa [dite_eq_right l.2] using congrFun aux_sym_10642 l.1
  have h_step_22608 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply aux_sym_6395; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨aux_sym_6647, fun v h_step_37996 aux_sym_6589 => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero h_step_22608 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := aux_sym_6589 i.1 i.2
    rw [h_step_1697 v _ h_step_37996] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact h_step_37996 l hl
  · exact congrFun hw ⟨l, hl⟩

end NumberFieldDerivationNs2
end aux_sym_5167.V.AuxNs391
