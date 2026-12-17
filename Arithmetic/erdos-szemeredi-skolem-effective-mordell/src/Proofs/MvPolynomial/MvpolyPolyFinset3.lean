module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.MvPolynomial.MvpolyPolyFinset10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3913
open Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72
open aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302 (mvpolyCoeffSumDef_22 aux_lem_16481)

section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

def mvpolyPolySumDef_2 (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * mvpolyPolyEvalDef_14 c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

theorem aux_eq_lem_14296 (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.AuxNs336 c t ϑ z f = mvpolyPolySumDef_2 c t ϑ z f -
      mvpolyPolyEvalDef_14 c t ϑ (derivative f) * mvpolyPolySumDef_2 c t ϑ z 𝒮.W / mvpolyPolyEvalDef_14 c t ϑ (derivative 𝒮.W) := rfl

theorem eq_of_mvpoly_poly_lem_4 (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolySumDef_2 c t ϑ (z + z') h = mvpolyPolySumDef_2 c t ϑ z h + mvpolyPolySumDef_2 c t ϑ z' h := by
  simp only [mvpolyPolySumDef_2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem eq_of_mvpoly_poly_lem_39 (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolySumDef_2 c t ϑ (a • z) h = a * mvpolyPolySumDef_2 c t ϑ z h := by
  simp only [mvpolyPolySumDef_2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem eq_zero_of_mvpoly_poly_lem_12 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : mvpolyPolySumDef_2 c t ϑ 0 h = 0 := by
  simp [mvpolyPolySumDef_2]

theorem aux_eq_lem_2168 (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (z + z') l = 𝒮.auxDef_7086 c t ϑ z l + 𝒮.auxDef_7086 c t ϑ z' l := by
  simp only [AuxNs1544.auxDef_7086, aux_eq_lem_14296, eq_of_mvpoly_poly_lem_4]
  ring

theorem aux_eq_lem_7984 (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (a • z) l = a * 𝒮.auxDef_7086 c t ϑ z l := by
  simp only [AuxNs1544.auxDef_7086, aux_eq_lem_14296, eq_of_mvpoly_poly_lem_39]
  ring

theorem aux_eq_zero_lem_963 (l : σ ⊕ Fin r) : 𝒮.auxDef_7086 c t ϑ 0 l = 0 := by
  simp [AuxNs1544.auxDef_7086, aux_eq_lem_14296, eq_zero_of_mvpoly_poly_lem_12]

theorem sum_eq_lem_223 {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.auxDef_7086 c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using aux_eq_zero_lem_963 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, aux_eq_lem_2168, aux_eq_lem_7984, ih]

theorem sum_lem_232 (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim z y) l = 𝒮.auxDef_7086 c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, aux_eq_lem_2168, sum_eq_lem_223]

theorem sum_lem_183 {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.auxDef_7086 c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, sum_eq_lem_223]

end Linear

section AuxNs4317
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (emb : γ → π)

def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom

def mvpolyPolySumDef_5 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

def mvpolyPolyDef_31 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  mvpolyPolySumDef_5 emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * mvpolyPolySumDef_5 emb Z 𝒮.W

def mvpolyDef_26 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  mvpolyPolyDef_31 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - mvpolyPolyDef_31 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
theorem of_mvpoly_poly_lem_97 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 p t θ (lift emb h) = mvpolyPolyEvalDef_14 (p ∘ emb) t θ h := by
  unfold mvpolyPolyEvalDef_14 lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [aux_sym_636]
  · cases i <;> simp [aux_sym_636]

theorem eq_of_mvpoly_poly_lem_16 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 p t θ (mvpolyPolySumDef_5 emb Z h) = mvpolyPolySumDef_2 (p ∘ emb) t θ (fun k => aux_sym_636 p t (Z k)) h := by
  unfold mvpolyPolySumDef_5 mvpolyPolySumDef_2
  rw [show mvpolyPolyEvalDef_14 p t θ = fun a => a.eval₂ (aux_sym_636 p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← of_mvpoly_poly_lem_97 emb p t θ]
  rfl

theorem of_mvpoly_poly_lem_85 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : mvpolyPolyEvalDef_14 (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    mvpolyPolyEvalDef_14 p t θ (mvpolyPolyDef_31 𝒮 emb Z h) =
      𝒮.AuxNs336 (p ∘ emb) t θ (fun k => aux_sym_636 p t (Z k)) h * mvpolyPolyEvalDef_14 (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), mvpolyPolyEvalDef_14 p t θ (a * b) = mvpolyPolyEvalDef_14 p t θ a * mvpolyPolyEvalDef_14 p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), mvpolyPolyEvalDef_14 p t θ (a - b) = mvpolyPolyEvalDef_14 p t θ a - mvpolyPolyEvalDef_14 p t θ b :=
    fun a b => eval₂_sub _
  rw [mvpolyPolyDef_31, e', e, e, eq_of_mvpoly_poly_lem_16, eq_of_mvpoly_poly_lem_16, of_mvpoly_poly_lem_97, of_mvpoly_poly_lem_97, aux_eq_lem_14296]
  field_simp

theorem eq_of_mvpoly_lem_287 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : mvpolyPolyEvalDef_14 (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : mvpolyPolyEvalDef_14 (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : mvpolyPolyEvalDef_14 (p ∘ emb) t θ 𝒮.B ≠ 0) :
    mvpolyPolyEvalDef_14 p t θ (mvpolyDef_26 𝒮 emb Z l) = 𝒮.auxDef_7086 (p ∘ emb) t θ (fun k => aux_sym_636 p t (Z k)) l *
      (mvpolyPolyEvalDef_14 (p ∘ emb) t θ (derivative 𝒮.W) * mvpolyPolyEvalDef_14 (p ∘ emb) t θ (𝒮.A l) * mvpolyPolyEvalDef_14 (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), mvpolyPolyEvalDef_14 p t θ (a * b) = mvpolyPolyEvalDef_14 p t θ a * mvpolyPolyEvalDef_14 p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), mvpolyPolyEvalDef_14 p t θ (a - b) = mvpolyPolyEvalDef_14 p t θ a - mvpolyPolyEvalDef_14 p t θ b :=
    fun a b => eval₂_sub _
  rw [mvpolyDef_26, e', e, e, of_mvpoly_poly_lem_85 𝒮 emb p t θ Z _ hW, of_mvpoly_poly_lem_85 𝒮 emb p t θ Z _ hW,
    of_mvpoly_poly_lem_97, of_mvpoly_poly_lem_97, AuxNs1544.auxDef_7086]
  field_simp

end AuxNs4317

section AuxNs6858

theorem of_mvpoly_lem_408 {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : aux_sym_388 b P) : aux_sym_388 b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2

private theorem sum_le_of_mvpoly_finset_lem_10 {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ u, f i) ≤ ∑ i ∈ u, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (aux_lem_16481 _ _).trans (Nat.add_le_add_left ih _)

private theorem aux_le_lem_10512 {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    mvpolyCoeffSumDef_22 (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp

private theorem sum_le_lem_198 {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem mvpoly_lem_307 {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : aux_sym_388 b P) (k : α) :
    aux_sym_388 (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show mvpolyCoeffSumDef_22 _ ≤ _
    have hP2 : mvpolyCoeffSumDef_22 P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc mvpolyCoeffSumDef_22 (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (aux_le_lem_10512 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (sum_le_lem_198 m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = mvpolyCoeffSumDef_22 P * b := by rw [mvpolyCoeffSumDef_22, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

theorem mvpoly_poly_lem_53 {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all

theorem mvpoly_poly_lem_63 {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : AuxNs302 d b h) (k : α) :
    AuxNs302 d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [mvpoly_poly_lem_53]; exact mvpoly_lem_307 (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [mvpoly_poly_lem_53, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]

variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) {emb : γ → π}

omit [Fintype γ] in
theorem of_mvpoly_poly_lem_95 (h_step_13798 : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : AuxNs302 d b h) : AuxNs302 d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact of_mvpoly_lem_408 (h_step_13798.sumMap Function.injective_id) (hh.2 j)⟩

theorem card_of_mvpoly_poly_lem (h_step_13798 : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (aux_sym_5944 : ∀ k, aux_sym_388 g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : AuxNs302 d g h) :
    AuxNs302 d (3 * g + 1 + (Fintype.card γ + s)) (mvpolyPolySumDef_5 emb Z h) := by
  have h_step_12338 : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), AuxNs302 d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact aux_lem_20031 (of_mvpoly_lem_353 (of_mvpoly_lem_200 (aux_sym_5944 k)) (of_mvpoly_poly_lem_95 h_step_13798 (mvpoly_poly_lem_63 hh k))) (by omega) (by omega)
  have := card_sum_of_mvpoly_lem _ _ h_step_12338
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this

theorem card_of_mvpoly_lem_2 (h_step_13798 : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (aux_sym_5944 : ∀ k, aux_sym_388 g (Z k)) (hW : AuxNs302 g g 𝒮.W) (hB : AuxNs302 g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : AuxNs302 g g (𝒮.A l)) : AuxNs302 (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (mvpolyDef_26 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), AuxNs302 g g h →
      AuxNs302 (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (mvpolyPolyDef_31 𝒮 emb Z h) := by
    intro h hh
    have h1 := of_mvpoly_lem_353 (card_of_mvpoly_poly_lem h_step_13798 aux_sym_5944 hh) (of_mvpoly_poly_lem_95 h_step_13798 (of_mvpoly_lem_257 hW))
    have h2 := of_mvpoly_lem_353 (of_mvpoly_poly_lem_95 h_step_13798 (of_mvpoly_lem_257 hh)) (card_of_mvpoly_poly_lem h_step_13798 aux_sym_5944 hW)
    have h_step_48525 : AuxNs302 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := aux_lem_20031 h1 (by omega) (by omega)
    have h2' : AuxNs302 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := aux_lem_20031 h2 (by omega) (by omega)
    exact aux_lem_20031 (of_mvpoly_lem_55 h_step_48525 h2') le_rfl (by omega)
  have h1 := of_mvpoly_lem_353 (hS _ hA) (of_mvpoly_poly_lem_95 h_step_13798 hB)
  have h2 := of_mvpoly_lem_353 (hS _ hB) (of_mvpoly_poly_lem_95 h_step_13798 hA)
  have h_step_48525 : AuxNs302 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := aux_lem_20031 h1 (by omega) (by omega)
  have h2' : AuxNs302 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := aux_lem_20031 h2 (by omega) (by omega)
  exact aux_lem_20031 (of_mvpoly_lem_55 h_step_48525 h2') le_rfl (by omega)

end AuxNs6858

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3913
