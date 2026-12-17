module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq43
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.MvPolynomial.MvpolyAlgHomOptionEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5895
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem sum_eq_of_derivation_lem_32 {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y 0 :=
  ⟨X none, X_ne_zero _, mvpoly_lem_226 _, by simp⟩

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y 1 := by
  have hX : mvpolyCoeffSumDef_18 (X none : MvPolynomial (Option τ) ℤ) = 1 := aux_lem_10125 _ _
  have h1 : mvpolyCoeffSumDef_18 (1 : MvPolynomial (Option τ) ℤ) = 1 := by
    simpa using aux_lem_10125 (0 : Option τ →₀ ℕ) (1 : ℤ)
  refine ⟨X none - 1, fun h => ?_, (mvpoly_iff_lem_9).2 ⟨(totalDegree_sub _ _).trans ?_, ?_⟩, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · simp
  · rw [sub_eq_add_neg]
    refine (le_of_mvpoly_lem_32 _ _).trans ?_
    rw [eq_of_mvpoly_lem_133, hX, h1]
    norm_num

theorem aux_lem_30291 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (S : AuxNs1802) {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.AuxNs5504 g θ P o ξ C) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (σ : Fin n → Fin S.ω.g) (aux_sym_1515 : ∀ i j, S.derivationDef_128 (D i) P (σ j) = if i = j then 1 else 0)
    (h_step_32482 : ∀ i j, D i (algebraMap C Ω (Γ.u j)) = 0)
    (h_step_26873 : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      D' = ∑ s, S.derivationDef_128 D' P (σ s) • D s) (i : Fin n) (l : Fin (S.r + 1)) :
    aux_sym_9536 (G^[3] g) (Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t) (D i (ξ l)) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨-, h_step_50180, -, -, -, -, -, h_step_10585, -⟩ := hT.1
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t
  let E : AuxNs1828 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := y, indep := Γ.basis.1 }
  have h_step_47354 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have h_step_47391 : S.r + 1 ≤ g := hD.2.2.2.1
  have h_step_19766 : Fintype.card Γ.T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using Finset.card_le_univ Γ.T
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ g := by
    have h1 := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hg1 : 1 ≤ g := by omega
  have hθ : aux_sym_9536 g y (algebraMap S.k Ω θ) := by
    obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, h_step_34433.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k Ω).toIntAlgHom μ
      rw [h_step_41775, map_zero] at h
      exact h.symm
  have : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_step_56117 : ∀ f : S.E, IsAlgebraic ℚ (algebraMap S.E Ω f) := fun f =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
  have hb : ∀ t : Γ.T, ∃ v : Derivation S.E Ω Ω,
      ∀ s, v (y s) = Sum.elim (fun _ => (0 : Ω)) (fun t' : Γ.T => if t' = t then 1 else 0) s := by
    intro t
    obtain ⟨D₀, h_step_19176⟩ := IntermediateFieldDerivationNs38.derivation_eq_lem (E := ℚ) (C := Ω) (K := Ω) Γ.basis.1
      (Sum.elim (fun _ => (0 : Ω)) fun t' : Γ.T => if t' = t then 1 else 0)
    obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := S.E) (K := Ω) D₀ fun f =>
      IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 D₀ (h_step_56117 f)
    exact ⟨v, fun s => (aux_sym_6589 _).trans (h_step_19176 s)⟩
  choose b hb using hb
  have hbu : ∀ t j, b t (algebraMap C Ω (Γ.u j)) = 0 := fun t j => hb t (Sum.inl j)
  have h_step_55713 : ∀ t t' : Γ.T, b t (ξ t') = if t' = t then 1 else 0 := fun t t' => hb t (Sum.inr t')
  have h_step_37755 : ∀ (t : Γ.T) (l : Fin (S.r + 1)), aux_sym_9536 (G g) y (b t (ξ l)) := by
    intro t l
    refine h_step_10585 E g ((b t).restrictScalars ℚ) (ξ l) ⟨hcard, hcard, fun s => ?_⟩ (Γ.size l)
    change aux_sym_9536 g y (b t (y s))
    rw [hb t s]
    rcases s with j | t'
    · exact (aux_lem_19447 y).mono hg1
    · simp only [Sum.elim_inr]
      split_ifs
      · exact (aux_lem_12297 y).mono hg1
      · exact (aux_lem_19447 y).mono hg1
  have aux_sym_4200 : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      ∀ x, D' x = ∑ t : Γ.T, D' (ξ t) * b t x := by
    intro D' hD' x
    let D'' : Derivation S.E Ω Ω := D' - ∑ t : Γ.T, D' (ξ t) • b t
    have h_step_24322 : ∀ z, D'' z = D' z - ∑ t : Γ.T, D' (ξ t) * b t z := fun z => by
      simp only [D'', Derivation.sub_apply, sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul]
    have h0 : D'' x = 0 := by
      refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D''.restrictScalars ℚ) (S := Set.range y) ?_
        (Γ.basis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j | t', rfl⟩
      · change D'' (algebraMap C Ω (Γ.u j)) = 0
        rw [h_step_24322, hD' j, Finset.sum_eq_zero fun t _ => by rw [hbu t j, mul_zero], sub_zero]
      · change D'' (ξ t') = 0
        rw [h_step_24322, Finset.sum_eq_single t' (fun t _ ht => by rw [h_step_55713 t t', if_neg (Ne.symm ht), mul_zero])
          (by simp), h_step_55713, if_pos rfl, mul_one, sub_self]
    rw [h_step_24322] at h0
    exact sub_eq_zero.1 h0
  have h_step_48668 : ∀ (D' : Derivation S.E Ω Ω) a, S.derivationDef_128 D' P a = ∑ l, aeval ξ (S.ω.c a o l) * D' (ξ l) :=
    fun D' a => aeval_sum_eq_of_derivation_lem S Γ.aux_sym_9201 Γ.aux_sym_10975 D' a
  let M : Matrix (Fin n) Γ.T Ω := fun s t => S.derivationDef_128 (b t) P (σ s)
  let N : Matrix Γ.T (Fin n) Ω := fun t i => D i (ξ t)
  have hNM : N * M = 1 := by
    ext t' t
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := DFunLike.congr_fun (h_step_26873 (b t) (hbu t)) (ξ t')
    rw [sum_eq_of_derivation_lem_32, h_step_55713] at h
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    simp only [N, M]
    rw [h]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hMN : M * N = 1 := by
    ext s i'
    have h1 : (if s = i' then (1 : Ω) else 0) = S.derivationDef_128 (D i') P (σ s) := by
      rw [aux_sym_1515 i' s]
      by_cases h : s = i'
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [Matrix.mul_apply, Matrix.one_apply, h1]
    simp only [M, N, h_step_48668, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aux_sym_4200 (D i') (h_step_32482 i') (ξ l), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h_step_55692 : Fintype.card Γ.T = n := by
    let f : (Γ.T → Ω) ≃ₗ[Ω] (Fin n → Ω) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  have hn : n ≤ g := by omega
  let e : Fin n ≃ Γ.T := (Fintype.equivFinOfCardEq h_step_55692).symm
  let M' : Matrix (Fin n) (Fin n) Ω := M.submatrix id e
  have h_step_27883 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have aux_sym_6395 : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse h_step_27883
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv h_step_27883, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  choose q hq hqc using fun s l => hD.2.2.2.2.2.2.2 (σ s) o l
  let h_step_10734 : Option (Fin (S.r + 1)) → Ω := fun o' => o'.elim (algebraMap S.k Ω θ) ξ
  have hc : ∀ s l, aeval ξ (S.ω.c (σ s) o l) = aeval h_step_10734 (q s l) := fun s l => by
    rw [AuxNs4389.aeval_eq_of_mvpoly_alg_hom_lem_7 θ (q s l) h_step_10734 rfl, hqc s l]
    rfl
  let w : Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1)) → Ω := Sum.elim h_step_10734 fun p => b p.1 (ξ p.2)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ) :=
    fun s s' => ∑ l, rename Sum.inl (q s l) * X (Sum.inr (e s', l))
  have hA : A.map (aeval w) = M' := by
    ext s s'
    change aeval w (A s s') = S.derivationDef_128 (b (e s')) P (σ s)
    rw [h_step_48668]
    simp only [A, map_sum, map_mul, aeval_rename, aeval_X]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc s l]
    rfl
  have h_step_51502 : ∀ s s', aux_sym_388 (2 * g + 1) (A s s') := by
    intro s s'
    have h := aux_sym_388.aux_sym_39 Finset.univ (fun l => rename Sum.inl (q s l) *
      (X (Sum.inr (e s', l)) : MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ))
      (fun l _ => ((hq s l).rename Sum.inl).mul (mvpoly_lem_226 _))
    refine h.mono ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have h_step_49219 : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      (∀ s s', aux_sym_388 (2 * g + 1) (B s s')) → aux_sym_388 (G g) B.det := by
    intro B hB
    refine (aux_sym_388.det B hB).mono ?_
    rw [Fintype.card_fin]
    calc n * (2 * g + 1 + n) ≤ (g + 2) * (3 * (g + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) * (g + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have aux_sym_5060 : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      aeval w B.det = (B.map (aeval w)).det := fun B => RingHom.map_det (aeval w).toRingHom B
  have h_step_48168 : ∀ t, AuxNs6360 (G g) w (N t i) := by
    intro t
    let B := A.updateRow i (Pi.single (e.symm t) 1)
    have hB : B.map (aeval w) = M'.updateRow i (Pi.single (e.symm t) 1) := by
      ext s s'
      simp only [B, Matrix.map_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      · exact congrFun (congrFun hA s) s'
    have h_step_16121 : ∀ s s', aux_sym_388 (2 * g + 1) (B s s') := by
      intro s s'
      simp only [B, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact aux_sym_413 _
        · exact mvpoly_lem_83 _
      · exact h_step_51502 s s'
    refine ⟨B.det, A.det, h_step_49219 B h_step_16121, h_step_49219 A h_step_51502, ?_, ?_⟩
    · rw [aux_sym_5060, hA]
      exact aux_sym_6395
    · rw [aux_sym_5060, aux_sym_5060, hA, hB, hN t, mul_inv_cancel_left₀ aux_sym_6395]
  have hw : ∀ v, aux_sym_9536 (G g) y (w v) := by
    rintro ((_ | l) | ⟨t, l⟩)
    · exact hθ.mono (h_step_47354 g)
    · exact (Γ.size l).mono (h_step_47354 g)
    · exact h_step_37755 t l
  have h_step_38299 : ∀ t, aux_sym_9536 (G (G g)) y (N t i) := fun t => (h_step_50180 E (G g) _).1 w (N t i) hw (h_step_48168 t)
  have h_step_29414 : g ≤ G (G g) := (h_step_47354 g).trans (h_step_47354 (G g))
  show aux_sym_9536 (G (G (G g))) y (D i (ξ l))
  refine h_step_10585 E (G (G g)) ((D i).restrictScalars ℚ) (ξ l) ⟨hcard.trans h_step_29414, hcard.trans h_step_29414, fun v => ?_⟩
    ((Γ.size l).mono h_step_29414)
  rcases v with j | t
  · change aux_sym_9536 (G (G g)) y (D i (algebraMap C Ω (Γ.u j)))
    rw [h_step_32482 i j]
    exact (aux_lem_19447 y).mono (hg1.trans h_step_29414)
  · exact h_step_38299 t

end AuxNs3019.AuxNs3294.AuxNs5895
