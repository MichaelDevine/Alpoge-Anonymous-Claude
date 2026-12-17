module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.MvPolynomial.MvpolyAlgHomOptionEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs2895
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))

theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (aux_sym_5016 hG) d _

theorem aux_le_lem_3399 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h1 : 2 * b + 2 ≤ (b + 2) ^ 2 := by nlinarith
  exact h1.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ b + 2)).trans (hG.2 b))

private theorem sum_eq_lem_15 {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem sum_eq_lem_643 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.AuxNs1344 o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.aux_sym_42 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [sum_eq_lem_15, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.aux_sym_2154, AuxNs3590.aux_sym_42, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 2 y 1 := by
  refine ⟨X none - 1, fun h => ?_, (mvpoly_lem_226 _).aux_sym_60 (aux_sym_413 1), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y 0 :=
  ⟨X none, X_ne_zero _, mvpoly_lem_226 _, by simp⟩

theorem aux_lem_30291 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {g m : ℕ} {k : Type} [Field k] [NumberField k]
    {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
    (hD : AuxNs4373 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.AuxNs1344 o ξ) {a : Fin Φ.n → Fin ω.g}
    (ha : ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) {T : Finset (Fin (r + 1))}
    (hT : IsTranscendenceBasis ℚ (fun t : T => ξ t)) (hm : g ≤ m) (hξ : ∀ l, aux_sym_9536 m (fun t : T => ξ t) (ξ l))
    (i : Fin Φ.n) (l : Fin (r + 1)) : aux_sym_9536 (G^[10] m) (fun t : T => ξ t) (Φ.D i (ξ l)) := by
  classical
  obtain ⟨h_step_32240, h_step_50180, -, -, -, -, -, h_step_10585, -⟩ := hL
  set y : T → K := fun t => ξ t with hy
  let E : AuxNs1828 := { K := K, τ := T, y := y, indep := hT.1 }
  have aux_sym_10764 : ∀ {i j : ℕ} {x : K}, i ≤ j → aux_sym_9536 (G^[i] m) y x → aux_sym_9536 (G^[j] m) y x :=
    fun hij h => h.mono (aux_le_lem_5421 hG hij m)
  have aux_sym_5024 : ∀ {i : ℕ} {x : K}, aux_sym_9536 (G (G^[i] m)) y x → aux_sym_9536 (G^[i + 1] m) y x := fun h => by
    rwa [Function.iterate_succ_apply']
  have h_step_47391 : r + 1 ≤ g := hD.2.2.2.1
  have h_step_55692 : Fintype.card T ≤ m := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    rw [Fintype.card_coe]
    omega
  have h_step_43070 : ∀ i, m ≤ G^[i] m := fun i => Function.id_le_iterate_of_id_le (aux_sym_5016 hG) i m
  have h2 : 2 ≤ G m := le_trans (by omega) (aux_le_lem_3399 hG m)
  have hθ : aux_sym_9536 g y (algebraMap k K θ) := by
    obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, h_step_34433.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
      rw [h_step_41775, map_zero] at h
      exact h.symm
  obtain ⟨b, hb⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := ℚ) (C := K) (K := K) hT
  have aux_sym_4200 : ∀ (D : Derivation ℚ K K) x, D x = ∑ t, D (y t) * b t x := by
    intro D x
    have hr : ∀ s, b.repr D s = D (y s) := by
      intro s
      have h := congrArg (fun D' : Derivation ℚ K K => D' (y s)) (b.sum_repr D)
      simp only [sum_eq_lem_15, Derivation.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    conv_lhs => rw [← b.sum_repr D]
    simp only [sum_eq_lem_15, Derivation.smul_apply, smul_eq_mul, hr]
  have h_step_37755 : ∀ t l, aux_sym_9536 (G^[2] m) y (b t (ξ l)) := by
    intro t l
    refine aux_sym_5024 (h_step_10585 E (G m) (b t) (ξ l) ⟨(h_step_55692.trans (h_step_43070 1)), (h_step_55692.trans (h_step_43070 1)), fun s => ?_⟩
      ((hξ l).mono (h_step_43070 1)))
    change aux_sym_9536 (G m) y (b t (y s))
    rw [hb]
    split_ifs
    · exact (aux_lem_12297 y).mono h2
    · exact (aux_lem_19447 y).mono (by omega)
  let M : Matrix (Fin Φ.n) T K := fun j t => ω.aux_sym_42 (a j) o ξ (b t)
  have hM : ∀ j t, aux_sym_9536 (G^[3] m) y (M j t) := by
    intro j t
    choose q hq hqc using fun l => hD.2.2.2.2.2.2.2 (a j) o l
    let h_step_10734 : Option (Fin (r + 1)) → K := fun o' => o'.elim (algebraMap k K θ) ξ
    have hc : ∀ l, aeval ξ (ω.c (a j) o l) = aeval h_step_10734 (q l) := fun l => by
      rw [AuxNs4389.aeval_eq_of_mvpoly_alg_hom_lem_7 θ (q l) h_step_10734 rfl, hqc l]
      rfl
    let w : Option (Fin (r + 1)) ⊕ Fin (r + 1) → K := Sum.elim h_step_10734 fun l => b t (ξ l)
    let P : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ := ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
    have hP : aux_sym_388 (G^[2] m) P := by
      have h := aux_sym_388.aux_sym_39 Finset.univ (fun l => rename Sum.inl (q l) *
        (X (Sum.inr l) : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ))
        (fun l _ => ((hq l).rename Sum.inl).mul (mvpoly_lem_226 _))
      refine h.mono ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have aux_sym_4939 : G m ≤ G^[2] m := by simpa using aux_le_lem_5421 hG (by omega : 1 ≤ 2) m
      have := aux_le_lem_3399 hG m
      omega
    have hx : M j t = aeval w P := by
      simp only [M, P, AuxNs3590.aux_sym_42, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc l]
      rfl
    refine aux_sym_5024 ((h_step_50180 E (G^[2] m) _).1 w (M j t) (fun v => ?_)
      ⟨P, 1, hP, aux_sym_413 _, by simp, by rw [map_one, one_mul, hx]⟩)
    rcases v with (_ | l) | l
    · exact hθ.mono (hm.trans (h_step_43070 2))
    · exact (hξ l).mono (h_step_43070 2)
    · exact h_step_37755 t l
  let N : Matrix T (Fin Φ.n) K := fun t i => Φ.D i (ξ t)
  have aux_sym_1515 : ∀ (D : Derivation k K K) j, ω.aux_sym_42 (a j) o ξ D = ∑ t, M j t * D (y t) := by
    intro D j
    have hx : ∀ x, D x = ∑ t, D (y t) * b t x := fun x => aux_sym_4200 (D.restrictScalars ℚ) x
    calc ω.aux_sym_42 (a j) o ξ D = ∑ l', aeval ξ (ω.c (a j) o l') * ∑ t, D (y t) * b t (ξ l') :=
          Finset.sum_congr rfl fun l' _ => by rw [hx (ξ l')]
      _ = ∑ t, M j t * D (y t) := by
          simp only [M, AuxNs3590.aux_sym_42, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l' _ => by ring
  have hMN : M * N = 1 := by
    ext j i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := aux_sym_1515 (Φ.D i') j
    rw [Φ.aux_sym_2154, ha] at h
    rw [← h]
    by_cases hij : i' = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hNM : N * M = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := k) (K := K) (b t) fun f =>
      IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 (b t) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
    have hvb : (⇑v : K → K) = ⇑(b t) := funext aux_sym_6589
    have hrep : ∀ j, Φ.D.repr v j = M j t := by
      intro j
      have h := sum_eq_lem_643 Φ v (a j)
      simp only [ha, apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h
      rw [← h]
      change ω.aux_sym_42 (a j) o ξ v = ω.aux_sym_42 (a j) o ξ (b t)
      rw [hvb]
    have hvx : v (ξ s) = ∑ j, M j t * Φ.D j (ξ s) := by
      conv_lhs => rw [← Φ.D.sum_repr v]
      simp only [sum_eq_lem_15, Derivation.smul_apply, smul_eq_mul, hrep]
    rw [aux_sym_6589] at hvx
    change b t (y s) = _ at hvx
    rw [hb] at hvx
    simp only [N]
    rw [show (∑ j, Φ.D j (ξ s) * M j t) = ∑ j, M j t * Φ.D j (ξ s) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, ← hvx]
    by_cases hst : s = t
    · subst hst
      simp
    · simp [hst, Ne.symm hst]
  have hcard : Fintype.card T = Φ.n := by
    let f : (T → K) ≃ₗ[K] (Fin Φ.n → K) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one]) (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  let e : Fin Φ.n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin Φ.n) (Fin Φ.n) K := M.submatrix id e
  have h_step_27883 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have aux_sym_6395 : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse h_step_27883
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv h_step_27883, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  have h_step_11383 : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin, ← hcard]
    exact h_step_55692.trans (h_step_43070 3)
  have h3 : 2 ≤ G^[3] m := h2.trans (by simpa using aux_le_lem_5421 hG (by omega : 1 ≤ 3) m)
  have hM' : ∀ (A : Matrix (Fin Φ.n) (Fin Φ.n) K), (∀ j j', A j j' = M' j j' ∨ A j j' = 0 ∨ A j j' = 1) →
      aux_sym_9536 (G^[4] m) y A.det := by
    intro A hA
    refine aux_sym_5024 ((h_step_50180 E (G^[3] m) (Fin Φ.n)).2 A h_step_11383 fun j j' => ?_)
    rcases hA j j' with h | h | h <;> rw [h]
    · exact hM j (e j')
    · exact (aux_lem_19447 y).mono (by omega)
    · exact (aux_lem_12297 y).mono h3
  have h_step_53924 : ∀ t, aux_sym_9536 (G^[6] m) y (N t i) := by
    intro t
    rw [hN t]
    have hd := hM' M' fun j j' => Or.inl rfl
    have hu := hM' (M'.updateRow i (Pi.single (e.symm t) 1)) fun j j' => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have hinv := aux_sym_5024 (h_step_32240 E (G^[4] m) _ _ hd hd).2.2.2.1
    exact aux_sym_5024 (h_step_32240 E (G^[5] m) _ _ hinv (aux_sym_10764 (by omega) hu)).2.1
  refine aux_sym_10764 (by omega : 7 ≤ 10) (aux_sym_5024 (h_step_10585 E (G^[6] m) ((Φ.D i).restrictScalars ℚ) (ξ l)
    ⟨h_step_55692.trans (h_step_43070 6), h_step_55692.trans (h_step_43070 6), fun s => h_step_53924 s⟩ ((hξ l).mono (h_step_43070 6))))

end AuxNs2895
end AuxNs3019.AuxNs3294
