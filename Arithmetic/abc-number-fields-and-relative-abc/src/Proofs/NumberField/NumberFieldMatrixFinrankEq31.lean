import Proofs.Measure.MeasureIntegralNumberField8

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6520

theorem eq_of_matrix_lem_530 (A : AuxStruct6) (π : A.aux_sym_7730) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (aux_sym_9362 (𝓞 A.F) t).map π.aux_sym_81 = aux_sym_9362 _ t := by
  ext k i
  simp

theorem eq_of_matrix_lem_939 (A : AuxStruct6) {ι κ : Type} (t : Matrix κ ι ℤ) : aux_sym_137 (aux_sym_9362 (𝓞 A.F) t) = aux_sym_9362 A.F t := by
  ext k i
  simp

theorem le_of_matrix_lem_184 (A : AuxStruct6) (π : A.aux_sym_7730) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (aux_sym_9362 _ t) ≤ A.B.red π (S.map (aux_sym_9362 A.F t)) := by
  simpa only [eq_of_matrix_lem_530, eq_of_matrix_lem_939] using A.B.matrix_fld_2 π (aux_sym_9362 (𝓞 A.F) t) S

theorem le_of_matrix_lem_141 (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.aux_sym_2528 ℓ S).map t ≤ A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) := by
  simpa only [A.B.matrix_fld_17, eq_of_matrix_lem_939] using A.B.matrix_fld_13 ℓ (aux_sym_9362 (𝓞 A.F) t) S

theorem aux_eq_lem_11118 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : aux_sym_9362 R (matrixDef_26 ℤ f) = matrixDef_26 R f :=
  eq_of_ring_hom_lem_13 (Int.castRingHom R) f

theorem matrix_eq_lem_245 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    aux_sym_9362 R (matrixDef_26 ℤ f).transpose = (matrixDef_26 R f).transpose := by
  rw [← aux_eq_lem_11118 R]
  rfl

theorem aux_eq_lem_9269 (R : Type) [CommRing R] (J : Type) :
    aux_sym_9362 R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem aux_le_lem_7244 (A : AuxStruct6) (π : A.aux_sym_7730) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (AuxStruct26.Sub.aux_decl_151 S) ≤ AuxStruct26.Sub.aux_decl_151 fun j => A.B.red π (S j) := by
  rw [AuxStruct26.Sub.finset_eq_lem_34 fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => AuxStruct26.Sub.iff_of_matrix_lem_2.1 ?_
  have h := le_of_matrix_lem_184 A π (matrixDef_26 ℤ fun i : Unit => (i, j)) (AuxStruct26.Sub.aux_decl_151 S)
  rw [aux_eq_lem_11118, aux_eq_lem_11118] at h
  refine h.trans ((A.B.red π).mono (AuxStruct26.Sub.iff_of_matrix_lem_2.2 ?_))
  rw [AuxStruct26.Sub.finset_eq_lem_34 S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem matrix_le_lem_31 (A : AuxStruct6) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.aux_sym_2528 ℓ (S j) ≤ (A.B.aux_sym_2528 ℓ (AuxStruct26.Sub.aux_decl_151 S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (matrixDef_26 ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, matrixDef_26]
  have inc : (S j).map (aux_sym_9362 A.F (matrixDef_26 ℤ fun i : Unit => (i, j)).transpose) ≤ AuxStruct26.Sub.aux_decl_151 S := by
    rw [matrix_eq_lem_245]
    exact AuxStruct26.Sub.matrix_le_lem_55 S j
  have key := AuxStruct26.Sub.aux_lem_91 (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((le_of_matrix_lem_141 A ℓ _ (S j)).trans ((A.B.aux_sym_2528 ℓ).mono inc))
  rwa [AuxStruct26.Sub.aux_eq_lem_195, one, AuxStruct26.Sub.aux_lem_78] at key

theorem finrank_sum_le_of_ring_hom_lem (A : AuxStruct6) (P : Nat.Primes) (s' : Finset (A.AuxStruct4 →+* AuxNs265 P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.aux_sym_2528 P (s.sup S)) (s.sup fun j => A.B.aux_sym_2528 P (S j)) := by
  have h := A.B.aux_sym_8319 P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (AuxStruct26.Sub.aux_decl_151 fun j : s => S j)
  rw [aux_eq_lem_9269, AuxStruct26.Sub.finset_eq_lem_155, Finset.univ_eq_attach, Finset.sup_attach s S, aux_eq_lem_9269] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.aux_le_lem_9646 _ ((AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_7244 A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [AuxStruct26.Sub.finset_eq_lem_155, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.aux_le_lem_9646 _ (Finset.sup_le fun j hj => matrix_le_lem_31 A P (fun j : s => S j) (⟨j, hj⟩ : s))

end AuxNs6520

open AuxNs6520 in
theorem aux_lem_3600 (fin : AuxNs1010) : AuxNs6520 := by
  intro A y z R P s' i aux_sym_10730 aux_sym_403 hy hz
  have step : ∀ {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y z : M.F}, aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
      (y ⊞₂ z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (aux_iff_lem_984.2 hy).aux_lem_27740 one_pos (aux_iff_lem_984.2 hz) i
  have hfin := (fin A y z R i aux_sym_10730 aux_sym_403 hy hz).1 P
  rw [ennrealNnrealFinsetDef_2, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (finrank_sum_le_of_ring_hom_lem A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => aux_sym_3844.aux_ne_lem_71 _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.aux_sym_27 ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.aux_sym_27 ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.aux_sym_27 ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [AuxStruct6.aux_sym_4084, step hy hz, step (AuxStruct6.aux_lem_9393 _ hy) (AuxStruct6.aux_lem_9393 _ hz)]
  simp only [AuxStruct6.aux_sym_4084]
  refine (AuxStruct315.aux_le_lem_9646 _ (Finset.sup_mono_fun fun j _ => (A.aux_sym_27 ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [AuxStruct315.rel, inf_eq_right.2 low, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.aux_eq_lem_7888 low]

end aux_sym_5167.aux_sym_10058.AuxNs263.Box
