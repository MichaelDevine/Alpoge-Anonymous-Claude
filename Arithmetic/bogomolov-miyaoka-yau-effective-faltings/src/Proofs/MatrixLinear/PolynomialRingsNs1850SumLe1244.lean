module
public import Proofs.PolynomialRings.PolynomialRingsNs1850SumMem848
public import Proofs.MatrixLinear.PolynomialRingsNs1850MatrixDetProd
public import Proofs.PolynomialRings.PolynomialRingsNs1850AbsLe2018
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRingsStruct172
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPoly1394
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField MvPolynomial Arithmetic2.V.EffectiveForm

private lemma sum_le_lem_1244 {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma witt_subspace_ne_zero_lem_206 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have polynomial_rings_eq_lem_774 : q = -1 := by linear_combination h0
      simp [polynomial_rings_eq_lem_774] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma matrix_linear_eq_lem_14038 {ι F : Type} [Field F] (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (b l : Fin (r + 1)) (β : Bool) :
    absAbsDef_6 T x z (mvpolyPolyAbsDef_22 T b l β) = bif β then 1 + z l / z b else z l / z b := by
  cases β <;> rfl

private lemma matrix_linear_eq_lem_12012 {ι F : Type} [DecidableEq ι] [Field F] (T : Finset ι) {r : ℕ}
    (v : T → ι → F) (wittSubspaceDef_1026 : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (s : T) (b l : Fin (r + 1))
    (β : Bool) :
    absDef_472 T v wittSubspaceDef_1026 z s (mvpolyPolyAbsDef_22 T b l β) = (v s (wittSubspaceDef_1026 l) - z l / z b * v s (wittSubspaceDef_1026 b)) / z b := by
  cases β <;> rfl

theorem matrix_linear_prop_lem_194 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {h_step_hyp_20042 : Type} [Fintype h_step_hyp_20042] {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} {deg : h_step_hyp_20042 → ℕ}
    (h_step_hyp_11380 : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : ArtinGaloisHelpersNs4 ρ) (hD : PolynomialRingsNs1504 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_coeff_ne_hyp : z o = 1)
    {ι : Type} [DecidableEq ι] (T : Finset ι) (x : ι → F) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (v : T → ι → F) (h_step_hyp_43026 : ∀ s, Arithmetic2.AmpleCotangent.Tangent2 ρ z (fun l => v s (wittSubspaceDef_1026 l)))
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g) (hI₀ : mvpolyPolyDef_1394 ω z o v wittSubspaceDef_1026 ν I₀ ≠ 0)
    (abv : AbsoluteValue F ℝ) :
    ∃ J : T → T ⊕ PolynomialRingsStruct172 ι T r, matrixDetDef_4 (absAbsDef_6 T x z) (absDef_472 T v wittSubspaceDef_1026 z) J ≠ 0 ∧
      (IsNonarchimedean abv → ∀ t, abv (absAbsDef_6 T x z (J t)) = 1) ∧
      ∀ I : Fin n → Fin ω.g,
        abv (mvpolyPolyDef_1394 ω z o v wittSubspaceDef_1026 ν I) ≤
            ((r + 1) * 2 ^ (g + 1) * max 1 (abv (algebraMap k F θ)) ^ g) ^ n *
              abv (matrixDetDef_4 (absAbsDef_6 T x z) (absDef_472 T v wittSubspaceDef_1026 z) J) ∧
          (IsNonarchimedean abv → abv (mvpolyPolyDef_1394 ω z o v wittSubspaceDef_1026 ν I) ≤
            max 1 (abv (algebraMap k F θ)) ^ (g * n) *
              abv (matrixDetDef_4 (absAbsDef_6 T x z) (absDef_472 T v wittSubspaceDef_1026 z) J)) := by
  set R := max 1 (abv (algebraMap k F θ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have h_step_hyp_14068 : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun l => abv (z l)) Finset.univ_nonempty
  have h_le_hyp_2498 : 1 ≤ abv (z b) := by simpa [h_coeff_ne_hyp] using hb o (Finset.mem_univ o)
  have hzb : z b ≠ 0 := abv.pos_iff.mp (one_pos.trans_le h_le_hyp_2498)
  have hq (l) : abv (z l / z b) ≤ 1 := by
    rw [map_div₀, div_le_one (one_pos.trans_le h_le_hyp_2498)]
    exact hb l (Finset.mem_univ l)
  choose β hβ using fun l => witt_subspace_ne_zero_lem_206 abv (hq l)
  obtain ⟨U, hU⟩ : ∃ U : Fin (r + 1) → T ⊕ PolynomialRingsStruct172 ι T r, ∀ l, U l = mvpolyPolyAbsDef_22 T b l (β l) :=
    ⟨_, fun _ => rfl⟩
  have h_eq_hyp_2250 (l) : absAbsDef_6 T x z (U l) = bif β l then 1 + z l / z b else z l / z b := by
    rw [hU, matrix_linear_eq_lem_14038]
  have hUne (l) : absAbsDef_6 T x z (U l) ≠ 0 := by
    rw [h_eq_hyp_2250]
    exact (hβ l).1
  obtain ⟨frame, hframe⟩ : ∃ frame : (Fin n → Fin (r + 1)) → T → T ⊕ PolynomialRingsStruct172 ι T r,
      ∀ J t, frame J t = U (J (ν.symm t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨jac, h_step_hyp_5298⟩ : ∃ jac : (Fin n → Fin (r + 1)) → F,
      ∀ J, jac J = matrixDetDef_4 (absAbsDef_6 T x z) (absDef_472 T v wittSubspaceDef_1026 z) (frame J) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coef, h_step_hyp_40776⟩ : ∃ coef : Fin ω.g → Fin (r + 1) → F,
      ∀ a l, coef a l = aeval (fun j => z j / z b) (ω.c a b l) * absAbsDef_6 T x z (U l) :=
    ⟨_, fun _ _ => rfl⟩
  have h_step_hyp_50248 (I) : mvpolyPolyDef_1394 ω z o v wittSubspaceDef_1026 ν I =
      ∑ J : Fin n → Fin (r + 1), (∏ i, coef (I i) (J i)) * jac J := by
    obtain ⟨primeDef_174, h_step_hyp_59736⟩ : ∃ primeDef_174 : Fin (r + 1) → Fin n → F,
        ∀ l s, primeDef_174 l s = absDef_472 T v wittSubspaceDef_1026 z (ν s) (U l) / absAbsDef_6 T x z (U l) :=
      ⟨_, fun _ _ => rfl⟩
    have hentry : (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (wittSubspaceDef_1026 l)) =
        Matrix.of fun i s => ∑ l, coef (I i) l * primeDef_174 l s := by
      ext i s
      simp only [Matrix.of_apply]
      rw [sum_mem_lem_848 h_step_hyp_11380 ω z o b h_coeff_ne_hyp hzb (fun l => v (ν s) (wittSubspaceDef_1026 l)) (h_step_hyp_43026 (ν s)) (I i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have coeff_ne_zero_of_val_lem := hUne l
      rw [h_step_hyp_40776, h_step_hyp_59736, hU l, matrix_linear_eq_lem_12012, ← hU l]
      field_simp
    unfold mvpolyPolyDef_1394
    rw [hentry, matrix_det_prod_eq_lem_64]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [h_step_hyp_5298, matrixDetDef_4, ← Matrix.det_submatrix_equiv_self ν.symm, ← Matrix.det_transpose]
    congr 1
    ext s t
    simp [h_step_hyp_59736, hframe]
  have h_le_hyp_6876 (a l) : abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ 2 ^ g * R ^ g ∧
      (IsNonarchimedean abv → abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ R ^ g) := by
    obtain ⟨p, hp, mvpoly_poly_submodule_exists_lem_6⟩ := hD.artin_galois_exists_lem_762 a b l
    have hy (i : Option (Fin (r + 1))) :
        abv ((fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) i) ≤
          R := by
      rcases i with _ | j
      · exact le_max_right _ _
      · exact (hq j).trans hR1
    have he : aeval (fun j => z j / z b) (ω.c a b l) =
        aeval (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b))
          p := by
      rw [← mvpoly_poly_submodule_exists_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_426 θ p
        (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) rfl]
      rfl
    rw [he]
    exact ⟨polynomial_rings_le_of_mvpoly_poly_lem_180 abv hp _ hR1 hy,
      fun hna => polynomial_rings_le_of_mvpoly_poly_lem_162 abv hna hp _ hR1 hy⟩
  have h_le_hyp_10384 (a l) : abv (coef a l) ≤ 2 ^ (g + 1) * R ^ g ∧
      (IsNonarchimedean abv → abv (coef a l) ≤ R ^ g) := by
    have hu := hβ l
    rw [← h_eq_hyp_2250] at hu
    rw [h_step_hyp_40776, map_mul]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ 2 ^ g * R ^ g * 2 :=
            mul_le_mul (h_le_hyp_6876 a l).1 hu.2.1 (abv.nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hu.2.2 hna, mul_one]
      exact (h_le_hyp_6876 a l).2 hna
  obtain ⟨h_step_hyp_18662, -, h_ideal_le_hyp_4⟩ :=
    Finset.exists_max_image Finset.univ (fun J => abv (jac J)) Finset.univ_nonempty
  have hbound (I : Fin n → Fin ω.g) :
      abv (mvpolyPolyDef_1394 ω z o v wittSubspaceDef_1026 ν I) ≤ ((r + 1) * 2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_step_hyp_18662) ∧
        (IsNonarchimedean abv →
          abv (mvpolyPolyDef_1394 ω z o v wittSubspaceDef_1026 ν I) ≤ R ^ (g * n) * abv (jac h_step_hyp_18662)) := by
    rw [h_step_hyp_50248]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ J : Fin n → Fin (r + 1), abv ((∏ i, coef (I i) (J i)) * jac J) :=
            abv.sum_le _ _
        _ ≤ ∑ _J : Fin n → Fin (r + 1), (2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_step_hyp_18662) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [map_mul, map_prod]
          refine mul_le_mul ?_ (h_ideal_le_hyp_4 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
          calc _ ≤ ∏ _i : Fin n, 2 ^ (g + 1) * R ^ g :=
                Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (h_le_hyp_10384 _ _).1)
            _ = _ := by simp
        _ = ((r + 1 : ℕ) : ℝ) ^ n * (2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_step_hyp_18662) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
        _ = _ := by
          rw [← mul_pow]
          congr 2
          push_cast
          ring
    · refine sum_le_lem_1244 hna _ _ (by positivity) fun J _ => ?_
      rw [map_mul, map_prod, pow_mul]
      refine mul_le_mul ?_ (h_ideal_le_hyp_4 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
      calc _ ≤ ∏ _i : Fin n, R ^ g :=
            Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (h_le_hyp_10384 _ _).2 hna)
        _ = _ := by simp
  refine ⟨frame h_step_hyp_18662, fun h0 => ?_, fun hna t => ?_, fun I => ?_⟩
  · have h1 := (hbound I₀).1
    rw [h_step_hyp_5298, h0, map_zero, mul_zero] at h1
    exact hI₀ (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  · rw [hframe, h_eq_hyp_2250]
    exact (hβ _).2.2 hna
  · rw [← h_step_hyp_5298]
    exact hbound I

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
