module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly103

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Polynomial

private lemma of_poly_lem_206 {k : Type} [Field k] {W : k[X][X]} {m n : ℕ} (h : auxDef_682 W m)
    (hmn : m ≤ n) : auxDef_682 W n :=
  ⟨h.1.trans hmn, fun i => (h.2 i).trans hmn⟩

private lemma mvpoly_eval_le_lem_3 {F E σ : Type} [Field F] [Field E] [Algebra F E] (p : F[X])
    (x : MvPolynomial σ E) (hx : x.totalDegree ≤ 1) :
    (p.eval₂ (MvPolynomial.C.comp (algebraMap F E)) x).totalDegree ≤ p.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [RingHom.comp_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hi' := Finset.mem_range.1 hi
  calc i * x.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hx
    _ ≤ p.natDegree := by omega

private lemma mvpoly_poly_le_lem_60 {F E σ : Type} [Field F] [Field E] [Algebra F E]
    (A : F[X][X]) (n : ℕ) (hA : auxDef_682 A n) (x z : MvPolynomial σ E) (hx : x.totalDegree ≤ 1)
    (hz : z.totalDegree ≤ 1) :
    (A.eval₂ (Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) x) z).totalDegree ≤
      n + n := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [Polynomial.coe_eval₂RingHom]
  have h1 := (mvpoly_eval_le_lem_3 (A.coeff i) x hx).trans (hA.2 i)
  have h2 : (z ^ i).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hi' := Finset.mem_range.1 hi
    have := hA.1
    calc i * z.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hz
      _ ≤ n := by omega
  omega

theorem aux_lem_15597 : auxDef_8151 := by
  intro G hG hS F K _ _ _ _ P₀ t y O E _ _ _ ψ g m H f ht hf hy hP aux_sym_8921 hrep h_step_20513 hψ h_step_25290
  obtain ⟨W, h_step_30850, h_step_2235, h_step_25290⟩ := h_step_25290
  have aux_sym_7803 : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have aux_sym_4939 : ∀ b, b ≤ G b := fun b => by have := aux_sym_7803 b; omega
  have h_step_47085 : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 b
    nlinarith
  have hg : 1 ≤ g := hP.natDegree_pos.trans_le aux_sym_8921.1
  let φ : F →+* O.1 := (algebraMap F K).codRestrict O.1 O.2.1
  let h_step_15089 : O.1 := ⟨t, ht⟩
  let aux_sym_10865 : O.1 := ⟨y, hy⟩
  let aux_sym_2492 : O.1 := ⟨f, hf⟩
  let Φ : F[X] →+* O.1 := Polynomial.eval₂RingHom φ h_step_15089
  have hsub : (SubringClass.subtype O.1).comp Φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [Φ, φ]
    · simp [Φ, h_step_15089]
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : aeval t p = 0 := by
      have := congrArg (SubringClass.subtype O.1) hp
      rw [map_zero, ← RingHom.comp_apply, hsub] at this
      exact this
    by_contra hp0
    exact hP.transcendental ⟨p, hp0, h0⟩
  have h_step_39631 : Function.Injective (ψ.comp Φ) := hψ.comp hΦ
  have hcomp : ∀ (n : ℕ) (a : Fin n → PowerSeries E) (i : Fin n), a i = ψ h_step_15089 →
      (MvPolynomial.aeval a : MvPolynomial (Fin n) E →ₐ[E] PowerSeries E).toRingHom.comp
        (Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X i)) =
        ψ.comp Φ := by
    intro n a i hi
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, Φ]
      rw [show ψ (φ c) = _ from h_step_20513 c (O.2.1 c)]
      rfl
    · simp [Φ, hi]
  have aux_sym_5102 : ∀ (P : F[X][X]) (x : O.1),
      P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom (x : K) = 0 →
        P.eval₂ (ψ.comp Φ) (ψ x) = 0 := by
    intro P x hx
    have hx' : P.eval₂ Φ x = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P Φ (SubringClass.subtype O.1) x
      rw [hsub] at this
      exact this.trans hx
    rw [← Polynomial.hom_eval₂, hx', map_zero]
  obtain ⟨-, -, aux_sym_6639⟩ := hS E (g + m)
  have hy' := by
    let a : Fin 1 → PowerSeries E := fun _ => ψ h_step_15089
    let Φ₁ : F[X] →+* MvPolynomial (Fin 1) E :=
      Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X 0)
    have hc := hcomp 1 a 0 rfl
    refine aux_sym_6639 1 a (P₀.map Φ₁) (ψ aux_sym_10865) (by omega)
      (fun _ => ⟨W, h_step_30850, of_poly_lem_206 h_step_2235 (by omega), h_step_25290⟩)
      ((natDegree_map_le).trans (aux_sym_8921.1.trans (by omega))) (fun j => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]
      exact (mvpoly_eval_le_lem_3 _ _ (by rw [MvPolynomial.totalDegree_X])).trans
        ((aux_sym_8921.2 j).trans (by omega))
    · rw [Polynomial.map_map, hc, Ne, Polynomial.map_eq_zero_iff h_step_39631]
      exact Polynomial.ne_zero_of_natDegree_gt hP.natDegree_pos
    · rw [Polynomial.eval₂_map, hc]
      exact aux_sym_5102 P₀ aux_sym_10865 hP.root
  obtain ⟨A, B, hB0, aux_sym_1012, h_step_14542, -, -, hAB⟩ := hrep
  obtain ⟨-, -, aux_sym_9278⟩ := hS E (G (g + m))
  let a : Fin 2 → PowerSeries E := ![ψ h_step_15089, ψ aux_sym_10865]
  let Φ₂ : F[X] →+* MvPolynomial (Fin 2) E :=
    Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X 0)
  let hom := (MvPolynomial.aeval a : MvPolynomial (Fin 2) E →ₐ[E] PowerSeries E).toRingHom
  have hc : hom.comp Φ₂ = ψ.comp Φ := hcomp 2 a 0 rfl
  let W₂ : Polynomial (MvPolynomial (Fin 2) E) :=
    Polynomial.C (Φ₂ B) * Polynomial.X + Polynomial.C (-(A.eval₂ Φ₂ (MvPolynomial.X 1)))
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) E).totalDegree ≤ 1 := fun i => by
    rw [MvPolynomial.totalDegree_X]
  have hf' := aux_sym_9278 2 a W₂ (ψ aux_sym_2492) (by have := aux_sym_7803 (g + m); omega) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨V, hV0, h_step_9243, h_step_4081⟩ := hf'
    refine ⟨V, hV0, of_poly_lem_206 h_step_9243 ?_, h_step_4081⟩
    change G (G (g + m)) ≤ G (G (G (g + m)))
    exact aux_sym_4939 _
  · intro i
    fin_cases i
    · exact ⟨W, h_step_30850, of_poly_lem_206 h_step_2235 (by have := aux_sym_4939 (g + m); omega), h_step_25290⟩
    · exact hy'
  · refine (natDegree_linear_le).trans ?_
    have := aux_sym_7803 (g + m)
    omega
  · intro j
    rcases j with _ | _ | j
    · have h0 : W₂.coeff 0 = -(A.eval₂ Φ₂ (MvPolynomial.X 1)) := by simp [W₂]
      rw [h0, MvPolynomial.totalDegree_neg]
      exact (mvpoly_poly_le_lem_60 A g aux_sym_1012 _ _ (hX 0) (hX 1)).trans
        ((h_step_47085 (g + m)).trans' (by omega))
    · have h0 : W₂.coeff (0 + 1) = Φ₂ B := by simp [W₂]
      rw [h0]
      exact (mvpoly_eval_le_lem_3 B _ (hX 0)).trans         (h_step_14542.trans
        ((aux_sym_4939 (g + m)).trans' (by omega)))
    · simp only [W₂, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
    have h3 : W₂.coeff 1 = Φ₂ B := by simp [W₂]
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, h3] at h1
    have h2 : (ψ.comp Φ) B = 0 := by rw [← hc]; exact h1
    exact hB0 (h_step_39631 (h2.trans (map_zero _).symm))
  · have hA' : A.eval₂ (ψ.comp Φ) (ψ aux_sym_10865) = ψ (A.eval₂ Φ aux_sym_10865) := (Polynomial.hom_eval₂ _ _ _ _).symm
    have hAB' : Φ B * aux_sym_2492 - A.eval₂ Φ aux_sym_10865 = 0 := by
      apply Subtype.ext
      have h1 := Polynomial.hom_eval₂ A Φ (SubringClass.subtype O.1) aux_sym_10865
      have h2 := congrArg (fun p => p B) hsub
      rw [hsub] at h1
      simp only [RingHom.comp_apply] at h2
      simp only [SubringClass.coe_subtype] at h1 h2
      rw [show ((Φ B * aux_sym_2492 - A.eval₂ Φ aux_sym_10865 : O.1) : K) =
          ((Φ B : O.1) : K) * f - ((A.eval₂ Φ aux_sym_10865 : O.1) : K) from rfl, h1, h2, ZeroMemClass.coe_zero, sub_eq_zero]
      exact hAB
    have key : hom (Φ₂ B) * ψ aux_sym_2492 - hom (A.eval₂ Φ₂ (MvPolynomial.X 1)) = 0 := by
      rw [Polynomial.hom_eval₂, hc]
      have : hom (MvPolynomial.X 1) = ψ aux_sym_10865 := by simp [hom, a]
      rw [this, hA', ← RingHom.comp_apply hom Φ₂, hc, RingHom.comp_apply, ← map_mul, ← map_sub,
        hAB', map_zero]
    simp only [W₂, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [map_neg, ← sub_eq_add_neg]
    exact key

end AuxNs3019.AuxNs6255
