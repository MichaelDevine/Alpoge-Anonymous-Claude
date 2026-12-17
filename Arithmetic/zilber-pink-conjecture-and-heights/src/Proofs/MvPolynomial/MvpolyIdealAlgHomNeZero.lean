import Proofs.MvPolynomial.MvpolyComplexFinset2
import Proofs.MvPolynomial.MvpolyMatrixComplexDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff

set_option autoImplicit false
namespace aux_sym_3620.Q
open MvPolynomial aux_sym_9078 aux_sym_9078.aux_sym_3096

theorem aux_sym_8476 (p1 : aux_sym_3096.aux_sym_918) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : aux_sym_4958 P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ aux_sym_4958 Q b (B * (b + 1) ^ b) ∧
      ∀ y : ι → ℂ, aeval y Q = aeval (fun o : Option ι => n * o.elim 1 y) P := by
  have e : ∀ (n : ℤ) (y : ι → ℂ), aeval y (aeval (fun o : Option ι => (C n * o.elim 1 X : MvPolynomial ι ℤ)) P) =
      aeval (fun o : Option ι => n * o.elim 1 y) P := fun n y => (comp_aeval_apply _ _ P).trans
    (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  by_contra! a
  refine p0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.Icc 1 (b + 1 : ℤ)) (fun i => by
    simpa using Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans (p1 _ P _ _ h).1)) fun x hx => ?_)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 (hx none)
  have a3 : (x none : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have aux_sym_6438 : |(x none : ℝ)| * 1 ≤ b + 1 := by
    rw [mul_one]
    exact_mod_cast abs_le.2 ⟨by omega, a2⟩
  have aux_sym_6135 := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((aux_sym_4958.C _).mul aux_sym_4958.aux_sym_62).mono (Nat.zero_le _) aux_sym_6438) fun i => ((aux_sym_4958.C _).mul (aux_sym_4958.X i)).mono le_rfl aux_sym_6438)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at aux_sym_6135
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) aux_sym_6135.symm))

theorem gen (aux_sym_9088 : AuxNs5361) (a2' : aux_sym_10) (p2 : F.aux_sym_3199) (aux_sym_1403 : auxDef_229) (al : auxDef_11124) (aux_sym_7758 : aux_sym_6951) {g M : ℕ}
    {𝒯 : Finset (Finset (aux_sym_6119 g M))} (lv : AuxNs5727 g M 𝒯) (g1 : ringHomComplexDef_52 g M) {c₀ : aux_sym_6119 g M}
    {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (h0 : aux_sym_9136 M τ c₀ ≠ 0) : ∃ p ∈ aux_sym_5808 g, aux_sym_9136 M p c₀ ≠ 0 ∧
      (∃ j : aux_sym_5475.aux_sym_6959 g → aux_sym_6119 g M, AlgebraicIndependent ℚ (aux_sym_177 M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (aux_sym_6119 g M) F.aux_sym_4014,
        aeval (aux_sym_177 M c₀ p) Q = 0 → ∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 → aeval (aux_sym_177 M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (aux_sym_7758 g M _ lv g1).sub _ (aux_sym_7758 g M _ lv g1).top
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := p2 _ _ _ _ _ (aux_sym_1403 g M _ lv)
  obtain ⟨p, hp, ge⟩ := aux_sym_5336 _ F.aux_sym_4014 s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : aux_sym_9136 M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (aux_sym_9136 M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.aux_sym_4014.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (aux_sym_5555 s2 F.aux_sym_4014 (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at aux_sym_1323 aux_sym_1492
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, aux_sym_7570 𝔰 p ∧ aux_sym_108 𝔰 = aux_sym_5808 g ∧ aux_sym_5355 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((aux_sym_9088 g p).2.2.2 hp).2.2 | exact ((aux_sym_9088 g p).2.2.2.2 hp).2.2
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (aux_sym_9088 g p).2.1 𝔰 a1
  have aux_sym_5404 := ((al g M _ lv).1 𝔰 p aux_sym_8407).2
  rw [← aux_sym_6691, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at aux_sym_5404
  obtain ⟨j, hj⟩ := (aux_sym_1492 (Fintype.card (aux_sym_5475.aux_sym_6959 g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) aux_sym_5404.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.aux_sym_4014).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (aux_sym_1323.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem aux_lem_26378 (aux_sym_9088 : AuxNs5361) (a2' : aux_sym_10) (p2 : F.aux_sym_3199) (aux_sym_1403 : auxDef_229) (al : auxDef_11124) (aux_sym_7758 : aux_sym_6951) (p1 : aux_sym_3096.aux_sym_918) : aux_decl_514 :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ aux_sym_4958.aux_sym_62.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, aux_sym_6438⟩ := gen aux_sym_9088 a2' p2 aux_sym_1403 al aux_sym_7758 G.aux_sym_5190 G.aux_sym_7594 h1 h2
  obtain ⟨h_step_6400, aux_sym_8407, aux_sym_6691⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.aux_sym_233; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.aux_decl_256 (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.aux_lem_283 (j := j) (R := b) h
  have n1 := aux_sym_10407 G.aux_sym_7269 (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have aux_sym_6544 := aux_sym_10407 G.aux_sym_7269 (((l 2 8 (by norm_num)).mul ((Le.aux_decl_256 G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have aux_sym_1186 := (aux_sym_10407 G.aux_sym_7269 ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have aux_sym_9071 : E 5 (E 1 b) ≤ E 8 b := (aux_eq_lem_9873 5 1 b).trans_le (aux_le_lem_9176 (by norm_num) b)
  have aux_sym_9878 := G.aux_sym_7269.E 1
  have aux_sym_6223 := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (aux_sym_6119 g M)) _ (fun o => o.elim ζ (aux_sym_177 M c₀ p)) (some ∘ j) R aux_sym_9878 (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((aux_sym_4958.X _).pow _).aux_sym_60 (aux_sym_4958.aux_sym_62.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.aux_sym_2024 fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, aux_sym_7858⟩ := aux_sym_8476 p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast aux_sym_1186), (aux_sym_7858 _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / aux_sym_9136 M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [aux_sym_177, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, aux_sym_3994⟩ : ∃ z : F.aux_sym_4014, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : aux_sym_6119 g M → ℂ) (P : MvPolynomial (Option (aux_sym_6119 g M)) ℤ), aeval (fun o : Option (aux_sym_6119 g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (aux_sym_6119 g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans aux_sym_3994).symm fun i => (aeval_X (R := F.aux_sym_4014) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.aux_sym_4014) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono aux_sym_9071 (pow_le_pow_right₀ one_le_two aux_sym_9071), fun τ a b P h => (e _ P).trans (aux_sym_6438 _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => aux_sym_6691 x fun P h' => c2 _ h P (aux_sym_8407 p a1 a2 P h')⟩

end aux_sym_3620.Q
