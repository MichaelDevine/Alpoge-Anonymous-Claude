module
public import Proofs.MvPolynomial.MvpolyPolyIdeal12
public import Proofs.MvPolynomial.MvpolyPolyIdeal24
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly21
public import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero7
public import Proofs.MvPolynomial.MvpolyPolySubmodule17
public import Proofs.MvPolynomial.MvpolyPolyIdealNeZero3
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs5268
open scoped Nat

section
variable {K ι : Type} [Field K]

theorem AuxNs5268.of_mvpoly_poly_lem_46 {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (hW : mvpolyPolyOptionDef_6 (aeval w u) (fun j => aeval w (base j)) (aeval w P) W)
    (hnum : ∀ l, aeval (fun j => aeval w (base j)) den * w l =
      (num l).eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w P))
    (k : Type) [Field k] (ω : k) (hω : auxDef_10650 (aeval w u) ω) :
    AuxNs8 (aux_sym_124 w u ω) (fun j => aux_sym_1546 k (base j)) (aux_sym_1546 k P) (aux_sym_1546 k den) (fun l => (num l).map (aux_sym_1546 k))
      (W.map (spec k ω)) := by
  have key := of_mvpoly_poly_lem_75 w (aeval w u) (fun j => aeval w (base j)) (aeval w P) den num W hW hnum k ω hω
  refine ⟨?_, fun l => ?_, fun F hF => ?_, fun j => ?_, ?_⟩
  · have h := aeval_eval_mem_of_mvpoly_lem_2 w u base P k ω 0 W (by rw [map_zero, hW.2.2.1])
    simpa using neg_mem h
  · have h := aeval_eval_mem_of_mvpoly_lem_2 w u base P k ω (aeval base den * X l) ((num l).map (rename some).toRingHom) (by
      have e1 : ((aeval (R := ℤ) fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom.comp
          (rename (R := ℤ) some).toRingHom) = (aeval fun j => aeval w (base j)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
      rw [map_mul, aeval_X, aux_sym_636, Polynomial.eval₂_map, e1, ← hnum l, MvPolynomial.comp_aeval_apply])
    rwa [map_mul, aeval_eq_of_mvpoly_lem_169, eq_of_mvpoly_poly_lem_46, map_X] at h
  · have hle : aux_sym_124 w u ω ≤ RingHom.ker (mvpolyIdealRingHomDef_15 (W.map (spec k ω)) (aux_sym_1546 k den) fun l => (num l).map (aux_sym_1546 k)) := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) ((Ideal.span_le).2 ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, key F 0 (by rw [aux_sym_636, Polynomial.eval₂_zero]; exact hF)]
        rw [Polynomial.map_zero, map_zero]
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub,
          key u (Polynomial.C (X none)) (by simp [aux_sym_636])]
        have hC : mvpolyIdealRingHomDef_15 (W.map (spec k ω)) (aux_sym_1546 k den) (fun l => (num l).map (aux_sym_1546 k)) (C ω) =
            mvpolyRingHomAlgHomDef (W.map (spec k ω)) (aux_sym_1546 k den) (Polynomial.C (C ω)) := by
          rw [mvpolyIdealRingHomDef_15, MvPolynomial.eval₂Hom_C]; rfl
        rw [hC, Polynomial.map_C, sub_eq_zero]
        simp [spec]
    exact hle hF
  · rw [key (base j) (Polynomial.C (X (some j))) (by simp [aux_sym_636])]
    simp
  · rw [key P Polynomial.X (by simp [aux_sym_636])]
    simp
end

theorem aux_sym_1405 : auxDef_11584 := by
  intro G G' hGG' hS hL h_step_33883 hR h_step_18265 h_step_9325 E g ι _ w u Φ hw hu hΦ aux_sym_8921 hcoeff h_step_30616 hC k _ ω hk hω
  have hG : aux_sym_8606 G := hGG'.1
  have fac : ∀ j ≤ 99, ((G^[j] g)! : k) ≠ 0 := fun j hj =>
    aux_ne_zero_lem_870 (hGG'.le (i := j) le_rfl hj) hk
  obtain ⟨M⟩ := h_step_33883 E g ι w hw
  have h_step_38049 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact RingHom.mem_ker.1 h_step_30616
  have hζ : IsAlgebraic ℚ (aeval w u) :=
    ⟨Φ.map (algebraMap ℤ ℚ), (hΦ.map _).ne_zero, by rw [Polynomial.aeval_map_algebraMap]; exact h_step_38049⟩
  obtain ⟨N, W, den, num, -, -, h_step_39649, h_step_34957, h_step_31994, aux_sym_2099, hnum⟩ :=
    mvpoly_poly_ne_zero_lem_31 G hG hS h_step_18265 E g ι w u hw hu hζ M
  obtain ⟨c, h_step_42085, hc'⟩ := aux_ne_zero_lem_754 G hG hS hL E g ι w u Φ hw hu hΦ aux_sym_8921 hcoeff h_step_30616 hC
  set P : MvPolynomial ι ℤ := C (N : ℤ) * M.prim
  have hxP : aeval w P = (N : E.K) * aeval w M.prim := by simp [P]
  rw [← hxP] at aux_sym_2099 hnum
  have maps := fun (k' : Type) [Field k'] (ω' : k') (hr : auxDef_10650 (aeval w u) ω') =>
    of_mvpoly_poly_lem_46 w u M.base P den num W aux_sym_2099 hnum k' ω' hr
  have aux_sym_5102 := aeval_of_mvpoly_poly_lem_5 w u Φ hΦ h_step_30616 hC k ω hω
  have h_step_40295 : ∀ ω' : ℂ, Polynomial.aeval ω' Φ = 0 → Irreducible (W.map (spec ℂ ω')) := by
    intro ω' h_step_22505
    refine (maps ℂ ω' (aeval_of_mvpoly_poly_lem_5 w u Φ hΦ h_step_30616 hC ℂ ω' h_step_22505)).irreducible (aux_sym_2099.1.map _) ?_ ?_ (hC ω' h_step_22505)
    · rw [aux_sym_2099.1.natDegree_map]; exact aux_sym_2099.2.1
    · exact fun h => h_step_31994 (MvPolynomial.map_injective _ (Int.castRingHom ℂ).injective_int (by rw [h, map_zero]))
  have ha : g ≤ G^[40] g := hG.aux_sym_582 40 g
  have h_step_37863 : M.dim ≤ G^[40] g := le_trans M.size.1 (hG.aux_sym_3857 (i := 1) (j := 40) (by norm_num) le_rfl)
  have h_step_11426 : ((G (G^[40] g))! : k) ≠ 0 := by
    rw [← Function.iterate_succ_apply' G 40 g]; exact fac 41 (by norm_num)
  have hirr : Irreducible (W.map (spec k ω)) :=
    h_step_9325 (G^[40] g) (Fin M.dim) Φ W (by rw [Fintype.card_fin]; exact h_step_37863) (aux_sym_8921.trans ha)
      (fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) ha)) aux_sym_2099.1 h_step_39649 h_step_40295 k ω h_step_11426 hω
  have h_step_37229 : aux_sym_1546 k den ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 h_step_31994
    have hle : (den.coeff m).natAbs ≤ 2 ^ (G^[40] g) :=
      le_trans (Finset.single_le_sum (f := fun a => (den.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 hm)) h_step_34957.2
    have aux_sym_8036 : ((den.coeff m : ℤ) : k) ≠ 0 :=
      aux_ne_zero_lem_227 hm (hle.trans (hG.aux_sym_1341 (i := 40) le_rfl)) (fac 41 (by norm_num))
    intro h0
    apply aux_sym_8036
    have := congrArg (fun p : MvPolynomial (Fin M.dim) k => p.coeff m) h0
    simpa [coeff_map] using this
  set s := G^[42] g with h_step_18713
  have hs : G g + g + 2 ≤ s := by
    have h1 : G g + (g + 2) ≤ G^[2] g := hG.aux_sym_266 (i := 1) le_rfl (hG.aux_le_lem_2123 g)
    have h2 : G^[2] g ≤ G^[42] g := hG.aux_sym_3857 (by norm_num) le_rfl
    omega
  have hgs : g ≤ s := hG.aux_sym_582 42 g
  have h_step_22058 : ((G s)! : k) ≠ 0 := by
    rw [h_step_18713, ← Function.iterate_succ_apply' G 42 g]; exact fac 43 (by norm_num)
  have h_step_46563 : Polynomial.aeval ω c = 0 := aux_sym_5102 c h_step_42085
  have h_step_22492 := hc' k ω (fac 10 (by norm_num)) hω
  have h_step_44472 : ∀ h₀ h' : MvPolynomial ι ℤ, aux_sym_388 s h₀ → aux_sym_388 s h' →
      (∀ x : MvPolynomial ι ℚ, aux_sym_1546 ℚ h' * x ∈
          RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {aux_sym_1546 ℚ h₀} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {aux_sym_1546 ℚ h₀}) →
      ∀ x, aux_sym_1546 k h' * x ∈ aux_sym_124 w u ω ⊔ Ideal.span {aux_sym_1546 k h₀} →
        x ∈ aux_sym_124 w u ω ⊔ Ideal.span {aux_sym_1546 k h₀} :=
    fun h₀ h' hh₀ hh' hq x hx => ideal_mem_of_mvpoly_poly_lem G hG hL hR E g s ι w u hw hs c h_step_42085 h₀ h' hh₀ hh' hq k ω h_step_22058 h_step_46563 h_step_22492 x hx
  have aux_sym_8711 : ∀ h' : MvPolynomial ι ℤ, aux_sym_388 s h' → aeval w h' ≠ 0 →
      ∀ x, aux_sym_1546 k h' * x ∈ aux_sym_124 w u ω → x ∈ aux_sym_124 w u ω := by
    intro h' hb aux_sym_8036 x hx
    have hq : ∀ x : MvPolynomial ι ℚ, aux_sym_1546 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {aux_sym_1546 ℚ (0 : MvPolynomial ι ℤ)} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {aux_sym_1546 ℚ (0 : MvPolynomial ι ℤ)} := by
      intro y hy
      rw [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at hy ⊢
      rw [RingHom.mem_ker, map_mul] at hy
      rw [RingHom.mem_ker]
      rcases mul_eq_zero.1 hy with h1 | h1
      · exact absurd (by rwa [aeval_eq_of_mvpoly_lem_213] at h1) aux_sym_8036
      · exact h1
    have aux_sym_989 : aux_sym_388 s (0 : MvPolynomial ι ℤ) := (aux_lem_31905 ι ι s s 0 0).2.1
    have := h_step_44472 0 h' aux_sym_989 hb hq x (by rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq])
    rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at this
  have hbase : ∀ j, aux_sym_388 (G^[40] g) (M.base j) := fun j =>
    aux_sym_6714 (hG.aux_sym_3857 (i := 1) (j := 40) (by norm_num) le_rfl) (M.size.2.2.1 j)
  have h_step_32049 : aux_sym_388 s (aeval M.base den) := by
    have h1 := (aux_lem_31905 (Fin M.dim) ι (G^[40] g) (G^[40] g) den den).2.2.2.2.2.2.2.2.2.2.2.1 h_step_34957 M.base hbase
    refine aux_sym_6714 ?_ h1
    have h2 : G^[40] g * G^[40] g ≤ G^[41] g := hG.aux_sym_351 le_rfl le_rfl
    have h3 : G^[40] g ≤ G^[41] g := hG.aux_sym_3857 (by norm_num) le_rfl
    have h4 : G^[40] g + G^[40] g * G^[40] g ≤ G^[42] g := hG.aux_sym_266 h3 h2
    exact h4
  have h_step_19446 : aeval w (aeval M.base den) ≠ 0 := by
    rw [MvPolynomial.comp_aeval_apply, ← aeval_eq_of_mvpoly_lem_213]
    intro h0
    exact h_step_31994 (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (M.indep (by rw [h0]; simp)))
  have hprime : (aux_sym_124 w u ω).IsPrime := by
    refine (maps k ω aux_sym_5102).of_poly_aeval_lem_2 (aux_sym_2099.1.map _) hirr h_step_37229 fun x hx => ?_
    refine aux_sym_8711 (aeval M.base den) h_step_32049 h_step_19446 x ?_
    rwa [aeval_eq_of_mvpoly_lem_169]
  refine ⟨hprime, fun h hh h_step_43248 => ⟨fun hmem => ?_, fun h' hh' H x hx => ?_⟩⟩
  · have aux_sym_8036 : aeval w h ≠ 0 := fun h0 => h_step_43248 (RingHom.mem_ker.2 h0)
    have h1 := aux_sym_8711 h (aux_sym_6714 hgs hh) aux_sym_8036 1 (by rw [mul_one]; exact hmem)
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have aux_sym_8036 : aeval w h ≠ 0 := fun h0 => h_step_43248 (RingHom.mem_ker.2 h0)
    exact h_step_44472 h h' (aux_sym_6714 hgs hh) (aux_sym_6714 hgs hh') (mvpoly_ideal_mem_lem_3 w h h' aux_sym_8036 H) x hx

end aux_sym_5167.AuxNs2876
