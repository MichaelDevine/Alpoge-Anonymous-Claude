module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3120
open MvPolynomial AuxNs3590

private theorem aeval_eq_of_mvpoly_lem_114 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem eval_eq_of_mvpoly_alg_hom_lem_2 (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.AuxStruct13 K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_step_39708 : P.AuxNs346 ξ) (h_step_52872 : ξ o = 1) {s : S.G.AuxStruct13 S.E}
    (τ : K →ₐ[S.E] K) (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s)
    {a b : MvPolynomial (Fin (S.r + 1)) S.E} (hab : τ (aeval ξ a / aeval ξ b) = aeval ξ a / aeval ξ b)
    {p : S.G.AuxStruct13 S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.AuxNs346 x)
    (hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → eval x q = 0) (hy : (p + s).AuxNs346 y)
    (hyo : y o = 1) (hbx : eval x b ≠ 0) (hby : eval y b ≠ 0) :
    eval x a / eval x b = eval y a / eval y b := by
  classical
  have h_step_55713 : aeval ξ b ≠ 0 := fun h => hbx (hrel b h)
  have hxo : x o = 1 := by
    have h := hrel (X o - 1) (by simp [h_step_52872])
    simpa [sub_eq_zero] using h
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) ξ x fun q hq => hrel q hq
  obtain ⟨J, aux_sym_5952, hc⟩ := S.aux_lem_8981 A.val Subtype.val_injective φ
  let h_step_40291 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have h_step_31833 : (fun l => φ (h_step_40291 l)) = x := funext hφ
  have hPp : (P, p) ∈ J := (aux_sym_5952 P p).2 ⟨h_step_40291, h_step_39708, by rw [h_step_31833]; exact hp⟩
  have hconst : S.const S.E s = s :=
    (S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 s)).ext (by simpa using AuxStruct13.aux_lem_21389 s)
  have hs : (P + S.const K s, p + s) ∈ J := by
    have h := J.add_mem hPp (hc s)
    rwa [Prod.mk_add_mk, hconst] at h
  obtain ⟨z, aux_sym_10234, hz2⟩ := (aux_sym_5952 _ _).1 hs
  have h_step_33681 : (P + S.const K s).AuxNs346 fun l => τ (ξ l) := by
    rw [← hτ]; exact S.G.aux_lem_17408 S.homogeneous (τ.restrictScalars S.k) h_step_39708
  obtain ⟨u, hu, hzu⟩ := h_step_33681.aux_lem_11091 aux_sym_10234
  obtain ⟨v, aux_sym_6589, aux_sym_6080⟩ := hy.aux_lem_11091 hz2
  have h_step_1968 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval (fun l => τ (ξ l)) q = τ (aeval ξ q) :=
    fun q => (comp_aeval_apply ξ τ q).symm
  have h_step_47604 : aeval (fun l => τ (ξ l)) b ≠ 0 := by
    rw [h_step_1968]; exact (map_ne_zero τ).2 h_step_55713
  have hK : aeval ξ a * aeval (fun l => τ (ξ l)) b = aeval (fun l => τ (ξ l)) a * aeval ξ b := by
    rw [map_div₀, ← h_step_1968, ← h_step_1968, div_eq_div_iff h_step_47604 h_step_55713] at hab
    rw [hab]
  obtain ⟨a', h_step_1312, ha'⟩ := mvpoly_aeval_eq_lem_117 a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', h_step_7572, hb'⟩ := mvpoly_aeval_eq_lem_117 b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  have h_step_21148 : τ (ξ o) = 1 := by rw [h_step_52872, map_one]
  have hA : aeval h_step_40291 a' * aeval z b' - aeval z a' * aeval h_step_40291 b' = 0 := by
    apply Subtype.val_injective
    have e1 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
        ((aeval w q : A) : K) = aeval (fun l => A.val (w l)) q := fun w q => comp_aeval_apply w A.val q
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero, e1]
    have h_step_50307 : (fun l => A.val (h_step_40291 l)) = ξ := rfl
    rw [h_step_50307, hzu, aeval_eq_of_mvpoly_lem_114 h_step_7572, aeval_eq_of_mvpoly_lem_114 h_step_1312,
      ha' K ξ h_step_52872, hb' K ξ h_step_52872, ha' K _ h_step_21148, hb' K _ h_step_21148]
    linear_combination u ^ max a.totalDegree b.totalDegree * hK
  have hE := congrArg φ hA
  have e2 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      φ (aeval w q) = aeval (fun l => φ (w l)) q := fun w q => comp_aeval_apply w φ q
  rw [map_sub, map_mul, map_mul, map_zero, e2, e2, e2, e2, h_step_31833, aux_sym_6080, aeval_eq_of_mvpoly_lem_114 h_step_7572,
    aeval_eq_of_mvpoly_lem_114 h_step_1312, ha' S.E x hxo, hb' S.E x hxo, ha' S.E y hyo, hb' S.E y hyo] at hE
  have h_step_54789 : v ^ max a.totalDegree b.totalDegree ≠ 0 := pow_ne_zero _ aux_sym_6589
  rw [div_eq_div_iff hbx hby]
  apply mul_left_cancel₀ h_step_54789
  change v ^ _ * (aeval x a * aeval y b) = v ^ _ * (aeval y a * aeval x b)
  linear_combination hE

end AuxNs3019.AuxNs3294.AuxNs3120
