import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq5
import Proofs.Kaehler.KaehlerSubmoduleMem
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq8
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero14

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5216.AuxNs1933

open IntermediateFieldDerivationNs2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_eq_zero_lem_1132 {p : ℕ} (m : ℕ) (τ : Fin p → K) : aux_decl_196 k m τ 0 = 0 :=
  zero_smul _ _

theorem aux_eq_lem_9869 {p : ℕ} (m : ℕ) (τ : Fin p → K) (a b : K) :
    a • aux_decl_196 k m τ b = aux_decl_196 k m τ (a * b) :=
  smul_smul _ _ _

theorem of_finset_lem_21 (Y : AuxNs400 k K) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : (auxDef_6688 Y).finsetAevalDef T y :=
  fun _ _ j => j.elim0

theorem aux_lem_9825 (Y : AuxNs400 k K) {F : Type} [Field F] [Algebra k F] {y : Fin (Y.M + 1) → F}
    (hy : auxDef_6025 Y y) {c : F} (hc : c ≠ 0) : auxDef_6025 Y fun i => c * y i := by
  refine ⟨fun h => hy.1 (funext fun i => ?_), fun G e hG h_step_48548 => ?_⟩
  · have := congrFun h i
    simpa [hc] using this
  · rw [aeval_lem_22 hG, hy.2 G e hG h_step_48548, mul_zero]

theorem aux_lem_5009 {V : ProjVarietyInternal k} (Y : AuxNs400 k V.auxDef_212)
    (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.mvpolyLocalizationDef_2) = V.aux_sym_271 (ι j) / V.aux_sym_271 (ι 0)) (hc : V.aux_sym_271 (ι 0) ≠ 0)
    (hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i) {F : Type} [Field F] [Algebra k F]
    {y : Fin (V.M + 1) → F} (hy : V.aux_decl_954 y) : auxDef_6025 Y (y ∘ ι) := by
  refine ⟨fun h0 => ?_, fun H e hH h_step_39941 => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
    have h_step_33693 : X i ∉ V.ideal := fun h_step_33693 => hi (by simpa using hy.2 _ h_step_33693)
    obtain ⟨j, rfl⟩ := hsurj i h_step_33693
    exact hi (congrFun h0 j)
  · rw [← aeval_rename]
    exact hy.2 _ ((aeval_iff_of_mvpoly_lem_25 V Y ι hx hc hH).1 h_step_39941)

theorem intermediate_field_mvpoly_ne_zero_of_alg_hom_lem (hFI : intermediateFieldMvpolyFinsetDef_3) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : AuxNs400 k K) (Δ : AuxNs4000 Y) {n m : ℕ} (hn : 0 < n) (aux_sym_6778 : HasTrdeg2 k K n)
    (ω : Fin (n + 1) → PluriFormInternal k K n m) (hind : IndependentRatios2 k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.AuxNs19 O (ω i)) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ auxDef_6025 Y r ∧ aeval r G ≠ 0 ∧ Δ.finsetAevalDef T r}.Finite := by
  classical
  obtain ⟨s, hs⟩ := aux_sym_6778
  obtain ⟨h_step_2164, g, hg, h_step_39204⟩ := hind
  obtain ⟨f₀, hf₀⟩ := aux_eq_lem_6866 hs m (ω 0)
  have h_step_14990 : f₀ ≠ 0 := by
    rintro rfl
    exact h_step_2164 (hf₀.trans (aux_eq_zero_lem_1132 _ _))
  let f : Fin (n + 1) → K := Fin.cons f₀ fun i => g i * f₀
  have aux_sym_5406 : ∀ i, ω i = aux_decl_196 k m s (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf₀
    · rw [h_step_39204, hf₀, aux_eq_lem_9869]
      rfl
  have h_step_23817 : Δ.algHomDef_213 m s f := by
    refine ⟨hn, ?_, fun i O hO => (aux_sym_5406 i) ▸ hreg i O hO⟩
    have h : (fun i => aux_decl_196 k m s (f i)) = ω := funext fun i => (aux_sym_5406 i).symm
    rw [h]
    exact ⟨h_step_2164, g, hg, h_step_39204⟩
  obtain ⟨Q, P, hQ, hP⟩ := aux_lem_13370 Y f
  have h_step_28935 : ∀ i, (P i).totalDegree ≤ Finset.univ.sup fun i => (P i).totalDegree :=
    fun i => Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)
  choose q h_step_19629 hqv using fun i => mvpoly_aeval_eq_lem_86 (P i) (h_step_28935 i)
  have hq : ∀ i, (q i).IsHomogeneous (Finset.univ.sup fun i => (P i).totalDegree) ∧
      aeval Y.x (q i) = aeval Y.x Q * f i := fun i =>
    ⟨h_step_19629 i, by rw [hqv i _ Y.x Y.x_zero, ← hP i, mul_comm]⟩
  obtain ⟨G, aux_sym_1876, h_step_52989, h_step_48548, hfin⟩ := hFI k K Y Δ n m _ s f q (aeval Y.x Q) hk h_step_23817 hQ hq
  have hP0 : aeval Y.x (P 0) ≠ 0 := by
    rw [← hP 0]
    exact mul_ne_zero h_step_14990 hQ
  have hgx : (fun i => aeval Y.x (P i.succ) / aeval Y.x (P 0)) = g := by
    funext i
    rw [← hP, ← hP]
    change g i * f₀ * aeval Y.x Q / (f₀ * aeval Y.x Q) = g i
    field_simp
  choose R h_step_30303 h_step_49300 using fun j : Fin (Y.M + 1) => aux_lem_4896 hg ⟨s, hs⟩ (Y.x j)
  let D := Finset.univ.sup fun j => (Finset.range ((R j).natDegree + 1)).sup
    fun l => ((R j).coeff l).totalDegree
  have h_step_19628 : ∀ j l, ((R j).coeff l).totalDegree ≤ D := by
    intro j l
    by_cases hl : l ≤ (R j).natDegree
    · exact le_trans (Finset.le_sup (f := fun l => ((R j).coeff l).totalDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        (Finset.le_sup (f := fun j => (Finset.range ((R j).natDegree + 1)).sup
          fun l => ((R j).coeff l).totalDegree) (Finset.mem_univ j))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hl), totalDegree_zero]
      exact Nat.zero_le _
  choose H hH using fun j l => mvpoly_aeval_ne_zero_lem_10 ((R j).coeff l) (h_step_19628 j l) (P 0)
    fun i => P i.succ
  let Rel : Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun j =>
    ∑ l ∈ Finset.range ((R j).natDegree + 1), H j l * X j ^ l
  let W : MvPolynomial (Fin (Y.M + 1)) k := P 0 * ∏ j, H j (R j).natDegree
  have aux_sym_9300 : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (Rel j) = aeval z (P 0) ^ D * (R j).eval₂
        (aeval fun i => aeval z (P i.succ) / aeval z (P 0) :
          MvPolynomial (Fin n) k →ₐ[k] S).toRingHom (z j) := by
    intro j S _ _ z hz
    simp only [Rel, map_sum, map_mul, map_pow, aeval_X, hH j _ S z hz,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  have h_step_38770 : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (H j (R j).natDegree) = aeval z (P 0) ^ D *
        aeval (fun i => aeval z (P i.succ) / aeval z (P 0)) (R j).leadingCoeff := by
    intro j S _ _ z hz
    rw [hH j _ S z hz, Polynomial.coeff_natDegree]
  have h_step_29952 : ∀ j, aeval Y.x (Rel j) = 0 := by
    intro j
    rw [aux_sym_9300 j K Y.x hP0, hgx, h_step_49300 j, mul_zero]
  have hWx : aeval Y.x W ≠ 0 := by
    simp only [W, map_mul, map_prod]
    refine mul_ne_zero hP0 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    rw [h_step_38770 j K Y.x hP0, hgx]
    exact mul_ne_zero (pow_ne_zero _ hP0) (h_step_30303 j)
  obtain ⟨aux_sym_5683, h_step_21476, h_step_32057⟩ := mvpoly_aeval_eq_lem_86 W le_rfl
  refine ⟨G * aux_sym_5683, _, h_step_52989.mul h_step_21476, by rw [map_mul, h_step_32057 _ Y.x Y.x_zero]; exact mul_ne_zero h_step_48548 hWx,
    fun F _ _ T hF => ?_⟩
  let Poly : Fin (Y.M + 1) → (Fin n → F) → Polynomial F := fun j v =>
    (R j).map (aeval v : MvPolynomial (Fin n) k →ₐ[k] F).toRingHom
  refine ((hfin F T hF).biUnion fun v _ => aux_lem_33091 fun j => Poly j v).subset ?_
  rintro r ⟨hr0, hr, h_step_43169, h_step_2550⟩
  rw [map_mul, h_step_32057 _ r hr0] at h_step_43169
  have h_step_4301 := right_ne_zero_of_mul h_step_43169
  simp only [W, map_mul, map_prod] at h_step_4301
  have h_step_29253 : aeval r (P 0) ≠ 0 := left_ne_zero_of_mul h_step_4301
  have h_step_54832 : ∀ j, aeval r (H j (R j).natDegree) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h_step_4301) j (Finset.mem_univ j)
  refine Set.mem_biUnion (x := fun i => aeval r (P i.succ) / aeval r (P 0))
    ⟨r, hr, left_ne_zero_of_mul h_step_43169, h_step_2550, fun i => ?_⟩ fun j => ⟨?_, ?_⟩
  · rw [hqv 0 _ r hr0, hqv i.succ _ r hr0]
    exact div_mul_cancel₀ _ h_step_29253
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p (R j).natDegree) h0
    simp only [Poly, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
    apply h_step_54832 j
    rw [h_step_38770 j F r h_step_29253]
    exact mul_eq_zero_of_right _ h1
  · have h1 := aeval_eq_zero_of_mvpoly_lem_38 Y hr hr0 (h_step_29952 j)
    rw [aux_sym_9300 j F r h_step_29253] at h1
    simp only [Poly, Polynomial.eval_map]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h_step_29253)

theorem aux_lem_3895 (hFI : intermediateFieldMvpolyFinsetDef_3) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : AuxNs400 k K) {n : ℕ} (hn : 0 < n) (hgt : algHomDef_167 k K n) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ auxDef_6025 Y r ∧ aeval r G ≠ 0}.Finite := by
  obtain ⟨aux_sym_6778, m, ω, hind, hreg⟩ := hgt
  obtain ⟨G, e, hG, h_step_48548, hfin⟩ := intermediate_field_mvpoly_ne_zero_of_alg_hom_lem hFI hk Y (auxDef_6688 Y) hn aux_sym_6778 ω hind
    fun i O hO => aux_lem_11247 Y O (hreg i O hO)
  exact ⟨G, e, hG, h_step_48548, fun F _ _ hF => (hfin F ∅ hF).subset
    fun r hr => ⟨hr.1, hr.2.1, hr.2.2, of_finset_lem_21 Y ∅ r⟩⟩

end aux_sym_5167.AuxNs5216.AuxNs1933

namespace aux_sym_5167.AuxNs5216

open AuxNs1933 IntermediateFieldDerivationNs2

theorem aux_lem_12729 : auxDef_5337 := by
  classical
  intro hFI k _ _ V n hn hk hgt
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := aux_lem_5303 V
  have hc0 : V.aux_sym_271 (ι 0) ≠ 0 := (aux_iff_lem_625 V _).not.2 (hι 0)
  obtain ⟨G, e, hG, h_step_48548, hfin⟩ := aux_lem_3895 hFI hk Y hn hgt
  have hGX : (G * X 0).IsHomogeneous (e + 1) := hG.mul (isHomogeneous_X _ _)
  refine ⟨rename ι (G * X 0), e + 1, hGX.rename_isHomogeneous, fun hmem => ?_, fun F _ _ hF => ?_⟩
  · have h := (aeval_iff_of_mvpoly_lem_25 V Y ι hx hc0 hGX).2 hmem
    rw [map_mul, aeval_X, Y.x_zero, mul_one] at h
    exact h_step_48548 h
  let φ : Projectivization F (Fin (V.M + 1) → F) → Fin (Y.M + 1) → F :=
    fun x j => (x.rep (ι 0))⁻¹ * x.rep (ι j)
  have aux_sym_8036 : ∀ x : Projectivization F (Fin (V.M + 1) → F),
      aeval x.rep (rename ι (G * X 0)) ≠ 0 → x.rep (ι 0) ≠ 0 ∧ aeval (x.rep ∘ ι) G ≠ 0 := by
    intro x h
    rw [aeval_rename, map_mul, aeval_X] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hxV, h_step_50430⟩, rfl⟩
    obtain ⟨hy0, h_step_55440⟩ := aux_sym_8036 x h_step_50430
    refine ⟨inv_mul_cancel₀ hy0, aux_lem_9825 Y (aux_lem_5009 Y ι hx hc0 hsurj hxV)
      (inv_ne_zero hy0), ?_⟩
    change aeval (fun i => (x.rep (ι 0))⁻¹ * (x.rep ∘ ι) i) G ≠ 0
    rw [aeval_lem_22 hG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy0)) h_step_55440
  · rintro x ⟨hxV, h_step_50430⟩ x' ⟨h_step_4201, h_step_32318⟩ hxx'
    have hy0 := (aux_sym_8036 x h_step_50430).1
    have h_step_2737 := (aux_sym_8036 x' h_step_32318).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep (ι 0) * (x'.rep (ι 0))⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : X i ∈ V.ideal
    · have h1 := hxV.2 _ hi
      have h_step_48525 := h_step_4201.2 _ hi
      rw [aeval_X] at h1 h_step_48525
      rw [h1, h_step_48525, mul_zero]
    · obtain ⟨j, rfl⟩ := hsurj i hi
      have h := congrFun hxx' j
      simp only [φ] at h
      rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]

end aux_sym_5167.AuxNs5216
