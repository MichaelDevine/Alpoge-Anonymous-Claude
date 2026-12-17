module
public import Proofs.WittVector.WittMvpolyPoly42

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def auxDef_4489 (l : ι) : aux_sym_384 (fun _ : ι => 2) := ⟨(l, 0), Nat.two_pos⟩

private theorem aux_eq_lem_4040 (l : ι) : (auxDef_4489 l).1 = (l, 0) := rfl

private theorem aux_sym_6652 {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p (fun _ : ι => 2) K 1 γ ≤ submoduleDef_45 p _ K 1 γ' := fun _ hQ =>
  (aux_sym_6919 (p := p)).2 fun a ha => ((aux_sym_6919 (p := p)).1 hQ a ha).trans h

private theorem submodule_mem_lem_20 {S : Set (AuxNs536 K 2 ι)} {Q A : AuxNs536 K 2 ι} {b b' c : ℝ}
    (hQ : Q ∈ submoduleDef_45 p _ K 1 c) (hc : b + c ≤ b') (hA : A ∈ Submodule.span K S * submoduleDef_45 p _ K 1 b) :
    Q * A ∈ Submodule.span K S * submoduleDef_45 p _ K 1 b' := by
  refine Submodule.mul_induction_on hA (fun m hm n hn => ?_) fun x y hx hy => ?_
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hm (aux_sym_6652 (by linarith) (aux_sym_3570 hQ hn))
  · rw [mul_add]
    exact add_mem hx hy

private theorem le_of_mvpoly_lem_85 {κ : Type} (ρ : κ → MvPolynomial ι ℤ) {b b' : ℕ} (h : b ≤ b') :
    mvpolySubmoduleCoeffDef_2 p K ρ b ≤ mvpolySubmoduleCoeffDef_2 p K ρ b' :=
  mul_le_mul' le_rfl (aux_sym_6652 (by exact_mod_cast h))

private theorem coeff_aeval_eq_of_mvpoly_lem_7 {S : Type} [CommRing S] [Algebra K S]
    (χ : AuxNs536 K 2 ι →ₐ[K] S) (f : MvPolynomial ι ℤ) :
    χ ((wittMvpolyAevalDef_2 p K f).coeff 0) = aeval (fun l => χ (X (auxDef_4489 l))) f := by
  have h := AlgHom.congr_fun (comp_aeval (aux_sym_3790 p (fun _ : ι => 2) K)
    ((χ.toRingHom.comp (WittVector.constantCoeff (p := p))).toIntAlgHom)) f
  refine h.trans (congrArg (aeval · f) (funext fun l => ?_))
  simp [aux_sym_3790, auxDef_4489]

private theorem coeff_of_mvpoly_lem_8 (f f' : MvPolynomial ι ℤ) :
    (wittMvpolyAevalDef_2 p K (f * f')).coeff 0 =
      (wittMvpolyAevalDef_2 p K f).coeff 0 * (wittMvpolyAevalDef_2 p K f').coeff 0 := by
  have h := coeff_aeval_eq_of_mvpoly_lem_7 (p := p) (AlgHom.id K (AuxNs536 K 2 ι))
  simp only [AlgHom.id_apply] at h
  rw [h, h, h, map_mul]

private theorem eq_zero_of_mvpoly_aeval_lem_5 (hComp : mvpolyPrimeCoeffDef_20) [CharP K p] {κ : Type}
    {ρ : κ → MvPolynomial ι ℤ} {x : aux_sym_3628 p ι K} (hx : ∀ i, aeval x (ρ i) = 0) {b : ℕ}
    {A : AuxNs536 K 2 ι} (hA : A ∈ mvpolySubmoduleCoeffDef_2 p K ρ b) : ev K _ x A = 0 := by
  rw [mvpolySubmoduleCoeffDef_2] at hA
  refine Submodule.mul_induction_on hA (fun m hm n _ => ?_) fun y z hy hz => by simp [hy, hz]
  rw [map_mul]
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hj, rfl⟩ := hy
    simp [(hComp p K ι (ρ i)).2.2 K x j hj, hx i]
  | zero => simp
  | add y z _ _ hy hz => simp [add_mul, hy, hz]
  | smul a y _ hy => simp [mul_assoc, hy]

private theorem mvpoly_coeff_mem_lem_3 (hComp : mvpolyPrimeCoeffDef_20) [CharP K p] (f : MvPolynomial ι ℤ) :
    (wittMvpolyAevalDef_2 p K f).coeff 0 ∈ submoduleDef_45 p _ K 1 (f.totalDegree / p) := by
  simpa using ((hComp p K ι f).1 f.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1

private theorem mem_of_mvpoly_lem_83 (hComp : mvpolyPrimeCoeffDef_20) [CharP K p] (f : MvPolynomial ι ℤ) :
    aux_sym_9980 p K f ∈ submoduleDef_45 p _ K 1 f.totalDegree := by
  have h := aux_mem_lem_1507 (mvpoly_coeff_mem_lem_3 hComp (K := K) f) p
  rw [aux_sym_9980]
  convert h using 1
  field_simp [(Fact.out : p.Prime).ne_zero]

section Local
variable [DecidableEq ι] (𝒟 : AuxNs385 ι) (ξ : aux_sym_384 (fun _ : ι => 2) → K)

private def mvpolyRingHomAevalDef_3 : MvPolynomial 𝒟.T ℤ →+* K :=
  (aeval fun t : 𝒟.T => ξ (auxDef_4489 t.1)).toRingHom

private def polyDef_156 (v : aux_sym_384 (fun _ : ι => 2)) : Polynomial K :=
  if h : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then (𝒟.ν ⟨v.1.1, h.1⟩).map (mvpolyRingHomAevalDef_3 𝒟 ξ)
  else Polynomial.X - Polynomial.C (ξ v)

private def aux_sym_1279 : Ideal (AuxNs536 K 2 ι) :=
  Ideal.span (Set.range fun v => Polynomial.aeval (X v) (polyDef_156 𝒟 ξ v))

private def aux_sym_4698 : AuxNs536 K 2 ι →ₐ[K] AuxNs536 K 2 ι :=
  aeval fun v => if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v)

private theorem aux_eq_zero_lem_1061 (v : aux_sym_384 (fun _ : ι => 2)) :
    aux_sym_4698 𝒟 ξ (X v) = if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v) :=
  aeval_X _ _

private theorem ideal_eq_lem_51 (f : AuxNs536 K 2 ι) :
    Ideal.Quotient.mk (aux_sym_1279 𝒟 ξ) (aux_sym_4698 𝒟 ξ f) = Ideal.Quotient.mk (aux_sym_1279 𝒟 ξ) f := by
  have h : (Ideal.Quotient.mkₐ K (aux_sym_1279 𝒟 ξ)).comp (aux_sym_4698 𝒟 ξ) =
      Ideal.Quotient.mkₐ K (aux_sym_1279 𝒟 ξ) := by
    refine algHom_ext fun v => ?_
    by_cases aux_sym_6589 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · simp [aux_eq_zero_lem_1061, aux_sym_6589]
    · simp only [AlgHom.comp_apply, aux_eq_zero_lem_1061, aux_sym_6589, ite_false, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.2 ?_).symm
      refine Ideal.subset_span ⟨v, ?_⟩
      simp [polyDef_156, aux_sym_6589]
  exact AlgHom.congr_fun h f

private theorem eval_eq_lem_54 (f : AuxNs536 K 2 ι) : eval ξ (aux_sym_4698 𝒟 ξ f) = eval ξ f := by
  have h : (aeval ξ).comp (aux_sym_4698 𝒟 ξ) = aeval ξ := by
    refine algHom_ext fun v => ?_
    by_cases aux_sym_6589 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 <;> simp [aux_eq_zero_lem_1061, aux_sym_6589]
  simpa [coe_aeval_eq_eval] using AlgHom.congr_fun h f

private theorem poly_coeff_of_mvpoly_lem_12 (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (l : {l // l ∉ 𝒟.T}) :
    aux_sym_4698 𝒟 ξ ((wittMvpolyAevalDef_2 p K (mvpolyPolyAlgHomDef_9 (fun i : 𝒟.T => X i.1) (X l.1) q)).coeff 0) =
      Polynomial.aeval (X (auxDef_4489 l.1)) (q.map (mvpolyRingHomAevalDef_3 𝒟 ξ)) := by
  rw [coeff_aeval_eq_of_mvpoly_lem_7, mvpolyPolyAlgHomDef_9, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  · refine ringHom_ext (fun n => by simp) fun t => ?_
    simp [aux_eq_zero_lem_1061, mvpolyRingHomAevalDef_3, aux_eq_lem_4040]
  · simp [aux_eq_zero_lem_1061, aux_eq_lem_4040, l.2]

private theorem aux_eq_lem_16094 (l : {l // l ∉ 𝒟.T}) :
    polyDef_156 𝒟 ξ (auxDef_4489 l.1) = (𝒟.ν l).map (mvpolyRingHomAevalDef_3 𝒟 ξ) :=
  dite_eq_left ⟨l.2, rfl⟩

private theorem poly_eq_lem_167 {v : aux_sym_384 (fun _ : ι => 2)} (aux_sym_6589 : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) :
    polyDef_156 𝒟 ξ v = Polynomial.X - Polynomial.C (ξ v) :=
  dite_eq_right aux_sym_6589

private theorem poly_coeff_lem_19 [Fintype ι] :
    aux_sym_4698 𝒟 ξ ((wittMvpolyAevalDef_2 p K 𝒟.aux_sym_211).coeff 0) =
      ∏ v, Polynomial.aeval (X v) (Polynomial.derivative (polyDef_156 𝒟 ξ v)) := by
  have hl (l : {l // l ∉ 𝒟.T}) : aux_sym_4698 𝒟 ξ ((wittMvpolyAevalDef_2 p K
      (mvpolyPolyAlgHomDef_9 (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l)))).coeff 0) =
      Polynomial.aeval (X (auxDef_4489 l.1))
        (Polynomial.derivative (polyDef_156 𝒟 ξ (auxDef_4489 l.1))) := by
    rw [poly_coeff_of_mvpoly_lem_12, aux_eq_lem_16094, Polynomial.derivative_map]
  have hinj : Set.InjOn (fun l : {l // l ∉ 𝒟.T} => auxDef_4489 l.1)
      (Finset.univ : Finset {l // l ∉ 𝒟.T}) :=
    fun l _ l' _ h => Subtype.ext (congrArg (·.1.1) h)
  rw [coeff_aeval_eq_of_mvpoly_lem_7, AuxNs385.aux_sym_211, map_prod]
  rw [Finset.prod_congr rfl fun l _ => (coeff_aeval_eq_of_mvpoly_lem_7 _ _).symm.trans (hl l)]
  rw [← Finset.prod_image (f := fun v => Polynomial.aeval (X v)
    (Polynomial.derivative (polyDef_156 𝒟 ξ v))) hinj]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ aux_sym_6589 => ?_
  have hv' : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0) := by
    rintro ⟨h₁, h₂⟩
    refine aux_sym_6589 (Finset.mem_image.2 ⟨⟨v.1.1, h₁⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
    exact Prod.ext rfl h₂.symm
  simp [poly_eq_lem_167 𝒟 ξ hv']

private def wittDef_11 (y : aux_sym_384 (fun _ : ι => 2) → K) (l : ι) : WittVector p K :=
  WittVector.mk p fun n => if h : n < 2 then y ⟨(l, n), h⟩ else 0

private theorem coeff_of_eval_lem (hRoot : wittPolyPrimeDef_17) [IsAlgClosed K] [CharP K p]
    (hlead : ∀ l, mvpolyRingHomAevalDef_3 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0) (y : aux_sym_384 (fun _ : ι => 2) → K)
    (hy : ∀ v, (polyDef_156 𝒟 ξ v).eval (y v) = 0 ∧
      (Polynomial.derivative (polyDef_156 𝒟 ξ v)).eval (y v) ≠ 0) :
    ∃ x : aux_sym_3628 p ι K, mvpolyAevalDef_105 (Set.range 𝒟.rel) x ∧
      ∀ v : aux_sym_384 (fun _ : ι => 2), v.1.1 ∈ 𝒟.T ∨ v.1.2 = 0 → (x v.1.1).coeff v.1.2 = y v := by
  have h_step_18130 (v : aux_sym_384 (fun _ : ι => 2)) (aux_sym_6589 : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) : y v = ξ v := by
    have h := (hy v).1
    rwa [poly_eq_lem_167 𝒟 ξ aux_sym_6589, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h
  set φ : MvPolynomial 𝒟.T ℤ →+* WittVector p K :=
    (aeval fun t : 𝒟.T => wittDef_11 y t.1).toRingHom
  have hφ : WittVector.constantCoeff.comp φ = mvpolyRingHomAevalDef_3 𝒟 ξ := by
    refine ringHom_ext (fun n => by simp) fun t => ?_
    have h := h_step_18130 (auxDef_4489 t.1) fun h => h.1 t.2
    simp only [RingHom.comp_apply, φ, mvpolyRingHomAevalDef_3, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X]
    exact h
  have hcoeff (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (a : K) :
      (q.map φ).eval₂ WittVector.constantCoeff a = (q.map (mvpolyRingHomAevalDef_3 𝒟 ξ)).eval a := by
    rw [Polynomial.eval₂_map, hφ, Polynomial.eval_map]
  have aux_sym_5102 (l : {l // l ∉ 𝒟.T}) :
      ∃ Y : WittVector p K, ((𝒟.ν l).map φ).eval Y = 0 ∧ Y.coeff 0 = y (auxDef_4489 l.1) := by
    have aux_sym_6589 := hy (auxDef_4489 l.1)
    rw [aux_eq_lem_16094] at aux_sym_6589
    have h0 : (φ (𝒟.ν l).leadingCoeff).coeff 0 ≠ 0 := by
      change WittVector.constantCoeff (φ _) ≠ 0
      rw [← RingHom.comp_apply, hφ]
      exact hlead l
    refine hRoot p K _ _ ?_ ?_ ?_
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ fun h => h0 (by simp [h])]
    · rw [hcoeff]
      exact aux_sym_6589.1
    · rw [Polynomial.derivative_map, hcoeff, ← Polynomial.derivative_map]
      exact aux_sym_6589.2
  choose Y hY h_step_33655 using aux_sym_5102
  let x : aux_sym_3628 p ι K := fun l => if h : l ∈ 𝒟.T then wittDef_11 y l else Y ⟨l, h⟩
  refine ⟨x, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    have h := hY l
    rw [Polynomial.eval_map] at h
    rw [AuxNs385.rel, mvpolyPolyAlgHomDef_9, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    convert h using 2
    · exact ringHom_ext (fun n => by simp) fun t => by simp [x, φ, t.2]
    · simp [x, l.2]
  · rintro ⟨⟨l, j⟩, hj⟩ aux_sym_6589
    by_cases hl : l ∈ 𝒟.T
    · have hj' : j ≤ 1 := Nat.lt_succ_iff.mp hj
      simp [x, hl, wittDef_11, hj']
    · obtain rfl : j = 0 := aux_sym_6589.resolve_left hl
      simp only [x, dite_eq_right hl]
      exact h_step_33655 ⟨l, hl⟩

end Local

private theorem aeval_le_of_mvpoly_lem_19 {σ : Type} [DecidableEq σ] (g : σ → MvPolynomial σ K) (w : σ)
    (k : ℕ) (hg : ∀ v, degreeOf w (g v) ≤ if v = w then k else 0) (f : MvPolynomial σ K) :
    degreeOf w (aeval g f) ≤ k * degreeOf w f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  calc degreeOf w (C (f.coeff m) * ∏ i ∈ m.support, g i ^ m i)
      ≤ ∑ i ∈ m.support, degreeOf w (g i ^ m i) :=
        (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_le _ _ _)
    _ ≤ ∑ i ∈ m.support, m i * (if i = w then k else 0) :=
        Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ ≤ k * m w := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> simp [mul_comm]
    _ ≤ k * degreeOf w f := Nat.mul_le_mul_left _ (monomial_le_degreeOf w hm)

private theorem aux_sym_6714 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_20031 [Fintype ι] [DecidableEq ι] {𝒟 : AuxNs385 ι} {g g' : ℕ} (h : g ≤ g')
    (h_step_24746 : 𝒟.AuxNs302 g) : 𝒟.AuxNs302 g' where
  card_le := h_step_24746.card_le.trans h
  bounded l := ⟨(h_step_24746.bounded l).1.trans h, fun k => aux_sym_6714 h ((h_step_24746.bounded l).2 k)⟩
  pos := h_step_24746.pos
  fld_2385 := aux_sym_6714 h h_step_24746.fld_2385
  fld_1629 := h_step_24746.fld_1629
  fld_1977 := h_step_24746.fld_1977

private theorem aux_sym_2227 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (3 * g + G g) + 2 * G g + (3 * g + G g) * G g + 3 * g +
      (2 * g + (3 * g + G g) * g + g * g) ≤ G' g ∧ 1 + (3 * g + G g) + 3 + g ≤ G' g := by
  obtain ⟨⟨hmono, h_step_34892⟩, aux_sym_6565⟩ := h
  have hsq (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_step_34892 b)
  have hle (b : ℕ) : b ≤ G b := by nlinarith [hsq b]
  have hga : 3 * g + 2 ≤ G g := by nlinarith [hsq g]
  have h4 : 3 * g + G g ≤ G (G g) := by nlinarith [hsq (G g)]
  have hc : G (3 * g + G g) ≤ G (G (G g)) := hmono h4
  have hac : G g ≤ G (G (G g)) := (hle _).trans (hmono (hle _))
  have h_step_8279 : (G (G (G g)) + 2) ^ 4 ≤ G (G (G (G g))) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [hle (G (G g))])).trans (h_step_34892 _)
  have h_step_46925 : G^[4] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun b => hle b) (by norm_num) g
  have hfin : G (G (G (G g))) ≤ G' g := h_step_46925.trans (aux_sym_6565 g)
  have h₁ : (3 * g + G g) * G g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) hac
  have h₂ : (3 * g + G g) * g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : g * g ≤ G (G (G g)) * G (G (G g)) := Nat.mul_le_mul (by omega) (by omega)
  have h₄ : 8 * G (G (G g)) + 5 * (G (G (G g)) * G (G (G g))) + 4 ≤ (G (G (G g)) + 2) ^ 4 := by
    nlinarith
  constructor <;> omega

private theorem coeff_eq_zero_of_poly_submodule_lem_2 (hComp : mvpolyPrimeCoeffDef_20) (hRoot : wittPolyPrimeDef_17)
    (h_step_49297 : mvpolyPolyIdealDef_23) (h_step_13343 : mvpolyPolyIdealDef_5) [Fintype ι] [DecidableEq ι] {𝒟 : AuxNs385 ι}
    [IsAlgClosed K] [CharP K p] (hpos : ∀ l, 0 < (𝒟.ν l).natDegree) (h_step_4656 : 𝒟.aux_sym_211 ∣ 𝒟.E)
    {A' r c : AuxNs536 K 2 ι}
    {N : Submodule K (AuxNs536 K 2 ι)}
    (aux_sym_3753 : ∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0)
    (h_step_17180 : ∀ x : aux_sym_3628 p ι K, wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A' = 0)
    (aux_sym_8921 : ∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree)
    (hr : c * (aux_sym_9980 p K 𝒟.E ^ 3 * A') - r ∈
      Submodule.span K (Set.range fun l => (wittMvpolyAevalDef_2 p K (𝒟.rel l)).coeff 0) * N) :
    (wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0 * r = 0 := by
  refine MvPolynomial.funext fun ξ => ?_
  rw [map_mul, map_zero]
  by_cases hξ : eval ξ ((wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0) = 0
  · rw [hξ, zero_mul]
  have hlead (l : {l // l ∉ 𝒟.T}) : mvpolyRingHomAevalDef_3 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0 := by
    have h_step_26704 : aeval (R := K) ξ ((wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0) ≠ 0 := hξ
    rw [coeff_aeval_eq_of_mvpoly_lem_7, AuxNs385.lead, map_prod] at h_step_26704
    have h' := Finset.prod_ne_zero_iff.1 h_step_26704 l (Finset.mem_univ _)
    rw [aeval_rename] at h'
    convert h' using 2
    simp only [mvpolyRingHomAevalDef_3, aeval_X]
    rfl
  set I := aux_sym_1279 𝒟 ξ
  have aux_sym_8036 (v : aux_sym_384 (fun _ : ι => 2)) : polyDef_156 𝒟 ξ v ≠ 0 := by
    by_cases aux_sym_6589 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = auxDef_4489 l.1 :=
        ⟨⟨v.1.1, aux_sym_6589.1⟩, Subtype.ext (Prod.ext rfl aux_sym_6589.2)⟩
      refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
      rw [aux_eq_lem_16094, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead _)]
      exact hpos l
    · rw [poly_eq_lem_167 𝒟 ξ aux_sym_6589]
      exact Polynomial.X_sub_C_ne_zero _
  have h_step_47190 (y : aux_sym_384 (fun _ : ι => 2) → K)
      (hy : ∀ v, (polyDef_156 𝒟 ξ v).eval (y v) = 0 ∧
        (Polynomial.derivative (polyDef_156 𝒟 ξ v)).eval (y v) ≠ 0) :
      eval y (aux_sym_9980 p K 𝒟.E * A') = 0 := by
    obtain ⟨x, hx0, hxy⟩ := coeff_of_eval_lem 𝒟 ξ hRoot hlead y hy
    have hE : eval y (aux_sym_9980 p K 𝒟.E) = ((aeval x 𝒟.E).coeff 0) ^ p := by
      rw [← (hComp p K ι 𝒟.E).2.2 K x 0 Nat.two_pos, aux_sym_9980, map_pow]
      congr 1
      have h₁ := coeff_aeval_eq_of_mvpoly_lem_7 (p := p) (aeval (R := K) y) 𝒟.E
      have h₂ := coeff_aeval_eq_of_mvpoly_lem_7 (p := p) (ev K (fun _ : ι => 2) x) 𝒟.E
      refine (h₁.trans ?_).trans h₂.symm
      refine congrArg (aeval · 𝒟.E) (funext fun l => ?_)
      simp only [ev, aeval_X]
      exact (hxy _ (Or.inr rfl)).symm
    have hA : eval y A' = ev K _ x A' := by
      change eval₂ (RingHom.id K) y A' = eval₂ (RingHom.id K) (fun v => (x v.1.1).coeff v.1.2) A'
      refine eval₂_congr _ _ _ fun {v m} aux_sym_6589 hm => (hxy v ?_).symm
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : j = 1 := by simp only at hcon hj; omega
      have h₁ := monomial_le_degreeOf ⟨(l, 1), hj⟩ (mem_support_iff.2 hm)
      have h₂ := aux_sym_3753 l hcon.1
      have h₃ := Finsupp.mem_support_iff.1 aux_sym_6589
      omega
    rw [map_mul, hE, hA]
    by_cases h_step_4308 : (aeval x 𝒟.E).coeff 0 = 0
    · rw [h_step_4308, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    · rw [h_step_17180 x ⟨hx0, h_step_4308⟩, mul_zero]
  have hSR := h_step_49297 K _ (polyDef_156 𝒟 ξ) (aux_sym_9980 p K 𝒟.E * A') aux_sym_8036 h_step_47190
  have aux_sym_5952 : Ideal.Quotient.mk I ((wittMvpolyAevalDef_2 p K 𝒟.aux_sym_211).coeff 0) ^ 2 *
      Ideal.Quotient.mk I (aux_sym_9980 p K 𝒟.E * A') = 0 := by
    rw [← ideal_eq_lem_51, poly_coeff_lem_19, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hSR
  obtain ⟨d, hd⟩ := h_step_4656
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm⟩
  have hB : aux_sym_9980 p K 𝒟.E ^ 3 * A' ∈ I := by
    set a := (wittMvpolyAevalDef_2 p K 𝒟.aux_sym_211).coeff 0
    set b := (wittMvpolyAevalDef_2 p K d).coeff 0
    have h_step_36098 : aux_sym_9980 p K 𝒟.E = (a * b) ^ (k + 1) := by
      rw [aux_sym_9980, hd, coeff_of_mvpoly_lem_8, ← hk]
    have h : ((a * b) ^ (k + 1)) ^ 3 * A' =
        a ^ 2 * ((a * b) ^ (k + 1) * A') * (a ^ (2 * k) * b ^ (2 * (k + 1))) := by ring
    rw [← Ideal.Quotient.eq_zero_iff_mem, h_step_36098, h, map_mul, map_mul, map_pow, ← h_step_36098, aux_sym_5952, zero_mul]
  have hrel (l : {l // l ∉ 𝒟.T}) : (wittMvpolyAevalDef_2 p K (𝒟.rel l)).coeff 0 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← ideal_eq_lem_51, Ideal.Quotient.eq_zero_iff_mem]
    have h := poly_coeff_of_mvpoly_lem_12 (p := p) 𝒟 ξ (𝒟.ν l) l
    rw [← aux_eq_lem_16094] at h
    change aux_sym_4698 𝒟 ξ ((wittMvpolyAevalDef_2 p K (mvpolyPolyAlgHomDef_9 _ _ (𝒟.ν l))).coeff 0) ∈ I
    rw [h]
    exact Ideal.subset_span ⟨_, rfl⟩
  have h_step_26873 : Submodule.span K (Set.range fun l => (wittMvpolyAevalDef_2 p K (𝒟.rel l)).coeff 0) * N ≤
      I.restrictScalars K := by
    refine Submodule.mul_le.2 fun m hm n _ => I.mul_mem_right n ?_
    refine (Submodule.span_le (p := I.restrictScalars K)).2 ?_ hm
    rintro _ ⟨l, rfl⟩
    exact hrel l
  have h_step_3302 : r ∈ I := by
    have h := I.sub_mem (I.mul_mem_left c hB) (h_step_26873 hr)
    rwa [sub_sub_cancel] at h
  have hfr : aux_sym_4698 𝒟 ξ r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ideal_eq_lem_51, Ideal.Quotient.eq_zero_iff_mem]
    exact h_step_3302
  have h_step_23599 (v : aux_sym_384 (fun _ : ι => 2)) :
      (aux_sym_4698 𝒟 ξ r).degreeOf v < (polyDef_156 𝒟 ξ v).natDegree := by
    have hle := aeval_le_of_mvpoly_lem_19 (fun u => if u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0 then X u else C (ξ u)) v
      (if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then 1 else 0) ?_ r
    · by_cases aux_sym_6589 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
      · rw [ite_eq_left aux_sym_6589, one_mul] at hle
        obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = auxDef_4489 l.1 :=
          ⟨⟨v.1.1, aux_sym_6589.1⟩, Subtype.ext (Prod.ext rfl aux_sym_6589.2)⟩
        rw [aux_eq_lem_16094, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead l)]
        exact hle.trans_lt (aux_sym_8921 l)
      · rw [ite_eq_right aux_sym_6589, zero_mul] at hle
        rw [poly_eq_lem_167 𝒟 ξ aux_sym_6589, Polynomial.natDegree_X_sub_C]
        exact hle.trans_lt one_pos
    · intro u
      by_cases hu : u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0
      · rw [ite_eq_left hu, degreeOf_X]
        by_cases huv : u = v
        · subst huv
          simp [hu]
        · simp [huv, Ne.symm huv]
      · rw [ite_eq_right hu, degreeOf_C]
        exact Nat.zero_le _
  have aux_sym_6647 := h_step_13343 K _ (polyDef_156 𝒟 ξ) (aux_sym_4698 𝒟 ξ r) hfr h_step_23599
  rw [← eval_eq_lem_54 𝒟 ξ r, aux_sym_6647, map_zero, mul_zero]

theorem aux_lem_23217 : auxDef_13876 := by
  intro hComp hRoot h_step_49297 h_step_13343 G G' h_step_51950 h_step_28819 h_step_17529 h_step_49823 ι _ _ 𝒟 g hg
  obtain ⟨hsize, aux_sym_4200⟩ := aux_sym_2227 h_step_51950 g
  set g₁ := 3 * g + G g with hg₁
  refine ⟨1 + g₁ + 3 + g, aux_sym_4200, fun p _ K _ _ _ A hA h_step_17180 => ?_⟩
  have hp := (Fact.out : p.Prime)
  by_cases h_step_4308 : 𝒟.E = 0
  · have h : aux_sym_9980 p K 𝒟.E = 0 := by simp [h_step_4308, aux_sym_9980, wittMvpolyAevalDef_2, hp.ne_zero]
    rw [h, zero_pow (by omega), zero_mul]
    exact zero_mem _
  obtain ⟨-, -, -, h_step_12803⟩ := h_step_28819 ι 𝒟 g hg
  obtain ⟨A', h_step_20348, h_step_8160, hA'⟩ := h_step_17529 ι 𝒟 g hg p K A hA
  have aux_sym_2075 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      (wittMvpolyAevalDef_2 p K f).coeff 0 ∈ submoduleDef_45 p _ K 1 b :=
    aux_sym_6652 ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp.one_lt.le)).trans
      (by exact_mod_cast hf)) (mvpoly_coeff_mem_lem_3 hComp f)
  have h_step_36098 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      aux_sym_9980 p K f ∈ submoduleDef_45 p _ K 1 b :=
    aux_sym_6652 (by exact_mod_cast hf) (mem_of_mvpoly_lem_83 hComp f)
  have hE := h_step_36098 𝒟.E hg.fld_2385.1
  have hB : aux_sym_9980 p K 𝒟.E ^ 3 * A' ∈ submoduleDef_45 p _ K 1 g₁ :=
    aux_sym_6652 (le_of_eq (by push_cast [g₁]; ring)) (aux_sym_3570 (aux_mem_lem_1507 hE 3) h_step_20348)
  obtain ⟨r, h_step_30840, hr⟩ := h_step_49823 ι 𝒟 g₁ (aux_lem_20031 (by omega) hg) p K _ hB
  have h_step_50782 (x : aux_sym_3628 p ι K) (hx : wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.E x) : ev K _ x A' = 0 := by
    have h := eq_zero_of_mvpoly_aeval_lem_5 hComp (fun i => hx.1 _ ⟨i, rfl⟩) hA'
    rwa [map_sub, map_mul, h_step_17180 x hx, mul_zero, zero_sub, neg_eq_zero] at h
  have h_step_2030 := coeff_eq_zero_of_poly_submodule_lem_2 hComp hRoot h_step_49297 h_step_13343 hg.pos hg.fld_1629 h_step_8160
    h_step_50782 h_step_30840 hr
  have h_step_14704 := aux_sym_2075 𝒟.lead h_step_12803.1
  have h_step_47151 := h_step_36098 𝒟.lead h_step_12803.1
  have h₁ : (wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0 * (aux_sym_9980 p K 𝒟.lead ^ g₁ *
      (aux_sym_9980 p K 𝒟.E ^ 3 * A')) ∈ mvpolySubmoduleCoeffDef_2 p K 𝒟.rel (G g₁ + G g) := by
    have h := submodule_mem_lem_20 (b' := ((G g₁ + G g : ℕ) : ℝ)) h_step_14704 (by push_cast; rfl) hr
    rw [mul_sub, h_step_2030, sub_zero] at h
    refine mul_le_mul' (Submodule.span_mono ?_) le_rfl h
    rintro _ ⟨l, rfl⟩
    exact ⟨l, 0, Nat.two_pos, rfl⟩
  have hM : (wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0 * aux_sym_9980 p K 𝒟.lead ^ g₁ * aux_sym_9980 p K 𝒟.E ^ 3 ∈
      submoduleDef_45 p _ K 1 ((G g + g₁ * G g + 3 * g : ℕ) : ℝ) :=
    aux_sym_6652 (le_of_eq (by push_cast; ring)) (aux_sym_3570 (aux_sym_3570 h_step_14704 (aux_mem_lem_1507 h_step_47151 g₁)) (aux_mem_lem_1507 hE 3))
  have h₂ := submodule_mem_lem_20 (b' := ((G g + (G g + g₁ * G g + 3 * g) : ℕ) : ℝ)) hM
    (by push_cast; rfl) hA'
  have h₃ : (wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0 * aux_sym_9980 p K 𝒟.lead ^ g₁ * aux_sym_9980 p K 𝒟.E ^ 3 *
      aux_sym_9980 p K 𝒟.aux_sym_211 ^ g * A ∈ mvpolySubmoduleCoeffDef_2 p K 𝒟.rel (G g₁ + 2 * G g + g₁ * G g + 3 * g) := by
    have h := add_mem (le_of_mvpoly_lem_85 (p := p) (K := K) 𝒟.rel
      (show G g + (G g + g₁ * G g + 3 * g) ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₂)
      (le_of_mvpoly_lem_85 𝒟.rel (show G g₁ + G g ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₁)
    convert h using 1
    ring
  obtain ⟨c₁, hc₁⟩ := hg.fld_1977
  obtain ⟨c₂, hc₂⟩ := hg.fld_1629
  have aux_sym_8921 (f f' : MvPolynomial ι ℤ) (h : 𝒟.E = f * f') : f'.totalDegree ≤ g := by
    have h' := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (h ▸ h_step_4308))
      (right_ne_zero_of_mul (h ▸ h_step_4308))
    rw [← h] at h'
    have := hg.fld_2385.1
    omega
  have aux_sym_5406 : (wittMvpolyAevalDef_2 p K 𝒟.E).coeff 0 ^ (p - 1) ∈ submoduleDef_45 p _ K 1 g := by
    refine aux_sym_6652 ?_ (aux_mem_lem_1507 (mvpoly_coeff_mem_lem_3 hComp 𝒟.E) (p - 1))
    have hd : (𝒟.E.totalDegree : ℝ) ≤ g := by exact_mod_cast hg.fld_2385.1
    calc ((p - 1 : ℕ) : ℝ) * (𝒟.E.totalDegree / p) ≤ p * (𝒟.E.totalDegree / p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (by positivity)
      _ ≤ g := by rwa [mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
  have hQ : (wittMvpolyAevalDef_2 p K c₁).coeff 0 * (wittMvpolyAevalDef_2 p K 𝒟.E).coeff 0 ^ (p - 1) *
      aux_sym_9980 p K c₁ ^ g₁ * aux_sym_9980 p K c₂ ^ g ∈ submoduleDef_45 p _ K 1 ((2 * g + g₁ * g + g * g : ℕ) : ℝ) :=
    aux_sym_6652 (le_of_eq (by push_cast; ring)) (aux_sym_3570 (aux_sym_3570 (aux_sym_3570
      (aux_sym_2075 c₁ (aux_sym_8921 _ _ hc₁)) aux_sym_5406) (aux_mem_lem_1507 (h_step_36098 c₁ (aux_sym_8921 _ _ hc₁)) g₁))
      (aux_mem_lem_1507 (h_step_36098 c₂ (aux_sym_8921 _ _ hc₂)) g))
  have h_step_20940 : aux_sym_9980 p K 𝒟.E = (wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0 *
      ((wittMvpolyAevalDef_2 p K c₁).coeff 0 * (wittMvpolyAevalDef_2 p K 𝒟.E).coeff 0 ^ (p - 1)) := by
    rw [← mul_assoc, ← coeff_of_mvpoly_lem_8, ← hc₁, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le, aux_sym_9980]
  have h_step_26162 : aux_sym_9980 p K 𝒟.E = aux_sym_9980 p K 𝒟.lead * aux_sym_9980 p K c₁ := by
    simp only [aux_sym_9980]
    rw [hc₁, coeff_of_mvpoly_lem_8, mul_pow]
  have h_step_29921 : aux_sym_9980 p K 𝒟.E = aux_sym_9980 p K 𝒟.aux_sym_211 * aux_sym_9980 p K c₂ := by
    simp only [aux_sym_9980]
    rw [hc₂, coeff_of_mvpoly_lem_8, mul_pow]
  have hsplit : aux_sym_9980 p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
      ((wittMvpolyAevalDef_2 p K c₁).coeff 0 * (wittMvpolyAevalDef_2 p K 𝒟.E).coeff 0 ^ (p - 1) *
        aux_sym_9980 p K c₁ ^ g₁ * aux_sym_9980 p K c₂ ^ g) *
      ((wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0 * aux_sym_9980 p K 𝒟.lead ^ g₁ * aux_sym_9980 p K 𝒟.E ^ 3 *
        aux_sym_9980 p K 𝒟.aux_sym_211 ^ g * A) := by
    calc aux_sym_9980 p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
        ((wittMvpolyAevalDef_2 p K 𝒟.lead).coeff 0 *
          ((wittMvpolyAevalDef_2 p K c₁).coeff 0 * (wittMvpolyAevalDef_2 p K 𝒟.E).coeff 0 ^ (p - 1))) *
          (aux_sym_9980 p K 𝒟.lead * aux_sym_9980 p K c₁) ^ g₁ * aux_sym_9980 p K 𝒟.E ^ 3 *
          (aux_sym_9980 p K 𝒟.aux_sym_211 * aux_sym_9980 p K c₂) ^ g * A := by
          rw [← h_step_20940, ← h_step_26162, ← h_step_29921]
          ring
      _ = _ := by ring
  rw [hsplit]
  exact le_of_mvpoly_lem_85 𝒟.rel hsize (submodule_mem_lem_20 hQ (by push_cast; rfl) h₃)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
