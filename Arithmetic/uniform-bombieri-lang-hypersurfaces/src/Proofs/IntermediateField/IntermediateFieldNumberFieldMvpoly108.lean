import Proofs.NumberField.NumberFieldMvpolyFinrank93
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation32
import Proofs.MvPolynomial.MvpolyAlgHomFinset15

noncomputable section

namespace aux_sym_5167.AuxNs1180

open MvPolynomial NumberField Module Height V.aux_sym_956 V.aux_sym_7037 AuxNs228 AuxNs5459 AuxNs3700

namespace AuxNs5465

theorem of_complex_lem_886 {N N' : ℕ} (ι : AuxStruct22 N' →L[ℂ] AuxStruct22 N) {S : Set (AuxStruct22 N)} {S' : Set (AuxStruct22 N')}
    (hS : ∀ p ∈ S', ι p ∈ S) {L : ℝ} {p q : AuxStruct22 N'} (hc : AuxNs423 S' L p q) : AuxNs423 S L (ι p) (ι q) := by
  induction hc with
  | refl p c hc0 =>
    rw [map_smul]
    exact .refl _ c hc0
  | step L p X a c hX h_step_20085 ha hc0 _ ih =>
    rw [map_smul]
    exact .step L (ι p) (ι ∘ X) a c (ι.differentiable.comp_differentiableOn hX)
      (fun z hz => hS _ (h_step_20085 z hz)) ha hc0 ih

theorem of_complex_lem_612 {N N' : ℕ} (ι : AuxStruct22 N' →L[ℂ] AuxStruct22 N) {S Δ : Set (AuxStruct22 N)}
    {S' Δ' : Set (AuxStruct22 N')} (h : HyperbolicModuloInternal S Δ) (hS : ∀ p ∈ S', ι p ∈ S)
    (hΔ : ∀ p ∈ S', ι p ∈ Δ → p ∈ Δ')
    (hinj : ∀ p ∈ S', ∀ q ∈ S', ∀ c : ℂ, ι q = c • ι p → q = c • p) : HyperbolicModuloInternal S' Δ' := by
  intro p hp q hq hpq
  rcases h (ι p) (hS p hp) (ι q) (hS q hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, of_complex_lem_886 ι hS hL.2⟩ with ⟨c, hc⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨c, hinj p hp q hq c hc⟩
  · exact Or.inr ⟨hΔ p hp h1, hΔ q hq h2⟩

variable {M : ℕ} {K : Type} [Field K]

open Classical in
def aux_sym_357 (b : Fin (M + 1)) (w : Fin (M + 1) → K) {R : Type} [Zero R] (v : Fin (M + 1) → R) :
    Fin (M + 1) → R :=
  fun i => if w i = 0 then 0 else v (Equiv.swap 0 b i)

def aux_sym_8506 (b : Fin (M + 1)) (w : Fin (M + 1) → K) : AuxStruct22 (M + 1) →L[ℂ] AuxStruct22 (M + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := aux_sym_357 b w
      map_add' := fun u v => by
        funext i
        simp only [aux_sym_357, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext i
        simp only [aux_sym_357, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem aux_eq_lem_9683 (b : Fin (M + 1)) (w : Fin (M + 1) → K) (v : AuxStruct22 (M + 1)) :
    aux_sym_8506 b w v = aux_sym_357 b w v :=
  rfl

open Classical in
def aux_sym_84 (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Fin (M + 1) → K :=
  fun j => if w (Equiv.swap 0 b j) = 0 then 1 else w (Equiv.swap 0 b j)

variable {b : Fin (M + 1)} {w : Fin (M + 1) → K}

theorem aux_eq_lem_7059 (hb : w b = 1) : aux_sym_84 b w 0 = 1 := by
  simp [aux_sym_84, hb]

theorem aux_ne_zero_lem_906 (j : Fin (M + 1)) : aux_sym_84 b w j ≠ 0 := by
  unfold aux_sym_84
  split_ifs with h
  exacts [one_ne_zero, h]

theorem aux_eq_lem_4028 : aux_sym_357 b w (aux_sym_84 b w) = w := by
  funext i
  by_cases hi : w i = 0 <;> simp [aux_sym_357, aux_sym_84, hi]

theorem aux_eq_lem_13269 (hb : w b = 1) (j : Fin (M + 1)) : ∃ i, aux_sym_84 b w j = w i := by
  by_cases h : w (Equiv.swap 0 b j) = 0
  · exact ⟨b, by simp [aux_sym_84, h, hb]⟩
  · exact ⟨Equiv.swap 0 b j, by simp [aux_sym_84, h]⟩

theorem aux_eq_lem_3147 (hb : w b = 1) {j : Fin (M + 1)} (hj : w (Equiv.swap 0 b j) = 0) :
    aux_sym_84 b w j = aux_sym_84 b w 0 := by
  simp [aux_sym_84, hj, hb]

theorem aux_eq_zero_lem_1238 (hb : w b ≠ 0) {v : AuxStruct22 (M + 1)} (aux_sym_6589 : ∀ j, w (Equiv.swap 0 b j) = 0 → v j = v 0)
    (h0 : aux_sym_357 b w v = 0) : v = 0 := by
  have key : ∀ j, w (Equiv.swap 0 b j) ≠ 0 → v j = 0 := fun j hj => by
    have := congrFun h0 (Equiv.swap 0 b j)
    simpa [aux_sym_357, hj] using this
  have h_step_44196 : v 0 = 0 := key 0 (by simpa using hb)
  funext j
  by_cases hj : w (Equiv.swap 0 b j) = 0
  · rw [aux_sym_6589 j hj, h_step_44196]
    rfl
  · exact key j hj

open Classical in
def aux_sym_198 {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) fun i => if w i = 0 then 0 else X (Equiv.swap 0 b i)) P

theorem aux_lem_18641 {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k) {a : ℕ}
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) a) :
    (aux_sym_198 b w c P).IsHomogeneous a :=
  AuxNs4873.aeval_of_mvpoly_lem_86 hP fun o => by
    cases o with
    | none => exact isHomogeneous_C _ _
    | some i =>
      simp only [Option.elim]
      split_ifs
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]

theorem aeval_lem_9 {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (b : Fin (M + 1))
    (w : Fin (M + 1) → K) (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (v : Fin (M + 1) → A) :
    aeval v (aux_sym_198 b w c P) = aux_sym_42 (algebraMap k A c) (aux_sym_357 b w v) P := by
  rw [aux_sym_198, aux_sym_42, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval v), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o with
  | none => simp
  | some i => by_cases hi : w i = 0 <;> simp [aux_sym_357, hi]


def gen (M g : ℕ) (b : Fin (M + 1)) : Option (Fin (M + 1)) → Fin (aux_sym_9432.dim M g + 1) :=
  fun o => o.elim (aux_sym_9432.aux_sym_204 M g b (b, 1)) fun i => aux_sym_9432.aux_sym_204 M g b (i, 0)

theorem aeval_of_mvpoly_option_lem_2 {R : Type} [CommRing R] (M g : ℕ) (b : Fin (M + 1))
    (z : Fin (aux_sym_9432.dim M g + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval z (rename (gen M g b) P) =
      aux_sym_42 (z (aux_sym_9432.aux_sym_204 M g b (b, 1))) (fun i => z (aux_sym_9432.aux_sym_204 M g b (i, 0))) P := by
  rw [aeval_rename, aux_sym_42]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem of_mvpoly_option_lem_28 (M g : ℕ) (b : Fin (M + 1)) {h : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : aux_sym_388 h P) : aux_sym_388 h (rename (gen M g b) P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (aux_sym_9432.le_of_mvpoly_lem_60 _ _).trans hP.2⟩

theorem aeval_eq_of_mvpoly_option_lem_4 {F : Type} [Field F] (M g : ℕ) {b : Fin (M + 1)} (θ : F) {y : Fin (M + 1) → F}
    (hb : y b ≠ 0) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval (aux_sym_9432.lift M g b θ y) (rename (gen M g b) P) = aux_sym_42 θ ((y b)⁻¹ • y) P := by
  rw [aeval_of_mvpoly_option_lem_2]
  congr 1
  · rw [aux_sym_9432.aux_eq_lem_16473]
    simp [hb]
  · funext i
    rw [aux_sym_9432.aux_eq_lem_16473]
    simp

theorem of_mvpoly_option_lem_12 {k : Type} [Field k] [Algebra k K] {g r e N : ℕ} (b : Fin (M + 1))
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} (hB : ∀ j, AuxNs2025 g e (B j))
    {z : Fin (aux_sym_9432.dim M g + 1) → K} {t : K} {w : Fin (M + 1) → K}
    (hz : ∀ i l, z (aux_sym_9432.aux_sym_204 M g b (i, l)) = t ^ (l : ℕ) * w i)
    {aux_sym_9892 : Fin r → MvPolynomial (Fin N) k} {x : Fin N → K} (hgx : ∀ j, aeval x (aux_sym_9892 j) = aux_sym_42 t w (B j))
    (hxz : ∀ c, ∃ i, x c = w i) {O : ValuationSubring K} {aux_sym_1749 : Fin (aux_sym_9432.dim M g + 1)}
    (hO : ∀ i, z i / z aux_sym_1749 ∈ O)
    (hoff : ∃ j, O.valuation (aeval (fun i => z i / z aux_sym_1749)
      (aux_sym_9432.aux_sym_79 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))) = 1) :
    AuxNs376.OffBoundary2 aux_sym_9892 e x O := by
  intro b' hb' _
  obtain ⟨j, hj⟩ := hoff
  obtain ⟨aux_sym_7635, hi1⟩ := hxz b'
  refine ⟨(finProdFinEquiv.symm j).1, ?_⟩
  rw [hi1] at hb' ⊢
  rw [hgx]
  have hw : ∀ i, z (aux_sym_9432.aux_sym_204 M g b (i, 0)) = w i := fun i => by simpa using hz i 0
  set c := (finProdFinEquiv.symm j).2
  set j' := (finProdFinEquiv.symm j).1
  have aux_sym_8921 : (B j').totalDegree ≤ g + 1 := by have := (hB j').2.1; omega
  have e1 : (fun i => z i / z aux_sym_1749) = fun i => (z aux_sym_1749)⁻¹ ^ (1 : Fin (aux_sym_9432.dim M g + 1) → ℕ) i * z i :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [e1, AuxNs4873.aeval_eq_of_mvpoly_lem_52 (aux_sym_9432.of_mvpoly_option_lem_20 M g b c (B j') (hB j').1),
    aux_sym_9432.aeval_eq_of_mvpoly_option_lem_2 M g b c (B j') aux_sym_8921 z t w hz] at hj
  have key : (z aux_sym_1749)⁻¹ ^ (e + 1) * (w c * aux_sym_42 t w (B j')) =
      w c / z aux_sym_1749 * ((w aux_sym_7635 / z aux_sym_1749) ^ e * (aux_sym_42 t w (B j') / w aux_sym_7635 ^ e)) := by
    have h1 : w aux_sym_7635 ^ e * (w aux_sym_7635 ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb')
    calc (z aux_sym_1749)⁻¹ ^ (e + 1) * (w c * aux_sym_42 t w (B j'))
        = (z aux_sym_1749)⁻¹ ^ (e + 1) * (w c * aux_sym_42 t w (B j')) * (w aux_sym_7635 ^ e * (w aux_sym_7635 ^ e)⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [key, map_mul, map_mul, map_pow] at hj
  have hp : O.valuation (w c / z aux_sym_1749) ≤ 1 := (O.valuation_le_one_iff _).mpr (by rw [← hw]; exact hO _)
  have hq : O.valuation (w aux_sym_7635 / z aux_sym_1749) ^ e ≤ 1 :=
    pow_le_one' ((O.valuation_le_one_iff (w aux_sym_7635 / z aux_sym_1749)).mpr (by rw [← hw]; exact hO _)) e
  calc (1 : O.ValueGroup) = _ := hj.symm
    _ ≤ 1 * (1 * O.valuation (aux_sym_42 t w (B j') / w aux_sym_7635 ^ e)) := mul_le_mul' hp (mul_le_mul' hq le_rfl)
    _ = _ := by rw [one_mul, one_mul]

theorem of_number_field_mvpoly_lem_23 {F : Type} [Field F] [NumberField F] (h_step_33086 : AuxNs376.mvpolyComplexAevalDef_3) (aux_sym_9862 : numberFieldMvpolyDef)
    {g r s e a' t : ℕ} {E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ} {a : Fin s → ℕ}
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} {h : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hE : ∀ i, AuxNs2025 g (a i) (E i)) (hB : ∀ j, AuxNs2025 g e (B j)) (hh : AuxNs2025 t a' h)
    (σ : F →+* ℂ) (θ : F) (hθ : aux_sym_6190 g ![θ])
    (h_step_30116 : HyperbolicModuloInternal (aux_decl_194 (σ θ) E B) {x | aux_sym_42 (σ θ) x h = 0}) {y : Fin (M + 1) → F}
    (h_step_40408 : ∀ i, aux_sym_42 θ y (E i) = 0) (h_step_17361 : ∃ j, aux_sym_42 θ y (B j) ≠ 0) (hyh : aux_sym_42 θ y h ≠ 0)
    {b : Fin (M + 1)} (hb : y b ≠ 0) {g' : ℕ} (hg' : g + 2 ≤ g') (X : AuxNs2966 (aux_sym_9432.dim M g))
    (h_step_49382 : 0 < X.n) (aux_sym_2720 : AuxNs3351 X.x (aux_sym_9432.lift M g b θ y))
    (hrel : ∀ ρ, aux_sym_388 g' ρ → aeval (aux_sym_9432.lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    mvpolyDef_62 X fun j : Fin (r * (M + 1)) =>
      aux_sym_9432.aux_sym_79 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1) := by
  have aux_sym_7917 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (aux_sym_9432.dim M g + 1)) ℤ}, h ≤ g' → aux_sym_388 h ρ →
      aux_sym_388 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, aux_sym_9432.lift M g b θ y (aux_sym_9432.aux_sym_204 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    aux_sym_9432.aux_eq_lem_16473 M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (aux_sym_9432.aux_sym_204 M g b (b, 1)) with ht'
  have hx0 : X.x (aux_sym_9432.aux_sym_204 M g b (b, 0)) = 1 := by rw [aux_sym_9432.aux_eq_zero_lem_196]; exact X.one
  have hx : ∀ i l, X.x (aux_sym_9432.aux_sym_204 M g b (i, l)) = t' ^ (l : ℕ) * X.x (aux_sym_9432.aux_sym_204 M g b (i, 0)) := by
    intro i l
    have h := hrel (aux_sym_9432.rel M g b i l) (aux_sym_7917 hg' (aux_sym_9432.aux_lem_30374 M g b i l)) (by
      simp only [aux_sym_9432.rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [aux_sym_9432.rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, h_step_8519, h_step_53716, h_step_13816⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => aux_sym_9432.aux_sym_204 M g b (b, 1)) H)
      (aux_sym_7917 (by omega) ⟨(totalDegree_rename_le _ _).trans h_step_53716.1, (aux_sym_9432.le_of_mvpoly_lem_60 _ _).trans h_step_53716.2⟩) (by
        have hc : (aux_sym_9432.lift M g b θ y ∘ fun _ => aux_sym_9432.aux_sym_204 M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact h_step_13816)
    rw [aeval_rename] at h
    exact aux_sym_9432.of_mvpoly_aeval_lem_7 t' H h_step_8519 h
  have aux_sym_5102 : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine aux_sym_9432.complex_mem_of_poly_ring_hom_lem t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (aux_sym_9432.aux_sym_204 M g b (b, 1)) : MvPolynomial (Fin (aux_sym_9432.dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (aux_sym_9432.lift M g b θ y))
      (MvPolynomial.X (aux_sym_9432.aux_sym_204 M g b (b, 1)) : MvPolynomial (Fin (aux_sym_9432.dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := aux_sym_2720 _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, aux_sym_5102⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t'}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {t'}) := ⟨⟩
  let _ : Algebra (IntermediateField.adjoin ℚ {t'}) ℂ := σ'.toRingHom.toAlgebra
  have h_step_55273 : algebraMap (IntermediateField.adjoin ℚ {t'}) X.K (IntermediateField.AdjoinSimple.gen ℚ t') = t' :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ t'
  have h_step_43568 : algebraMap (IntermediateField.adjoin ℚ {t'}) ℂ (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ := hσ'
  have aux_sym_6778 : HasTrdeg2 (IntermediateField.adjoin ℚ {t'}) X.K X.n := by
    have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {t'}) := Algebra.IsAlgebraic.of_finite _ _
    exact ⟨X.x ∘ X.T, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (IntermediateField.adjoin ℚ {t'})).mp X.basis⟩
  obtain ⟨v0, aux_sym_10642⟩ : ∃ v0 : Fin (M + 1) → X.K, ∀ i, X.x (aux_sym_9432.aux_sym_204 M g b (i, 0)) = v0 i :=
    ⟨_, fun _ => rfl⟩
  have hz : ∀ i l, X.x (aux_sym_9432.aux_sym_204 M g b (i, l)) = t' ^ (l : ℕ) * v0 i := fun i l => by rw [hx, aux_sym_10642]
  have hvb : v0 b = 1 := by rw [← aux_sym_10642, hx0]
  have aux_sym_1515 : ∀ P, aeval X.x (rename (gen M g b) P) = aux_sym_42 t' v0 P := fun P => by
    rw [aeval_of_mvpoly_option_lem_2]
    congr 1
    funext i
    exact aux_sym_10642 i
  have hlift : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      aeval (aux_sym_9432.lift M g b θ y) (rename (gen M g b) P) = (y b)⁻¹ ^ c * aux_sym_42 θ y P :=
    fun hP => by rw [aeval_eq_of_mvpoly_option_lem_4 M g θ hb, AuxNs4873.aux_eq_lem_9193 hP]
  have h_step_20144 : ∀ i, aux_sym_42 t' v0 (E i) = 0 := fun i => by
    rw [← aux_sym_1515]
    refine hrel _ (aux_sym_7917 (by omega) (of_mvpoly_option_lem_28 M g b (hE i).2)) ?_
    rw [hlift (hE i).1, h_step_40408 i, mul_zero]
  have aux_sym_8036 : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      aux_sym_42 θ y P ≠ 0 → aux_sym_42 t' v0 P ≠ 0 := fun {c P} hP hP0 h0 => by
    have h1 := aux_sym_2720 (rename (gen M g b) P) (by rw [aux_sym_1515]; exact h0)
    rw [hlift hP] at h1
    exact hP0 ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hb)))
  have hadj : IntermediateField.adjoin (IntermediateField.adjoin ℚ {t'}) (Set.range (aux_sym_84 b v0)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hz' : z ∈ IntermediateField.adjoin ℚ (Set.range X.x) := by rw [X.top]; trivial
    refine (IntermediateField.mem_restrictScalars _).mp (IntermediateField.adjoin_le_iff.mpr ?_ hz')
    rintro _ ⟨m, rfl⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (aux_sym_9432.aux_sym_204 M g b).surjective m
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, hz]
    refine mul_mem (pow_mem ?_ _) ?_
    · rw [← h_step_55273]
      exact IntermediateField.algebraMap_mem _ _
    · by_cases hi : v0 i = 0
      · rw [hi]
        exact zero_mem _
      · refine IntermediateField.subset_adjoin _ _ ⟨Equiv.swap 0 b i, ?_⟩
        simp [aux_sym_84, hi]
  let Y : AuxNs400 (IntermediateField.adjoin ℚ {t'}) X.K := ⟨M, aux_sym_84 b v0, aux_eq_lem_7059 hvb, aux_ne_zero_lem_906, hadj⟩
  have aux_sym_4336 : ∀ P, aeval (aux_sym_84 b v0) (aux_sym_198 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = aux_sym_42 t' v0 P :=
    fun P => by
    rw [aeval_lem_9, h_step_55273, aux_eq_lem_4028]
  have h_step_19747 : ∀ P (u : AuxStruct22 (M + 1)),
      aeval u (aux_sym_198 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = aux_sym_42 (σ θ) (aux_sym_8506 b v0 u) P :=
    fun P u => by rw [aeval_lem_9, h_step_43568, aux_eq_lem_9683]
  have aux_sym_8385 : ∀ u : AuxStruct22 (M + 1), AuxNs5216.auxDef_6025 Y u → ∀ j, v0 (Equiv.swap 0 b j) = 0 → u j = u 0 := by
    intro u hu j hj
    have h1 := hu.2
      (MvPolynomial.X j - MvPolynomial.X 0 : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {t'})) 1
      ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)) (by
        simp only [map_sub, aeval_X]
        exact sub_eq_zero.mpr (aux_eq_lem_3147 hvb hj))
    simpa [sub_eq_zero] using h1
  have hb1 : v0 b ≠ 0 := by rw [hvb]; exact one_ne_zero
  have h_step_13786 : HyperbolicModuloInternal {u : AuxStruct22 (Y.M + 1) | AuxNs5216.auxDef_6025 Y u ∧
      ∃ l, aeval u (aux_sym_198 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l)) ≠ 0}
      {u | aeval u (aux_sym_198 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) = 0} := by
    refine of_complex_lem_612 (aux_sym_8506 b v0) h_step_30116 ?_ ?_ ?_
    · rintro u ⟨hu, l, hl⟩
      refine ⟨fun h0 => hu.1 (aux_eq_zero_lem_1238 hb1 (aux_sym_8385 u hu) h0), fun i => ?_, l, ?_⟩
      · rw [← h_step_19747]
        exact hu.2 _ _ (aux_lem_18641 b v0 _ (hE i).1) ((aux_sym_4336 _).trans (h_step_20144 i))
      · rwa [← h_step_19747]
    · rintro u - hu
      show aeval u _ = 0
      rw [h_step_19747]
      exact hu
    · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ c hc
      have h0 := aux_eq_zero_lem_1238 (v := q - c • p) hb1
        (fun j hj => by simp only [Pi.sub_apply, Pi.smul_apply, aux_sym_8385 q hq j hj, aux_sym_8385 p hp j hj])
        (by rw [← aux_eq_lem_9683, map_sub, map_smul, hc, sub_self])
      exact sub_eq_zero.mp h0
  have aux_sym_5417 := h_step_33086 (IntermediateField.adjoin ℚ {t'}) X.K Y X.n r e a'
    (fun l => aux_sym_198 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (aux_sym_198 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) h_step_49382 aux_sym_6778
    (fun l => aux_lem_18641 b v0 _ (hB l).1)
    (by
      obtain ⟨j, hj⟩ := h_step_17361
      exact ⟨j, fun h0 => aux_sym_8036 (hB j).1 hj ((aux_sym_4336 (B j)).symm.trans h0)⟩)
    (aux_lem_18641 b v0 _ hh.1) (fun h0 => aux_sym_8036 hh.1 hyh ((aux_sym_4336 h).symm.trans h0)) h_step_13786
  exact aux_sym_9862 (aux_sym_9432.dim M g) (r * (M + 1)) (M + 1) r e X _ (IntermediateField.adjoin ℚ {t'})
    (fun l => aux_sym_198 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (aux_sym_84 b v0) h_step_49382 aux_sym_5417 fun O aux_sym_1749 h_step_7875 aux_sym_5603 => of_mvpoly_option_lem_12 b hB hz (fun j => aux_sym_4336 (B j)) (aux_eq_lem_13269 hvb)
      h_step_7875.2.2 aux_sym_5603

end AuxNs5465

open AuxNs5465 in
theorem AuxNs5465 : AuxNs5128 := by
  intro _ h_step_33086 aux_sym_9862 G G' h_step_51950 h_step_42658 g M r s e a' t E a B h hMr hE hB hh F _ _ σ θ hθ h_step_30116 y hy hyh
  obtain ⟨hy0, h_step_40408, h_step_17361⟩ := hy
  obtain ⟨b, aux_sym_989⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := aux_sym_989
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have h_step_10988 : AuxStruct29 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => aux_sym_9432.aux_sym_79 M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun _ => e + 1) ![] := by
    refine ⟨aux_sym_9432.aux_lem_23 g M r hMr, fun j => ⟨aux_sym_9432.of_mvpoly_option_lem_20 _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (aux_sym_9432.mvpoly_le_of_option_lem_12 _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (aux_sym_9432.le_of_mvpoly_option_lem _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_step_44101 : aux_sym_9432.lift M g b (θ : F) y 0 = 1 := by
    rw [← aux_sym_9432.aux_eq_zero_lem_196 M g b, aux_sym_9432.aux_eq_lem_16473]; simp [hb]
  have h_step_6920 : ∃ j, aeval (aux_sym_9432.lift M g b (θ : F) y)
      (aux_sym_9432.aux_sym_79 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨aux_sym_3336, hj0⟩ := h_step_17361
    refine ⟨finProdFinEquiv (aux_sym_3336, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [aux_sym_9432.aeval_eq_of_mvpoly_option_lem_6 M g b b (θ : F) y (B aux_sym_3336) (hB aux_sym_3336)]
    simp [hb, hj0]
  rcases h_step_42658 ((g + 2) ^ (g + 3)) (aux_sym_9432.dim M g) (r * (M + 1)) _ _ h_step_10988 F
      (aux_sym_9432.lift M g b (θ : F) y) h_step_44101 h_step_6920 with key | ⟨X, h_step_49382, -, aux_sym_2720, hrel, hnot⟩
  swap
  · exact absurd (of_number_field_mvpoly_lem_23 h_step_33086 aux_sym_9862 hE hB hh σ (θ : F) hθ h_step_30116 h_step_40408 h_step_17361 hyh hb hg2 X h_step_49382 aux_sym_2720 hrel) hnot
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := aux_sym_9432.aux_lem_1077 G G' h_step_51950 g (finrank ℚ F) hd
  have h_step_41509 : G ((g + 2) ^ (g + 3)) ≤ G' g := by
    obtain ⟨⟨hmono, h_step_52168⟩, aux_sym_6565⟩ := h_step_51950
    have aux_sym_8526 : ∀ x, x ≤ G x := fun x =>
      le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (h_step_52168 x)
    have h1 : (g + 2) ^ (g + 3) ≤ G (G g) := by
      calc (g + 2) ^ (g + 3) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
            rw [show g + 1 + 2 = g + 3 by omega]
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ G (g + 1) := h_step_52168 (g + 1)
        _ ≤ G (G g) := hmono (le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2)) |>.trans (h_step_52168 g))
    have h_step_16576 := hmono.monotone_iterate_of_le_map (aux_sym_8526 g)
    calc G ((g + 2) ^ (g + 3)) ≤ G (G (G g)) := hmono h1
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := h_step_16576 (by norm_num)
      _ ≤ G' g := aux_sym_6565 g
  have hc := aux_sym_9432.aux_le_lem_100 g θ B (fun _ => e) hB y b hb h_step_17361
  have h_step_7613 : 0 ≤ aux_decl_297 (fun j : Fin (r * (M + 1)) => aux_sym_9432.aux_sym_79 M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun _ => e + 1) (aux_sym_9432.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (aux_sym_9432.lift M g b (θ : F) y) :=
        aux_sym_9432.le_of_number_field_lem_117 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := add_le_add (mul_le_mul (by exact_mod_cast h_step_41509) hc h_step_7613 (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by linarith))

end aux_sym_5167.AuxNs1180
