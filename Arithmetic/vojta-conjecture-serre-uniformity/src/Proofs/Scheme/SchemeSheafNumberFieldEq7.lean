module
public import Proofs.MvPolynomial.MvpolyLogAeval
import Proofs.Scheme.SchemeSheafKaehlerEq5
import Proofs.MvPolynomial.MvpolyPolyMatrix9
import Proofs.General.AuxLeLemmas121

@[expose] public section

namespace aux_sym_5167.AuxNs1827

open aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435 aux_sym_5167.aux_sym_6159 aux_sym_5167.AuxNs5494 aux_sym_5167.AuxNs1827.AuxNs6192
open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_956.AuxNs4306 aux_sym_4157

private theorem aeval_eq_of_mvpoly_lem_114 {σ F : Type} [Finite σ] [Field F]
    {g : MvPolynomial σ ℤ} {n : ℕ} (hg : g.IsHomogeneous n) (c : F) (y : σ → F) :
    aeval (c • y) g = c ^ n * aeval y g := by
  have := Fintype.ofFinite σ
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have aux_sym_8921 : ∑ i, e i = n := by
    rw [← hg (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem eq_of_number_field_lem_60 (P : aux_sym_4157.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) {c : F} (hc : c ≠ 0) :
    P.logSumDef_13 (c • y) = P.logSumDef_13 y := by
  unfold aux_sym_4157.Pair.logSumDef_13
  congr 1
  refine finsum_congr fun v => ?_
  have aux_sym_6589 : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [aeval_eq_of_mvpoly_lem_114 (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos aux_sym_6589 _)
  rw [key]

private theorem alg_hom_lem_51 {k : Type} [Field k] (V : AuxNs4306 k)
    (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra]
  simp only [const]
  have h := V.X.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := x) trivial
    ((genericPoint_spec V.X).specializes trivial)
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c)
  exact h.trans rfl

private theorem aeval_eq_of_ring_hom_lem_3 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (c : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun j => ρ (c j)) f = ρ (aeval c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  aux_lem_7501 h hx

private theorem aux_sym_9639 {g g' : ℕ} {P : aux_sym_4157.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : auxDef_4018 g P T) : auxDef_4018 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => aux_sym_10705 h (hP.2.2.1 b),
    fun j => aux_sym_6714 h (hP.2.2.2 j)⟩

private theorem eq_of_number_field_lem_72 {k : Type} [Field k] [NumberField k]
    (V : AuxNs4306 k) (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.aux_sym_3969 θ (auxDef_9682 i) = V.coord i / V.coord 0 := by
  have e1 : (2 * i.val) / 2 = i.val := by omega
  have e2 : (2 * i.val) % 2 = 0 := by omega
  simp [aux_sym_3969, numberFieldAlgHomDef_18, auxDef_9682, e1, e2]

private theorem alg_hom_eq_lem_341 {k : Type} [Field k] [NumberField k]
    (V : AuxNs4306 k) (θ : 𝓞 k) :
    V.aux_sym_3969 θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [aux_sym_3969, numberFieldAlgHomDef_18, div_self (V.aux_sym_10820 0)]


private theorem alg_hom_eq_of_number_field_lem_8 {k : Type} [Field k] [NumberField k] {V : AuxNs4306 k}
    {F : Type} [Field F] [Algebra k F] (θ : 𝓞 k) (P : V.AuxStruct13 F) {y : Fin (V.M + 1) → F}
    (hy : algHomDef_65 P V.coord y) (hy0 : y 0 ≠ 0) :
    ∃ c : Fin (2 * V.M + 1 + 1) → V.X.presheaf.stalk P.pt,
      (∀ j, algebraMap _ V.K (c j) = V.aux_sym_3969 θ j) ∧
      ∀ j, P.iso ((V.X.residue P.pt).hom (c j)) = (y 0)⁻¹ * numberFieldAlgHomDef_18 V.M θ y j := by
  obtain ⟨w, b, hw, hb, -, hyb⟩ := hy
  have hunit : IsUnit (b 0) := by
    by_contra h
    apply hy0
    rw [hyb 0]
    have : (V.X.residue P.pt).hom (b 0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b 0)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [this, map_zero]
  have aux_sym_989 : algebraMap _ V.K (b 0) ≠ 0 := (hunit.map _).ne_zero
  have h_step_28292 : ∀ i, V.coord i / V.coord 0 =
      algebraMap _ V.K (b i) / algebraMap _ V.K (b 0) := by
    intro i; rw [hb i, hb 0, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ hw]
  refine ⟨fun j => b ⟨j / 2, by have := j.isLt; omega⟩ * ↑hunit.unit⁻¹ *
      V.X.presheaf.germ ⊤ P.pt trivial (V.const (θ : k)) ^ (j.val % 2), fun j => ?_, fun j => ?_⟩
  · simp only [map_mul, map_pow, alg_hom_lem_51, aux_sym_3969, numberFieldAlgHomDef_18, h_step_28292, map_units_inv,
      IsUnit.unit_spec]
    rw [div_eq_mul_inv]
  · have hρ : ∀ s, P.iso ((V.X.residue P.pt).hom s) =
        (P.iso.toRingHom.comp (V.X.residue P.pt).hom) s := fun s => rfl
    rw [hρ, map_mul, map_mul, map_pow, map_units_inv, IsUnit.unit_spec, ← hρ, ← hρ, ← hρ,
      P.fld_394, ← hyb, ← hyb, numberFieldAlgHomDef_18]
    ring


private theorem mvpoly_finrank_le_of_sheaf_lem (aux_sym_4336 : numberFieldDerivationLinearMapDef) (hoff : sheafNumberFieldMvpolyDef_5)
    (aux_sym_5417 : sheafNumberFieldLinearMapDef) (hconst : AuxNs2737) (aux_sym_6647 : AuxNs570) (hgen : auxDef_3604)
    (hcomp : sheafNumberFieldMvpolyDef_4 fun g => g * auxDef_5204 g) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : AuxNs4306 k} {D : V.X.IdealSheafData} (d : V.AuxNs484 D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : AuxNs4531 D) (hω : ∀ i, V.sheafIdealAlgHomDef D a (ω i)) (ha : a ≤ g)
    (aux_sym_2965 : sheafNumberFieldKaehlerDef g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : algHomDef_65 P V.coord y)
    (hz : algHomDef_65 P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      AuxNs890.auxDef_12992 (4 * (g + 1) ^ 2) d.aux_sym_163 (fun l => auxDef_9682 (T l)) 1 a f ∧
      (∀ i, d.aux_sym_163.prodDef_20 1 a (f i)) ∧ (∀ i, aux_sym_388 (4 * (g + 1) ^ 2) (p i)) ∧
      (∀ i, q * f i = aeval d.aux_sym_163.x (p i)) ∧ AuxNs3351 d.aux_sym_163.x y' ∧
      (y' ∘ fun l => auxDef_9682 (T l)) = (fun l => y (T l) / y 0) ∧
      (aux_sym_6190 (aux_sym_8097 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.aux_sym_163.logSumDef_13 y' = d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (numberFieldAlgHomDef_18 V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) ≤
        V.finrankSumDef D y + ((g * auxDef_5204 g : ℕ) : ℝ) ∧
      Height.logHeight (numberFieldAlgHomDef_18 V.M d.θ y) ≤
        Height.logHeight y + ((g * auxDef_5204 g : ℕ) : ℝ) * finrank k F ∧
      finrank ℚ k ≤ g ∧ |discr k| ≤ auxDef_5204 g := by
  classical
  have h_step_43032 : N + 1 ≤ g := aux_sym_2965.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := aux_sym_2965.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (aux_sym_2965.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.aux_sym_3969 d.θ with hx
  obtain ⟨E, hE, h_step_47908⟩ := aux_sym_4336 k V.K V.dim (aux_lem_29675 k V) d.aux_sym_1508
  choose h_step_19712 h_step_7002 h_step_14185 using aux_sym_2965.2.2
  choose aux_sym_2268 nb hna hnb h_step_53090 hnab using h_step_7002
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have h_step_2256 : ∀ i, E (ω i) = h_step_19712 i * E W := fun i => by rw [h_step_14185 i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, h_step_13591⟩ := hz
  have h_step_39489 : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have h_step_18490 : E (ω i₁) ≠ 0 := fun h => h_step_39489 (h_step_47908 (h.trans (map_zero E).symm))
  have aux_sym_5952 : E W ≠ 0 := fun h => h_step_18490 (by rw [h_step_2256, h, mul_zero])
  have hu : ∀ l, x (auxDef_9682 (T l)) ≠ 0 := fun l => V.aux_ne_zero_lem_400 d.θ d.fld_1915 _
  have h_step_3617 : d.aux_sym_163.aux_sym_10671 (d.aux_sym_163.x ∘ fun l => auxDef_9682 (T l)) =
      (∏ l, x (auxDef_9682 (T l)))⁻¹ * E W := by
    rw [hW, hE, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    change (Matrix.of fun i j => d.aux_sym_1508 j (x (auxDef_9682 (T i))) / x (auxDef_9682 (T i))).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, hx, eq_of_number_field_lem_72]
    rw [div_eq_inv_mul]
  set q := (∏ i, aeval x (nb i)) / E W with h_step_4024
  have aux_sym_2439 : q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h_step_53090 i) aux_sym_5952
  set p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ :=
    fun i => aux_sym_2268 i * ∏ j ∈ Finset.univ.erase i, nb j with h_step_12248
  have hq : ∀ i, q * E (ω i) = aeval x (p i) := by
    intro i
    have h1 : q * (h_step_19712 i * E W) = (∏ j, aeval x (nb j)) * h_step_19712 i := by
      rw [h_step_4024]; field_simp
    rw [h_step_2256, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h_step_12248]
    simp only [map_mul, map_prod]
    rw [← hnab i]
    ring
  have hp : ∀ i, aux_sym_388 (4 * (g + 1) ^ 2) (p i) := by
    intro i
    refine aux_sym_6714 ?_ (aux_lem_8754 (hna i) (prod_of_mvpoly_lem_2 _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_step_43326 : AuxNs890.auxDef_12992 (4 * (g + 1) ^ 2) d.aux_sym_163 (fun l => auxDef_9682 (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨aux_sym_9639 (by nlinarith) aux_sym_2965.1, by nlinarith, fun i => ?_⟩
    refine ⟨aux_sym_2268 i * ∏ l, X (auxDef_9682 (T l)), nb i,
      aux_sym_6714 ?_ (aux_lem_8754 (hna i) (prod_of_mvpoly_lem_2 _ _ fun l _ => mvpoly_lem_226 _)),
      aux_sym_6714 (by nlinarith) (hnb i), h_step_53090 i, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · have key : aeval x (nb i) * (E (ω i) / ((∏ l, x (auxDef_9682 (T l)))⁻¹ * E W)) =
          aeval x (aux_sym_2268 i * ∏ l, X (auxDef_9682 (T l))) := by
        rw [h_step_2256, map_mul, map_prod]
        simp only [aeval_X]
        rw [← hnab i]
        have aux_sym_8200 : ∏ l, x (auxDef_9682 (T l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => hu l
        field_simp
        exact mul_comm _ _
      rw [pow_one, h_step_3617]
      exact key
  have h_step_34781 : ∀ i, d.aux_sym_163.prodDef_20 1 a (E (ω i)) := fun i =>
    aux_sym_5417 k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, h_step_43467⟩ := alg_hom_eq_of_number_field_lem_8 d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with h_step_7367
  have hy' : y' = (y 0)⁻¹ • numberFieldAlgHomDef_18 V.M d.θ y := funext fun j => h_step_43467 j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have aux_sym_398 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← aeval_eq_of_ring_hom_lem_3, hcx]
  have h_step_26869 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [aux_sym_398, map_zero]; exact hf)
    rw [h_step_7367, aeval_eq_of_ring_hom_lem_3, h0, map_zero]
  have hspec : AuxNs3351 d.aux_sym_163.x y' := h_step_26869
  have hyT : (y' ∘ fun l => auxDef_9682 (T l)) = fun l => y (T l) / y 0 := by
    funext l
    have e1 : (2 * (T l).val) / 2 = (T l).val := by omega
    have e2 : (2 * (T l).val) % 2 = 0 := by omega
    simp only [Function.comp_apply, hy', Pi.smul_apply, smul_eq_mul, numberFieldAlgHomDef_18, auxDef_9682, e1,
      e2, pow_zero, mul_one]
    rw [div_eq_inv_mul]
  set s := aeval c (p i₁) * ↑hi₁.unit⁻¹ with h_step_2211
  have hα0 : algebraMap _ V.K (α i₁) ≠ 0 := (hi₁.map _).ne_zero
  have hs : algebraMap _ V.K s = q * E w := by
    rw [h_step_2211, map_mul, map_units_inv, IsUnit.unit_spec, aux_sym_398, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [aux_sym_398, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [h_step_7367, aeval_eq_of_ring_hom_lem_3, hps, map_mul, Pi.smul_apply, smul_eq_mul, h_step_13591 i, mul_comm]
    rfl
  have h_step_49023 : aux_sym_6190 (aux_sym_8097 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases h_step_17229 : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero aux_sym_2439 h_step_18490
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, h_step_17229, zero_smul] at this
        exact this
      rw [← hyT]
      exact aux_sym_6647 (4 * (g + 1) ^ 2) V.K F V.dim (2 * V.M + 1 + 1) x (fun l => auxDef_9682 (T l)) (p i₁) y'
        (by nlinarith) d.aux_sym_163.intermediate_field_fld_3 aux_sym_2965.1.2.1 (fun l => aux_sym_10705 (by nlinarith) (aux_sym_2965.1.2.2.1 l))
        (hp i₁) hp1 hspec h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ h_step_17229]
  have h_step_8129 : aux_sym_6190 g (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine hconst g V.K (Fin V.dim) (fun l => x (auxDef_9682 (T l))) (algebraMap k V.K (d.θ : k)) aux_sym_2965.1.2.1
      (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap ?_
    rw [← alg_hom_eq_lem_341 V d.θ]
    exact aux_sym_2965.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩
  have h_step_46573 : aux_sym_6190 g (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, h_step_18726⟩ := h_step_8129
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aeval_eq_of_ring_hom_lem_3]
    exact h_step_18726
  obtain ⟨hκ, hdisc, -⟩ := hgen g k d.θ d.fld_1915 d.intermediate_field_fld_4 h_step_46573
  obtain ⟨hc1, aux_sym_514⟩ := hcomp g k V D d h_step_46573 F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', h_step_43326, h_step_34781, hp, hq, hspec, hyT, h_step_49023, ?_, ?_, hc1, aux_sym_514,
    hκ, hdisc⟩
  · rw [hy']
    exact eq_of_number_field_lem_60 d.aux_sym_163 (numberFieldAlgHomDef_18 V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem aux_le_lem_6431 {aux_sym_1830 aux_sym_4240 aux_sym_10496 aux_sym_6077 aux_sym_8498 c X ε ε' a κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (h_step_13664 : ε' ≤ ε) (aux_sym_3785 : ε' ≤ 1) (ha : 0 ≤ a) (hε0 : 0 ≤ ε') (h_step_26561 : 0 ≤ aux_sym_10496) (hc : 0 ≤ c)
    (htop : aux_sym_1830 / (κ * r) ≤ ((1 : ℕ) : ℝ) * aux_sym_6077 + (a + ε') * (aux_sym_4240 / (κ * r)) + X)
    (htc : κ * aux_sym_6077 ≤ aux_sym_8498 + c) (hHs : aux_sym_4240 ≤ aux_sym_10496 + c * r) :
    aux_sym_1830 / r ≤ aux_sym_8498 + (a + ε) * (aux_sym_10496 / r) + (κ * X + c + (a + 1) * c) := by
  have e1 : aux_sym_1830 / r = κ * (aux_sym_1830 / (κ * r)) := by field_simp
  have e2 : κ * (((1 : ℕ) : ℝ) * aux_sym_6077 + (a + ε') * (aux_sym_4240 / (κ * r)) + X) =
      κ * aux_sym_6077 + (a + ε') * (aux_sym_4240 / r) + κ * X := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left htop hκ.le
  rw [e2, ← e1] at h1
  have h3 : aux_sym_4240 / r ≤ aux_sym_10496 / r + c := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  have h_step_54981 : (a + ε') * (aux_sym_4240 / r) ≤ (a + ε') * (aux_sym_10496 / r) + (a + ε') * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h4 : (a + ε') * (aux_sym_10496 / r) ≤ (a + ε) * (aux_sym_10496 / r) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg h_step_26561 hr.le)
  have h5 : (a + ε') * c ≤ (a + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith


private theorem aux_le_lem_9312 {k : Type} [Field k] [NumberField k] {c : ℕ}
    (h : |discr k| ≤ c) : Real.log |(discr k : ℝ)| ≤ c := by
  have hpos : (0 : ℝ) < |(discr k : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hc : |(discr k : ℝ)| ≤ c := by exact_mod_cast h
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private theorem aux_le_lem_1332 (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ 4 * (g + 1) ^ 2 := by nlinarith
  have h' : (g : ℝ) ≤ ((4 * (g + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  gcongr

private theorem aux_le_lem_5225 (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (4 * (g + 1) ^ 2) : (0 : ℝ) ≤ _)]

private theorem log_le_lem_305 {κ g r B B' : ℕ} (hκ : 0 < κ) (h_step_21145 : κ ≤ g) (hr : 1 ≤ r) (hB : B ≤ B') :
    (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := by
  have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_16167 : (κ : ℝ) ≤ g := by exact_mod_cast h_step_21145
  have h1 : (1 : ℝ) ≤ κ * r := by nlinarith
  have h2 : (κ : ℝ) * r ≤ g * r := by nlinarith
  have h0 : 0 ≤ Real.log ((κ : ℝ) * r) := Real.log_nonneg h1
  have h3 : Real.log ((κ : ℝ) * r) ≤ Real.log ((g : ℝ) * r) := Real.log_le_log (by linarith) h2
  calc (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B :=
        pow_le_pow_left₀ (by linarith) (by linarith) B
    _ ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := pow_le_pow_right₀ (by linarith) hB

private theorem log_lem_51 (aux_sym_4336 : numberFieldDerivationLinearMapDef) (hoff : sheafNumberFieldMvpolyDef_5) (aux_sym_5417 : sheafNumberFieldLinearMapDef)
    (aux_sym_2075 : ∀ (P : Pair) (k : ℕ) (f : P.K), P.prodDef_20 1 k f → aevalDef_11 P 1 k f) (hconst : AuxNs2737)
    (aux_sym_6647 : AuxNs570) (hgen : auxDef_3604) (hcomp : sheafNumberFieldMvpolyDef_4 fun g => g * auxDef_5204 g)
    {S E : ℕ → ℕ} (hSE : ∀ {g κ r : ℕ}, κ ≤ g → S (4 * (g + 1) ^ 2 + κ * r) ≤ E (g + r))
    (h_step_34031 : ∀ g, S (4 * (g + 1) ^ 2) ≤ E g)
    (hC : ∀ {g a κ r : ℕ}, a ≤ g → κ ≤ g → κ * S (4 * (g + 1) ^ 2 + κ * r) +
      (g * auxDef_5204 g + (a + 1) * (g * auxDef_5204 g)) + auxDef_5204 g ≤ E (g + r))
    (aux_sym_9176 : ∀ {g a κ : ℕ}, a ≤ g → κ ≤ g →
      κ * S (4 * (g + 1) ^ 2) + (g * auxDef_5204 g + (a + 1) * (g * auxDef_5204 g)) ≤ E g)
    (aux_sym_5944 : ∀ g r, aux_sym_8097 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E (g + r))
    (h_step_1054 : ∀ g, aux_sym_8097 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E g) :
    (aux_sym_6159.auxDef_9033 S → auxDef_12152 E) ∧
      (aux_sym_6159.aux_sym_5681 (fun g _ => S g) (fun g _ d L => logDef_58 (S g) d L) →
        sheafNumberFieldFinrankDef_5 (fun g _ => E g) fun g r L _ => E g * (L / r + (1 + Real.log (g * r)) ^ E g)) := by
  refine ⟨fun h_step_43446 => ?_, fun h_step_2673 => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha aux_sym_2965 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_step_43326, h_step_34781, hp, hq, hspec, hyT, h_step_49023, htc, hHs, hc1, aux_sym_514, hκ, hdisc⟩ :=
      mvpoly_finrank_le_of_sheaf_lem aux_sym_4336 hoff aux_sym_5417 hconst aux_sym_6647 hgen hcomp g d T hD hω ha aux_sym_2965 P hP hy hz hy0
    have aux_sym_8921 : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_step_28070 : 0 < finrank ℚ k := Module.finrank_pos
    rcases h_step_43446 (4 * (g + 1) ^ 2) d.aux_sym_163 _ 1 a (N + 1) f p q h_step_43326 (fun i => aux_sym_2075 _ _ _ (h_step_34781 i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : aux_sym_6190 (S (4 * (g + 1) ^ 2 + finrank ℚ F))
          (fun l => y' (auxDef_9682 (T l))) := hex
      rw [show (fun l => y' (auxDef_9682 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine aux_lem_7501 ?_ hex'
      change S _ ≤ E (g + finrank k F)
      rw [← aux_sym_8921]
      exact hSE hκ
    rcases h_step_49023 with hex | hH
    · exact Or.inl (aux_lem_7501 (aux_sym_5944 g _) hex)
    right
    have h_step_54839 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.aux_sym_163.logSumDef_13 y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at h_step_54839
    have h_step_47574 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast aux_sym_8921.symm
    rw [h_step_47574] at h_step_54839
    have h_step_7688 := aux_le_lem_6431 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_step_28070)
      (by exact_mod_cast hr) (aux_le_lem_1332 g) (aux_le_lem_5225 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_step_54839 hc1 aux_sym_514
    refine h_step_7688.trans ?_
    have h_step_14704 := aux_le_lem_9312 hdisc
    have h_step_6613 : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) +
        (((g * auxDef_5204 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * auxDef_5204 g : ℕ) : ℝ)) +
        ((auxDef_5204 g : ℕ) : ℝ) ≤ ((E (g + finrank k F) : ℕ) : ℝ) := by
      exact_mod_cast hC ha hκ
    have h_step_25917 : (finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast h_step_28070.ne'
    have hrR : (finrank k F : ℝ) ≠ 0 := by exact_mod_cast (by omega : finrank k F ≠ 0)
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) := by rw [aux_sym_8921]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha aux_sym_2965 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_step_43326, h_step_34781, hp, hq, hspec, hyT, h_step_49023, htc, hHs, hc1, aux_sym_514, hκ, -⟩ :=
      mvpoly_finrank_le_of_sheaf_lem aux_sym_4336 hoff aux_sym_5417 hconst aux_sym_6647 hgen hcomp g d T hD hω ha aux_sym_2965 P hP hy hz hy0
    have aux_sym_8921 : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_step_28070 : 0 < finrank ℚ k := Module.finrank_pos
    rcases h_step_2673 (4 * (g + 1) ^ 2) d.aux_sym_163 _ 1 a (N + 1) f p q h_step_43326 (fun i => aux_sym_2075 _ _ _ (h_step_34781 i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : aux_sym_6190 (S (4 * (g + 1) ^ 2)) (fun l => y' (auxDef_9682 (T l))) := hex
      rw [show (fun l => y' (auxDef_9682 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact aux_lem_7501 (h_step_34031 g) hex'
    rcases h_step_49023 with hex | hH
    · exact Or.inl (aux_lem_7501 (h_step_1054 g) hex)
    right
    have h_step_54839 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.aux_sym_163.logSumDef_13 y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F +
            (1 + Real.log (finrank ℚ F)) ^ S (4 * (g + 1) ^ 2)) := hineq
    rw [hH, htc, hHs] at h_step_54839
    have h_step_47574 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast aux_sym_8921.symm
    rw [h_step_47574] at h_step_54839
    have h_step_7688 := aux_le_lem_6431 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_step_28070)
      (by exact_mod_cast hr) (aux_le_lem_1332 g) (aux_le_lem_5225 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_step_54839 hc1 aux_sym_514
    refine h_step_7688.trans ?_
    beta_reduce
    have hL := log_le_lem_509 F
    have h_step_31046 : ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) ≤ ((E g : ℕ) : ℝ) := by
      exact_mod_cast h_step_34031 g
    have h_step_34580 : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) +
        (((g * auxDef_5204 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * auxDef_5204 g : ℕ) : ℝ)) ≤
        ((E g : ℕ) : ℝ) := by
      exact_mod_cast aux_sym_9176 ha hκ
    have hP := log_le_lem_305 h_step_28070 hκ hr (h_step_34031 g)
    have h_step_28299 : (1 : ℝ) ≤ 1 + Real.log ((g : ℝ) * finrank k F) := by
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast h_step_28070.trans_le hκ
      have hr1 : (1 : ℝ) ≤ finrank k F := by exact_mod_cast hr
      linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (g : ℝ) * finrank k F)]
    have hP2 : (1 : ℝ) ≤ (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g := one_le_pow₀ h_step_28299
    have h_step_25917 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast h_step_28070
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have hc0 : (0 : ℝ) ≤ ((g * auxDef_5204 g : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have h_step_16605 : (finrank ℚ k : ℝ) ≠ 0 := h_step_25917.ne'
    have h_step_23729 : (finrank k F : ℝ) ≠ 0 := hrR.ne'
    have e0 : (finrank ℚ k : ℝ) * (Real.log |(discr F : ℝ)| / ((finrank ℚ k : ℝ) * finrank k F)) =
        Real.log |(discr F : ℝ)| / finrank k F := by field_simp
    have e : (finrank ℚ k : ℝ) * (((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F) + (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^
          S (4 * (g + 1) ^ 2))) =
        ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank k F) +
        (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) *
          (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^ S (4 * (g + 1) ^ 2) := by
      rw [← e0]; ring
    rw [e]
    have hLr : 0 ≤ Real.log |(discr F : ℝ)| / finrank k F := div_nonneg hL hrR.le
    have h1 := mul_le_mul_of_nonneg_left hP (mul_nonneg h_step_25917.le hB0)
    have h2 := mul_le_mul_of_nonneg_right h_step_31046 hLr
    have h3 := mul_le_mul_of_nonneg_right h_step_34580 (zero_le_one.trans hP2)
    have h4 : ((g * auxDef_5204 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * auxDef_5204 g : ℕ) : ℝ) ≤
        (((g * auxDef_5204 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * auxDef_5204 g : ℕ) : ℝ)) *
          (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g :=
      le_mul_of_one_le_right (add_nonneg hc0 (mul_nonneg (by linarith) hc0)) hP2
    nlinarith

theorem aux_lem_25167 : AuxNs6192 := fun aux_sym_4336 hoff aux_sym_5417 aux_sym_2075 hconst aux_sym_6647 hgen hcomp =>
  log_lem_51 aux_sym_4336 hoff aux_sym_5417 aux_sym_2075 hconst aux_sym_6647 hgen hcomp (fun hκ => aux_le_lem_7570 hκ) aux_le_lem_7416
    (fun ha hκ => aux_le_lem_15 ha hκ) (fun ha hκ => aux_le_lem_4058 ha hκ)
    (fun g r => (aux_le_lem_2737 g).trans (aux_le_lem_2479 (Nat.le_add_right g r))) aux_le_lem_2737

end aux_sym_5167.AuxNs1827
