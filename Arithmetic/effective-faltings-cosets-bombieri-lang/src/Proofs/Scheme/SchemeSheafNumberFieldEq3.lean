module
public import Proofs.Sheaf.SheafNumberFieldKaehler
import Proofs.Scheme.SchemeSheafKaehlerEq5
import Proofs.MvPolynomial.MvpolyPolyMatrix117

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial AuxNs4306
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435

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


private theorem aux_le_lem_6682 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : 4 * (g + 1) ^ 2 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · norm_num
  · calc 4 * (g + 1) ^ 2 ≤ (g + 2) ^ 3 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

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
    (aux_sym_5417 : sheafNumberFieldLinearMapDef) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G)
    (hgen : intermediateFieldNumberFieldFinrankDef_41 G) (hcomp : sheafNumberFieldMvpolyDef_4 G) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : AuxNs4306 k} {D : V.X.IdealSheafData} (d : V.AuxNs484 D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : AuxNs4531 D) (hω : ∀ i, V.sheafIdealAlgHomDef D a (ω i)) (ha : a ≤ g)
    (aux_sym_2965 : sheafNumberFieldKaehlerDef g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : algHomDef_65 P V.coord y)
    (hz : algHomDef_65 P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      AuxNs890.auxDef_12992 (G g) d.aux_sym_163 (fun l => auxDef_9682 (T l)) 1 a f ∧
      (∀ i, d.aux_sym_163.prodDef_20 1 a (f i)) ∧ (∀ i, aux_sym_388 (G g) (p i)) ∧
      (∀ i, q * f i = aeval d.aux_sym_163.x (p i)) ∧ AuxNs3351 d.aux_sym_163.x y' ∧
      (y' ∘ fun l => auxDef_9682 (T l)) = (fun l => y (T l) / y 0) ∧
      (aux_sym_6190 (G (G g)) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.aux_sym_163.logSumDef_13 y' = d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (numberFieldAlgHomDef_18 V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) ≤
        V.finrankSumDef D y + G (G (g + 1)) ∧
      Height.logHeight (numberFieldAlgHomDef_18 V.M d.θ y) ≤
        Height.logHeight y + G (G (g + 1)) * finrank k F ∧
      finrank ℚ k ≤ G (g + 1) ∧ |discr k| ≤ G (G (g + 1)) := by
  classical
  have h_step_47354 : 4 * (g + 1) ^ 2 ≤ G g := aux_le_lem_6682 hG g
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
  have hp : ∀ i, aux_sym_388 (G g) (p i) := by
    intro i
    refine aux_sym_6714 ?_ (aux_lem_8754 (hna i) (prod_of_mvpoly_lem_2 _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_step_43326 : AuxNs890.auxDef_12992 (G g) d.aux_sym_163 (fun l => auxDef_9682 (T l)) 1 a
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
  let aux_sym_5432 : AuxNs1828 :=
    { K := V.K, τ := Fin V.dim, y := (fun l => x (auxDef_9682 (T l))), indep := aux_sym_2965.1.2.1 }
  have h_step_49023 : aux_sym_6190 (G (G g)) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases h_step_17229 : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero aux_sym_2439 h_step_18490
      obtain ⟨H, h_step_8519, h_step_53716, hHs⟩ := h_step_53332.2.2.2.2.2.2.2.2.1 aux_sym_5432 (G g) (Fin (2 * V.M + 1 + 1)) x
        (fun l => auxDef_9682 (T l)) (p i₁) rfl
        (fun l => aux_sym_10705 (by nlinarith) (aux_sym_2965.1.2.2.1 l)) (hp i₁) hp1
      refine ⟨H, h_step_8519, h_step_53716, ?_⟩
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, h_step_17229, zero_smul] at this
        exact this
      rw [← hyT]
      exact hHs F y' h_step_26869 h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ h_step_17229]
  have h_step_8129 : aux_sym_6190 (G (g + 1)) (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine h_step_53332.2.2.1 aux_sym_5432 (g + 1) Unit (fun _ => algebraMap k V.K (d.θ : k))
      ⟨by simp only [aux_sym_5432, Fintype.card_fin]; omega, by simp only [Fintype.card_unit]; omega,
        fun _ => ?_⟩ ?_
    · rw [← alg_hom_eq_lem_341 V d.θ]
      exact aux_sym_10705 (Nat.le_succ g) (aux_sym_2965.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩)
    · intro hind
      exact hind.transcendental () (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap
  have h_step_46573 : aux_sym_6190 (G (g + 1)) (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, h_step_18726⟩ := h_step_8129
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aeval_eq_of_ring_hom_lem_3]
    exact h_step_18726
  obtain ⟨hκ, hdisc, -⟩ := hgen (G (g + 1)) k d.θ d.fld_1915 d.intermediate_field_fld_4 h_step_46573
  obtain ⟨hc1, aux_sym_514⟩ := hcomp (G (g + 1)) k V D d h_step_46573 F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', h_step_43326, h_step_34781, hp, hq, hspec, hyT, h_step_49023, ?_, ?_, hc1, aux_sym_514,
    hκ, hdisc⟩
  · rw [hy']
    exact eq_of_number_field_lem_60 d.aux_sym_163 (numberFieldAlgHomDef_18 V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem aux_le_lem_15 {G G' : ℕ → ℕ} (h_step_35702 : Lift G G') {g a r κ : ℕ} (ha : a ≤ g)
    (hr : 1 ≤ r) (hκ : κ ≤ G (g + 1)) :
    G (G g + κ * r) ≤ G' (g + r) ∧ G (G g) ≤ G' g ∧ G (G g) ≤ G' (g + r) ∧
      G (G (g + 1)) + (a + 1) * G (G (g + 1)) + κ * G (G g + κ * r) + G (G (g + 1)) ≤
        G' (g + r) := by
  have hG := h_step_35702.1
  have hmono : Monotone G := hG.1
  have hlt : ∀ c, c < G c := fun c =>
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (c + 2))) (hG.2 c)
  have hsq : ∀ c, (c + 2) ^ 2 ≤ G c := fun c =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 c)
  have aux_sym_6565 : ∀ j i b, G^[i] b ≤ G^[i + j] b := by
    intro j
    induction j with
    | zero => intro i b; rfl
    | succ j ih =>
      intro i b
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (ih i b).trans (hlt _).le
  have h2 : ∀ c, G (G c) ≤ G' c := fun c => (aux_sym_6565 97 2 c).trans (h_step_35702.2 c)
  have h4 : ∀ c, G (G (G (G c))) ≤ G' c := fun c => (aux_sym_6565 95 4 c).trans (h_step_35702.2 c)
  have aux_sym_10106 : ∀ c, G (G (G (G (G (G c))))) ≤ G' c := fun c => (aux_sym_6565 93 6 c).trans (h_step_35702.2 c)
  set b := g + r with hb
  set A := G (G b) with hA
  have h_step_4260 : G (g + 1) ≤ G b := hmono (by omega)
  have hc1 : G (G (g + 1)) ≤ A := hmono h_step_4260
  have h_step_11398 : b ≤ A := ((hlt b).trans (hlt (G b))).le
  have h_step_18673 : κ ≤ A := hκ.trans (h_step_4260.trans (hlt (G b)).le)
  have h_step_27862 : G g ≤ A := (hmono (by omega : g ≤ b)).trans (hlt (G b)).le
  have h_step_11615 : r ≤ A := (by omega : r ≤ b).trans h_step_11398
  have h_step_2756 : κ * r ≤ A * A := Nat.mul_le_mul h_step_18673 h_step_11615
  have aux_sym_5044 : G g + κ * r ≤ G A := by nlinarith [hsq A]
  have aux_sym_9466 : G (G g + κ * r) ≤ G (G A) := hmono aux_sym_5044
  have h_step_35077 : A ≤ G (G A) := ((hlt A).trans (hlt (G A))).le
  have aux_sym_1810 : 2 * (G (G A) + 2) ^ 2 ≤ G (G (G A)) + G (G (G A)) := by
    nlinarith [hsq (G (G A))]
  refine ⟨aux_sym_9466.trans (h4 b), h2 g, (hmono (hmono (by omega : g ≤ b))).trans (h2 b), ?_⟩
  have t1 : (a + 1) * G (G (g + 1)) ≤ G (G A) * G (G A) :=
    Nat.mul_le_mul ((by omega : a + 1 ≤ b).trans (h_step_11398.trans h_step_35077)) (hc1.trans h_step_35077)
  have t2 : κ * G (G g + κ * r) ≤ G (G A) * G (G A) := Nat.mul_le_mul (h_step_18673.trans h_step_35077) aux_sym_9466
  have aux_sym_9222 : G (G (G A)) + G (G (G A)) ≤ G (G (G (G A))) := by
    nlinarith [hsq (G (G (G A)))]
  have aux_sym_8421 := aux_sym_10106 b
  nlinarith [hc1.trans h_step_35077]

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

private theorem aux_le_lem_1332 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) :
    1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ G g := (aux_le_lem_6682 hG g).trans' (by nlinarith)
  have h' : (g : ℝ) ≤ G g := by exact_mod_cast h
  gcongr

private theorem aux_le_lem_5225 {G : ℕ → ℕ} (g : ℕ) : 1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]

theorem aux_lem_30726 : auxDef_6471 := by
  intro aux_sym_4336 hoff aux_sym_5417 G G' h_step_35702 h_step_53332 hgen hcomp
  refine ⟨fun h_step_43446 => ?_, fun h_step_2673 => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha aux_sym_2965 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_step_43326, h_step_34781, hp, hq, hspec, hyT, h_step_49023, htc, hHs, hc1, aux_sym_514, hκ, hdisc⟩ :=
      mvpoly_finrank_le_of_sheaf_lem aux_sym_4336 hoff aux_sym_5417 h_step_35702.1 h_step_53332 hgen hcomp g d T hD hω ha aux_sym_2965 P hP hy hz hy0
    have aux_sym_8921 : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_step_28070 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨hb1, -, h_step_52102, h_step_34045⟩ := aux_le_lem_15 h_step_35702 ha hr hκ
    rcases h_step_43446 (G g) d.aux_sym_163 _ 1 a (N + 1) f p q h_step_43326 h_step_34781 hp hq F y' hspec with hex | hineq
    · left
      have hex' : aux_sym_6190 (G (G g + finrank ℚ F)) (fun l => y' (auxDef_9682 (T l))) := hex
      rw [show (fun l => y' (auxDef_9682 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine aux_lem_7501 ?_ hex'
      simp only [auxDef_4561]
      rw [← aux_sym_8921]
      exact hb1
    rcases h_step_49023 with hex | hH
    · exact Or.inl (aux_lem_7501 h_step_52102 hex)
    right
    have h_step_54839 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.aux_sym_163.logSumDef_13 y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((G (G g + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at h_step_54839
    have h_step_47574 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast aux_sym_8921.symm
    rw [h_step_47574] at h_step_54839
    have h_step_7688 := aux_le_lem_6431 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_step_28070)
      (by exact_mod_cast hr) (aux_le_lem_1332 h_step_35702.1 g) (aux_le_lem_5225 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_step_54839 hc1 aux_sym_514
    refine h_step_7688.trans ?_
    have h_step_14704 := aux_le_lem_9312 hdisc
    have h_step_6613 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast h_step_34045
    push_cast at h_step_6613
    have h_step_25917 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast h_step_28070
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [aux_sym_8921]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha aux_sym_2965 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_step_43326, h_step_34781, hp, hq, hspec, hyT, h_step_49023, htc, hHs, hc1, aux_sym_514, hκ, -⟩ :=
      mvpoly_finrank_le_of_sheaf_lem aux_sym_4336 hoff aux_sym_5417 h_step_35702.1 h_step_53332 hgen hcomp g d T hD hω ha aux_sym_2965 P hP hy hz hy0
    have aux_sym_8921 : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_step_28070 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨-, hb2, -, h_step_34045⟩ := aux_le_lem_15 h_step_35702 ha hr hκ
    rcases h_step_2673 (G g) d.aux_sym_163 _ 1 a (N + 1) f p q h_step_43326 h_step_34781 hp hq F y' hspec with hex | hineq
    · left
      have hex' : aux_sym_6190 (G (G g)) (fun l => y' (auxDef_9682 (T l))) := hex
      rw [show (fun l => y' (auxDef_9682 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact aux_lem_7501 hb2 hex'
    rcases h_step_49023 with hex | hH
    · exact Or.inl (aux_lem_7501 hb2 hex)
    right
    have h_step_54839 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.aux_sym_163.logSumDef_13 y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((G (G g + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := hineq
    rw [hH, htc, hHs] at h_step_54839
    have h_step_47574 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast aux_sym_8921.symm
    rw [h_step_47574] at h_step_54839
    have h_step_7688 := aux_le_lem_6431 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_step_28070)
      (by exact_mod_cast hr) (aux_le_lem_1332 h_step_35702.1 g) (aux_le_lem_5225 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_step_54839 hc1 aux_sym_514
    refine h_step_7688.trans ?_
    have h_step_6613 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast h_step_34045
    push_cast at h_step_6613
    have hL := log_le_lem_509 F
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [aux_sym_8921]
    rw [← e'] at h_step_7688 ⊢
    beta_reduce
    set c : ℝ := ((G (G (g + 1)) : ℕ) : ℝ)
    set aux_sym_8465 : ℝ := ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have h_step_48548 : 0 ≤ aux_sym_8465 := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hsum : c + (a + 1) * c + (finrank ℚ k : ℝ) * aux_sym_8465 ≤ G' (g + finrank k F) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hsum
      (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : c + (a + 1) * c ≤ (c + (a + 1) * c) * (1 + Real.log |(discr F : ℝ)|) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith

end aux_sym_5167.V.aux_sym_956
