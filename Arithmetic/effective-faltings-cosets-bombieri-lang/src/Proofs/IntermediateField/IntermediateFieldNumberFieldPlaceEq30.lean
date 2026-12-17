module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly110
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe51

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open NumberField MvPolynomial Module aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs340

theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem aeval_eq_of_mvpoly_lem_153 {R L σ : Type} [CommSemiring R] [CommSemiring L] [Algebra R L] {f f' : σ → L}
    (h : ∀ i, f i = f' i) (q : MvPolynomial σ R) : aeval f q = aeval f' q := by
  rw [funext h]

theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]
  exact map_zero z.φ

theorem aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem _)]
  exact map_one z.φ

theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_mul]
  rfl

theorem aux_lem_530 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z (add_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_add]
  rfl

theorem sum_lem_4 {K F ι : Type} [Field K] [Field F] (z : AuxStruct13 K F) (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ z.A) : z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, aux_sym_290 z]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ z.A := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, aux_lem_530 z (hx i (Finset.mem_insert_self i s)) (sum_mem hs),
      ih hs]

theorem aux_sym_10227 {K F σ : Type} [Field K] [Field F] (z : AuxStruct13 K F) (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (μ : MvPolynomial σ ℤ) : aeval x μ ∈ z.A ∧ z.val (aeval x μ) = aeval (fun i => z.val (x i)) μ := by
  let xa : σ → z.A := fun i => ⟨x i, hx i⟩
  have h : aeval x μ = (aeval xa μ : z.A) :=
    (MvPolynomial.comp_aeval_apply (f := xa) (z.A.subtype : z.A →+* K).toIntAlgHom μ).symm
  have hm : aeval x μ ∈ z.A := h ▸ (aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [aux_sym_6400 z hm]
  have h2 : (⟨aeval x μ, hm⟩ : z.A) = aeval xa μ := Subtype.ext h
  rw [h2]
  refine (MvPolynomial.comp_aeval_apply (f := xa) z.φ.toIntAlgHom μ).trans ?_
  exact aeval_eq_of_mvpoly_lem_153 (fun i => (aux_sym_6400 z (hx i)).symm) μ

theorem poly_aeval_eq_lem_22 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A)
    (μ : Polynomial ℤ) : Polynomial.aeval x μ ∈ z.A ∧ z.val (Polynomial.aeval x μ) = Polynomial.aeval (z.val x) μ := by
  let xa : z.A := ⟨x, hx⟩
  have h : Polynomial.aeval x μ = (Polynomial.aeval xa μ : z.A) :=
    Polynomial.aeval_algHom_apply (z.A.subtype : z.A →+* K).toIntAlgHom xa μ
  have hm : Polynomial.aeval x μ ∈ z.A := h ▸ (Polynomial.aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [aux_sym_6400 z hm, aux_sym_6400 z hx]
  have h2 : (⟨Polynomial.aeval x μ, hm⟩ : z.A) = Polynomial.aeval xa μ := Subtype.ext h
  rw [h2]
  exact (Polynomial.aeval_algHom_apply z.φ.toIntAlgHom xa μ).symm

theorem aeval_eq_lem_38 {C σ : Type} [Field C] [CharZero C] (K : IntermediateField ℚ C) (v : σ → K) (μ : MvPolynomial σ ℤ) :
    ((aeval v μ : K) : C) = aeval (fun i => (v i : C)) μ :=
  MvPolynomial.comp_aeval_apply (f := v) (K.val : K →+* C).toIntAlgHom μ

theorem aeval_of_mvpoly_lem_96 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (x : Fin (r + 1) → L) :
    aeval x (AuxNs4389.aux_sym_9076 θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  refine (MvPolynomial.comp_aeval_apply
    (f := fun o : Option (Fin (r + 1)) => o.elim (C θ) (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k))
    (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L).toRingHom.toIntAlgHom q).trans ?_
  refine aeval_eq_of_mvpoly_lem_153 (fun o => ?_) q
  cases o with
  | none => exact aeval_C x θ
  | some l => exact aeval_X x l

theorem aux_le_lem_10257 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) {q₀ q₁ : κ}
    (hq : q₀ ≠ q₁) : max 1 (f (t q₀)) ^ g * max 1 (f (t q₁)) ^ g ≤ prodDef_31 f g t := by
  classical
  have h := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun q => max 1 (f (t q)) ^ g)
    (Finset.subset_univ {q₀, q₁}) (fun i _ => by positivity) (fun i _ _ => one_le_pow₀ (le_max_left _ _))
  rwa [Finset.prod_pair hq] at h

theorem aux_le_lem_8168 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : 0 ≤ prodDef_31 f g t :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem aux_sym_8920 {F σ : Type} [Field F] (f : AbsoluteValue F ℝ) {g : ℕ} (m : σ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ g) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, f (x i) ≤ T) :
    f (∏ i ∈ m.support, x i ^ m i) ≤ T ^ g := by
  rw [map_prod]
  calc ∏ i ∈ m.support, f (x i ^ m i) ≤ ∏ i ∈ m.support, T ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => apply_nonneg f _) fun i _ => by
          rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg f _) (hx i) _
    _ = T ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ g := pow_le_pow_right₀ hT hm

theorem aeval_le_of_place_mvpoly_lem_2 {F σ : Type} [Field F] [NumberField F] (v : InfinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : aux_sym_388 g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, v (x i) ≤ T) :
    v (aeval x q) ≤ 2 ^ g * T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  calc v (∑ m ∈ q.support, algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i)
        ≤ ∑ m ∈ q.support, v (algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i) :=
          AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ) * T ^ g := Finset.sum_le_sum fun m hm => by
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (aux_sym_8920 v.1 m ((le_totalDegree hm).trans hq.1) x hT hx)
          (apply_nonneg v _) (by positivity)
        rw [eq_intCast, InfinitePlace.map_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ = (∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ)) * T ^ g := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 ^ g * T ^ g := mul_le_mul_of_nonneg_right (by exact_mod_cast hq.2) (by positivity)

theorem aeval_le_of_place_mvpoly_lem_4 {F σ : Type} [Field F] [NumberField F] (w : FinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : aux_sym_388 g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, w (x i) ≤ T) :
    w (aeval x q) ≤ T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine AuxNs2516.sum_le_of_place_finset_lem_3 w _ _ (by positivity) fun m hm => ?_
  rw [map_mul]
  calc w (algebraMap ℤ F (q.coeff m)) * w (∏ i ∈ m.support, x i ^ m i) ≤ 1 * T ^ g :=
        mul_le_mul (AuxNs2516.aux_sym_5174 w isIntegral_algebraMap)
          (aux_sym_8920 w.1 m ((le_totalDegree hm).trans hq.1) x hT hx) (apply_nonneg w _) zero_le_one
    _ = T ^ g := one_mul _

end AuxNs340

open AuxNs340

variable (S : AuxNs1802) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem aux_mem_lem_570 {F : Type} [Field F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F)
    (hx : ∀ b, aux_sym_313 (aux_sym_104 θ lam y) b ∈ z.A) (j : Fin N) (l : Fin (S.r + 1)) : aux_sym_296 S θ lam y j l ∈ z.A := by
  by_cases h0 : y (j, l) = 0
  · have h : aux_sym_296 S θ lam y j l = 0 := Subtype.ext h0
    rw [h]
    exact zero_mem _
  · have h := hx (Fintype.equivFin _ (some (.inr (j, l)))).succ
    convert h using 1
    apply Subtype.ext
    simp [aux_sym_313, cardDef_55, auxDef_271, aux_sym_104, aux_sym_296, h0]

theorem mvpoly_aeval_ne_zero_of_intermediate_field_lem_5 (g : ℕ) (hS : S.AuxNs3915 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (aux_sym_6910 : ∀ i, aux_sym_6190 g fun _ : Unit => lam i) {F : Type} [Field F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F)
    (h_step_11789 : intermediateFieldAlgHomDef_3 S θ lam y hθ ∈ z.A) (h_step_7183 : ∀ ia, aux_sym_1582 S θ lam y ia ∈ z.A)
    (q : Option (Fin p × Fin S.ω.g)) :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aux_sym_388 g μ ∧ aeval (fun _ => intermediateFieldOptionDef_2 S θ lam y hθ z q) μ = 0 := by
  obtain ⟨_, hD, -⟩ := hS
  rcases q with _ | ia
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := hD.2.1
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => intermediateFieldAlgHomDef_3 S θ lam y hθ) μ = 0 := by
      apply Subtype.val_injective
      rw [aeval_eq_lem_38 (gen (aux_sym_104 θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (intermediateFieldAlgHomDef_3 S θ lam y hθ)) μ = 0
    rw [← (aux_sym_10227 z _ (fun _ => h_step_11789) μ).2, hc, aux_sym_290]
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := aux_sym_6910 ia
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => aux_sym_1582 S θ lam y ia) μ = 0 := by
      apply Subtype.val_injective
      rw [aeval_eq_lem_38 (gen (aux_sym_104 θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => lam ia) (algebraMap S.E C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (aux_sym_1582 S θ lam y ia)) μ = 0
    rw [← (aux_sym_10227 z _ (fun _ => h_step_7183 ia) μ).2, hc, aux_sym_290]

theorem ne_zero_of_intermediate_field_number_field_lem (g : ℕ) (hS : S.AuxNs3915 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (o : Fin N → Fin (S.r + 1)) (hy : ∀ j, S.ω.auxDef_5983 (o j) (fun l => y (j, l))) {F : Type} [Field F]
    [NumberField F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F) (h_step_11789 : intermediateFieldAlgHomDef_3 S θ lam y hθ ∈ z.A)
    (hx : ∀ b, aux_sym_313 (aux_sym_104 θ lam y) b ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (aux_sym_296 S θ lam y j b) ≠ 0) (l : Fin (S.r + 1)) (hl : l ∈ S.ω.Λ b) :
    z.val (aux_sym_296 S θ lam y j l) ≠ 0 := by
  obtain ⟨_, hD, -⟩ := hS
  have hρ := hD.2.2.2.2.2.2.1
  have hxA : ∀ l, aux_sym_296 S θ lam y j l ∈ z.A := aux_mem_lem_570 S θ lam y z hx j
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb : PowerBasis ℚ S.k := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have aux_sym_5102 : Polynomial.aeval (z.val (intermediateFieldAlgHomDef_3 S θ lam y hθ)) (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval (z.val (intermediateFieldAlgHomDef_3 S θ lam y hθ)) (minpoly ℚ θ) = 0
    obtain ⟨d, hd, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ θ)
    have h_step_43405 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ θ)
    have aux_sym_9943 : Polynomial.aeval (intermediateFieldAlgHomDef_3 S θ lam y hθ)
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 := by
      apply Subtype.val_injective
      have h1 := Polynomial.aeval_algHom_apply ((gen (aux_sym_104 θ lam y)).val : gen (aux_sym_104 θ lam y) →+* C).toIntAlgHom
        (intermediateFieldAlgHomDef_3 S θ lam y hθ) (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      have h2 := Polynomial.aeval_algHom_apply (algebraMap S.k C).toIntAlgHom θ
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      rw [h_step_43405, map_zero] at h2
      exact h1.symm.trans h2
    have hQz := (poly_aeval_eq_lem_22 z h_step_11789
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))).2
    rw [aux_sym_9943, aux_sym_290] at hQz
    have h3 := hQz.symm
    rw [← Polynomial.aeval_map_algebraMap ℚ, hQ, ← algebraMap_smul ℚ d (minpoly ℚ θ), map_smul] at h3
    exact (smul_eq_zero.mp h3).resolve_left (by simpa using nonZeroDivisors.ne_zero hd)
  letI : Algebra S.k F := (pb.lift _ aux_sym_5102).toRingHom.toAlgebra
  have hσ : algebraMap S.k F θ = z.val (intermediateFieldAlgHomDef_3 S θ lam y hθ) := pb.lift_gen _ aux_sym_5102
  have aux_sym_6647 : ∀ i, aeval (fun l => z.val (aux_sym_296 S θ lam y j l)) (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, -, hq⟩ := hρ i
    have aux_sym_6589 := aux_sym_10227 z (fun o : Option (Fin (S.r + 1)) => o.elim (intermediateFieldAlgHomDef_3 S θ lam y hθ) (aux_sym_296 S θ lam y j))
      (by rintro (_ | l); exacts [h_step_11789, hxA l]) q
    have h0 : aeval (fun o : Option (Fin (S.r + 1)) => o.elim (intermediateFieldAlgHomDef_3 S θ lam y hθ) (aux_sym_296 S θ lam y j)) q = 0 := by
      apply Subtype.val_injective
      rw [aeval_eq_lem_38 (gen (aux_sym_104 θ lam y))]
      have h := (hy j).2.2 i
      rw [← hq, aeval_of_mvpoly_lem_96] at h
      refine (aeval_eq_of_mvpoly_lem_153 (fun o => ?_) q).trans h
      cases o <;> rfl
    rw [← hq, aeval_of_mvpoly_lem_96, hσ]
    refine (aeval_eq_of_mvpoly_lem_153 (fun o => ?_) q).trans (aux_sym_6589.2.symm.trans (by rw [h0, aux_sym_290]))
    cases o <;> rfl
  have aux_sym_7472 : InteriorInternal S.ω.Λ (fun l => z.val (aux_sym_296 S θ lam y j l)) := by
    refine ⟨o j, (hy j).1, ?_⟩
    have h1 : aux_sym_296 S θ lam y j (o j) = 1 := Subtype.ext (hy j).2.1
    simp only [h1, aux_lem_319]
    exact one_ne_zero
  exact S.ω.unit F _ aux_sym_6647 aux_sym_7472 b hb l hl

private theorem mvpoly_option_eq_of_intermediate_field_lem (g : ℕ) (hS : S.AuxNs3915 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    {F : Type} [Field F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F)
    (hA : ∀ t ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508, t ∈ z.A) (hx : ∀ b, aux_sym_313 (aux_sym_104 θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (aux_sym_296 S θ lam y j b) ≠ 0) (i : Fin p) (l : Fin (S.r + 1)) :
    ∃ qs : Fin S.ω.g → MvPolynomial (Option (Fin (S.r + 1))) ℤ, (∀ a, aux_sym_388 g (qs a)) ∧
      z.val (intermediateFieldDef_41 S θ lam y hθ j b i l) = ∑ a, intermediateFieldOptionDef_2 S θ lam y hθ z (some (i, a)) *
        aeval (fun o : Option (Fin (S.r + 1)) => o.elim (intermediateFieldOptionDef_2 S θ lam y hθ z none)
          fun m => z.val (aux_sym_296 S θ lam y j m) / z.val (aux_sym_296 S θ lam y j b)) (qs a) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hc : ∀ a, ∃ q, aux_sym_388 g q ∧ AuxNs4389.aux_sym_9076 θ q = S.ω.c a b l :=
    fun a => hD.2.2.2.2.2.2.2 a b l
  choose qs hqs using hc
  refine ⟨qs, fun a => (hqs a).1, ?_⟩
  have hxA : ∀ m, aux_sym_296 S θ lam y j m ∈ z.A := aux_mem_lem_570 S θ lam y z hx j
  have h_step_32148 : ∀ m, aux_sym_2394 S θ lam y j b m 0 ∈ z.A := fun m => hA _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, b, m, 0))))))))
  have h_step_54585 : intermediateFieldAlgHomDef_3 S θ lam y hθ ∈ z.A := hA _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  have h_step_22731 : ∀ ia, aux_sym_1582 S θ lam y ia ∈ z.A := fun ia => hA _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ia))))
  have hpb : aux_sym_296 S θ lam y j b ≠ 0 := fun h => hb (by rw [h, aux_sym_290])
  have h_step_55390 : ∀ m, aux_sym_2394 S θ lam y j b m 0 = aux_sym_296 S θ lam y j m / aux_sym_296 S θ lam y j b := fun m => by
    simp [aux_sym_2394]
  have h_step_55136 : ∀ m, z.val (aux_sym_2394 S θ lam y j b m 0) =
      z.val (aux_sym_296 S θ lam y j m) / z.val (aux_sym_296 S θ lam y j b) := by
    intro m
    refine eq_div_of_mul_eq hb ?_
    rw [← aux_lem_585 z (h_step_32148 m) (hxA b), h_step_55390, div_mul_cancel₀ _ hpb]
  let ex : Option (Fin (S.r + 1)) → gen (aux_sym_104 θ lam y) :=
    fun o => o.elim (intermediateFieldAlgHomDef_3 S θ lam y hθ) fun m => aux_sym_2394 S θ lam y j b m 0
  have h_step_36737 : ∀ o, ex o ∈ z.A := by
    rintro (_ | m)
    exacts [h_step_54585, h_step_32148 m]
  have aux_sym_8526 : intermediateFieldDef_41 S θ lam y hθ j b i l = ∑ a, aux_sym_1582 S θ lam y (i, a) * aeval ex (qs a) := by
    apply Subtype.val_injective
    show ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) = _
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, aeval_eq_lem_38 (gen (aux_sym_104 θ lam y))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (hqs a).2, aeval_of_mvpoly_lem_96]
    refine congrArg₂ (· * ·) rfl (aeval_eq_of_mvpoly_lem_153 (fun o => ?_) _)
    cases o with
    | none => rfl
    | some m => simp [ex, aux_sym_2394, aux_sym_296]
  rw [aux_sym_8526, sum_lem_4 z _ _ fun a _ => mul_mem (h_step_22731 _) (aux_sym_10227 z ex h_step_36737 _).1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aux_lem_585 z (h_step_22731 _) (aux_sym_10227 z ex h_step_36737 _).1, (aux_sym_10227 z ex h_step_36737 _).2]
  refine congrArg₂ (· * ·) rfl (aeval_eq_of_mvpoly_lem_153 (fun o => ?_) _)
  cases o with
  | none => rfl
  | some m => exact h_step_55136 m

theorem le_of_intermediate_field_number_field_lem_3 (g : ℕ) (hS : S.AuxNs3915 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F)
    (hA : ∀ t ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508, t ∈ z.A) (hx : ∀ b, aux_sym_313 (aux_sym_104 θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (aux_sym_296 S θ lam y j b) ≠ 0) (v : InfinitePlace F)
    (aux_sym_8683 : ∀ l, v (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    v (z.val (intermediateFieldDef_41 S θ lam y hθ j b i l)) ≤
      S.ω.g * 2 ^ g * prodDef_31 (fun x => v x) g (intermediateFieldOptionDef_2 S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := mvpoly_option_eq_of_intermediate_field_lem S θ lam y g hS hθ n aux_sym_1508 z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (v (intermediateFieldOptionDef_2 S θ lam y hθ z none)) := le_max_left _ _
  refine (AbsoluteValue.sum_le v.1 _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 2 ^ g * prodDef_31 (fun x => v x) g (intermediateFieldOptionDef_2 S θ lam y hθ z)) fun a _ => ?_).trans (le_of_eq ?_))
  · rw [map_mul]
    refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
      (aeval_le_of_place_mvpoly_lem_2 v (qs a) (hqs a) _ hT ?_) (apply_nonneg v _) (by positivity)).trans ?_
    · rintro (_ | m)
      · exact le_max_right _ _
      · exact (aux_sym_8683 m).trans hT
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (aux_le_lem_10257 (fun x => v x) g _ (Option.some_ne_none _))
        (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem le_of_intermediate_field_number_field_lem (g : ℕ) (hS : S.AuxNs3915 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F)
    (hA : ∀ t ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508, t ∈ z.A) (hx : ∀ b, aux_sym_313 (aux_sym_104 θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (aux_sym_296 S θ lam y j b) ≠ 0) (w : FinitePlace F)
    (aux_sym_8683 : ∀ l, w (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    w (z.val (intermediateFieldDef_41 S θ lam y hθ j b i l)) ≤ prodDef_31 (fun x => w x) g (intermediateFieldOptionDef_2 S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := mvpoly_option_eq_of_intermediate_field_lem S θ lam y g hS hθ n aux_sym_1508 z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (w (intermediateFieldOptionDef_2 S θ lam y hθ z none)) := le_max_left _ _
  refine AuxNs2516.sum_le_of_place_finset_lem_3 w _ _ (aux_le_lem_8168 _ g _) fun a _ => ?_
  rw [map_mul]
  refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
    (aeval_le_of_place_mvpoly_lem_4 w (qs a) (hqs a) _ hT ?_) (apply_nonneg w _) (by positivity)).trans
    (aux_le_lem_10257 (fun x => w x) g _ (Option.some_ne_none _))
  rintro (_ | m)
  · exact le_max_right _ _
  · exact (aux_sym_8683 m).trans hT

end AuxNs3019.AuxNs3294.AuxNs6077
