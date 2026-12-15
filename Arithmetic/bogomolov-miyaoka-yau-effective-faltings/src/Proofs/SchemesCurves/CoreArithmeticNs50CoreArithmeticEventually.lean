import Proofs.MatrixLinear.CoreArithmeticNs50CoreArithmeticExists
import Proofs.SchemesCurves.SchemeCoreArithmeticNs2976

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs50

open CoreArithmeticNs3662 DynamicalSetting Scheme IsLocalRing
open scoped Classical TensorProduct

section

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V : ValuationSubring K} {x : K}

theorem core_arithmetic_eventually_lem_10 (h : Scheme.WittSubspaceWeightNs2 Q V) {c : Q} : residue Q c = 0 ↔ algebraMap E K c ∈ V.nonunits := by
  rw [residue_eq_zero_iff, schemes_curves_iff_of_scheme_lem_2 h, ValuationSubring.coe_mem_nonunits_iff]

theorem artin_galois_eq_lem_202 (h : Scheme.WittSubspaceWeightNs2 Q V) {c d : Q} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) : residue Q c = residue Q d := by
  rw [← sub_eq_zero, ← map_sub, core_arithmetic_eventually_lem_10 h, AddSubgroupClass.coe_sub, map_sub]
  exact sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k

theorem SchemesCurvesNs516.up {A B : Set E} (h : SchemesCurvesNs516 A B) {S : Subring K} (hA : ∀ a ∈ A, algebraMap E K a ∈ V)
    (hB : ∀ a ∈ B, algebraMap E K a ∈ V) (hS : IsSaturated V S) (k : ∀ a ∈ B, algebraMap E K a ∈ S) :
    ∀ a ∈ A, algebraMap E K a ∈ S := fun a ha => by
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := h (V.comap (algebraMap E K)) hA hB a ha
  replace s2 : algebraMap E K s ∉ V.nonunits := mt (schemes_curves_iff_of_scheme_lem_2 fun _ => Iff.rfl).1 s2
  have := mul_mem (hS _ (k s s1) s2) (k _ witt_subspace_eq_lem_2272)
  rwa [map_mul, inv_mul_cancel_left₀ (schemes_curves_ne_zero_lem_118 s2).1] at this

def flat (V : ValuationSubring K) (D : Derivation E K K) : Subring K where
  carrier := {z | z ∈ V ∧ D z ∈ V.nonunits}
  mul_mem' a b := ⟨mul_mem a.1 b.1, D.leibniz _ _ ▸ add_mem (coeff_exists_lem_14 a.1 b.2) (coeff_exists_lem_14 b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, map_add D _ _ ▸ add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' a := ⟨neg_mem a.1, map_neg D _ ▸ neg_mem a.2⟩

theorem schemes_curves_eq_lem_3148 (D : Derivation E K K) : IsSaturated V (flat V D) := fun s a b =>
  ⟨(schemes_curves_ne_zero_lem_118 b).2, D.leibniz_inv s ▸ coeff_exists_lem_14 (neg_mem (pow_mem (schemes_curves_ne_zero_lem_118 b).2 2)) a.2⟩

end

structure ArtinGaloisNs1088 {F K₀ : Type} (K : Type) [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K]
    {O : ValuationSubring F} {n : ℕ} (B : Fin n → Subalgebra O K₀) (Q : ValuationSubring ArtinGaloisStruct462) where
  i : Fin n
  P : Place ArtinGaloisStruct462 K
  π : B i →+* Q
  h : ∀ b : B i, algebraMap K₀ K b - algebraMap ArtinGaloisStruct462 K (π b) ∈ P.R.nonunits

theorem matrix_linear_prop_of_matrix_lem : IsArtinGaloisEqPred580 := by
  intro hS hL mvpolyPolyDef_720 sc F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι n B θ δ S N G g hG hg r i e he coeff_ne_zero_of_val_lem
  replace mvpolyPolyDef_720 := fun j => mvpolyPolyDef_720 F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  replace sc := fun j => sc F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  have IsCoreArithmeticEqPred2272 := ((core_arithmetic_eq_lem_304 hS hL).val_fld_4454 F K₀ hK K X d hadj hx hd 2).1
  let φ := algebraMap K₀ K
  let c := algebraMap ArtinGaloisStruct462 K
  let A (j : Fin n) := ring K (B j : Set K₀) Q
  have absDef_436 : ∀ a, φ (algebraMap F K₀ a) = c (algebraMap F ArtinGaloisStruct462 a) := fun a =>
    (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans (IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K a)
  have coreArithmeticDef_2210 : ∀ j, ∀ b ∈ B j, φ b ∈ A j := fun j b k => Subring.subset_closure (.inl ⟨b, k, rfl⟩)
  have mQ : ∀ j, ∀ a ∈ Q, c a ∈ A j := fun j b k => Subring.subset_closure (.inr ⟨b, k, rfl⟩)
  have le : ∀ j (T : Subring K), (∀ b ∈ B j, φ b ∈ T) → (∀ a ∈ Q, c a ∈ T) → A j ≤ T := fun j T a b =>
    Subring.closure_le.2 (Set.union_subset (fun _ ⟨x, k, e⟩ => e ▸ a x k) fun _ ⟨x, k, e⟩ => e ▸ b x k)
  have matrixLinearDef_184 : ∀ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 Q W → Scheme.WittSubspaceWeightNs2 O (W.comap φ) := fun W h a =>
    (show φ _ ∈ W ↔ _ from absDef_436 a ▸ h _).trans (hQ a)
  have cm : ∀ (W : ValuationSubring K) a, φ a ∈ W.nonunits ↔ a ∈ (W.comap φ).nonunits := fun W a =>
    schemes_curves_iff_of_scheme_lem_2 fun _ => Iff.rfl
  have t0 : ∀ j, φ (θ j) ≠ 0 := fun j => (map_ne_zero φ).2 (S.patch j).ne
  have IsAbsExistsPred210 : ∀ i j (W : ValuationSubring K) T, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → IsSaturated W T → A j ≤ T → A i ≤ T :=
    fun i j W T a b s k => le i T ((S.IsAbsExistsPred210 i j).1.up (fun x l => a (coreArithmeticDef_2210 i x l)) (fun x l => b (coreArithmeticDef_2210 j x l)) s
      fun x l => k (coreArithmeticDef_2210 j x l)) fun x l => k (mQ j x l)
  have ratio : ∀ i j (W : ValuationSubring K), (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → φ (θ i) / φ (θ j) ∈ W :=
    fun i j W a b => map_div₀ φ _ _ ▸ (S.IsAbsExistsPred210 i j).2 (W.comap φ) (fun x l => a (coreArithmeticDef_2210 i x l)) fun x l => b (coreArithmeticDef_2210 j x l)
  have deriv_sum_eq_of_coeff_lem : ∀ j (b : B j), X.D (φ b) / φ (θ j) = φ (δ j b) := fun j b => by rw [S.deriv_sum_eq_of_coeff_lem, map_div₀, hd]
  have gen : ∀ j (P : Place ArtinGaloisStruct462 K), (A j : Set K) ⊆ P.R → (∃ b : B j, φ (δ j b) ∉ P.R.nonunits) ∧
      P.nat_deg_exists_lem (φ (θ j)) = -X.K P := fun j P h => by
    have o : SmoothCurve.Over F (P.R.comap φ) := fun a => show φ _ ∈ P.R from absDef_436 a ▸ P.prop_fld_770 _
    have h' : (B j : Set K₀) ⊆ P.R.comap φ := fun x l => h (coreArithmeticDef_2210 j x l)
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := S.gen j _ o h'
    rw [← cm, map_div₀, ← hd] at polynomial_rings_eq_lem_4406
    refine ⟨⟨⟨b, mvpoly_poly_eq_lem_1986⟩, deriv_sum_eq_of_coeff_lem j _ ▸ polynomial_rings_eq_lem_4406⟩, ?_⟩
    obtain ⟨z, D, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := polynomial_rings_exists_lem_18 hL X P
    have sp := SchemesCurvesOrdNs.submodule_mem_lem_4 hS hK hadj
    have := (hS.val_fld_90 F K₀ ArtinGaloisStruct462 K hK SchemesCurvesOrdNs.schemes_curves_eq_lem_2382 hadj).1
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := SchemesCurvesOrdNs.artin_galois_ne_zero_lem (F := F) hL sp X hx P (fun k => P.ne_top (eq_top_iff.2 fun a _ =>
      Submodule.span_induction (fun _ ⟨x, e⟩ => e ▸ (k.ge trivial : x ∈ P.R.comap φ)) (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun a y _ l => Algebra.smul_def a y ▸ mul_mem (P.prop_fld_770 a) l) (sp a))) matrix_linear_mem_lem_1776 D matrix_linear_ne_zero_lem_38
    have l : φ _ ∈ P.R := (S.patch j).loc _ o h' y core_arithmetic_le_lem_1694
    rw [map_div₀, ← hd, matrix_linear_mem_lem_616, hL.val_fld_892, P.matrix_linear_iff_lem_570 (div_ne_zero (mul_ne_zero polynomialRingsDef_754 y2) (t0 j)),
      P.sum_prod_ne_zero_lem_10 hL.val_eq_lem_308 (mul_ne_zero polynomialRingsDef_754 y2) (t0 j), hL.val_eq_lem_308 _ _ _ _ _ polynomialRingsDef_754 y2] at l
    rw [matrix_linear_mem_lem_616, mul_comm, mul_div_assoc] at polynomial_rings_eq_lem_4406
    have := mt (coeff_exists_lem_14 (SchemesCurvesOrdNs.core_arithmetic_mem_lem_152 hL P matrix_linear_mem_lem_1776 D matrix_linear_ne_zero_lem_38 _ (h' mvpoly_poly_eq_lem_1986))) polynomial_rings_eq_lem_4406
    rw [← matrix_linear_eq_lem_7612 hL, P.matrix_linear_iff_lem_570 (div_ne_zero polynomialRingsDef_754 (t0 j)), P.sum_prod_ne_zero_lem_10 hL.val_eq_lem_308 polynomialRingsDef_754 (t0 j)] at this
    omega
  let _ : Algebra O Q := ι.toAlgebra
  have h_step_hyp_2298 : ∀ j (a : O), φ (algebraMap O (B j) a) = c (ι a) := fun j a => (absDef_436 a).trans (congrArg c (hι a).symm)
  let μ (j : Fin n) : Q ⊗[O] B j →ₐ[O] K := Algebra.TensorProduct.productMap
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
    { φ.comp (B j).val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
  have h_step_hyp_53848 : ∀ j (a : Q) (b : B j), μ j (a ⊗ₜ b) = c a * φ b := fun _ _ _ => rfl
  have h_inj_hyp_46 : ∀ j, Function.Injective (μ j) := fun j => (injective_iff_map_eq_zero _).2 fun τ h => by
    obtain ⟨k, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq τ
    simpa [TensorProduct.smul_tmul'] using (sc j).2 _ (TensorProduct.mk O Q (B j) 1).toAddMonoidHom
      (fun a b => (TensorProduct.tmul_smul a 1 b).trans (algebraMap_smul Q a _).symm) k a b
      (by simpa only [map_sum, h_step_hyp_53848, Algebra.smul_def] using h)
  have μs : ∀ j, ∀ a ∈ A j, ∃ τ, μ j τ = a := fun j => le j (μ j).toRingHom.range
    (fun b k => ⟨1 ⊗ₜ ⟨b, k⟩, by simpa using h_step_hyp_53848 j 1 ⟨b, k⟩⟩) fun a k => ⟨⟨a, k⟩ ⊗ₜ 1, by simpa using h_step_hyp_53848 j ⟨a, k⟩ 1⟩
  choose V hV using fun P : Place ArtinGaloisStruct462 K => schemes_curves_eq_lem_1230 Q P.prop_fld_770 fun a k =>
    ⟨_, (matrix_linear_eq_lem_7612 hL ..).1 (P.matrix_linear_prop_lem_254 hL.val_fld_4816 ((hL.val_fld_892 ..).1 k))⟩
  have on : ∀ p : ArtinGaloisNs1088 K B Q, (A p.i : Set K) ⊆ V p.P := fun p => le p.i (V p.P).toSubring
    (fun b k => ((hV _).mem _).2 ⟨_, (p.π _).2, p.h ⟨b, k⟩⟩) fun a => ((hV _).InjSurjStruct a).2
  have val_fld_6358 := fun (p : ArtinGaloisNs1088 K B Q) b => matrix_linear_eventually_of_submodule_lem (hV _).le (p.h b)
  have pt : ∀ j (e : B j →+* ResidueField Q), (∀ a, e (algebraMap O _ a) = residue Q (ι a)) → ∃ P π h,
      ∀ b, residue Q ((⟨j, P, π, h⟩ : ArtinGaloisNs1088 K B Q).π b) = e b := fun j e k =>
    have ⟨P, π, h⟩ := mvpolyPolyDef_720 j e k
    ⟨P, π, fun b => (h b).2.1 ▸ (matrix_linear_eq_lem_7612 hL ..).1 (P.matrix_linear_prop_lem_254 hL.val_fld_4816 (h b).1), fun b => (h b).2.2⟩
  choose P π hπ hr using fun l => pt (i l) (e l) (he l).1
  have statement_type_bridge : ∀ p p' : ArtinGaloisNs1088 K B Q, (∃ j, A j ≤ sum_ne_zero_of_abs_lem Q (V p.P) (V p'.P)) → (A p.i : Set K) ⊆ V p'.P ∧
      ∀ b : B p.i, φ b - c (p.π b) ∈ (V p'.P).nonunits := fun p p' ⟨j, k⟩ =>
    have l := IsAbsExistsPred210 p.i j _ _ (on p) (fun x l => (k l).1) (schemes_curves_eq_of_scheme_lem_964 (hV _).InjSurjStruct (hV _).InjSurjStruct) k
    ⟨fun x k => (l k).2.1, fun b => have ⟨_, _, _, _, u, v⟩ := l (coreArithmeticDef_2210 _ b b.2)
      move (hV _).InjSurjStruct (hV _).InjSurjStruct (val_fld_6358 p b) u v⟩
  by_contra dep
  obtain ⟨κ, _, p, a, IsMatrixLePred24, rel, ⟨q₀, unit⟩, node⟩ := IsCoreArithmeticExistsPred22 (fun (p : ArtinGaloisNs1088 K B Q) j => p.π (g p.i j))
    (fun p p' => ∃ j, A j ≤ sum_ne_zero_of_abs_lem Q (V p.P) (V p'.P)) (fun p p' k => ⟨k.imp fun j k x l =>
      have ⟨a, b, c, d, e, f⟩ := k l; ⟨b, a, c, d, f, e⟩, by
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := statement_type_bridge p p' k
      have u0 := ratio _ _ _ (on p') linear_recurrence_eq_lem_486
      obtain ⟨-, -, u, u1, core_arithmetic_eq_lem_20322, -⟩ := (hV _).sum_ne_zero_of_abs_lem u0
      refine ⟨residue Q (⟨u, u1⟩ * ⟨u, u1⟩), fun j => (artin_galois_eq_lem_202 (hV _).InjSurjStruct (linear_recurrence_eq_lem_500 _) ?_).trans (map_mul _ _ _)⟩
      convert schemes_curves_mem_lem_252 (mul_mem u0 u0) (on p' (coreArithmeticDef_2210 _ _ (g _ j).2)) (schemes_curves_mem_lem_252 u0 u0 core_arithmetic_eq_lem_20322 core_arithmetic_eq_lem_20322) (val_fld_6358 p' _) using 2
      · have := t0 p'.i
        simp only [hg, map_div₀, map_pow]
        field_simp
      · simp⟩) (fun a j ha => by
      have := (SchemesCurvesNs104 F O hO).1
      have lo : ∀ x ∈ maximalIdeal O, ι x ∈ maximalIdeal Q := fun x n =>
        Q.coe_mem_nonunits_iff.1 (hι x ▸ (schemes_curves_iff_of_scheme_lem_2 hQ).2 (O.coe_mem_nonunits_iff.2 n))
      have : IsLocalHom (algebraMap O Q) := ⟨fun x k => by_contra fun n => lo x n k⟩
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      have h_eq_hyp_8246 : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
      obtain ⟨i, hi⟩ : ∃ i, ∀ u ∈ maximalIdeal Q, ¬u ⊗ₜ[O] (1 : B i) ∣ ∑ l, a l ⊗ₜ[O] g i l := by
        by_contra! h
        choose u u1 core_arithmetic_eq_lem_20322 using h
        obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.finite_range u))).principal
        obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := MatrixLinearNs668.ideal_prime_eq_zero_lem hϖ.maximalIdeal_eq (Submodule.span_le.2 (Set.range_subset_iff.2 u1)
          (core_arithmetic_eq_lem_15176.ge (Submodule.mem_span_singleton_self v))) a j ha
        have h1 := (hG.2.2 fun l => y l / ϖ).2 (fun i => ?_) j
        · refine hϖ.not_isUnit (isUnit_of_mul_isUnit_right (x := ⟨_, h1⟩) ?_)
          rwa [show (⟨_, h1⟩ * ϖ : O) = y j from Subtype.ext (div_mul_cancel₀ _ h_eq_hyp_8246)]
        obtain ⟨b, hb⟩ := y2 (B i) (g i) (Ideal.mem_span_singleton.2 ((map_dvd Algebra.TensorProduct.includeLeftRingHom
          (Ideal.mem_span_singleton.1 (core_arithmetic_eq_lem_15176.le (Submodule.subset_span ⟨i, rfl⟩)))).trans (core_arithmetic_eq_lem_20322 i)))
        have h2 : ∑ l, (y l : F) • (g i l : K₀) = (ϖ : F) • (b : K₀) := (map_sum (B i).val _ _).symm.trans
          (congrArg (B i).val hb)
        have h3 : (∑ l, ((y l : F) / ϖ) • G l) / θ i ^ 2 = b := by
          rw [← inv_smul_smul₀ h_eq_hyp_8246 (b : K₀), ← h2, Finset.smul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_div_assoc, div_eq_inv_mul, hg]
        exact h3 ▸ b.2
      obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (B i).toSubring)
        (.span {algebraMap O (B i) ϖ}) fun k => hi _ (lo ϖ hϖ.not_isUnit) (IsUnit.dvd (by
          have : IsUnit (algebraMap O (B i) ϖ) := Ideal.span_singleton_eq_top.1 k
          have := this.map (Algebra.TensorProduct.includeRight (R := O) (A := Q))
          rwa [AlgHom.commutes] at this))
      have h0 : μ i (∑ l, a l ⊗ₜ[O] g i l) ∈ A i := by
        rw [map_sum]
        exact sum_mem fun l _ => mul_mem (mQ i _ (a l).2) (coreArithmeticDef_2210 i _ (g i l).2)
      obtain ⟨k, linear_recurrence_eq_lem_486, ⟨ε, h_eq_hyp_8616, h_eq_hyp_6226⟩, -⟩ := (sc i).1 ⟨W, fun x => ⟨fun l => by_contra fun n => by
          have n' := O.inv_mem_nonunits_iff.2 (.inr n)
          obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (hϖ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
            (a := ⟨_, O.nonunits_subset n'⟩)).1 n'))
          have := coeff_exists_lem_14 (mul_mem l (abelianHeightsDef_260 ((B i).algebraMap_mem y))) (complexAnalyticDef_38 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
          change algebraMap F K₀ x * algebraMap F K₀ y * algebraMap F K₀ ϖ ∈ _ at this
          rw [mul_assoc, ← map_mul, ← map_mul, show (y : F) * ϖ = x⁻¹ from congrArg Subtype.val e,
            mul_inv_cancel₀ fun e : x = 0 => n (e ▸ zero_mem O), map_one] at this
          exact schemes_curves_eq_lem_2942 this, fun l => abelianHeightsDef_260 ((B i).algebraMap_mem ⟨x, l⟩)⟩, abelianHeightsDef_260⟩ _
        (fun k => hi 0 (zero_mem _) (by rw [h_inj_hyp_46 i (k.trans (map_zero _).symm)]; exact dvd_zero _)) fun P h => (hL.val_fld_892 ..).1
          (le i P.R.toSubring (fun b k => (hL.val_fld_892 ..).2 (h b k)) (fun a _ => P.prop_fld_770 a) h0)
      have hk : k ∈ Q := by_contra fun n => by
        have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
        obtain ⟨τ, e⟩ := μs i _ linear_recurrence_eq_lem_486
        refine hi ⟨_, Q.nonunits_subset n'⟩ (Q.coe_mem_nonunits_iff.1 n') ⟨τ, h_inj_hyp_46 i ?_⟩
        rw [map_mul, h_step_hyp_53848, e, OneMemClass.coe_one, map_one, mul_one, ← Algebra.smul_def,
          inv_smul_smul₀ fun e : k = 0 => n (e ▸ zero_mem Q)]
      let ψ : B i →+* A i := (φ.comp (B i).val.toRingHom).codRestrict _ fun b => coreArithmeticDef_2210 i b b.2
      obtain ⟨P, π, h, hr⟩ := pt i (ε.comp ψ) fun a =>
        (congrArg ε (Subtype.ext (h_step_hyp_2298 i a))).trans (h_eq_hyp_8616 _ (mQ i _ (ι a).2))
      refine ⟨⟨i, P, π, h⟩, (residue_ne_zero_iff_isUnit _).1 fun z => h_eq_hyp_6226 ?_⟩
      rw [show (⟨_, linear_recurrence_eq_lem_486⟩ : A i) = ⟨_, mQ i k hk⟩ * ∑ l, ⟨_, mQ i _ (a l).2⟩ * ψ (g i l) from Subtype.ext (by
        simp [Algebra.smul_def, h_step_hyp_53848, ψ, c]), map_mul, map_sum]
      refine mul_eq_zero_of_right _ (.trans ?_ z)
      simp only [map_sum, map_mul, hr, c, h_eq_hyp_8616, RingHom.comp_apply])
    (fun l => ⟨i l, P l, π l, hπ l⟩) (fun l l' k => coeff_ne_zero_of_val_lem l l' fun b => by
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := statement_type_bridge ⟨_, _, _, hπ l⟩ ⟨_, _, _, hπ l'⟩ k
      obtain ⟨o, o'⟩ := And.intro (on ⟨_, _, _, hπ l'⟩) (val_fld_6358 ⟨_, _, _, hπ l'⟩)
      obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := (S.IsAbsExistsPred210 (i l) (i l')).1 ((V (P l')).comap φ) (fun x k => linear_recurrence_eq_lem_486 (coreArithmeticDef_2210 _ x k))
        (fun x k => o (coreArithmeticDef_2210 _ x k)) b b.2
      refine ⟨⟨s, s1⟩, ⟨_, witt_subspace_eq_lem_2272⟩, fun z => s2 ((cm ..).1 ((schemes_curves_iff_lem_200 (o' ⟨s, s1⟩)).2
        ((core_arithmetic_eventually_lem_10 (hV _).InjSurjStruct).1 ((hr ..).trans z)))), rfl, ?_⟩
      rw [← hr, ← hr, ← hr, ← map_mul]
      refine artin_galois_eq_lem_202 (hV _).InjSurjStruct ?_ (o' _)
      simpa using schemes_curves_mem_lem_252 (o (coreArithmeticDef_2210 _ s s1)) (linear_recurrence_eq_lem_486 (coreArithmeticDef_2210 _ _ b.2)) (o' ⟨s, s1⟩) (linear_recurrence_eq_lem_500 b)) (by simpa only [← hr] using dep)
  have h_eq_hyp_798 := fun q => (on (p q)).trans (hV _).le
  obtain ⟨f, f1, f2⟩ := combinatoricsGraphDef_72 hL (P := fun q => (p q).P) (fun q q' k => IsMatrixLePred24 q q' ⟨_, fun x l =>
      (show (p q).P = (p q').P from k) ▸ (hV _).sum_ne_zero_of_abs_lem (on (p q) l)⟩) (fun q => t0 (p q).i) (fun q => (gen _ _ (h_eq_hyp_798 q)).2)
    (fun q => a q) (G := fun j => φ (G j)) (fun q j => (p q).π (g _ j)) (IsCoreArithmeticEqPred2272 ▸ Submodule.span_le.2 fun _ ⟨y, k, e⟩ => by
      obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hG.2.1 y).1 k)
      rw [← e, map_sum]
      refine sum_mem fun j _ => ?_
      rw [Algebra.smul_def, map_mul, absDef_436, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (fun q j => by simpa only [hg, map_div₀, map_pow] using (p q).h (g _ j)) fun j => by
      simpa using congrArg Q.subtype (congrFun rel j)
  have coreArithmeticDef_2112 : ∀ i j z, f * φ (θ j) * z = φ (θ j) / φ (θ i) * (f * φ (θ i) * z) := fun i j z => by
    have := t0 i
    field_simp
  refine matrix_linear_prop_of_mvpoly_poly_lem_14 (Q := Q) (fun k => hO (eq_top_iff.2 fun a _ => (hQ a).1 (k.ge trivial))) A (fun j => φ (θ j)) f
    (fun q => (p q).P.R) (fun q => V (p q).P) q₀ _ t0 (fun j => ?_) (fun q => hV _) (on _)
    (fun j q q' k => IsMatrixLePred24 q q' ⟨j, k⟩) (fun W k => (S.cover _ (matrixLinearDef_184 W k)).imp fun j l =>
      le j W.toSubring l fun a => (k a).2) IsAbsExistsPred210 (fun j W abelianHeightsDef_260 complexAnalyticDef_38 => ?_) (fun j ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 => ?_)
    (fun j q k z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => ?_) fun k s s1 s2 witt_subspace_eq_lem_2272 => ?_
  · obtain ⟨s, hs⟩ := (B j).fg_iff_finiteType.2 (S.patch j).fin
    refine ⟨φ '' s, s.finite_toSet.image _, le_antisymm (le j _ (fun b k => ?_) fun a k =>
      Subring.subset_closure (.inr ⟨a, k, rfl⟩)) (Subring.closure_mono (Set.union_subset_union_left _
        (Set.image_mono (hs ▸ Algebra.subset_adjoin))))⟩
    refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 (hs.ge k)))
    rintro a (⟨a, rfl⟩ | k)
    exacts [Subring.subset_closure (.inr ⟨_, (ι a).2, (h_step_hyp_2298 j a).symm⟩), Subring.subset_closure (.inl ⟨a, k, rfl⟩)]
  · obtain ⟨w, s, Z, s1, s2, witt_subspace_eq_lem_2272⟩ := S.core_arithmetic_eq_lem_17060 _ (matrixLinearDef_184 W abelianHeightsDef_260)
    refine ⟨w, φ s, φ '' Z, ?_⟩
    simp only [← map_pow, ← map_div₀, cm]
    exact ⟨fun j => coreArithmeticDef_2210 j _ (s1 j).1, (witt_subspace_eq_lem_2272 _ j fun x k => complexAnalyticDef_38 (coreArithmeticDef_2210 j x k)).1 s2, fun k => le j _ ((s1 j).2.up
      (fun x k => complexAnalyticDef_38 (coreArithmeticDef_2210 j x k)) s2 (schemes_curves_eq_of_scheme_lem_964 abelianHeightsDef_260 abelianHeightsDef_260) fun x l => k ⟨x, l, rfl⟩) fun a l =>
        ⟨(abelianHeightsDef_260 a).2 l, (abelianHeightsDef_260 a).2 l, a, l, by simp [c]⟩, fun j U k l _ ⟨x, y, e⟩ =>
          e ▸ (witt_subspace_eq_lem_2272 _ j fun x l => k (coreArithmeticDef_2210 j x l)).2 l y⟩
  · obtain ⟨k, linear_recurrence_eq_lem_486, -, U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (sc j).1 ⟨_, matrixLinearDef_184 W abelianHeightsDef_260, fun x k => complexAnalyticDef_38 (coreArithmeticDef_2210 j x k)⟩ _ matrix_linear_mem_lem_616 fun P h => by
      have h' : (A j : Set K) ⊆ P.R := le j P.R.toSubring (fun b k => (hL.val_fld_892 ..).2 (h b k)) fun a _ => P.prop_fld_770 a
      rw [← hL.val_fld_892]
      by_cases k : P ∈ Set.range fun q => (p q).P
      · obtain ⟨q, rfl⟩ := k
        exact coreArithmeticDef_2112 _ j z ▸ mul_mem (ratio _ _ _ h' (h_eq_hyp_798 q)) ((core_arithmetic_eq_zero_lem_372 (f2 q z (matrix_linear_ne_zero_lem_38 q h'))).2 (mul_mem ((p q).P.prop_fld_770 _)
          (artin_galois_mem_lem_154 hL (t0 _) (gen _ _ (h_eq_hyp_798 q)).2 (h' matrix_linear_mem_lem_1776))))
      · exact mul_mem ((hL.val_fld_892 ..).2 (add_neg_cancel (X.K P) ▸ P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (f1 P k) (.inr (gen j P h').2.ge)))
          (h' matrix_linear_mem_lem_1776)
    rw [Algebra.smul_def, ← mul_assoc] at linear_recurrence_eq_lem_486 wittMvpolyPolyDef_84
    exact ⟨k, linear_recurrence_eq_lem_486, U, u1, le j U.toSubring core_arithmetic_eq_lem_20322 fun a => (u1 a).2, wittMvpolyPolyDef_84, fun l =>
      have ⟨_, _, a, a1, a2, _⟩ := l (coreArithmeticDef_2210 j b mvpoly_poly_eq_lem_1986); polynomial_rings_eq_lem_4406 a a1 a2⟩
  · have e : ∀ z, ((c (a q) / φ (θ (p q).i)) • X.D) z = c (a q) * (X.D z / φ (θ (p q).i)) := fun z => by
      rw [Derivation.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine coreArithmeticDef_2112 _ j z ▸ coeff_exists_lem_14 (ratio _ _ _ k (on _)) ((schemes_curves_iff_lem_200 (matrix_linear_eventually_of_submodule_lem (hV _).le (f2 q z matrix_linear_ne_zero_lem_38))).2 (e z ▸
      (IsAbsExistsPred210 j _ _ _ k (on (p q)) (schemes_curves_eq_lem_3148 _) (le _ _ (fun b l => ⟨on _ (coreArithmeticDef_2210 _ b l), ?_⟩) fun a l =>
        ⟨on _ (mQ _ a l), by simp [c]⟩) matrix_linear_mem_lem_1776).2))
    rw [e, deriv_sum_eq_of_coeff_lem _ ⟨b, l⟩]
    rcases node q with h | ⟨l', h⟩
    · exact mul_comm (φ _) _ ▸ coeff_exists_lem_14 (on _ (coreArithmeticDef_2210 _ _ (δ _ _).2))
        ((core_arithmetic_eventually_lem_10 (hV _).InjSurjStruct).1 ((residue_eq_zero_iff _).2 h))
    · refine coeff_exists_lem_14 (k (mQ j _ (a q).2)) ((schemes_curves_iff_lem_200 (val_fld_6358 _ _)).2 ((core_arithmetic_eventually_lem_10 (hV _).InjSurjStruct).1 ?_))
      generalize (⟨b, l⟩ : B (p q).i) = b
      revert b
      exact h ▸ fun b => (hr l' _).trans ((he l').2 b)
  · specialize f2 q₀
    specialize h_eq_hyp_798 q₀
    generalize p q₀ = p at *
    have eq : ∀ {x u v}, x - c u ∈ p.P.R.nonunits → x - c v ∈ p.P.R.nonunits → u = v := fun {x u v} k l =>
      sub_eq_zero.1 (polynomial_rings_eq_zero_lem_8 p.P.prop_fld_770 (map_sub c u v ▸ sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k))
    let π : B p.i →ₐ[O] Q := { p.π with
      commutes' := fun a => Subtype.ext (eq (p.h _) (by rw [h_step_hyp_2298]; exact sub_self (c (ι a)) ▸ zero_mem _)) }
    let ρ := Algebra.TensorProduct.productMap (.id O Q) π
    have hρ : ∀ τ, μ p.i τ - c (ρ τ) ∈ p.P.R.nonunits := fun τ => by
      induction τ with
      | tmul a b => simpa [h_step_hyp_53848, ρ, mul_sub, c, φ, π] using coeff_exists_lem_14 (p.P.prop_fld_770 a) (p.h b)
      | add a b k l => simpa [add_sub_add_comm] using add_mem k l
    obtain ⟨σ, σ1, σ2⟩ := ((hV _).mem s).1 (on p s1)
    choose τ hτ using fun b : B p.i => μs _ _ (witt_subspace_eq_lem_2272 _ (sub_mem (coreArithmeticDef_2210 _ b b.2) (mQ _ _ (p.π b).2)) (p.h b))
    refine polynomial_rings_eq_lem_18 (schemes_curves_mem_lem_232 (mt (Q.coe_mem_nonunits_iff).1 (not_not.2 unit)) (mt ((schemes_curves_iff_lem_200 (matrix_linear_eventually_of_submodule_lem (hV _).le σ2)).trans
      (schemes_curves_iff_of_scheme_lem_2 (hV _).InjSurjStruct)).2 s2)) (S.bound p.i Q p.π _ (fun b => ρ (τ b)) ((gen _ _ h_eq_hyp_798).1.imp fun b k l =>
        k (by simpa [l] using p.h (δ _ b))) (fun b => eq (hρ _) ?_) fun M _ _ D h h0 b b' => ?_)
    · have := f2 _ (p.h b)
      rw [map_sub, X.D.map_algebraMap, sub_zero, deriv_sum_eq_of_coeff_lem] at this
      convert coeff_exists_lem_14 (p.P.prop_fld_770 k) (add_mem (coeff_exists_lem_14 (h_eq_hyp_798 s1) this) (coeff_exists_lem_14 (p.P.prop_fld_770 (a q₀))
        (schemes_curves_mem_lem_252 (h_eq_hyp_798 s1) (h_eq_hyp_798 (coreArithmeticDef_2210 _ _ (δ _ b).2)) σ2 (p.h _)))) using 1
      simp only [hτ, map_mul, c, φ]
      ring
    · obtain ⟨L, l⟩ := polynomialRingsDef_18 π D h fun a => h0 _ ⟨a, rfl⟩
      refine (l _ _).symm.trans ((congrArg L (h_inj_hyp_46 _ ?_)).trans (l _ _))
      simp only [map_mul, map_sub, h_step_hyp_53848, hτ, OneMemClass.coe_one, map_one]
      change _ * (_ - c (p.π _) * _) = _ * (_ - c (p.π _) * _)
      ring

end Arithmetic2.Parshin.CoreArithmeticNs50
