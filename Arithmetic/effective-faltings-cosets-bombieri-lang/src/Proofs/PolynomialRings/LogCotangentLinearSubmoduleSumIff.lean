module
public import Proofs.ArtinGalois.ArtinGaloisNs1502WittSubspaceMem
public import Proofs.ArtinGalois.ArtinGaloisNs1502PolynomialRingsEq
public import Proofs.MatrixLinear.ArtinGaloisNs1502DetMemMatrix
public import Proofs.ArtinGalois.ArtinGaloisNs1502CombinatoricsGraphEq
public import Proofs.ArtinGalois.ArtinGaloisNs1502ArtinGalois856
public import Proofs.ArtinGalois.LogCotangentLinearArtinGalois1012
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs1502

section Linear
variable {E : Type} [Field E] {g m : ℕ}

def IsSubmoduleSumIffPred (e : Fin m → Fin g → E) (σ : Fin m → Fin g) (i a : Fin g) : E :=
  (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0

theorem submodule_sum_iff_lem_10 (e : Fin m → Fin g → E) (σ : Fin m → Fin g)
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0) (M : Type) [Field M] [Algebra E M] (v : Fin g → M) :
    (∀ i, ∑ a, IsSubmoduleSumIffPred e σ i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  have val_fld_4140 : ∀ i, ∑ a, IsSubmoduleSumIffPred e σ i a • v a = v i - ∑ s, e s i • v (σ s) := by
    intro i
    simp only [IsSubmoduleSumIffPred, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [val_fld_4140, sub_eq_zero]
  constructor
  · intro h
    have core_arithmetic_eq_lem_15176 : v = ∑ s, v (σ s) • fun a => algebraMap E M (e s a) := by
      funext a
      rw [h a]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
    rw [core_arithmetic_eq_lem_15176]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro core_arithmetic_eq_lem_15176
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 core_arithmetic_eq_lem_15176
    have hc : ∀ s', (∑ s, c s • fun a => algebraMap E M (e s a)) (σ s') = c s' := by
      intro s'
      simp [Finset.sum_apply, hδ]
    intro a
    simp only [hc]
    simp [Finset.sum_apply, Algebra.smul_def, mul_comm]

end Linear

theorem sum_mem_lem_2000 {R A M ι : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
    [Module A M] [Module R M] (t : Finset ι) (f : ι → Derivation R A M) (x : A) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

theorem polynomial_rings_mem_lem_182 (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (θ : S.k) (ξ : Fin (S.r + 1) → Ω) {x : Ω}
    (hx : x ∈ gen fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) :
    x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hle : gen (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) ≤
      (IntermediateField.adjoin S.E (Set.range ξ)).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases j with _ | l
    · change algebraMap S.k Ω θ ∈ IntermediateField.adjoin S.E (Set.range ξ)
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact IntermediateField.algebraMap_mem _ _
    · change ξ l ∈ IntermediateField.adjoin S.E (Set.range ξ)
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  exact hle hx

theorem sum_eq_of_submodule_lem_26 {E K : Type} [Field E] [Field K] [Algebra E K] {g m q : ℕ} (f : Fin m → Fin g → E)
    (e' : Fin q → Fin g → E) (σ' : Fin q → Fin g) (hf : ∀ j, f j = ∑ s, f j (σ' s) • e' s) {v : Fin g → K}
    (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span K (Set.range fun j a => algebraMap E K (f j a))) :
    v = ∑ s, v (σ' s) • fun a => algebraMap E K (e' s a) := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    funext a
    have ha := congrArg (algebraMap E K) (congrFun (hf j) a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at ha ⊢
    exact ha
  | zero => simp
  | add x y _ _ hx hy =>
    calc x + y = (∑ s, x (σ' s) • fun a => algebraMap E K (e' s a)) +
          ∑ s, y (σ' s) • fun a => algebraMap E K (e' s a) := congrArg₂ (· + ·) hx hy
      _ = _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    calc c • x = c • ∑ s, x (σ' s) • fun a => algebraMap E K (e' s a) := congrArg _ hx
      _ = _ := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem sum_eq_lem_350 {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {y : σ → K} (hy : IsTranscendenceBasis F y) (b : σ → Derivation F K K)
    (hb : ∀ i j, b i (y j) = if i = j then 1 else 0) (D : Derivation F K K) : D = ∑ i, D (y i) • b i := by
  classical
  ext f
  have h := MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D - ∑ i, D (y i) • b i) (S := Set.range y) (by
    rintro _ ⟨j, rfl⟩
    simp [Finset.sum_apply, hb]) (hy.isAlgebraic_field.isAlgebraic f)
  rw [Derivation.sub_apply, sub_eq_zero] at h
  exact h

theorem polynomial_rings_prop_lem_668 {K : Type} [Field K] [CharZero K] {τ : Type} (y : τ → K) {n : ℕ} (hn : 3 ≤ n)
    {c : K} (hc : c * c = c) : AlgOfSize n y c := by
  refine ⟨X none * X none - X none, fun h => ?_, ?_, by simp [hc]⟩
  · have := congrArg (eval fun _ => (2 : ℤ)) h
    simp at this
  · exact (((mvpoly_poly_inj_le_lem_8 _).mul (mvpoly_poly_inj_le_lem_8 _)).core_arithmetic_prop_lem_12 ((mvpoly_poly_inj_le_lem_8 _).mono (by norm_num))).mono (by omega)

variable (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}

theorem polynomial_rings_eq_lem_1002 (hP : P.ConvexMeasureNs74 ξ) (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (D : Derivation S.E Ω Ω) :
    S.artinGaloisDef_1510 D P = ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o ξ D := by
  funext a
  rw [MatrixLinearNs708.artinGaloisDef_1510, PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a _ hP ho]
  rfl

theorem polynomial_rings_prop_lem_758 (hP : P.ConvexMeasureNs74 ξ) (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω)
    (σ : Fin q → Fin S.ω.g) (he : ∀ s, e s ∈ LinearMap.range (ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o ξ))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_mem_hyp_2074 : ∀ v ∈ LinearMap.range (ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o ξ), v = ∑ s, v (σ s) • e s)
    (D : Derivation S.E Ω Ω) :
    MatrixLinearNs836 (fun D : Derivation S.E Ω Ω => S.artinGaloisDef_1510 D P) D ↔ ∀ s a, D (e s a) = 0 := by
  have hw : (fun D : Derivation S.E Ω Ω => S.artinGaloisDef_1510 D P) = ⇑(ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o ξ) :=
    funext fun D => polynomial_rings_eq_lem_1002 S hP ho D
  rw [hw]
  constructor
  · intro hD s a
    refine ArtinGaloisLinearNs.artin_galois_eq_zero_of_sum_lem_2 he hδ h_mem_hyp_2074 D (fun x hx => ?_) s a
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨s', hs'⟩ := hD U
    exact ⟨s', hs'.symm⟩
  · intro hD U
    obtain ⟨s', hs'⟩ := ArtinGaloisLinearNs.artin_galois_mem_of_sum_lem he h_mem_hyp_2074 D hD (LinearMap.mem_range_self _ U)
    exact ⟨s', hs'.symm⟩

theorem polynomial_rings_eq_lem_198 (hP : P.ConvexMeasureNs74 ξ) (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (D : Derivation S.E Ω Ω)
    (v : Fin S.ω.g → S.E) (core_arithmetic_eq_lem_15176 : S.artinGaloisDef_1510 D P = fun a => algebraMap S.E Ω (v a)) :
    MatrixLinearNs836 (fun D : Derivation S.E Ω Ω => S.artinGaloisDef_1510 D P) D := by
  have hw : (fun D : Derivation S.E Ω Ω => S.artinGaloisDef_1510 D P) = ⇑(ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o ξ) :=
    funext fun D => polynomial_rings_eq_lem_1002 S hP ho D
  rw [hw, ArtinGaloisLinearNs.artin_galois_eq_lem_1200 S.closed ho]
  intro t
  refine ⟨0, funext fun a => ?_⟩
  rw [← polynomial_rings_eq_lem_1002 S hP ho, core_arithmetic_eq_lem_15176, map_zero]
  simp

theorem polynomial_rings_mem_lem_512 (D : Derivation S.E Ω Ω)
    (h : ∀ l, D (ξ l) ∈ IntermediateField.adjoin S.E (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin S.E (Set.range ξ)) : D x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end ArtinGaloisNs1502

open ArtinGaloisNs1502 in
theorem polynomial_rings_eq_lem_5826 : ArtinGaloisNs1502 := by
  classical
  intro hCK G G' matrix_eq_zero_lem_168 h_step_hyp_15982 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hT
  obtain ⟨_, h_step_hyp_12456, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_step_hyp_12456.2.2.2.1
  have h_le_hyp_10964 : S.ω.g ≤ g := h_step_hyp_12456.2.2.2.2.2.1
  have hL : PolynomialRingsNs10.CoreArithmeticNs134 G := h_step_hyp_15982.1
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have h_step_hyp_58680 : Lift G G' := matrix_eq_zero_lem_168.lift
  have hfin : ∀ {x : ℕ} (k : ℕ), x = G^[k] g → k ≤ 99 → x ≤ G' g := fun k hx hk => h_step_hyp_58680.le hx.le hk
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.artin_galois_le_lem_3310 1 g).trans (hG.core_arithmetic_le_lem_2330 hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.core_arithmetic_le_lem_262 k g
  obtain ⟨hch, h_eq_hyp_4096, -, log_height_finrank_log_le_lem_8⟩ := hP
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_step_hyp_5246 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := artin_galois_prop_lem_856 hT
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := h_step_hyp_5246.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have h_mem_hyp_4090 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_mem_hyp_1318 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.witt_subspace_le_lem_236 g; omega
  obtain ⟨b, hb⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (K := Ω) hT
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ AlgOfSize (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine artin_galois_mem_of_card_lem_6 hL hy₁ (g := G g) (mvpoly_poly_ideal_exists_lem_42 1 le_rfl (by omega)) K0 (fun s => h_mem_hyp_1318 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (h_mem_hyp_1318 l) ((log_height_finrank_log_le_lem_8 l).mono (hG.core_arithmetic_le_lem_36 g).le)
    show b t (ξ s) ∈ K0 ∧ AlgOfSize (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, polynomial_rings_prop_lem_668 _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, polynomial_rings_prop_lem_668 _ hg3 (mul_zero 0)⟩
  let polynomial_rings_eq_lem_2610 := ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o ξ
  have h_step_hyp_54974 : ∀ D, S.artinGaloisDef_1510 D P = polynomial_rings_eq_lem_2610 D := polynomial_rings_eq_lem_1002 S h_eq_hyp_4096 hch
  have hV₁ : ∀ (t : T) a, S.artinGaloisDef_1510 (b t) P a ∈ K0 ∧
      AlgOfSize (G^[2] (G (G g))) (fun t : T => ξ t) (S.artinGaloisDef_1510 (b t) P a) := by
    intro t a
    have h := artin_galois_prop_lem_1474 hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 h_mem_hyp_4090 o ξ
      (fun l => ⟨h_mem_hyp_1318 l, (log_height_finrank_log_le_lem_8 l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [h_step_hyp_54974]
    exact h
  have h_step_hyp_60088 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D => sum_eq_lem_350 hT (fun t => b t) hb D
  have hrange : LinearMap.range polynomial_rings_eq_lem_2610 = Submodule.span Ω (Set.range fun (t : T) a => S.artinGaloisDef_1510 (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [h_step_hyp_60088 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_step_hyp_54974]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [h_step_hyp_54974]⟩
  obtain ⟨q, e, σ, he, hδ, mvpoly_poly_submodule_exists_lem_6⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (LinearMap.range polynomial_rings_eq_lem_2610)
  obtain ⟨hc, hY⟩ := matrix_linear_prop_of_submodule_card_lem_4 hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.artinGaloisDef_1510 (b t) P a) (mvpoly_poly_ideal_exists_lem_42 4 (by norm_num) (by omega)) hV₁ e σ
    (fun s => by rw [← hrange]; exact he s) hδ (fun v core_arithmetic_eq_lem_15176 => mvpoly_poly_submodule_exists_lem_6 v (by rw [hrange]; exact core_arithmetic_eq_lem_15176))
  obtain ⟨A, T', h_step_hyp_59430, hcard, hB, halg⟩ :=
    card_exists_lem_58 (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T h_step_hyp_5246
  let a := A.card
  let h_step_hyp_15846 : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen h_step_hyp_15846 = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range h_step_hyp_15846) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have h_step_hyp_4280 : ∀ s a', IsAlgebraic (gen h_step_hyp_15846) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have h_step_hyp_14332 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (h_step_hyp_15846 i) = 0) → ∀ s a', D (e s a') = 0 := by
    intro D hD s a'
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D.restrictScalars ℚ) (S := Set.range h_step_hyp_15846)
      (by rintro _ ⟨i, rfl⟩; exact hD i) (h_step_hyp_4280 s a')
  have h_scheme_eq_hyp_10 : ∀ D : Derivation S.E Ω Ω,
      MatrixLinearNs836 (fun D : Derivation S.E Ω Ω => S.artinGaloisDef_1510 D P) D ↔ ∀ i, D (h_step_hyp_15846 i) = 0 := by
    intro D
    rw [polynomial_rings_prop_lem_758 S h_eq_hyp_4096 hch e σ he hδ mvpoly_poly_submodule_exists_lem_6 D]
    exact ⟨fun h i => h _ _, h_step_hyp_14332 D⟩
  have h_step_hyp_63364 : ∀ x : S.E, algebraMap S.E Ω x ∈ (algebraicClosure (gen h_step_hyp_15846) Ω).toSubfield := by
    intro x
    show algebraMap S.E Ω x ∈ algebraicClosure (gen h_step_hyp_15846) Ω
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.tower_top (gen h_step_hyp_15846) (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic x))
  let C : IntermediateField S.E Ω := (algebraicClosure (gen h_step_hyp_15846) Ω).toSubfield.toIntermediateField h_step_hyp_63364
  have h_step_hyp_25626 : ∀ x, x ∈ C ↔ IsAlgebraic (gen h_step_hyp_15846) x := fun x => mem_algebraicClosure_iff
  let u : Fin a → C := fun i => ⟨h_step_hyp_15846 i, (h_step_hyp_25626 _).2 (isAlgebraic_algebraMap
    (⟨h_step_hyp_15846 i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen h_step_hyp_15846))⟩
  have hB' : IsTranscendenceBasis ℚ (Sum.elim h_step_hyp_15846 fun t : T' => ξ t) := by
    have := hB.comp_equiv (Equiv.sumCongr A.equivFin.symm (Equiv.refl T'))
    convert this using 1
    funext x
    cases x <;> rfl
  let y₂ : Fin a ⊕ T' → Ω := Sum.elim h_step_hyp_15846 fun t : T' => ξ t
  have hy₂ : AlgebraicIndependent ℚ y₂ := hB'.1
  have h_card_hyp_156 : a + Fintype.card T' = Fintype.card T := by simpa [Fintype.card_coe] using hcard
  have h_card_hyp_174 : Fintype.card (Fin a ⊕ T') ≤ S.r + 1 := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_step_hyp_40568 : ∀ l, AlgOfSize (G (G^[7] g)) y₂ (ξ l) := by
    intro l
    refine (hL.2.2.1 : PolynomialRingsNs10.WittSubspaceStruct6 G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin a ⊕ T')) (fun o => o.elim (ξ l) y₂) ⟨mvpoly_poly_ideal_exists_lem_42 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]
      exact mvpoly_poly_ideal_exists_lem_42 7 (by norm_num) (by omega)
    · rintro (_ | i | t)
      · exact (log_height_finrank_log_le_lem_8 l).mono (hgk 7)
      · exact (hY _ _).2
      · exact (log_height_finrank_log_le_lem_8 t).mono (hgk 7)
    · intro h
      haveI := hB'.isAlgebraic
      exact ((hy₂.option_iff_transcendental (ξ l)).1 h) (Algebra.IsAlgebraic.isAlgebraic (ξ l))
  obtain ⟨β, hβ⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := ℚ) (K := Ω) hB'
  have h_step_hyp_9710 : ∀ j (c : S.E), β j (algebraMap S.E Ω c) = 0 := fun j c =>
    MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 (β j)
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
  choose b₂ hb₂ using fun j => MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := S.E) (K := Ω) (β j) (h_step_hyp_9710 j)
  have h_step_hyp_23382 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (h_step_hyp_15846 i) = 0) → D = ∑ t : T', D (ξ t) • b₂ (Sum.inr t) := by
    intro D hD
    have h := sum_eq_lem_350 hB' (fun j => β j) hβ (D.restrictScalars ℚ)
    ext x
    have hx : D x = ∑ j, D (y₂ j) * β j x := by
      have := congrArg (fun D' : Derivation ℚ Ω Ω => D' x) h
      simpa only [sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul, Derivation.coe_restrictScalars]
        using this
    rw [Fintype.sum_sum_type] at hx
    simp only [y₂, Sum.elim_inl, Sum.elim_inr, hD, zero_mul, Finset.sum_const_zero, zero_add] at hx
    rw [sum_mem_lem_2000]
    simp only [Derivation.smul_apply, smul_eq_mul, hb₂]
    exact hx
  have h_step_hyp_42570 : ∀ j j', b₂ j (y₂ j') = if j = j' then 1 else 0 := fun j j' => (hb₂ j _).trans (hβ j j')
  have h_mem_hyp_1688 : ∀ j, y₂ j ∈ K0 := by
    rintro (i | t)
    · exact (hY _ _).1
    · exact h_mem_hyp_1318 _
  let n₂ := G (G^[7] g)
  have h_le_hyp_2880 : g ≤ n₂ := hgk 8
  have h_le_hyp_14808 : 3 ≤ n₂ := hg3.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 8) (by norm_num) le_rfl)
  have hd₂ : ∀ (t : T') l, b₂ (Sum.inr t) (ξ l) ∈ K0 ∧ AlgOfSize (G n₂) y₂ (b₂ (Sum.inr t) (ξ l)) := by
    intro t l
    rw [hb₂]
    refine artin_galois_mem_of_card_lem_6 hL hy₂ (g := n₂) (h_card_hyp_174.trans (by omega)) K0 h_mem_hyp_1688 (β (Sum.inr t))
      (fun j => ?_) (h_mem_hyp_1318 l) (h_step_hyp_40568 l)
    rw [hβ]
    split_ifs
    · exact ⟨one_mem _, polynomial_rings_prop_lem_668 _ h_le_hyp_14808 (mul_one 1)⟩
    · exact ⟨zero_mem _, polynomial_rings_prop_lem_668 _ h_le_hyp_14808 (mul_zero 0)⟩
  have h_le_hyp_14878 : Fintype.card T' ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin] at h_card_hyp_174
    omega
  have hV₂ : ∀ (t : T') a, S.artinGaloisDef_1510 (b₂ (Sum.inr t)) P a ∈ K0 ∧
      AlgOfSize (G^[2] (G n₂)) y₂ (S.artinGaloisDef_1510 (b₂ (Sum.inr t)) P a) := by
    intro t a
    have h := artin_galois_prop_lem_1474 hL hG S hS hy₂ (m := G n₂) (h_le_hyp_2880.trans (hG.core_arithmetic_le_lem_36 _).le) K0 h_mem_hyp_4090 o ξ
      (fun l => ⟨h_mem_hyp_1318 l, (h_step_hyp_40568 l).mono (hG.core_arithmetic_le_lem_36 _).le⟩) (b₂ (Sum.inr t)) (hd₂ t) a
    rw [h_step_hyp_54974]
    exact h
  let K' := IntermediateField.adjoin S.E (Set.range ξ)
  have h_mem_hyp_2320 : ∀ x ∈ K0, x ∈ K' := fun x hx => polynomial_rings_mem_lem_182 S θ ξ hx
  have hpres : ∀ D : Derivation S.E Ω Ω, (∀ l, D (ξ l) ∈ K0) → ∀ x ∈ K', D x ∈ K' :=
    fun D h x hx => polynomial_rings_mem_lem_512 S D (fun l => h_mem_hyp_2320 _ (h l)) hx
  obtain ⟨supp_coeff_eq_lem_2, f, hfv, h_submodule_hyp_8⟩ := artin_galois_prop_lem_812 hCK S hch h_eq_hyp_4096 e σ (fun s => by
      obtain ⟨c, h_le_hyp_15204, hce⟩ := hc s
      refine ⟨∑ t, c t • b t, hpres _ (fun l => ?_), ?_⟩
      · rw [sum_mem_lem_2000]
        simp only [Derivation.smul_apply, smul_eq_mul]
        exact sum_mem fun t _ => mul_mem (h_le_hyp_15204 t) (hd t l).1
      · rw [h_step_hyp_54974, map_sum, hce]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]
        congr 1
        funext a'
        simp only [h_step_hyp_54974])
    (fun D => by rw [h_step_hyp_54974]; exact mvpoly_poly_submodule_exists_lem_6 _ (LinearMap.mem_range_self _ _))
  have h_step_hyp_28234 : ∀ (t : T') i, b₂ (Sum.inr t) (h_step_hyp_15846 i) = 0 := by
    intro t i
    have := h_step_hyp_42570 (Sum.inr t) (Sum.inl i)
    simpa [y₂] using this
  have h_step_hyp_57532 : ∀ t : T', S.artinGaloisDef_1510 (b₂ (Sum.inr t)) P ∈
      Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) :=
    fun t => h_submodule_hyp_8 _ (hpres _ fun l => (hd₂ t l).1) (h_step_hyp_14332 _ (h_step_hyp_28234 t))
  let IsPolynomialRingsEqPred490 : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D : Derivation S.E Ω Ω, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E Ω (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [h_step_hyp_54974, map_add, ← h_step_hyp_54974, ← h_step_hyp_54974, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by rw [h_step_hyp_54974, map_zero]; funext a; simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E Ω c • D, ?_⟩
        rw [h_step_hyp_54974, map_smul, ← h_step_hyp_54974, hD]
        funext a
        simp [Algebra.smul_def] }
  obtain ⟨q', e', σ', h_step_hyp_18106, prop_fld_1140, h_step_hyp_37802⟩ := MatrixLinearNs1930.submodule_exists_lem_8 IsPolynomialRingsEqPred490
  have hconst : ∀ (D : Derivation S.E Ω Ω) (v : Fin S.ω.g → S.E),
      S.artinGaloisDef_1510 D P = (fun a => algebraMap S.E Ω (v a)) → ∀ i, D (h_step_hyp_15846 i) = 0 :=
    fun D v core_arithmetic_eq_lem_15176 => (h_scheme_eq_hyp_10 D).1 (polynomial_rings_eq_lem_198 S h_eq_hyp_4096 hch D v core_arithmetic_eq_lem_15176)
  have h_step_hyp_14982 : ∀ s, (fun a => algebraMap S.E Ω (e' s a)) ∈
      Submodule.span Ω (Set.range fun (t : T') a => S.artinGaloisDef_1510 (b₂ (Sum.inr t)) P a) := by
    intro s
    obtain ⟨D, hD⟩ := h_step_hyp_18106 s
    rw [← hD, h_step_hyp_23382 D (hconst D _ hD), h_step_hyp_54974, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_step_hyp_54974]⟩)
  have h_step_hyp_39310 : ∀ s s', (fun a => algebraMap S.E Ω (e' s a)) (σ' s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [prop_fld_1140]
    split_ifs <;> simp
  have h_eq_hyp_322 : ∀ v ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) :=
    fun v core_arithmetic_eq_lem_15176 => sum_eq_of_submodule_lem_26 f e' σ' (fun j => h_step_hyp_37802 (f j) (hfv j)) core_arithmetic_eq_lem_15176
  have h_submodule_mem_hyp_2 : ∀ v ∈ Submodule.span Ω (Set.range fun (t : T') a => S.artinGaloisDef_1510 (b₂ (Sum.inr t)) P a),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) := fun v core_arithmetic_eq_lem_15176 =>
    h_eq_hyp_322 v (Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact h_step_hyp_57532 t) core_arithmetic_eq_lem_15176)
  obtain ⟨-, h_exp_le_hyp_114⟩ := matrix_linear_prop_of_submodule_card_lem_4 hL hG hy₂ (m := G^[2] (G n₂)) K0
    (fun (t : T') a => S.artinGaloisDef_1510 (b₂ (Sum.inr t)) P a) (h_le_hyp_14878.trans (hgk 11)) hV₂
    (fun s a => algebraMap S.E Ω (e' s a)) σ' h_step_hyp_14982 h_step_hyp_39310 h_submodule_mem_hyp_2
  have h_inj_hyp_160 : Function.Injective σ' := by
    intro s s' h
    by_contra coeff_ne_zero_of_val_lem
    have := prop_fld_1140 s s'
    rw [← h, prop_fld_1140 s s, if_pos rfl, if_neg coeff_ne_zero_of_val_lem] at this
    exact one_ne_zero this
  have hq' : q' ≤ S.ω.g := by simpa using Fintype.card_le_of_injective σ' h_inj_hyp_160
  let m₃ := G^[3] (G^[2] (G n₂))
  have h_le_hyp_2046 : g + 14 ≤ m₃ := hG.artin_galois_le_lem_3310 14 g
  let h_mvpoly_poly_hyp_138 : Fin S.ω.g → Fin S.ω.g → MvPolynomial (Fin q' × Fin S.ω.g) ℤ := fun i c =>
    MvPolynomial.C (if c = i then 1 else 0) - ∑ s, if c = σ' s then X (s, i) else 0
  have h_step_hyp_22016 : ∀ i c, Bounded2 m₃ (h_mvpoly_poly_hyp_138 i c) := by
    intro i c
    have h1 := Bounded2.core_arithmetic_prop_lem_8 Finset.univ
      (fun s => if c = σ' s then (X (s, i) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) else 0) (g := 1)
      (fun s _ => by split_ifs; exacts [mvpoly_poly_inj_le_lem_8 _, mvpoly_poly_le_lem_90 1])
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h0 : Bounded2 (1 + q') (MvPolynomial.C (if c = i then (1 : ℤ) else 0) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) :=
      mvpoly_poly_tot_deg_le_lem_60 _ (by split_ifs <;> simp [Nat.one_le_two_pow])
    exact (h0.core_arithmetic_prop_lem_12 h1).mono (by omega)
  have h_step_hyp_53886 : ∀ i c, algebraMap S.E Ω (IsSubmoduleSumIffPred e' σ' i c) =
      aeval (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2)) (h_mvpoly_poly_hyp_138 i c) := by
    intro i c
    simp [h_mvpoly_poly_hyp_138, IsSubmoduleSumIffPred, apply_ite, mul_ite]
  have h_step_hyp_4402 : ∀ i c, algebraMap S.E Ω (IsSubmoduleSumIffPred e' σ' i c) ∈ K0 := by
    intro i c
    rw [h_step_hyp_53886]
    exact witt_subspace_mem_of_mvpoly_poly_lem_80 K0 (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2))
      (fun p => (h_exp_le_hyp_114 p.1 p.2).1) (h_mvpoly_poly_hyp_138 i c)
  have h_step_hyp_34818 : ∀ i c, AlgOfSize (G m₃) y₂ (algebraMap S.E Ω (IsSubmoduleSumIffPred e' σ' i c)) := by
    intro i c
    refine ((hL.2.1 : PolynomialRingsNs10.WittSubspaceNs60 G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } m₃
      (Fin q' × Fin S.ω.g)).1 (fun p => algebraMap S.E Ω (e' p.1 p.2)) (algebraMap S.E Ω (IsSubmoduleSumIffPred e' σ' i c))
      (fun p => (h_exp_le_hyp_114 p.1 p.2).2)
      ⟨h_mvpoly_poly_hyp_138 i c, 1, h_step_hyp_22016 i c, mvpoly_poly_eq_lem_34 _, by simp, by rw [map_one, one_mul, h_step_hyp_53886]⟩
  have hW : ∀ {τ : Type} [Fintype τ] (y : τ → Ω) (m : ℕ), g ≤ m → (∀ l, AlgOfSize m y (ξ l)) → ∀ j, AlgOfSize m y (W j) := by
    intro τ _ y m hm hξ j
    rcases j with _ | l
    · exact (MatrixLinearNs708.polynomial_rings_prop_lem_1626 S hS y).mono hm
    · exact hξ l
  have h_card_hyp_112 : Fintype.card (Option (Fin (S.r + 1))) ≤ g + 1 := by simp; omega
  have hquot : ∀ i, QuotOfSize (G (G^[7] g)) W (h_step_hyp_15846 i) := fun i =>
    (hL.2.2.2.2.1 : PolynomialRingsNs10.Quot G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin (S.r + 1))) W (h_step_hyp_15846 i)
      ⟨mvpoly_poly_ideal_exists_lem_42 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), mvpoly_poly_ideal_exists_lem_42 7 (by norm_num) h_card_hyp_112,
        hW _ _ (hgk 7) fun l => (log_height_finrank_log_le_lem_8 l).mono (hgk 7)⟩ (hY _ _).2 (hY _ _).1
  have h_card_hyp_84 : Fintype.card (Fin a ⊕ T') ≤ G m₃ := by
    have : Fintype.card (Fin a ⊕ T') ≤ g := by omega
    exact this.trans (hgk 15)
  have h_step_hyp_41356 : ∀ i c, Exceptional (G (G m₃)) (fun _ : Unit => IsSubmoduleSumIffPred e' σ' i c) := by
    intro i c
    obtain ⟨H, hH, h_step_hyp_60686, h_step_hyp_24646⟩ := (hL.2.2.1 : PolynomialRingsNs10.WittSubspaceStruct6 G)
      { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃) Unit
      (fun _ => algebraMap S.E Ω (IsSubmoduleSumIffPred e' σ' i c))
      ⟨h_card_hyp_84, by simp; exact (hgk 15).trans' (by omega), fun _ => h_step_hyp_34818 i c⟩
      (fun h => (algebraicIndependent_unique_type_iff.1 h)
        (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω)
          (Algebra.IsAlgebraic.isAlgebraic (IsSubmoduleSumIffPred e' σ' i c))))
    refine ⟨H, hH, h_step_hyp_60686, (algebraMap S.E Ω).injective ?_⟩
    rw [map_zero, ← h_step_hyp_24646, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_step_hyp_23976 : ∀ i c, QuotOfSize (G (G m₃)) W (algebraMap S.E Ω (IsSubmoduleSumIffPred e' σ' i c)) := fun i c =>
    (hL.2.2.2.2.1 : PolynomialRingsNs10.Quot G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃)
      (Option (Fin (S.r + 1))) W _
      ⟨h_card_hyp_84, h_card_hyp_112.trans (((by omega : g + 1 ≤ g + 14).trans h_le_hyp_2046).trans (hG.core_arithmetic_le_lem_36 _).le), hW _ _ (hgk 15)
        fun l => (h_step_hyp_40568 l).mono (hG.core_arithmetic_le_lem_2330 (i := 8) (j := 15) (by norm_num) le_rfl)⟩
      (h_step_hyp_34818 i c) (h_step_hyp_4402 i c)
  have h_eq_hyp_6982 : G (G^[7] g) ≤ G' g := hfin 8 rfl (by norm_num)
  have h_step_hyp_24770 : G (G m₃) ≤ G' g := hfin 16 rfl (by norm_num)
  have h_step_hyp_40406 : a + S.ω.g + S.r + 1 ≤ G' g := by
    have ha : a ≤ g := by omega
    have h1 : a + S.ω.g ≤ G^[1] g := hG.log_le_lem_14 (i := 0) ha h_le_hyp_10964
    have h2 : (a + S.ω.g) + (S.r + 1) ≤ G^[2] g := hG.log_le_lem_14 (i := 1) h1 ((hr.trans (hgk 1)))
    have := hfin 2 rfl (by norm_num) |>.trans' h2
    omega
  refine ⟨C, ⟨MatrixLinearNs708.PolynomialRingsNs1844.mk a u T' S.ω.g (IsSubmoduleSumIffPred e' σ') hch h_eq_hyp_4096 h_step_hyp_40406 hB' ?_
    (fun l => (h_step_hyp_40568 l).mono h_eq_hyp_6982) (fun i => (hquot i).mono h_eq_hyp_6982)
    (fun i b => ⟨(h_step_hyp_41356 i b).mono h_step_hyp_24770, (h_step_hyp_23976 i b).mono h_step_hyp_24770⟩) h_scheme_eq_hyp_10 ?_ ?_⟩⟩
  · intro x
    constructor
    · rintro ⟨c, rfl⟩
      exact (h_step_hyp_25626 _).1 c.2
    · intro hx
      exact ⟨⟨x, (h_step_hyp_25626 x).2 hx⟩, rfl⟩
  · intro D
    constructor
    · intro hD i
      have h1 : S.artinGaloisDef_1510 D P ∈
          Submodule.span Ω (Set.range fun (t : T') a => S.artinGaloisDef_1510 (b₂ (Sum.inr t)) P a) := by
        rw [h_step_hyp_23382 D hD, h_step_hyp_54974, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_step_hyp_54974]⟩)
      have h2 : S.artinGaloisDef_1510 D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (e' j a)) := by
        rw [h_submodule_mem_hyp_2 _ h1]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      exact (submodule_sum_iff_lem_10 e' σ' prop_fld_1140 Ω _).2 h2 i
    · intro h
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1
        ((submodule_sum_iff_lem_10 e' σ' prop_fld_1140 Ω (S.artinGaloisDef_1510 D P)).1 h)
      choose CoreArithmeticNs3580 hDs using fun s => (h_step_hyp_18106 s : ∃ D : Derivation S.E Ω Ω, _)
      have h0 : polynomial_rings_eq_lem_2610 (D - ∑ s, c s • CoreArithmeticNs3580 s) = 0 := by
        have h1 : polynomial_rings_eq_lem_2610 D = ∑ s, c s • polynomial_rings_eq_lem_2610 (CoreArithmeticNs3580 s) := by
          rw [← h_step_hyp_54974 D, ← hc']
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← h_step_hyp_54974 (CoreArithmeticNs3580 s), hDs s]
        rw [map_sub, map_sum, h1]
        simp only [map_smul, sub_self]
      have h_deriv_hyp_28 : S.artinGaloisDef_1510 (D - ∑ s, c s • CoreArithmeticNs3580 s) P = fun a => algebraMap S.E Ω ((0 : Fin S.ω.g → S.E) a) := by
        rw [h_step_hyp_54974, h0]
        funext a
        simp
      intro i
      have hi := hconst _ _ h_deriv_hyp_28 i
      rw [Derivation.sub_apply, sum_mem_lem_2000] at hi
      simp only [Derivation.smul_apply, smul_eq_mul, fun s => hconst _ _ (hDs s) i, mul_zero,
        Finset.sum_const_zero, sub_zero] at hi
      exact hi
  · intro v
    have h1 := submodule_sum_iff_lem_10 e' σ' prop_fld_1140 S.E v
    simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1]
    constructor
    · intro core_arithmetic_eq_lem_15176
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact h_step_hyp_18106 s) : Submodule.span S.E (Set.range e') ≤ IsPolynomialRingsEqPred490) core_arithmetic_eq_lem_15176
    · intro core_arithmetic_eq_lem_15176
      rw [h_step_hyp_37802 v core_arithmetic_eq_lem_15176]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end Corollaries.LogCotangent
