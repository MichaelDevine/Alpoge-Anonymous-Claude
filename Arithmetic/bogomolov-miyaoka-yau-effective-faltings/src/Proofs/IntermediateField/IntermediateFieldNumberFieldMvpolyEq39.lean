module
public import Proofs.NumberField.NumberFieldMvpolyAlgHom13
public import Proofs.NumberField.NumberFieldMvpolyAlgHom12
public import Proofs.NumberField.NumberFieldMvpolyRingHomLe4
public import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.MvPolynomial.MvpolyMatrixDetEq37
import Proofs.Norm.NormMod3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

variable {r : ℕ}

section Values
variable {K F : Type} [Field K] [Field F] (φ : aux_sym_5167.V.AuxStruct13 K F)

private theorem aux_eq_lem_4002 [CharZero K] [CharZero F] (q : ℚ) (hq : (q : K) ∈ φ.A) :
    φ.val (q : K) = q := by
  have hd : ((q.den : ℤ) : K) ∈ φ.A := intCast_mem φ.A _
  have hnum : ((q.den : ℤ) : K) * (q : K) = (q.num : K) := by
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hmul : ((q.den : ℤ) : F) * φ.val (q : K) = q.num := by
    rw [← φ.aux_eq_lem_60 (q.den : ℤ), ← φ.aux_lem_585 hd hq, hnum, φ.aux_eq_lem_60]
  have hden : ((q.den : ℤ) : F) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply mul_left_cancel₀ hden
  rw [hmul, Int.cast_natCast, Rat.cast_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

private theorem poly_aeval_eq_lem_9 [CharZero K] [CharZero F] (hq : ∀ q : ℚ, (q : K) ∈ φ.A)
    {a : K} (ha : a ∈ φ.A) (P : Polynomial ℚ) :
    Polynomial.aeval a P ∈ φ.A ∧ φ.val (Polynomial.aeval a P) = Polynomial.aeval (φ.val a) P := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [φ.aux_lem_530 hp.1 hp'.1, hp.2, hp'.2]⟩
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, eq_ratCast]
    exact ⟨mul_mem (hq c) (pow_mem ha n),
      by rw [φ.aux_lem_585 (hq c) (pow_mem ha n), aux_eq_lem_4002 φ c (hq c), φ.aux_lem_531 ha]⟩

end Values

section Field

private theorem of_mvpoly_aeval_lem_10 {K : Type} [Field K] [CharZero K] {μ : MvPolynomial Unit ℤ}
    (hμ : μ ≠ 0) {t : K} (ht : aeval (fun _ => t) μ = 0) : IsAlgebraic ℚ t := by
  have key : (Polynomial.aeval t).comp (uniqueAlgEquiv ℤ Unit).toAlgHom = aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun _ => by simp
  have aux_sym_5944 : IsAlgebraic ℤ t := ⟨uniqueAlgEquiv ℤ Unit μ,
    fun h => hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm)), by
    rw [← ht, ← key]; rfl⟩
  exact aux_sym_5944.extendScalars (IsFractionRing.injective ℤ ℚ)

private theorem poly_aeval_eq_zero_of_number_field_lem {k K F σ : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Field F] [CharZero F] [Algebra k F] (θ : k) (w : σ → K) (x : σ → F)
    (hspec : AuxNs3351 w x) (i : σ) (hx : x i = algebraMap k F θ)
    (halg : IsAlgebraic ℚ (w i)) : Polynomial.aeval (w i) (minpoly ℚ θ) = 0 := by
  have hint : IsIntegral ℚ (w i) := halg.isIntegral
  obtain ⟨b, h_step_43635, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  set h_step_48591 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  have h0 : Polynomial.aeval (w i) h_step_48591 = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ (w i))
  have hw : aeval w (Polynomial.aeval (X i : MvPolynomial σ ℤ) h_step_48591) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, h0]
  have hF : Polynomial.aeval (algebraMap k F θ) h_step_48591 = 0 := by
    have := hspec _ hw
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, hx] at this
  have hQ : Polynomial.aeval (algebraMap k F θ) (minpoly ℚ (w i)) = 0 := by
    have h1 : Polynomial.aeval (algebraMap k F θ) (h_step_48591.map (algebraMap ℤ ℚ)) = 0 := by
      rwa [Polynomial.aeval_map_algebraMap]
    rw [hb] at h1
    have aux_sym_989 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero h_step_43635)
    rw [← IsScalarTower.algebraMap_smul ℚ b, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left aux_sym_989
  have h_step_54337 : Polynomial.aeval θ (minpoly ℚ (w i)) = 0 := by
    apply (algebraMap k F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hQ
  rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h_step_54337 (minpoly.monic hint)]
  exact minpoly.aeval ℚ (w i)

private theorem alg_hom_eq_lem_17 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {t : K} (ht : Polynomial.aeval t (minpoly ℚ θ) = 0) :
    ∃ ψ : k →ₐ[ℚ] K, ψ θ = t := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : minpoly ℚ pb.gen = minpoly ℚ θ := by simp [pb, IntermediateField.minpoly_gen]
  let e : k ≃ₐ[ℚ] IntermediateField.adjoin ℚ {θ} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)
  have ht' : Polynomial.aeval t (minpoly ℚ pb.gen) = 0 := by rw [hgen]; exact ht
  refine ⟨(pb.lift t ht').comp e.toAlgHom, ?_⟩
  have he : e θ = pb.gen := Subtype.ext rfl
  change pb.lift t ht' (e θ) = t
  rw [he, PowerBasis.lift_gen]

private theorem mvpoly_matrix_ne_zero_of_finset_lem_3 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : mvpolyFinsetAevalDef_14 T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro aux_sym_6395
  obtain ⟨v, aux_sym_6589, h_step_54861⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_step_54861 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply aux_sym_6589
  funext j
  simpa [V, j.2] using congrFun hV j.1

end Field

theorem mvpoly_aeval_eq_zero_of_intermediate_field_lem_3 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G)
    (hlift : Field.AuxNs5184) (hgen : Field.AuxNs6622) (htan : Field.auxDef_1953)
    (h_step_16316 : Field.aevalDef_24 G) {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aux_sym_388 g μ ∧ aeval (fun _ => θ) μ = 0)
    (hr : r + 1 ≤ g) {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ)
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (h_step_10759 : ∀ i, ∃ q, aux_sym_388 g q ∧ aux_sym_9076 θ q = ρ i)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : aux_sym_388 g qs) {e : ℕ} (he : e ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    (hz : ∀ i, aeval z (ρ i) = 0) (o : Fin (r + 1)) (ho : z o ≠ 0) (B : Finset (Fin (r + 1)))
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, aux_sym_388 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      Nonempty (AuxNs6080 G θ ρ μ' qs e z o B (G g)) := by
  classical
  have hnorm : AuxNs32.auxDef_13 G := h_step_53332.norm
  have h_step_26414 : AuxNs32.AuxNs454 G := h_step_53332.aux_lem_316
  have h_step_6112 : ∀ b ∈ B, z b / z o ≠ 0 := fun b hb => div_ne_zero ((hB b).1 hb) ho
  obtain ⟨μ', h_step_15455, h_step_47131, h_step_31211, aux_sym_7917, hcard⟩ := mvpoly_alg_hom_eq_zero_of_number_field_lem (B := B) hG hμ qs hq he hr
    (fun l => z l / z o) o (div_self ho) h_step_6112
  refine ⟨μ', h_step_15455, h_step_47131, ?_⟩
  obtain ⟨S⟩ := nonempty_of_mvpoly_finset_lem (auxDef_6495 G) hlift hgen htan h_step_26414 h_step_31211 aux_sym_7917 hcard
  set x : aux_sym_4987 r B → F := mvpolyAlgHomOptionDef θ qs e z o with hx
  have hrel : ∀ i ∉ aux_sym_452 (B := B) o, aeval S.w (mvpolyOptionDef_12 μ' qs e o i) = 0 := fun i hi => by
    rw [← S.keep i hi]
    exact S.rel i fun h => hi (S.sub h)
  have h_step_54147 : (aux_sym_4987.aux_sym_153 : aux_sym_4987 r B) ∉ aux_sym_452 (B := B) o := by
    simp [aux_sym_452, aux_sym_4987.aux_sym_153, aux_sym_4987.aux_sym_271]
  have h_step_14121 : μ' ≠ 0 := by
    rintro rfl
    exact mvpoly_matrix_ne_zero_of_finset_lem_3 h_step_31211
      (Matrix.det_eq_zero_of_row_eq_zero ⟨aux_sym_4987.aux_sym_153, h_step_54147⟩ fun j => by
        simp [mvpolyOptionDef_12, aux_sym_4987.aux_sym_153])
  have h_step_13592 : IsAlgebraic ℚ (S.w aux_sym_4987.aux_sym_153) := of_mvpoly_aeval_lem_10 h_step_14121 (by
    simpa [mvpolyOptionDef_12, aux_sym_4987.aux_sym_153, aeval_rename, Function.comp_def] using hrel _ h_step_54147)
  obtain ⟨ψ, hψ⟩ := alg_hom_eq_lem_17 (K := S.K) hθ
    (poly_aeval_eq_zero_of_number_field_lem θ S.w x S.spec aux_sym_4987.aux_sym_153 rfl h_step_13592)
  let _ : Algebra k S.K := ψ.toRingHom.toAlgebra
  have h_step_36832 : algebraMap k S.K θ = S.w aux_sym_4987.aux_sym_153 := hψ
  have hwB : ∀ b : B, S.w (aux_sym_4987.aux_sym_271 b) ≠ 0 := fun b h0 => by
    have := S.spec (X (aux_sym_4987.aux_sym_271 b)) (by simpa using h0)
    simp only [aeval_X] at this
    exact h_step_6112 b b.2 this
  have hquot : ∀ l (b : B),
      S.w (aux_sym_4987.aux_decl_310 l b) = S.w (aux_sym_4987.aux_sym_271 l) / S.w (aux_sym_4987.aux_sym_271 b) := fun l b => by
    have h := hrel (aux_sym_4987.aux_decl_310 l b) (by simp [aux_sym_452, aux_sym_4987.aux_decl_310, aux_sym_4987.aux_sym_271])
    simp only [mvpolyOptionDef_12, aux_sym_4987.aux_decl_310, map_sub, map_mul, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (hwB b) h
  have hshift : ∀ l (b : B), S.w (aux_sym_4987.shift l b) = 1 + S.w (aux_sym_4987.aux_decl_310 l b) := fun l b => by
    have h := hrel (aux_sym_4987.shift l b) (by simp [aux_sym_452, aux_sym_4987.shift, aux_sym_4987.aux_sym_271])
    simp only [mvpolyOptionDef_12, aux_sym_4987.shift, aux_sym_4987.aux_decl_310, map_sub, map_one, aeval_X] at h
    simp only [aux_sym_4987.shift, aux_sym_4987.aux_decl_310]
    linear_combination h
  have aux_sym_2075 : ∀ b : B,
      S.w (aux_sym_4987.aux_decl_265 b) = aeval S.w (aux_sym_9201 qs) / S.w (aux_sym_4987.aux_sym_271 b) ^ e := fun b => by
    have h := hrel (aux_sym_4987.aux_decl_265 b) (by simp [aux_sym_452, aux_sym_4987.aux_decl_265, aux_sym_4987.aux_sym_271])
    simp only [mvpolyOptionDef_12, aux_sym_4987.aux_decl_265, map_sub, map_mul, map_pow, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (pow_ne_zero _ (hwB b)) h
  have aux_sym_3753 : S.w (aux_sym_4987.aux_sym_271 o) = 1 := by
    have h := hrel (aux_sym_4987.aux_sym_271 o) (by simp [aux_sym_452, aux_sym_4987.aux_sym_271])
    simpa [mvpolyOptionDef_12, aux_sym_4987.aux_sym_271, sub_eq_zero] using h
  have hadj : IntermediateField.adjoin k (Set.range fun l => S.w (aux_sym_4987.aux_sym_271 l)) = ⊤ := by
    set L := IntermediateField.adjoin k (Set.range fun l => S.w (aux_sym_4987.aux_sym_271 l))
    have h_step_40667 : ∀ l, S.w (aux_sym_4987.aux_sym_271 l) ∈ L := fun l =>
      IntermediateField.subset_adjoin k _ ⟨l, rfl⟩
    have h_step_14401 : S.w aux_sym_4987.aux_sym_153 ∈ L := h_step_36832 ▸ L.algebraMap_mem θ
    have hmem : ∀ i, S.w i ∈ L := by
      rintro (⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b)
      · exact h_step_14401
      · exact h_step_40667 l
      · exact (hquot l b).symm ▸ div_mem (h_step_40667 l) (h_step_40667 b)
      · exact (hshift l b).symm ▸ (hquot l b).symm ▸
          add_mem (one_mem L) (div_mem (h_step_40667 l) (h_step_40667 b))
      · refine (aux_sym_2075 b).symm ▸ div_mem ?_ (pow_mem (h_step_40667 b) e)
        rw [option_aeval_eq_of_mvpoly_lem_11]
        exact eval₂_mem (f := algebraMap ℤ S.K)
          (fun _ _ => by rw [eq_intCast]; exact intCast_mem L _)
          fun o' => by cases o' <;> simp [h_step_14401, h_step_40667]
    have hle : gen S.w ≤ L.restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [S.fld_961] at hle
    exact eq_top_iff.mpr fun y _ => (IntermediateField.mem_restrictScalars ℚ).mp (hle trivial)
  let Z : AuxNs455 k r :=
    { K := S.K, algebra := ψ.toRingHom.toAlgebra, ξ := fun l => S.w (aux_sym_4987.aux_sym_271 l), o := o,
      one := aux_sym_3753, adjoin := hadj, n := S.T.card, D := S.D.reindex S.T.equivFin }
  have hinj : Function.Injective
      fun o' : Option (Fin (r + 1)) => o'.elim (aux_sym_4987.aux_sym_153 : aux_sym_4987 r B) aux_sym_4987.aux_sym_271 := by
    rintro (_ | a) (_ | a') h <;> simp_all [aux_sym_4987.aux_sym_153, aux_sym_4987.aux_sym_271]
  have h_step_39749 : G^[1 + 3] S.m ≤ auxDef_6495 G S.m := hG.aux_sym_3857 (by norm_num) le_rfl
  have h_step_56104 : G^[12 + 3] S.m ≤ auxDef_6495 G S.m := hG.aux_sym_3857 (by norm_num) le_rfl
  have hgm : g ≤ G^[1 + 1] S.m :=
    (hG.aux_sym_582 1 g).trans (S.aux_sym_4744.trans (hG.aux_sym_582 2 S.m))
  have h_step_20345 : ∀ i, aeval Z.ξ (ρ i) = 0 := fun i => by
    obtain ⟨q, hqb, h_step_47419⟩ := h_step_10759 i
    have hζ : aeval x (aux_sym_9201 q) = 0 := by
      rw [option_aeval_eq_of_mvpoly_lem_11]
      have h1 : aeval (fun l => z l / z o) (ρ i) = 0 := by
        have := (hρ i).aeval_eq_of_mvpoly_lem_2 (z o)⁻¹ z
        simp only [hz i, mul_zero] at this
        simpa [div_eq_inv_mul] using this
      rw [← h_step_47419, aeval_of_mvpoly_lem_96 θ q (fun l => z l / z o)] at h1
      exact h1
    have h_step_27306 := S.aeval_lem_2 hG 1 h_step_39749 hnorm h_step_26414 hgen hcard (aux_sym_9201 q)
      ((hqb.rename _).mono hgm) hζ
    rw [option_aeval_eq_of_mvpoly_lem_11] at h_step_27306
    change aeval (fun l => S.w (aux_sym_4987.aux_sym_271 l)) (ρ i) = 0
    rw [← h_step_47419, aeval_of_mvpoly_lem_96 θ q (fun l => S.w (aux_sym_4987.aux_sym_271 l)), h_step_36832]
    exact h_step_27306
  have h_step_13494 : ∀ 𝒢 : Finset Z.K, Field.AuxNs1384 (G^[12] S.m) (fun t : S.T => S.w t) 𝒢 →
      ∃ φ : aux_sym_5167.V.AuxStruct13 Z.K F, Z.AuxNs5610 𝒢 z φ ∧ ∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i := by
    intro 𝒢 h𝒢
    obtain ⟨φ, h_step_2847, h_step_3140, h_step_31429⟩ :=
      S.aux_lem_593 hG 12 (by norm_num) h_step_56104 hnorm h_step_26414 hgen h_step_16316 hcard 𝒢 h𝒢
    refine ⟨φ, ⟨ho, h_step_2847, fun l => h_step_3140 (aux_sym_4987.aux_sym_271 l), fun c => ?_⟩, h_step_3140⟩
    have htop : Algebra.adjoin ℚ {θ} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ)).mp hθ
    obtain ⟨P, rfl⟩ : ∃ P : Polynomial ℚ, Polynomial.aeval θ P = c := by
      have hc : c ∈ Algebra.adjoin ℚ {θ} := htop ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
      exact (AlgHom.mem_range _).mp hc
    have h_step_29585 :
        algebraMap k Z.K (Polynomial.aeval θ P) = Polynomial.aeval (S.w aux_sym_4987.aux_sym_153) P := by
      rw [← hψ]
      exact (Polynomial.aeval_algHom_apply ψ θ P).symm
    rw [h_step_29585, ← Polynomial.aeval_algebraMap_apply]
    obtain ⟨h_step_11789, h_step_11845⟩ := h_step_3140 aux_sym_4987.aux_sym_153
    obtain ⟨h_step_13420, h_step_22719⟩ := poly_aeval_eq_lem_9 φ h_step_31429 h_step_11789 P
    exact ⟨h_step_13420, h_step_22719.trans (by rw [h_step_11845]; rfl)⟩
  exact ⟨⟨Z, rfl, S.T, S.ρ, S.m, S.le, S.aux_sym_4744, S.sub, S.keep, S.etale, S.bounded,
    S.fld_2884, S.w, fun l => rfl, h_step_36832.symm, S.spec, S.rel, S.indep, S.T.equivFin.symm,
    fun s t => by
      simp only [Z, Basis.reindex_apply]
      rw [S.dual]
      simp [(Equiv.injective _).eq_iff], S.size, h_step_20345, h_step_13494⟩⟩

end aux_sym_7037

end AuxNs3019.AuxNs4389
