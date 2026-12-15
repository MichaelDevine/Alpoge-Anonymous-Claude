module
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs
public import Proofs.PolynomialRings.EffectiveFormPolynomialRingsMvpoly
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.MatrixLinear.CoreArithmeticNs62PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (n := b + 2) (by omega) (b + 2))).trans (hG.2 b)

private theorem abs_le_lem_1902 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k b : ℕ) : b ≤ G^[k] b :=
  Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) k b

section Val
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

private theorem polynomial_rings_mem_lem_462 [CharZero K] [CharZero F] :
    ∃ z' : Arithmetic2.V.CoreArithmeticNs62 K F, (∀ a ∈ z.A, a ∈ z'.A ∧ z'.val a = z.val a) ∧
      ∀ q : ℚ, (q : K) ∈ z'.A := by
  let A' : Subring K :=
    { carrier := {y | ∃ n : ℕ, n ≠ 0 ∧ (n : K) * y ∈ z.A}
      mul_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.mul_mem ha hb using 1
        push_cast
        ring
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.add_mem (z.A.mul_mem (natCast_mem z.A n') ha)
          (z.A.mul_mem (natCast_mem z.A n) hb) using 1
        push_cast
        ring
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn, ha⟩
        exact ⟨n, hn, by simpa using z.A.neg_mem ha⟩ }
  have hcast : ∀ n : ℕ, n ≠ 0 → (n : F) ≠ 0 := fun n hn => Nat.cast_ne_zero.mpr hn
  have h_deriv_hyp_20 : ∀ (y : K) (n n' : ℕ), n ≠ 0 → n' ≠ 0 → (n : K) * y ∈ z.A → (n' : K) * y ∈ z.A →
      z.val ((n : K) * y) / n = z.val ((n' : K) * y) / n' := by
    intro y n n' hn hn' h h'
    have e1 := z.artin_galois_mem_lem_24 (natCast_mem z.A n') h
    have e2 := z.artin_galois_mem_lem_24 (natCast_mem z.A n) h'
    rw [z.sum_mem_lem] at e1 e2
    have h_step_hyp_19990 : (n' : K) * ((n : K) * y) = (n : K) * ((n' : K) * y) := by ring
    rw [h_step_hyp_19990, e2] at e1
    rw [div_eq_div_iff (hcast n hn) (hcast n' hn')]
    linear_combination -e1
  let ψ : A' → F := fun y =>
    z.val ((Classical.choose y.2 : ℕ) * (y : K)) / (Classical.choose y.2 : ℕ)
  have hψ : ∀ (y : A') (n : ℕ), n ≠ 0 → (n : K) * y ∈ z.A → ψ y = z.val ((n : K) * y) / n :=
    fun y n hn h => h_deriv_hyp_20 _ _ _ (Classical.choose_spec y.2).1 hn (Classical.choose_spec y.2).2 h
  let φ' : A' →+* F :=
    { toFun := ψ
      map_one' := by
        rw [hψ 1 1 one_ne_zero (by simp)]
        simpa using z.sum_mem_lem 1
      map_mul' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hab : ((n * n' : ℕ) : K) * (a * b) = ((n : K) * a) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_mul, hab] using z.A.mul_mem ha hb), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_mul]
        rw [hab, z.artin_galois_mem_lem_24 ha hb, Nat.cast_mul, mul_div_mul_comm]
      map_zero' := by
        rw [hψ 0 1 one_ne_zero (by simp)]
        simpa using z.sum_mem_lem 0
      map_add' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hA : (n' : K) * ((n : K) * a) ∈ z.A := z.A.mul_mem (natCast_mem z.A n') ha
        have hB : (n : K) * ((n' : K) * b) ∈ z.A := z.A.mul_mem (natCast_mem z.A n) hb
        have hab : ((n * n' : ℕ) : K) * (a + b) =
            (n' : K) * ((n : K) * a) + (n : K) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_add, hab] using z.A.add_mem hA hB), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_add]
        rw [hab, z.artin_galois_mem_lem_22 hA hB, z.artin_galois_mem_lem_24 (natCast_mem z.A n') ha,
          z.artin_galois_mem_lem_24 (natCast_mem z.A n) hb, z.sum_mem_lem, z.sum_mem_lem, Nat.cast_mul]
        field_simp [hcast n hn, hcast n' hn'] }
  have hmem : ∀ a ∈ z.A, a ∈ A' := fun a ha => ⟨1, one_ne_zero, by simpa using ha⟩
  refine ⟨⟨A', φ'⟩, fun a ha => ⟨hmem a ha, ?_⟩, fun q => ⟨q.den, q.den_ne_zero, ?_⟩⟩
  · rw [Arithmetic2.V.CoreArithmeticNs62.polynomial_rings_eq_lem_4206 ⟨A', φ'⟩ (hmem a ha)]
    change ψ ⟨a, hmem a ha⟩ = _
    rw [hψ _ 1 one_ne_zero (by simpa using ha)]
    simp
  · have hq : (q.den : K) * (q : K) = q.num := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
    rw [hq]
    exact intCast_mem z.A q.num

end Val

variable {G w' : ℕ → ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
  {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}

omit [CharZero F] in
theorem PolynomialRingsValNs.mvpoly_poly_iff_lem_6 (S : PolynomialRingsValNs G w' T₀ ρ₀ x m₀) (hG : CoreArithmeticNs3170 G) (j : ℕ)
    (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : PolynomialRingsNs10.IsMvpolyPolyExistsPred G) (h_step_hyp_29918 : PolynomialRingsNs10.ArtinGaloisNs90 G) (hgen : Field.PolynomialRingsNs2248)
    (hcard : Fintype.card ι ≤ m₀)
    (h : MvPolynomial ι ℤ) (hh : Bounded2 (G^[j + 1] S.m) h) (hx : aeval x h = 0) :
    aeval S.w h = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hm : S.m ≤ G^[j + 1] S.m := abs_le_lem_1902 hG _ _
  have artin_galois_exists_of_submodule_matrix_lem : ¬ Exceptional (G (max (G^[j + 1] S.m) (G (G^[j + 1] S.m)))) fun t : S.T => x t := by
    intro hE
    apply S.val_fld_6508
    refine Exceptional.mono ?_ hE
    rw [max_eq_right (combinatorics_graph_le_lem_1332 hG _)]
    simpa only [Function.iterate_succ_apply'] using hw'
  exact polynomial_rings_prop_of_mvpoly_poly_lem_446 hnorm h_step_hyp_29918 hgen S.etale
    (fun i hi => Bounded2.mono hm (S.bounded i hi)) (hcard.trans (S.artin_galois_le_lem_1488.trans hm)) S.w S.spec
    S.rel S.indep artin_galois_exists_of_submodule_matrix_lem h hh coeff_ne_zero_of_val_lem hx

theorem PolynomialRingsValNs.mvpoly_poly_ne_zero_lem_8 (S : PolynomialRingsValNs G w' T₀ ρ₀ x m₀) (hG : CoreArithmeticNs3170 G) (j : ℕ)
    (hj : 1 ≤ j) (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : PolynomialRingsNs10.IsMvpolyPolyExistsPred G) (h_step_hyp_29918 : PolynomialRingsNs10.ArtinGaloisNs90 G) (hgen : Field.PolynomialRingsNs2248)
    (h_step_hyp_18460 : Field.IsMvpolyPolyExistsPred206 G) (hcard : Fintype.card ι ≤ m₀) (𝒢 : Finset S.K)
    (h𝒢 : Field.FewOptimal (G^[j] S.m) (fun t : S.T => S.w t) 𝒢) :
    ∃ φ : Arithmetic2.V.CoreArithmeticNs62 S.K F, (∀ f ∈ 𝒢, f ∈ φ.A) ∧ (∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i) ∧
      ∀ q : ℚ, (q : S.K) ∈ φ.A := by
  let E : ArtinGaloisNs758 := { K := S.K, τ := {t // t ∈ S.T}, y := fun t => S.w t, indep := S.indep }
  have h_sum_le_hyp_66 : G S.m ≤ G^[j] S.m := by
    simpa using Monotone.monotone_iterate_of_le_map hG.1 (combinatorics_graph_le_lem_1332 hG S.m) hj
  have hι : Fintype.card ι ≤ G^[j] S.m := hcard.trans (S.artin_galois_le_lem_1488.trans (abs_le_lem_1902 hG _ _))
  have sumDef_588 : E.ConvexMeasureNs1988 (G^[j] S.m) S.w :=
    ⟨(Fintype.card_subtype_le _).trans hι, hι, fun l => AlgOfSize.mono h_sum_le_hyp_66 (S.size l)⟩
  obtain ⟨H, h_step_hyp_60686, h_step_hyp_10776, matrix_linear_exists_lem_288⟩ := h_step_hyp_18460 E (G^[j] S.m) ι S.w 𝒢 sumDef_588 S.val_fld_2158 h𝒢
  have h_step_hyp_50364 : Bounded2 (G^[j + 1] S.m) H := by rwa [Function.iterate_succ_apply']
  have h_step_hyp_45232 : aeval x H ≠ 0 := fun hx =>
    h_step_hyp_10776 (S.mvpoly_poly_iff_lem_6 hG j hw' hnorm h_step_hyp_29918 hgen hcard H h_step_hyp_50364 hx)
  obtain ⟨z, h_step_hyp_56860, hzw⟩ := matrix_linear_exists_lem_288 F x S.spec h_step_hyp_45232
  obtain ⟨z', hz', hq⟩ := polynomial_rings_mem_lem_462 z
  exact ⟨z', fun f hf => (hz' f (h_step_hyp_56860 f hf)).1,
    fun i => ⟨(hz' _ (hzw i).1).1, (hz' _ (hzw i).1).2.trans (hzw i).2⟩, hq⟩

end EffectiveForm

end Corollaries.GeneratedCotangent
