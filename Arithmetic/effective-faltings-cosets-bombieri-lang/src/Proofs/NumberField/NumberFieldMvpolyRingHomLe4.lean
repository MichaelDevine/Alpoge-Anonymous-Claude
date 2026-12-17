module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs9
public import Proofs.MvPolynomial.MvpolyFinsetCardNeZero
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.MvPolynomial.MvpolyMatrixDetEq37

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (n := b + 2) (by omega) (b + 2))).trans (hG.2 b)

private theorem aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k b : ℕ) : b ≤ G^[k] b :=
  Function.id_le_iterate_of_id_le (aux_sym_5016 hG) k b

section Val
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

private theorem aux_eq_lem_12173 [CharZero K] [CharZero F] :
    ∃ z' : aux_sym_5167.V.AuxStruct13 K F, (∀ a ∈ z.A, a ∈ z'.A ∧ z'.val a = z.val a) ∧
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
  have h_step_40688 : ∀ (y : K) (n n' : ℕ), n ≠ 0 → n' ≠ 0 → (n : K) * y ∈ z.A → (n' : K) * y ∈ z.A →
      z.val ((n : K) * y) / n = z.val ((n' : K) * y) / n' := by
    intro y n n' hn hn' h h'
    have e1 := z.aux_lem_585 (natCast_mem z.A n') h
    have e2 := z.aux_lem_585 (natCast_mem z.A n) h'
    rw [z.aux_eq_lem_4] at e1 e2
    have h_step_17688 : (n' : K) * ((n : K) * y) = (n : K) * ((n' : K) * y) := by ring
    rw [h_step_17688, e2] at e1
    rw [div_eq_div_iff (hcast n hn) (hcast n' hn')]
    linear_combination -e1
  let ψ : A' → F := fun y =>
    z.val ((Classical.choose y.2 : ℕ) * (y : K)) / (Classical.choose y.2 : ℕ)
  have hψ : ∀ (y : A') (n : ℕ), n ≠ 0 → (n : K) * y ∈ z.A → ψ y = z.val ((n : K) * y) / n :=
    fun y n hn h => h_step_40688 _ _ _ (Classical.choose_spec y.2).1 hn (Classical.choose_spec y.2).2 h
  let φ' : A' →+* F :=
    { toFun := ψ
      map_one' := by
        rw [hψ 1 1 one_ne_zero (by simp)]
        simpa using z.aux_eq_lem_4 1
      map_mul' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hab : ((n * n' : ℕ) : K) * (a * b) = ((n : K) * a) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_mul, hab] using z.A.mul_mem ha hb), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_mul]
        rw [hab, z.aux_lem_585 ha hb, Nat.cast_mul, mul_div_mul_comm]
      map_zero' := by
        rw [hψ 0 1 one_ne_zero (by simp)]
        simpa using z.aux_eq_lem_4 0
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
        rw [hab, z.aux_lem_530 hA hB, z.aux_lem_585 (natCast_mem z.A n') ha,
          z.aux_lem_585 (natCast_mem z.A n) hb, z.aux_eq_lem_4, z.aux_eq_lem_4, Nat.cast_mul]
        field_simp [hcast n hn, hcast n' hn'] }
  have hmem : ∀ a ∈ z.A, a ∈ A' := fun a ha => ⟨1, one_ne_zero, by simpa using ha⟩
  refine ⟨⟨A', φ'⟩, fun a ha => ⟨hmem a ha, ?_⟩, fun q => ⟨q.den, q.den_ne_zero, ?_⟩⟩
  · rw [aux_sym_5167.V.AuxStruct13.aux_sym_6400 ⟨A', φ'⟩ (hmem a ha)]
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
theorem AuxNs4156.aeval_lem_2 (S : AuxNs4156 G w' T₀ ρ₀ x m₀) (hG : aux_sym_8606 G) (j : ℕ)
    (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : AuxNs32.auxDef_13 G) (h_step_26414 : AuxNs32.AuxNs454 G) (hgen : Field.AuxNs6622)
    (hcard : Fintype.card ι ≤ m₀)
    (h : MvPolynomial ι ℤ) (hh : aux_sym_388 (G^[j + 1] S.m) h) (hx : aeval x h = 0) :
    aeval S.w h = 0 := by
  by_contra aux_sym_8036
  have hm : S.m ≤ G^[j + 1] S.m := aux_le_lem_8254 hG _ _
  have aux_sym_2099 : ¬ aux_sym_6190 (G (max (G^[j + 1] S.m) (G (G^[j + 1] S.m)))) fun t : S.T => x t := by
    intro hE
    apply S.fld_2884
    refine aux_sym_6190.mono ?_ hE
    rw [max_eq_right (aux_sym_5016 hG _)]
    simpa only [Function.iterate_succ_apply'] using hw'
  exact aeval_ne_zero_of_mvpoly_finset_lem hnorm h_step_26414 hgen S.etale
    (fun i hi => aux_sym_388.mono hm (S.bounded i hi)) (hcard.trans (S.aux_sym_4744.trans hm)) S.w S.spec
    S.rel S.indep aux_sym_2099 h hh aux_sym_8036 hx

theorem AuxNs4156.aux_lem_593 (S : AuxNs4156 G w' T₀ ρ₀ x m₀) (hG : aux_sym_8606 G) (j : ℕ)
    (hj : 1 ≤ j) (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : AuxNs32.auxDef_13 G) (h_step_26414 : AuxNs32.AuxNs454 G) (hgen : Field.AuxNs6622)
    (h_step_16316 : Field.aevalDef_24 G) (hcard : Fintype.card ι ≤ m₀) (𝒢 : Finset S.K)
    (h𝒢 : Field.AuxNs1384 (G^[j] S.m) (fun t : S.T => S.w t) 𝒢) :
    ∃ φ : aux_sym_5167.V.AuxStruct13 S.K F, (∀ f ∈ 𝒢, f ∈ φ.A) ∧ (∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i) ∧
      ∀ q : ℚ, (q : S.K) ∈ φ.A := by
  let E : AuxNs1828 := { K := S.K, τ := {t // t ∈ S.T}, y := fun t => S.w t, indep := S.indep }
  have h_step_26091 : G S.m ≤ G^[j] S.m := by
    simpa using Monotone.monotone_iterate_of_le_map hG.1 (aux_sym_5016 hG S.m) hj
  have hι : Fintype.card ι ≤ G^[j] S.m := hcard.trans (S.aux_sym_4744.trans (aux_le_lem_8254 hG _ _))
  have aux_sym_9871 : E.AuxStruct302 (G^[j] S.m) S.w :=
    ⟨(Fintype.card_subtype_le _).trans hι, hι, fun l => aux_sym_9536.mono h_step_26091 (S.size l)⟩
  obtain ⟨H, h_step_53716, h_step_9457, aux_sym_2202⟩ := h_step_16316 E (G^[j] S.m) ι S.w 𝒢 aux_sym_9871 S.fld_961 h𝒢
  have h_step_44583 : aux_sym_388 (G^[j + 1] S.m) H := by rwa [Function.iterate_succ_apply']
  have h_step_39941 : aeval x H ≠ 0 := fun hx =>
    h_step_9457 (S.aeval_lem_2 hG j hw' hnorm h_step_26414 hgen hcard H h_step_44583 hx)
  obtain ⟨z, h_step_50332, hzw⟩ := aux_sym_2202 F x S.spec h_step_39941
  obtain ⟨z', hz', hq⟩ := aux_eq_lem_12173 z
  exact ⟨z', fun f hf => (hz' f (h_step_50332 f hf)).1,
    fun i => ⟨(hz' _ (hzw i).1).1, (hz' _ (hzw i).1).2.trans (hzw i).2⟩, hq⟩

end aux_sym_7037

end AuxNs3019.AuxNs4389
