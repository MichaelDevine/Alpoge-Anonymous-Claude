import Mathlib
import Proofs.MatrixLinear.SchemesCurvesNsPrime258

set_option autoImplicit false

namespace PureShimura.SchemesCurvesNs
open scoped Matrix

section h_step_hyp_43644
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {r : ℕ}

def matrixProdDef_2 (y : Fin r → κ) (e : Fin r → ℕ) : κ := ∏ j, y j ^ e j

theorem artin_galois_eq_of_matrix_lem_92 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ) (hD : (Matrix.of fun i b => D i (y b)) = 1)
    (i b : Fin r) : D i (y b) = if i = b then 1 else 0 := by
  have h := congrFun (congrFun hD i) b
  simpa [Matrix.of_apply, Matrix.one_apply] using h

theorem prod_eq_zero_lem_6 {ι : Type} (E : Derivation ℤ κ κ) (s : Finset ι) (f : ι → κ)
    (h : ∀ j ∈ s, E (f j) = 0) : E (∏ j ∈ s, f j) = 0 :=
  Finset.prod_induction f (fun a => E a = 0)
    (fun a b ha hb => by rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero])
    (Derivation.map_one_eq_zero E) h

theorem artin_galois_eq_of_matrix_lem_4 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (i : Fin r) (e : Fin r → ℕ) :
    D i (matrixProdDef_2 y e) = (e i : κ) * matrixProdDef_2 y (Function.update e i (e i - 1)) := by
  unfold matrixProdDef_2
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => y j ^ Function.update e i (e i - 1) j) (Finset.mem_univ i)]
  have hR : (∏ j ∈ Finset.univ.erase i, y j ^ Function.update e i (e i - 1) j) =
      ∏ j ∈ Finset.univ.erase i, y j ^ e j :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hk : D i (∏ j ∈ Finset.univ.erase i, y j ^ e j) = 0 := by
    refine prod_eq_zero_lem_6 (D i) _ _ fun j hj => ?_
    rw [Derivation.leibniz_pow, artin_galois_eq_of_matrix_lem_92 y D hD, if_neg (Ne.symm (Finset.ne_of_mem_erase hj)),
      smul_zero, smul_zero]
  rw [hR, Derivation.leibniz, hk, Derivation.leibniz_pow, artin_galois_eq_of_matrix_lem_92 y D hD, if_pos rfl,
    Function.update_self]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, mul_one]
  ring

theorem artin_galois_eq_of_matrix_lem_36 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (i : Fin r) (c : κ) (hc : D i c = 0)
    (e : Fin r → ℕ) (k : ℕ) :
    (⇑(D i))^[k] (c * matrixProdDef_2 y e) =
      c * ((e i).descFactorial k : κ) * matrixProdDef_2 y (Function.update e i (e i - k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, artin_galois_eq_of_matrix_lem_4 y D hD, Derivation.leibniz, hc,
      Derivation.map_natCast]
    simp only [Function.update_self, Function.update_idem, smul_eq_mul, mul_zero, add_zero,
      Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring

def IsMatrixEqZeroPred6 (D : Fin r → Derivation ℤ κ κ) (b : Fin r → ℕ) (l : List (Fin r)) : Module.End ℤ κ :=
  (l.map fun i => ((D i : κ →ₗ[ℤ] κ)) ^ (b i)).prod

theorem artin_galois_mem_of_matrix_lem_6 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (b : Fin r → ℕ) (c : κ) (hc : ∀ j, D j c = 0)
    (l : List (Fin r)) (hl : l.Nodup) (e : Fin r → ℕ) :
    IsMatrixEqZeroPred6 D b l (c * matrixProdDef_2 y e) =
      c * (((l.map fun i => (e i).descFactorial (b i)).prod : ℕ) : κ) *
        matrixProdDef_2 y (fun j => if j ∈ l then e j - b j else e j) := by
  induction l with
  | nil => simp [IsMatrixEqZeroPred6]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [IsMatrixEqZeroPred6] at ih ⊢
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih hl.2, Module.End.pow_apply,
      Derivation.coeFn_coe]
    have hc' : D i (c * (((l.map fun i => (e i).descFactorial (b i)).prod : ℕ) : κ)) = 0 := by
      rw [Derivation.leibniz, hc, Derivation.map_natCast, smul_zero, smul_zero, add_zero]
    rw [artin_galois_eq_of_matrix_lem_36 y D hD i _ hc']
    have he : (if i ∈ l then e i - b i else e i) = e i := if_neg hl.1
    rw [he, List.map_cons, List.prod_cons, Nat.cast_mul]
    have hu : Function.update (fun j => if j ∈ l then e j - b j else e j) i (e i - b i) =
        fun j => if j ∈ i :: l then e j - b j else e j := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; simp [hj]
    rw [hu]
    ring

theorem lin_indep_prod_eq_of_matrix_lem (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) :
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) := by
  classical
  have hp : p.Prime := Fact.out
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  obtain ⟨a1, polynomial_rings_lt_lem_106⟩ := coeff_ne_zero_of_val_lem
  have hS : (Finset.univ.filter fun a => g a ≠ 0).Nonempty := ⟨a1, by simp [polynomial_rings_lt_lem_106]⟩
  obtain ⟨a0, h_step_hyp_55774, hmax⟩ := (Finset.univ.filter fun a => g a ≠ 0).exists_max_image
    (fun a => ∑ i, (a i).1) hS
  have ha0 : g a0 ≠ 0 := (Finset.mem_filter.mp h_step_hyp_55774).2
  have hc : ∀ a j, D j ((g a : κ)) = 0 := by
    intro a j
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.mp (g a).2
    rw [← hz]
    change D j (z ^ p) = 0
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hg' : ∑ a, (g a : κ) * matrixProdDef_2 y (fun i => (a i).1) = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]
    rfl
  have h1 := congrArg (IsMatrixEqZeroPred6 D (fun i => (a0 i).1) (List.finRange r)) hg'
  rw [map_sum, map_zero, Finset.sum_eq_single a0] at h1
  · rw [artin_galois_mem_of_matrix_lem_6 y D hD _ _ (hc a0) _ (List.nodup_finRange r)] at h1
    have hM : matrixProdDef_2 y (fun j => if j ∈ List.finRange r then (a0 j).1 - (a0 j).1 else (a0 j).1) = 1 := by
      simp [matrixProdDef_2]
    rw [hM, mul_one] at h1
    have hP : (((List.finRange r).map fun i => (a0 i).1.descFactorial (a0 i).1).prod : κ) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff κ p, hp.prime.dvd_prod_iff]
      rintro ⟨m, hm, hdvd⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      rw [Nat.descFactorial_self, hp.dvd_factorial] at hdvd
      exact absurd (a0 i).2 (not_lt.mpr hdvd)
    have := (mul_eq_zero.mp h1).resolve_right hP
    exact ha0 (Subtype.ext (by simpa using this))
  · intro a _ ha
    rw [artin_galois_mem_of_matrix_lem_6 y D hD _ _ (hc a) _ (List.nodup_finRange r)]
    by_cases hlt : ∃ i, (a i).1 < (a0 i).1
    · obtain ⟨i, hi⟩ := hlt
      have h0 : ((List.finRange r).map fun j => (a j).1.descFactorial (a0 j).1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i,
          Nat.descFactorial_eq_zero_iff_lt.mpr hi⟩)
      rw [h0]; simp
    · push_neg at hlt
      have hga : g a = 0 := by
        by_contra hga
        have hle := hmax a (by simp [hga])
        obtain ⟨i, hi⟩ : ∃ i, (a0 i).1 < (a i).1 := by
          by_contra h
          push_neg at h
          exact ha (funext fun i => Fin.ext (le_antisymm (h i) (hlt i)))
        have hlt' : ∑ j, (a0 j).1 < ∑ j, (a j).1 :=
          Finset.sum_lt_sum (fun j _ => hlt j) ⟨i, Finset.mem_univ _, hi⟩
        exact absurd hle (not_le.mpr hlt')
      simp [hga]
  · intro h; exact absurd (Finset.mem_univ a0) h

end h_step_hyp_43644


section h_step_hyp_5110
variable {κ : Type} [Field κ]

structure ArtinGaloisStruct32 (κ : Type) [Field κ] where
  L : Subfield κ
  d : κ → κ

instance h_step_hyp_51884 : Preorder (ArtinGaloisStruct32 κ) where
  le P Q := P.L ≤ Q.L ∧ ∀ a ∈ P.L, P.d a = Q.d a
  le_refl P := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans P Q R h1 h2 := ⟨h1.1.trans h2.1, fun a ha => (h1.2 a ha).trans (h2.2 a (h1.1 ha))⟩

theorem artin_galois_iff_lem_288 {P Q : ArtinGaloisStruct32 κ} : P ≤ Q ↔ P.L ≤ Q.L ∧ ∀ a ∈ P.L, P.d a = Q.d a := Iff.rfl

def IsAbsExistsPred206 (F : Subfield κ) (P : ArtinGaloisStruct32 κ) : Prop :=
  F ≤ P.L ∧ (∀ a ∈ F, P.d a = 0) ∧
    ∀ a ∈ P.L, ∀ b ∈ P.L, P.d (a + b) = P.d a + P.d b ∧ P.d (a * b) = a * P.d b + b * P.d a

theorem abs_exists_lem_284 (F : Subfield κ) (c : Set (ArtinGaloisStruct32 κ)) (hcs : c ⊆ {P | IsAbsExistsPred206 F P})
    (hc : IsChain (· ≤ ·) c) (sumDef_200 : ArtinGaloisStruct32 κ) (hy : sumDef_200 ∈ c) :
    ∃ ub ∈ {P | IsAbsExistsPred206 F P}, ∀ z ∈ c, z ≤ ub := by
  classical
  haveI : Nonempty c := ⟨⟨sumDef_200, hy⟩⟩
  have two : ∀ P ∈ c, ∀ Q ∈ c, ∃ R ∈ c, P ≤ R ∧ Q ≤ R := by
    intro P hP Q hQ
    rcases eq_or_ne P Q with h | h
    · exact ⟨P, hP, le_rfl, h ▸ le_rfl⟩
    · rcases hc hP hQ h with h1 | h1
      · exact ⟨Q, hQ, h1, le_rfl⟩
      · exact ⟨P, hP, le_rfl, h1⟩
  have hdir : Directed (· ≤ ·) (fun P : c => P.1.L) := by
    intro P Q
    obtain ⟨R, hR, hPR, hQR⟩ := two P.1 P.2 Q.1 Q.2
    exact ⟨⟨R, hR⟩, hPR.1, hQR.1⟩
  have polynomial_rings_mem_lem_364 : ∀ a, a ∈ (⨆ P : c, P.1.L) ↔ ∃ P ∈ c, a ∈ P.L := by
    intro a
    rw [Subfield.mem_iSup_of_directed hdir]
    exact ⟨fun ⟨P, h⟩ => ⟨P.1, P.2, h⟩, fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h⟩⟩
  let d : κ → κ := fun a => if h : ∃ P ∈ c, a ∈ P.L then (Classical.choose h).d a else 0
  have hd : ∀ P ∈ c, ∀ a ∈ P.L, d a = P.d a := by
    intro P hP a ha
    have h : ∃ P ∈ c, a ∈ P.L := ⟨P, hP, ha⟩
    simp only [d, dif_pos h]
    obtain ⟨hQ, h_le_hyp_7376⟩ := Classical.choose_spec h
    obtain ⟨R, _, hPR, hQR⟩ := two P hP _ hQ
    rw [hQR.2 a h_le_hyp_7376, hPR.2 a ha]
  refine ⟨⟨⨆ P : c, P.1.L, d⟩, ⟨?_, ?_, ?_⟩, fun P hP => artin_galois_iff_lem_288.mpr ⟨?_, ?_⟩⟩
  · exact (hcs hy).1.trans (fun a ha => (polynomial_rings_mem_lem_364 a).2 ⟨sumDef_200, hy, ha⟩)
  · intro a ha
    show d a = 0
    rw [hd sumDef_200 hy a ((hcs hy).1 ha)]
    exact (hcs hy).2.1 a ha
  · intro a ha b hb
    obtain ⟨P, hP, h_supp_mem_hyp_66⟩ := (polynomial_rings_mem_lem_364 a).1 ha
    obtain ⟨Q, hQ, h_eq_hyp_9456⟩ := (polynomial_rings_mem_lem_364 b).1 hb
    obtain ⟨R, hR, hPR, hQR⟩ := two P hP Q hQ
    have ha' := hPR.1 h_supp_mem_hyp_66
    have hb' := hQR.1 h_eq_hyp_9456
    obtain ⟨h1, h2⟩ := (hcs hR).2.2 a ha' b hb'
    show d (a + b) = d a + d b ∧ d (a * b) = a * d b + b * d a
    rw [hd R hR _ (R.L.add_mem ha' hb'), hd R hR _ (R.L.mul_mem ha' hb'), hd R hR a ha',
      hd R hR b hb']
    exact ⟨h1, h2⟩
  · exact fun a ha => (polynomial_rings_mem_lem_364 a).2 ⟨P, hP, ha⟩
  · intro a ha
    exact (hd P hP a ha).symm

end h_step_hyp_5110


section h_step_hyp_21004
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

def artinGaloisDef_1166 (F : Subfield κ) (P : ArtinGaloisStruct32 κ) (hP : IsAbsExistsPred206 F P) : P.L →+* TrivSqZeroExt κ κ where
  toFun a := TrivSqZeroExt.inl (a : κ) + TrivSqZeroExt.inr (P.d a)
  map_one' := by
    have h := hP.2.1 1 F.one_mem
    ext
    · simp
    · simp [h]
  map_mul' a b := by
    have h := (hP.2.2 a a.2 b b.2).2
    ext
    · simp
    · simp only [Subfield.coe_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        h, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero]
      ring
  map_zero' := by
    have h := hP.2.1 0 F.zero_mem
    ext
    · simp
    · simp [h]
  map_add' a b := by
    have h := (hP.2.2 a a.2 b b.2).1
    ext
    · simp
    · simp [h]

theorem artin_galois_eq_lem_3710 (F : Subfield κ) (P : ArtinGaloisStruct32 κ) (hP : IsAbsExistsPred206 F P) (a : P.L) :
    (artinGaloisDef_1166 F P hP a).fst = a := by simp [artinGaloisDef_1166]

theorem artin_galois_eq_lem_1836 (F : Subfield κ) (P : ArtinGaloisStruct32 κ) (hP : IsAbsExistsPred206 F P) (a : P.L) :
    (artinGaloisDef_1166 F P hP a).snd = P.d a := by simp [artinGaloisDef_1166]

theorem artin_galois_le_lem_1938 (F : Subfield κ) (hF : ∀ a : κ, a ^ p ∈ F) (P : ArtinGaloisStruct32 κ) (hP : IsAbsExistsPred206 F P)
    (z v : κ) (hz : z ∉ P.L) : ∃ Q : ArtinGaloisStruct32 κ, IsAbsExistsPred206 F Q ∧ P ≤ Q ∧ z ∈ Q.L ∧ Q.d z = v := by
  classical
  have hp : p.Prime := Fact.out
  let φ := artinGaloisDef_1166 F P hP
  have h_norm_lt_hyp_2 : z ^ p ∈ P.L := hP.1 (hF z)
  let IsTensorLiouvilleLePred : P.L := ⟨z ^ p, h_norm_lt_hyp_2⟩
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C IsTensorLiouvilleLePred) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hz ?_
    have h1 : (b : κ) ^ p = z ^ p := by
      have h3 := congrArg (fun t : P.L => (t : κ)) hb
      simpa using h3
    have h2 : (b : κ) = z := frobenius_inj κ p h1
    exact h2 ▸ b.2
  have h_step_hyp_18768 : (Polynomial.X ^ p - Polynomial.C IsTensorLiouvilleLePred).Monic :=
    Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  have h_step_hyp_23690 : Polynomial.aeval z (Polynomial.X ^ p - Polynomial.C IsTensorLiouvilleLePred) = 0 := by
    first | (simp [IsTensorLiouvilleLePred]; done) | (simp [IsTensorLiouvilleLePred]; exact sub_self _)
  have hzi : IsIntegral P.L z := ⟨_, h_step_hyp_18768, by rwa [Polynomial.aeval_def] at h_step_hyp_23690⟩
  have artin_galois_exists_of_submodule_matrix_lem : minpoly P.L z = Polynomial.X ^ p - Polynomial.C IsTensorLiouvilleLePred :=
    (minpoly.eq_of_irreducible_of_monic hirr h_step_hyp_23690 h_step_hyp_18768).symm
  let w : TrivSqZeroExt κ κ := (z, v)
  have hw : (minpoly P.L z).eval₂ φ w = 0 := by
    rw [artin_galois_exists_of_submodule_matrix_lem, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_pow, artin_galois_eq_lem_3710]; rfl
    · rw [TrivSqZeroExt.snd_pow, artin_galois_eq_lem_1836]
      show (p • (z ^ p.pred • v)) = P.d (z ^ p)
      rw [hP.2.1 _ (hF z), nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let e := IntermediateField.adjoinRootEquivAdjoin P.L hzi
  let ψ : IntermediateField.adjoin P.L {z} →+* TrivSqZeroExt κ κ :=
    (AdjoinRoot.lift φ w hw).comp e.symm.toAlgHom.toRingHom
  have H : (TrivSqZeroExt.fstHom κ κ κ).toRingHom.comp (AdjoinRoot.lift φ w hw) =
      (IntermediateField.adjoin P.L {z}).val.toRingHom.comp e.toAlgHom.toRingHom := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun a => ?_) ?_
    · show (AdjoinRoot.lift φ w hw (AdjoinRoot.of _ a)).fst = ((e (AdjoinRoot.of _ a) : _) : κ)
      rw [AdjoinRoot.lift_of, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, artin_galois_eq_lem_3710]
      rfl
    · show (AdjoinRoot.lift φ w hw (AdjoinRoot.root _)).fst = ((e (AdjoinRoot.root _) : _) : κ)
      rw [AdjoinRoot.lift_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
      rfl
  have hfst : ∀ t : IntermediateField.adjoin P.L {z}, (ψ t).fst = t := by
    intro t
    have h4 := congrArg (fun f => f (e.symm t)) H
    simp only [RingHom.comp_apply] at h4
    show (AdjoinRoot.lift φ w hw (e.symm t)).fst = t
    refine h4.trans ?_
    show ((e (e.symm t) : _) : κ) = t
    rw [AlgEquiv.apply_symm_apply]
  have hK : ∀ a : P.L, ψ (algebraMap P.L (IntermediateField.adjoin P.L {z}) a) = φ a := by
    intro a
    show AdjoinRoot.lift φ w hw (e.symm (algebraMap P.L _ a)) = φ a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have hgen : ψ (IntermediateField.AdjoinSimple.gen P.L z) = w := by
    show AdjoinRoot.lift φ w hw (e.symm (IntermediateField.AdjoinSimple.gen P.L z)) = w
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.lift_root]
  let E := IntermediateField.adjoin P.L {z}
  have h_mem_hyp_370 : ∀ a ∈ P.L, a ∈ E := fun a ha => E.algebraMap_mem (⟨a, ha⟩ : P.L)
  let logSumDef_26 : κ → κ := fun a => if h : a ∈ E then (ψ ⟨a, h⟩).snd else 0
  have h_step_hyp_3190 : ∀ a (h : a ∈ E), logSumDef_26 a = (ψ ⟨a, h⟩).snd := fun a h => by simp only [logSumDef_26, dif_pos h]
  have h_det_mem_hyp : ∀ a ∈ P.L, logSumDef_26 a = P.d a := by
    intro a ha
    rw [h_step_hyp_3190 a (h_mem_hyp_370 a ha)]
    have h5 : (⟨a, h_mem_hyp_370 a ha⟩ : E) = algebraMap P.L E ⟨a, ha⟩ := Subtype.ext rfl
    rw [h5, hK, artin_galois_eq_lem_1836]
  refine ⟨⟨E.toSubfield, logSumDef_26⟩, ⟨?_, ?_, ?_⟩,
    artin_galois_iff_lem_288.mpr ⟨fun a ha => h_mem_hyp_370 a ha, fun a ha => (h_det_mem_hyp a ha).symm⟩,
    IntermediateField.mem_adjoin_simple_self P.L z, ?_⟩
  · exact fun a ha => h_mem_hyp_370 a (hP.1 ha)
  · intro a ha
    show logSumDef_26 a = 0
    rw [h_det_mem_hyp a (hP.1 ha)]
    exact hP.2.1 a ha
  · intro a ha b hb
    show logSumDef_26 (a + b) = logSumDef_26 a + logSumDef_26 b ∧ logSumDef_26 (a * b) = a * logSumDef_26 b + b * logSumDef_26 a
    have ha' : a ∈ E := ha
    have hb' : b ∈ E := hb
    rw [h_step_hyp_3190 a ha', h_step_hyp_3190 b hb', h_step_hyp_3190 _ (E.add_mem ha' hb'), h_step_hyp_3190 _ (E.mul_mem ha' hb')]
    have e1 : (⟨a + b, E.add_mem ha' hb'⟩ : E) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
    have e2 : (⟨a * b, E.mul_mem ha' hb'⟩ : E) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
    rw [e1, e2, map_add, map_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, hfst, hfst,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact ⟨rfl, by ring⟩
  · show logSumDef_26 z = v
    rw [h_step_hyp_3190 z (IntermediateField.mem_adjoin_simple_self P.L z)]
    have core_arithmetic_eq_lem_23628 : (⟨z, IntermediateField.mem_adjoin_simple_self P.L z⟩ : E) =
        IntermediateField.AdjoinSimple.gen P.L z := rfl
    rw [core_arithmetic_eq_lem_23628, hgen]
    rfl

end h_step_hyp_21004


section h_step_hyp_49150
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem artin_galois_eq_lem_8710 (x : κ) (hx : x ∉ (frobenius κ p).fieldRange) :
    ∃ E : Derivation ℤ κ κ, E x = 1 := by
  classical
  have hF : ∀ a : κ, a ^ p ∈ (frobenius κ p).fieldRange := fun a => RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
  let P0 : ArtinGaloisStruct32 κ := ⟨(frobenius κ p).fieldRange, fun _ => 0⟩
  have hP0 : IsAbsExistsPred206 (frobenius κ p).fieldRange P0 :=
    ⟨le_rfl, fun _ _ => rfl, fun a _ b _ => ⟨by simp [P0], by simp [P0]⟩⟩
  obtain ⟨CoreArithmeticNs3418, h_ne_zero_hyp_604, -, h_step_hyp_62596, hdx⟩ := artin_galois_le_lem_1938 (p := p) _ hF P0 hP0 x 1 hx
  obtain ⟨m, h_eq_hyp_5318, hmax⟩ := zorn_le_nonempty₀ {P : ArtinGaloisStruct32 κ | IsAbsExistsPred206 (frobenius κ p).fieldRange P}
    (fun c hcs hc y hy => abs_exists_lem_284 _ c hcs hc y hy) CoreArithmeticNs3418 h_ne_zero_hyp_604
  have hm : IsAbsExistsPred206 (frobenius κ p).fieldRange m := hmax.1
  have htop : ∀ a, a ∈ m.L := by
    intro a
    by_contra ha
    obtain ⟨Q, hQ, h_le_hyp_11174, h_le_hyp_7376, -⟩ := artin_galois_le_lem_1938 (p := p) _ hF m hm a 0 ha
    exact ha ((artin_galois_iff_lem_288.mp (hmax.2 hQ h_le_hyp_11174)).1 h_le_hyp_7376)
  let f : κ →+ κ := AddMonoidHom.mk' m.d (fun a b => (hm.2.2 a (htop a) b (htop b)).1)
  refine ⟨Derivation.mk' f.toIntLinearMap (fun a b => ?_), ?_⟩
  · show m.d (a * b) = a • m.d b + b • m.d a
    rw [(hm.2.2 a (htop a) b (htop b)).2, smul_eq_mul, smul_eq_mul]
  · show m.d x = 1
    rw [← (artin_galois_iff_lem_288.mp h_eq_hyp_5318).2 x h_step_hyp_62596, hdx]

theorem artin_galois_exists_lem_98 (x : κ) (h : ∀ E : Derivation ℤ κ κ, E x = 0) : ∃ x', x = x' ^ p := by
  by_cases hx : x ∈ (frobenius κ p).fieldRange
  · obtain ⟨x', hx'⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨x', hx'.symm⟩
  · obtain ⟨E, hE⟩ := artin_galois_eq_lem_8710 (p := p) x hx
    rw [h E] at hE
    exact absurd hE zero_ne_one

theorem sum_mem_lem_1006 {ι : Type} (s : Finset ι) (g : ι → Derivation ℤ κ κ) (a : κ) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  have h1 : (∑ i ∈ s, g i) a = ((∑ i ∈ s, g i : Derivation ℤ κ κ) : κ →ₗ[ℤ] κ) a := rfl
  rw [h1, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem artin_galois_exists_of_matrix_lem_4 {r : ℕ} (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1)
    (core_arithmetic_eq_lem_7230 : ∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) (x : κ) (hx : ∀ i, D i x = 0) :
    ∃ x', x = x' ^ p := by
  refine artin_galois_exists_lem_98 x fun E => ?_
  have hδ := core_arithmetic_eq_lem_7230 (E - ∑ b, E (y b) • D b) fun c => by
    rw [Derivation.sub_apply, sum_mem_lem_1006]
    simp [Derivation.smul_apply, artin_galois_eq_of_matrix_lem_92 y D hD]
  have h7 : (E - ∑ b, E (y b) • D b) x = 0 := by rw [hδ]; rfl
  rw [Derivation.sub_apply, sum_mem_lem_1006] at h7
  simpa [Derivation.smul_apply, hx] using h7

theorem artin_galois_eq_lem_172 : LinIndepPrimeProdStruct := by
  intro κ _ p _ _ r y D hD
  exact ⟨lin_indep_prod_eq_of_matrix_lem y D hD, fun core_arithmetic_eq_lem_7230 x hx => artin_galois_exists_of_matrix_lem_4 y D hD core_arithmetic_eq_lem_7230 x hx⟩

end h_step_hyp_49150

end PureShimura.SchemesCurvesNs
