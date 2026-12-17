module
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureMatrixPrime6

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs3775
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime]

namespace MeasureMatrixNs4

variable {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ}

theorem aux_lem_11803 {ι : Type} {x x' y y' : ℕ → ι → Ω.F} (h : AuxNs2139 p x y) (hx : ∀ D i, x D i = x' D i)
    (hy : ∀ D i, y D i = y' D i) : AuxNs2139 p x' y' :=
  ((AuxNs2139.aux_lem_439 fun D i => (hx D i).symm).trans h).trans (AuxNs2139.aux_lem_439 hy)

theorem aux_lem_20962 {N : AuxNs5727 Ω} {y : Ω.F} (h : AuxNs3780 N p fun _ (_ : Unit) => y) (ι : Type) :
    AuxNs3780 N p fun _ (_ : ι) => y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD _ => hD ()⟩

theorem aux_lem_3859 (X : AuxNs2134 m Ω κ) (k k' : ℕ →₀ ℤ) (D : ℕ) (s t : (aux_sym_7932 p)ˣ) :
    Commute ((X.aux_decl_439 k).tor p D s) ((X.aux_decl_439 k').tor p D t) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, AuxNs5727.aux_eq_lem_13575, AuxNs5727.aux_eq_lem_13575]
  exact ((X.aux_lem_18250 k' k _) _).symm.eq

theorem aux_lem_1405 (X : AuxNs2134 m Ω κ) {ι : Type} {y : Ω.F} (h : AuxNs3780 (X.aux_decl_439 0) p fun _ (_ : ι) => y)
    (t : ι → (aux_sym_7932 p)ˣ) : AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_decl_439 0).tor p D (t i)) • y) fun _ _ => y := by
  have ha := AuxNs2134.aux_lem_31312 h h t
  have hn := aux_lem_19940 X h t
  simp only [add_zero, neg_zero] at ha hn
  have hs := hn.smul fun D i => auxDef_4375 ((X.aux_decl_439 0).tor p D (t i))
  refine ha.trans (aux_lem_11803 hs.symm ?_ ?_)
  · intro D i
    rw [map_mul, mul_smul]
  · intro D i
    simp

theorem aux_lem_4179 (X : AuxNs2134 m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : ι) => y)
    (t : ι → (aux_sym_7932 p)ˣ) (k : ℕ →₀ ℤ) (n : ℕ) :
    AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_decl_439 (n • k)).tor p D (t i)) • y)
      fun D i => auxDef_4375 ((X.aux_decl_439 k).tor p D (t i) ^ n) • y := by
  induction n with
  | zero => simpa using aux_lem_1405 X (hy 0) t
  | succ n ih =>
    rw [show (n + 1) • k = k + n • k by rw [add_nsmul, one_nsmul, add_comm]]
    have ha := AuxNs2134.aux_lem_31312 (hy k) (hy (n • k)) t
    have hs := ih.smul fun D i => auxDef_4375 ((X.aux_decl_439 k).tor p D (t i))
    refine ha.trans (aux_lem_11803 hs ?_ ?_)
    · intro D i
      rw [map_mul, mul_smul]
    · intro D i
      rw [pow_succ', map_mul, mul_smul]

theorem finset_finsupp_mem_lem_2 (X : AuxNs2134 m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : ι) => y)
    (t : ι → (aux_sym_7932 p)ˣ) (j : ℕ) :
    AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_decl_439 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
      fun D i => auxDef_4375 (auxDef_5832 (fun l => X.aux_sym_1545 l) p D (t i) j) • y := by
  induction j with
  | zero => simpa [auxDef_5832] using aux_lem_1405 X (hy 0) t
  | succ j ih =>
    have hW : ∑ l ∈ Finset.range (j + 1), Finsupp.single l (l : ℤ) =
        j • Finsupp.single j (1 : ℤ) + ∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ) := by
      rw [Finset.sum_range_succ, add_comm, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    have hnl : X.aux_sym_1545 j = X.aux_decl_439 (Finsupp.single j 1) := rfl
    rw [hW]
    simp only [auxDef_5832, hnl]
    have ha := AuxNs2134.aux_lem_31312 (hy (j • Finsupp.single j (1 : ℤ)))
      (hy (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))) t
    have hn := (aux_lem_4179 X hy t (Finsupp.single j 1) j).smul fun D i =>
      auxDef_4375 ((X.aux_decl_439 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i))
    have hi := ih.smul fun D i => auxDef_4375 ((X.aux_decl_439 (Finsupp.single j 1)).tor p D (t i) ^ j)
    have e1 : AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_decl_439 (j • Finsupp.single j (1 : ℤ))).tor p D (t i) *
          (X.aux_decl_439 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
        fun D i => auxDef_4375 ((X.aux_decl_439 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          auxDef_4375 ((X.aux_decl_439 (Finsupp.single j 1)).tor p D (t i) ^ j) • y := by
      refine aux_lem_11803 hn (fun D i => ?_) fun D i => rfl
      rw [← mul_smul, ← map_mul, (aux_lem_3859 X _ _ D (t i) (t i)).eq]
    have e2 : AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_decl_439 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          auxDef_4375 ((X.aux_decl_439 (Finsupp.single j 1)).tor p D (t i) ^ j) • y)
        fun D i => auxDef_4375 ((X.aux_decl_439 (Finsupp.single j 1)).tor p D (t i) ^ j *
          auxDef_5832 (fun l => X.aux_sym_1545 l) p D (t i) j) • y := by
      refine aux_lem_11803 hi (fun D i => ?_) fun D i => ?_
      · rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ((aux_lem_3859 X _ _ D (t i) (t i)).pow_right j).eq]
      · rw [map_mul, mul_smul]
    exact ha.trans (e1.trans e2)

end MeasureMatrixNs4

open MeasureMatrixNs4 in
theorem finsupp_sum_lem_11 {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) (r : ℕ) {y : Ω.F}
    (hy : ∀ k, AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : Unit) => y) (t : ℕ → (aux_sym_7932 p)ˣ) :
    AuxNs2139 p (fun D (_ : Unit) =>
            auxDef_4375 ((X.aux_decl_439 (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).tor p D (t D))⁻¹ • y)
      (fun D _ => auxDef_4375 (auxDef_5832 (fun l => X.aux_sym_1545 l) p D (t D) (r + 1)) • y) := by
  have hs : ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun l => Finsupp.single l (l : ℤ)) (r + 1)
  have hy' : ∀ k, AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : ℕ) => y := fun k => aux_lem_20962 (hy k) ℕ
  rw [hs]
  have h1 := aux_lem_19940 X (hy' (∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ))) t
  have h2 := finset_finsupp_mem_lem_2 X hy' t (r + 1)
  exact (h1.trans h2).comp fun D (_ : Unit) => D

end aux_sym_10207.AuxNs829.AuxNs3775
