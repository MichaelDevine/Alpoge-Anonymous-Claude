module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Matrix.MatrixIdealRingHom3
import Proofs.Ideal.IdealRingHomDistEq
import Proofs.Convex.ConvexMatrixTendstoMem2
import Proofs.Measure.MeasureIntegralFilter11
import Proofs.Measure.MeasureIntegralMatrixEq7
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249 aux_sym_10020
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}

theorem aux_eq_lem_14934 {T : aux_sym_4249.aux_sym_223} {U : T.Sub Unit} (hU : T.AuxNs94 U) {t : ℝ} (ht : 0 ≤ t) :
    T.aux_sym_9569 (-t) U ⊓ T.o = U := by
  have h_step_10594 : T.o ∈ T.C Unit := by simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using (aux_sym_4249.aux_sym_223.aux_mem_lem_2553 (T := T) (ι := Unit))
  have h1 : T.aux_sym_9569 (-t) (T.aux_sym_9569 t T.o) = T.o := by
    rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ h_step_10594, neg_add_cancel, aux_sym_4249.aux_sym_223.aux_eq_lem_845 h_step_10594]
  have h2 : T.aux_sym_9569 (-t) (T.aux_sym_9569 t U) = U := by
    rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hU.1, neg_add_cancel, aux_sym_4249.aux_sym_223.aux_eq_lem_845 hU.1]
  have hp : U ⊓ T.aux_sym_9569 t T.o = T.aux_sym_9569 t U := by
    simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using hU.2.2 t ht
  calc T.aux_sym_9569 (-t) U ⊓ T.o = T.aux_sym_9569 (-t) U ⊓ T.aux_sym_9569 (-t) (T.aux_sym_9569 t T.o) := by rw [h1]
    _ = T.aux_sym_9569 (-t) (U ⊓ T.aux_sym_9569 t T.o) := (aux_sym_4249.aux_sym_223.aux_eq_lem_5686 _ hU.1 (T.aux_sym_7336 t _ h_step_10594)).symm
    _ = U := by rw [hp, h2]

theorem aux_mem_lem_431 {T : aux_sym_4249.aux_sym_223} : T.o ∈ T.C Unit := by
  simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using (aux_sym_4249.aux_sym_223.aux_mem_lem_2553 (T := T) (ι := Unit))

theorem aux_le_lem_4374 {T : aux_sym_4249.aux_sym_223} {S U n : T.Sub Unit} (hS : T.AuxNs94 S) (hU : T.AuxNs94 U) (hn : n ∈ T.C Unit)
    {b N : ℝ} (h_step_20824 : b ≤ N) (aux_sym_10764 : n ≤ T.aux_sym_9569 (1 - b) T.o ⊔ T.aux_sym_9569 (-N) U) :
    T.aux_sym_9569 b (n ⊓ T.aux_sym_9569 (-b) S) ≤ S ⊓ T.aux_sym_3054 1 U := by
  have h_step_10594 := aux_mem_lem_431 (T := T)
  have hSo : S ≤ T.o := by simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using hS.2.1
  have hmem : T.aux_sym_9569 (1 - b) T.o ⊔ T.aux_sym_9569 (-N) U ∈ T.C Unit :=
    (T.C Unit).sup_mem (T.aux_sym_7336 _ _ h_step_10594) (T.aux_sym_7336 _ _ hU.1)
  have e1 : T.aux_sym_9569 b (n ⊓ T.aux_sym_9569 (-b) S) = T.aux_sym_9569 b n ⊓ S := by
    rw [aux_sym_4249.aux_sym_223.aux_eq_lem_5686 _ hn (T.aux_sym_7336 _ _ hS.1), ← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hS.1, add_neg_cancel,
      aux_sym_4249.aux_sym_223.aux_eq_lem_845 hS.1]
  have e2 : T.aux_sym_9569 b (T.aux_sym_9569 (1 - b) T.o ⊔ T.aux_sym_9569 (-N) U) = T.aux_sym_9569 1 T.o ⊔ T.aux_sym_9569 (-(N - b)) U := by
    rw [aux_sym_4249.aux_sym_223.aux_eq_lem_4766 _ (T.aux_sym_7336 _ _ h_step_10594) (T.aux_sym_7336 _ _ hU.1), ← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ h_step_10594,
      ← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hU.1]
    congr 2 <;> ring
  have h1 : T.aux_sym_9569 b n ≤ T.aux_sym_9569 1 T.o ⊔ T.aux_sym_9569 (-(N - b)) U := by
    rw [← e2]; exact (aux_sym_4249.aux_sym_223.aux_sym_4375 b hn hmem).2 aux_sym_10764
  have h2 : (T.aux_sym_9569 1 T.o ⊔ T.aux_sym_9569 (-(N - b)) U) ⊓ T.o = T.aux_sym_9569 1 T.o ⊔ U := by
    rw [sup_inf_assoc_of_le _ (T.aux_sym_2354 1 zero_le_one _ h_step_10594), aux_eq_lem_14934 hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.aux_sym_9569 b n ⊓ S ≤ (T.aux_sym_9569 1 T.o ⊔ T.aux_sym_9569 (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.aux_sym_9569 1 T.o ⊔ U := h2
    _ = T.aux_sym_3054 1 U := by simp [aux_sym_4249.aux_sym_223.aux_sym_3054, aux_sym_4249.aux_sym_223.aux_eq_lem_16223, sup_comm]

theorem ennreal_finset_le_lem {T : aux_sym_4249.aux_sym_223} {S n : T.Sub Unit} (hS : T.AuxNs94 S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n)
    {N : ℕ} {U : ℕ → T.Sub Unit} (hU : ∀ b, T.AuxNs94 (U b))
    (aux_sym_10764 : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.aux_sym_9569 (1 - (b : ℝ)) T.o ⊔ T.aux_sym_9569 (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.aux_sym_9569 (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.aux_sym_332 (T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U b))) := by
  have h_step_10594 := aux_mem_lem_431 (T := T)
  have hSo : S ≤ T.o := by simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using hS.2.1
  intro m
  induction m with
  | zero =>
    intro _
    have : n ⊓ T.aux_sym_9569 (-((0 : ℕ) : ℝ)) S = S := by
      rw [Nat.cast_zero, neg_zero, aux_sym_4249.aux_sym_223.aux_eq_lem_845 hS.1]; exact inf_eq_right.2 (hSo.trans hon)
    rw [this, AuxStruct318.aux_eq_zero_lem_1373]; exact bot_le
  | succ m ih =>
    intro hm
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have a1 : T.aux_sym_9569 (-(m : ℝ)) S ≤ T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S :=
      aux_sym_4249.aux_sym_223.aux_sym_9837 (by push_cast; linarith) hS.1
    have a2 : T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S ⊓ T.aux_sym_9569 (-(m : ℝ)) T.o = T.aux_sym_9569 (-(m : ℝ)) S := by
      have : T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S = T.aux_sym_9569 (-(m : ℝ)) (T.aux_sym_9569 (-1) S) := by
        rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hS.1]; congr 1; push_cast; ring
      rw [this, ← aux_sym_4249.aux_sym_223.aux_eq_lem_5686 _ (T.aux_sym_7336 _ _ hS.1) h_step_10594, aux_eq_lem_14934 hS zero_le_one]
    have h_step_31735 : (n ⊓ T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.aux_sym_9569 (-(m : ℝ)) S) =
        (n ⊓ T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.aux_sym_9569 (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.aux_sym_7336 _ _ hS.1)
    have hle : T.aux_sym_9569 ((m + 1 : ℕ) : ℝ) (n ⊓ T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S) ≤
        T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U (m + 1)) :=
      (aux_le_lem_4374 hS (hU _) hn (by exact_mod_cast hm) (aux_sym_10764 (m + 1) (by omega) hm)).trans
        (inf_le_inf_right _ (by simp only [aux_sym_4249.aux_sym_223.aux_sym_3054]; exact le_sup_left))
    have hwo : T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U (m + 1)) ≤ T.o.pow Unit := by
      rw [aux_sym_4249.aux_sym_223.aux_eq_lem_16223]
      exact inf_le_left.trans (sup_le hSo (by simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using T.aux_sym_2354 1 zero_le_one _ h_step_10594))
    have hfin := aux_sym_4249.AuxNs227.aux_ne_lem_109 hwo zero_le_one
    have aux_sym_5024 : T.rel (n ⊓ T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.aux_sym_9569 (-(m : ℝ)) S) ≤
        ENNReal.ofReal (T.aux_sym_332 (T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U (m + 1)))) := by
      rw [AuxStruct318.aux_eq_lem_146 _ h_step_31735, ← aux_sym_4249.aux_sym_223.aux_eq_lem_9031 ((m + 1 : ℕ) : ℝ) hXC (T.aux_sym_7336 _ _ h_step_10594),
        ← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ h_step_10594]
      have e : ((m + 1 : ℕ) : ℝ) + -(m : ℝ) = 1 := by push_cast; ring
      rw [e, aux_sym_4249.aux_sym_223.aux_sym_332, ENNReal.ofReal_toReal hfin]
      simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using AuxStruct318.aux_le_lem_5168 _ hle (T.aux_sym_9569 1 T.o)
    calc T.rel (n ⊓ T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S) S
        ≤ T.rel (n ⊓ T.aux_sym_9569 (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.aux_sym_9569 (-(m : ℝ)) S) +
            T.rel (n ⊓ T.aux_sym_9569 (-(m : ℝ)) S) S := AuxStruct318.aux_le_lem_7259 _ _ _ _
      _ ≤ ENNReal.ofReal (T.aux_sym_332 (T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U (m + 1)))) +
            ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.aux_sym_332 (T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U b))) :=
          add_le_add aux_sym_5024 (ih hmN)
      _ = ∑ b ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (T.aux_sym_332 (T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U b))) := by
          rw [Finset.sum_Icc_succ_top (by omega), add_comm]

theorem finset_sum_le_lem_8 {T : aux_sym_4249.aux_sym_223} {S n : T.Sub Unit} (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    {N : ℕ} (hnN : n ≤ T.aux_sym_9569 (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.AuxNs94 (U b))
    (aux_sym_10764 : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.aux_sym_9569 (1 - (b : ℝ)) T.o ⊔ T.aux_sym_9569 (-(N : ℝ)) (U b)) :
    T.aux_sym_6907 S n ≤ ∑ b ∈ Finset.Icc 1 N, T.aux_sym_332 (T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U b)) := by
  rw [aux_sym_4249.aux_sym_223.aux_eq_lem_8850 hS hn hnN, aux_sym_4249.aux_sym_223.aux_eq_lem_16223, aux_sym_4249.aux_sym_223.aux_sym_204]
  have hch := ennreal_finset_le_lem hS (T.fld_1412 Unit hn) hon hU aux_sym_10764 N le_rfl
  have hnn : ∀ b, 0 ≤ T.aux_sym_332 (T.aux_sym_3054 1 S ⊓ T.aux_sym_3054 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.aux_sym_9569 (-(N : ℝ)) S))]

theorem aux_le_lem_3746 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_4249.aux_sym_9762 𝔏) {z : aux_sym_6440 𝔏}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {N : ℕ}
    (hR : aux_sym_6440.AuxNs381 z N) :
    v.T.o ≤ (v.fld_2693 (z.aux_sym_366 N)).pt.1 ∧
    (v.fld_2693 (z.aux_sym_366 N)).pt.1 ≤ v.T.aux_sym_9569 (-((2 * N : ℕ) : ℝ)) v.T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * N → (v.fld_2693 (z.aux_sym_366 N)).pt.1 ≤
      v.T.aux_sym_9569 (1 - (b : ℝ)) v.T.o ⊔ v.T.aux_sym_9569 (-((2 * N : ℕ) : ℝ)) (v.aux_sym_2528 ((z.aux_sym_366 N).step b)) := by
  have h_step_10594 : v.T.o ∈ v.T.C Unit := aux_mem_lem_431
  have hfin : (Set.range (z.aux_sym_366 N).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - N, by simp⟩
  have h_step_12054 := v.fld_791 (z.aux_sym_366 N) hfin
  have h_step_35476 : ∀ S, v.aux_sym_2528 S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h_step_38546 : ∀ S, v.aux_sym_2528 S ≤ v.T.o := fun S => by
    simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using (v.pure S).2.1
  have h_step_35415 : ∀ β S, v.T.aux_sym_9569 (-β) (v.aux_sym_2528 S) ≤ v.T.aux_sym_9569 (-β) v.T.o := fun β S =>
    (aux_sym_4249.aux_sym_223.aux_sym_4375 _ (h_step_35476 S) h_step_10594).2 (h_step_38546 S)
  have h_step_34892 : ∀ β : ℝ, ((2 * N : ℕ) : ℝ) < β → v.T.aux_sym_9569 (-β) (v.aux_sym_2528 ((z.aux_sym_366 N).step β)) = ⊥ := by
    intro β hβ
    have : (z.aux_sym_366 N).step β = ⊥ := by
      simp only [aux_sym_6440.aux_sym_3903]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, v.aux_eq_lem_7196, aux_sym_4249.aux_sym_223.aux_eq_lem_13946]
  refine ⟨?_, ?_, ?_⟩
  · apply h_step_12054.1
    refine ⟨0, ?_⟩
    have : (z.aux_sym_366 N).step 0 = ⊤ := by
      simp only [aux_sym_6440.aux_sym_3903, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, v.aux_eq_lem_9487, neg_zero]
    exact aux_sym_4249.aux_sym_223.aux_eq_lem_845 h_step_10594
  · apply h_step_12054.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [h_step_34892 β hβ]; exact bot_le
    · push Not at hβ
      exact (h_step_35415 β _).trans (aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith) h_step_10594)
  · intro b hb1 hb2
    have h_step_50695 := h_step_35476 ((z.aux_sym_366 N).step b)
    apply h_step_12054.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [h_step_34892 β hβ]; exact bot_le
    · push Not at hβ
      by_cases h_step_27026 : β ≤ (b : ℝ) - 1
      · exact ((h_step_35415 β _).trans (aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith) h_step_10594)).trans le_sup_left
      · push Not at h_step_27026
        refine le_sup_of_le_right ?_
        have aux_sym_5024 : (z.aux_sym_366 N).step β ≤ (z.aux_sym_366 N).step b := by
          simp only [aux_sym_6440.aux_sym_3903]
          rw [hzi (β - N)]
          apply z.anti
          have : ((b : ℤ) - N) ≤ ⌈β - N⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc v.T.aux_sym_9569 (-β) (v.aux_sym_2528 ((z.aux_sym_366 N).step β))
            ≤ v.T.aux_sym_9569 (-β) (v.aux_sym_2528 ((z.aux_sym_366 N).step b)) :=
              (aux_sym_4249.aux_sym_223.aux_sym_4375 _ (h_step_35476 _) h_step_50695).2 (v.aux_sym_2528.monotone aux_sym_5024)
          _ ≤ v.T.aux_sym_9569 (-((2 * N : ℕ) : ℝ)) (v.aux_sym_2528 ((z.aux_sym_366 N).step b)) :=
              aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith) h_step_50695

theorem finset_sum_eq_lem_111 (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at *; omega
  · intro i hi; simp only [Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem aux_le_lem_10400 (Z : aux_sym_5890 B ι R) (S : M.Sub Unit) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.T.aux_sym_6907 (B.aux_sym_2528 S) (B.aux_sym_195.aux_sym_344 z).pt.1 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (Z.red S)) (Z.auxDef_6224 z).aux_sym_2728 := by
  obtain ⟨aux_sym_7579, h_step_12408⟩ := aux_sym_6440.nnreal_exists_lem_5 hz
  set N : ℕ := ⌈(aux_sym_7579 : ℝ)⌉₊ with h_step_50861
  have h_step_10213 : (aux_sym_7579 : ℝ) ≤ N := Nat.le_ceil _
  have hR : aux_sym_6440.AuxNs381 z N := ⟨fun a ha => h_step_12408.low a (by linarith), fun a ha => h_step_12408.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := aux_le_lem_3746 B.aux_sym_195 hz hzi hR
  have hpure := B.fld_288 S
  have h_step_20283 := finset_sum_le_lem_8 hpure.1 (B.aux_sym_195.fld_2693 (z.aux_sym_366 N)).pt.2 h1 h2
    (U := fun b => B.aux_sym_2528 ((z.aux_sym_366 N).step b)) (fun b => (B.fld_288 _).1) h3
  simp only [aux_lem_16743 Z] at h_step_20283
  have hnz : (B.aux_sym_195.fld_2693 z).pt.1 ∈ B.T.L Unit := (B.aux_sym_195.fld_2693 z).pt.2
  have e2 : (B.aux_sym_195.aux_sym_344 z).pt.1 = B.T.aux_sym_9569 (-(-z.aux_sym_181)) (B.aux_sym_195.fld_2693 z).pt.1 := by
    rw [neg_neg]; exact B.aux_sym_195.aux_eq_lem_4658 z
  have hna : (B.aux_sym_195.fld_2693 (z.aux_sym_366 N)).pt.1 = B.T.aux_sym_9569 (-(N : ℝ)) (B.aux_sym_195.fld_2693 z).pt.1 :=
    B.aux_sym_195.aux_eq_lem_8442 z N
  have aux_sym_6691 := aux_sym_4249.aux_sym_223.aux_eq_lem_15594 hpure.1 hnz (-z.aux_sym_181)
  have aux_sym_5404 := aux_sym_4249.aux_sym_223.aux_eq_lem_15594 hpure.1 hnz (N : ℝ)
  rw [hna, aux_sym_5404] at h_step_20283
  have aux_sym_9763 : Z.red (⊥ : M.Sub Unit) = ⊥ :=
    (aux_sym_3844.aux_eq_lem_8229 bot_le (by rw [Z.aux_sym_9838, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398])).symm
  have hIS : aux_sym_10033.MeasureIntegralNs26.AuxNs5847 (Z.auxDef_6224 z) := by
    intro a; rw [aux_sym_5890.aux_sym_4084, aux_sym_5890.aux_sym_4084, hzi a]
  have h_step_10338 : aux_sym_6440.AuxNs381 (Z.auxDef_6224 z) N :=
    ⟨fun a ha => by rw [aux_sym_5890.aux_sym_4084, hR.low a ha, Z.aux_sym_8649],
     fun a ha => by rw [aux_sym_5890.aux_sym_4084, hR.high a ha, aux_sym_9763]⟩
  have hip := aux_sym_10033.MeasureIntegralNs26.AuxNs5847.aux_eq_lem_11018 hIS h_step_10338 (Z.red S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * N), aux_sym_3844.aux_sym_6360 (M := R)
      (Z.red S ⊓ Z.red ((z.aux_sym_366 N).step b)) =
      ∑ i ∈ Finset.range (2 * N), aux_sym_4249.val (Z.red S ⊓ (Z.auxDef_6224 z).step (N - i)) := by
    rw [finset_sum_eq_lem_111]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * N := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * N - i : ℕ) : ℝ) - N = N - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_5890.aux_sym_4084, aux_sym_6440.aux_sym_3903, hc]
  have h_step_47938 : aux_sym_6129 (aux_sym_6440.aux_sym_294 (Z.red S)) (Z.auxDef_6224 z).aux_sym_2728 =
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (Z.red S)) (Z.auxDef_6224 z) + (-(Z.auxDef_6224 z).aux_sym_181) * (aux_sym_6440.aux_sym_294 (Z.red S)).aux_sym_181 :=
    aux_sym_6440.aux_eq_lem_12527 _ _ _
  have aux_sym_1515 : aux_sym_4249.val (Z.red S) = aux_sym_3844.aux_sym_6360 S := by rw [aux_sym_3844.aux_eq_lem_4150, Z.aux_sym_9838]
  rw [aux_sym_6440.aux_eq_lem_8348, aux_sym_1515, (Z.aux_eq_lem_3563 z).1] at h_step_47938
  have h_step_38892 : B.T.aux_sym_6907 (B.aux_sym_2528 S) (B.aux_sym_195.aux_sym_344 z).pt.1 =
      B.T.aux_sym_6907 (B.aux_sym_2528 S) (B.aux_sym_195.fld_2693 z).pt.1 + -z.aux_sym_181 * B.T.aux_sym_332 (B.aux_sym_2528 S) := by
    rw [e2]; exact aux_sym_6691
  rw [h_step_38892, h_step_47938, hpure.2]
  rw [hpure.2] at h_step_20283
  rw [aux_sym_1515] at hip
  linarith

end aux_sym_9833.Field.AuxNs281
