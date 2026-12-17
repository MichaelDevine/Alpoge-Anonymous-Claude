import Proofs.Metric.DistLogFinset2
import Proofs.Measure.MeasureZmodPrime53
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.ZMod.ZmodExpLog
import Proofs.Finset.FinsetCardSum55
import Proofs.Measure.MeasurableMeasureFinset3

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

def auxDef_13456 : Prop :=
  ∀ {A : aux_sym_279} (d : AuxNs273 A) (y : A.M.F) (R : ℕ) (g : aux_sym_4202), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R →
    A.AuxNs1526 (g • y) ∧ aux_sym_10033.AuxNs2652 (g • y) R ∧ d.D (g • y) = d.D y

theorem aux_lem_8302 : auxDef_13456 := fun d _ _ g hF hI =>
  ⟨hF.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, d.aux_eq_lem_5493 g hF⟩

def nnrealDef_73 : Prop :=
  ∀ {A : aux_sym_279} (d : AuxNs273 A) (y : A.M.F) (R k : ℕ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R →
    A.AuxNs1526 ((k : ℝ≥0) • y) ∧ aux_sym_10033.AuxNs2652 ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

theorem aux_lem_18163 : nnrealDef_73 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.aux_sym_2338 (k : ℝ≥0) 0 y
  rw [aux_sym_6440.aux_eq_lem_6083] at h
  rw [h, NNReal.coe_natCast]

def distNnrealDef_4 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → aux_decl_627 (Z α) (z α) π → S.fld_2872 + π + p ≤ 1 / 2 →
    ∃ y, A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (⌈(ξ : ℝ) * S.aux_sym_9537⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.aux_sym_4213) * ((j : ℕ) + 1) * S.κ * z α + S.aux_sym_2456) ∧
      ∀ P ∈ S.aux_sym_5528, ∀ E, AuxNs2068 ((P : ℕ) ^ n) Z E p →
        dist (A.auxDef_6224 P y) (S.aux_sym_5969 P E (Pi.single (α, j) ξ)) ≤ ξ * (S.aux_sym_3221 + S.auxDef_8258
            (S.fld_2872 + π + p)) + 2

theorem aux_lem_19574 : distNnrealDef_4 := by
  intro A d n S σ _ _ Z z π p α j ξ hz aux_sym_5944 hp
  obtain ⟨g, hg⟩ := aux_lem_21625 (Z α) (z α) π aux_sym_5944 (S.fld_812 _ hz)
  obtain ⟨fL, lL, aux_sym_5214, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, aux_sym_10730, aux_sym_8322, ny, ly⟩ := AuxNs2793.aux_lem_11091 d (fL.aux_sym_192 g) ξ
  refine ⟨y, aux_sym_10730, ly _ (AuxNs2793.aux_lem_1490 lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.aux_eq_lem_5493 g fL] at aux_sym_8322
    exact aux_sym_8322.trans (mul_le_mul_of_nonneg_left aux_sym_5214 ξ.coe_nonneg)
  have hζ := S.fld_76 P hP
  obtain ⟨E₀, h_step_35869, h_step_53416⟩ := hL P hP
  have loc : Loc (aux_sym_1256.aux_decl_140 (z α) 0) := ⟨_, aux_sym_1256.finset_lem_14 (z α) 0⟩
  have hoff : auxDef_8549 (auxDef_14037 g
      fun _ : Unit => aux_sym_1256.aux_decl_140 (z α) 0) (fun _ : Unit => Z α) π := by
    simpa [auxDef_8549, auxDef_14037] using hg
  have h_step_20940 := aux_lem_28465 _ _ _ _ _ _ (aux_lem_27181 _ _ _ _ h_step_35869 (fun _ => loc) g) hoff
  have aux_sym_3679 := aux_lem_20848 S (fun _ : Unit => Z α) P (fun u => aux_decl_574 g (E₀ u))
    (E ∘ AuxNs647.only α) (S.fld_2872 + π) p (Pi.single ((), j) 1) hP h_step_20940
    (aux_lem_13092 _ _ _ _ hE (AuxNs647.only α)) (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.aux_sym_2144 E₀ _ g h_step_35869.1] at aux_sym_3679
  have aux_sym_2955 : S.aux_sym_5969 P E (Pi.single (α, j) ξ) = ξ • S.aux_sym_5969 P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h_step_23599 : A.auxDef_6224 P (ξ • A.toAuxStruct53.aux_sym_192 g (S.lift (z α) j)) =
      ξ • (A.res P).aux_sym_192 g (A.auxDef_6224 P (S.lift (z α) j)) := by
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_279.aux_lem_31005]
  have h_step_43166 : dist (A.auxDef_6224 P y) (A.auxDef_6224 P (ξ • A.toAuxStruct53.aux_sym_192 g (S.lift (z α) j))) ≤ 2 :=
    ((aux_sym_279.aux_lem_20003 P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso : dist ((A.res P).aux_sym_192 g (A.auxDef_6224 P (S.lift (z α) j))) (g • S.aux_sym_5969 P E₀ (Pi.single ((), j)
      1))
      ≤ S.aux_sym_3221 := by
    rwa [AuxStruct53.aux_eq_lem_22, ((A.res P).aux_lem_11934 g).dist_eq]
  have h_step_12338 : dist ((A.res P).aux_sym_192 g (A.auxDef_6224 P (S.lift (z α) j))) (S.aux_sym_5969 P E (Pi.single (α, j) 1))
      ≤ S.aux_sym_3221 + S.auxDef_8258 (S.fld_2872 + π + p) := by
    rw [AuxNs647.aux_eq_lem_7732 hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso aux_sym_3679)
  calc dist (A.auxDef_6224 P y) (S.aux_sym_5969 P E (Pi.single (α, j) ξ))
      ≤ 2 + ξ * (S.aux_sym_3221 + S.auxDef_8258 (S.fld_2872 + π + p)) := by
        refine (dist_triangle _ (A.auxDef_6224 P (ξ • A.toAuxStruct53.aux_sym_192 g (S.lift (z α) j))) _).trans
          (add_le_add h_step_43166 ?_)
        rw [h_step_23599, aux_sym_2955, aux_sym_10020.dist_eq_of_nnreal_lem]
        exact mul_le_mul_of_nonneg_left h_step_12338 ξ.coe_nonneg
    _ = ξ * (S.aux_sym_3221 + S.auxDef_8258 (S.fld_2872 + π + p)) + 2 := add_comm _ _

def nnrealCardSumDef_2 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ aux_decl_627 (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.aux_sym_9537⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.aux_sym_1745 → S.fld_2872 + π + p ≤ 1 / 2 →
    ∃ y, A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (Fintype.card (σ × Fin n) * r) ∧
        d.D y ≤ nnrealCardSumDef_4 S z a ∧
      AuxNs4748 S Z a y
          ((∑ x, (a x : ℝ)) * (S.aux_sym_3221 + S.auxDef_8258 (S.fld_2872 + π + p)) + Fintype.card (σ ×
              Fin n) *
              (2 + S.auxDef_9810)) p
        (2 * nnrealCardSumDef_4 S z a / S.η)

theorem aux_lem_15739 : nnrealCardSumDef_2 := by
  intro A d n S σ _ _ Z z π p a r aux_sym_5944 hr hcard hπ
  choose y aux_sym_10730 ly aux_sym_2073 ry using fun x : σ × Fin n =>
    aux_lem_19574 S Z z π p x.1 x.2 (a x) (aux_sym_5944 x.1).1 (aux_sym_5944 x.1).2 hπ
  obtain ⟨Y, err, aux_sym_1053, hY⟩ := AuxNs5013.card_exists_of_finset_lem d y S.aux_sym_9712 (r := r) S.fld_1139 aux_sym_10730
    (fun x => (ly x).aux_sym_224 (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at aux_sym_1053
  have hD : ∑ x, d.D (y x) + Fintype.card (σ × Fin n) * (2 * S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^
      2) ≤
      nnrealCardSumDef_4 S z a := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => aux_sym_2073 x
    rw [nnrealCardSumDef_4]
    linarith
  obtain ⟨B, hB, h_step_52168⟩ := aux_lem_19811 S err (nnrealCardSumDef_4 S z a) S.η
    hY.aux_sym_4207 S.fld_2681 fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.aux_sym_3481 hY.fin]
  refine ⟨Y, hY.fin, aux_sym_1053, ?_, B, hB, fun P hP h_step_55255 E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.fld_76 P hP
  have aux_sym_4691 : S.aux_sym_5969 P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have h_step_23599 := hY.red P (fun w => S.aux_sym_5969 P E w) (fun x => Pi.single x (a x)) aux_sym_4691
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at h_step_23599
  have h_step_12338 : ∑ x, dist (A.auxDef_6224 P (y x)) (S.aux_sym_5969 P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.aux_sym_3221 + S.auxDef_8258 (S.fld_2872 + π + p)) + Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.aux_sym_1745 : ℝ) * err P) ≤ S.auxDef_9810 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_step_52168 P hP h_step_55255) (by positivity))
  calc dist (A.auxDef_6224 P Y) (S.aux_sym_5969 P E a) ≤ _ := h_step_23599
    _ ≤ _ := add_le_add h_step_12338 (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring

end aux_sym_4781.AuxNs6801
