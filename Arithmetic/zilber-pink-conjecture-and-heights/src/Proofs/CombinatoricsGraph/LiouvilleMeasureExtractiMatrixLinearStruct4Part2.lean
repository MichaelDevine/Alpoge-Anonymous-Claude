module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2654CombinatoricsGraphIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2654CoreArithmeticLe
import Proofs.ConvexMeasure.CoreArithmeticNs2654ConvexMeasureIntegrablePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

abbrev MatrixLinearStruct4 (I : Finset matrixDef_658) : Type := (n : I) → Fin (ConvexMeasureTypeclass.size (n : matrixDef_658))

def CMFieldProperties (I : Finset matrixDef_658) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → MatrixLinearStruct4 I // ∀ a, #{i | ω i = a} * Fintype.card (MatrixLinearStruct4 I) = 2 ^ j}

instance (I : Finset matrixDef_658) (j : ℕ) : Fintype (CMFieldProperties I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset matrixDef_658) (j : ℕ) : DecidableEq (CMFieldProperties I j) :=
  inferInstanceAs (DecidableEq {_ω // _})

abbrev ConvexMeasureNs544 (I : Finset matrixDef_658) (j : ℕ) : Type := Fin (2 ^ j) → Finset (MatrixLinearStruct4 I)

variable {I J : Finset matrixDef_658} {j : ℕ}

open Classical in
def IsSubmoduleIffPred (Y : ConvexMeasureNs106 matrixDef_658) (a : MatrixLinearStruct4 I) : Finset (MatrixLinearStruct4 I) :=
  univ.filter fun b => Y (extend_2 I a) (extend_2 I b)

def CMFieldProperties.convexMeasureDef_462 (Y : ConvexMeasureNs106 matrixDef_658) (ω : CMFieldProperties I j) : ConvexMeasureNs544 I j := fun i => IsSubmoduleIffPred Y (ω.1 i)

def logDef_70 (Y : ConvexMeasureNs106 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) : ℝ :=
  Real.log #(univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j))

def MatrixLinearNs596 (I : Finset matrixDef_658) (j : ℕ) : ℝ := Real.log (Fintype.card (CMFieldProperties I j))

def absDef_16 (j : ℕ) : ℝ := √(2 / 2 ^ j)

def integralDef_22 (x : ConvexMeasureNs406 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) : ℝ :=
  absDef_16 j / 2 * ∫ t in Set.Ioi (0 : ℝ), logDef_70 (x t) I j

def CombinatoricsGraphNs1042 (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem CMFieldProperties.artin_galois_mem_lem_26 (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) (a : MatrixLinearStruct4 I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (MatrixLinearStruct4 I) = 2 ^ j :=
  CoreArithmeticNs2654.CombinatoricsGraphNs134.combinatorics_graph_eq_lem_4176 ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.artin_galois_mem_lem_26 g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem CMFieldProperties.combinatorics_graph_eq_lem_2822 (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) (i) :
    (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem CMFieldProperties.combinatorics_graph_eq_lem_5206 (Y : ConvexMeasureNs106 matrixDef_658) (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) :
    (g • ω).convexMeasureDef_462 Y = fun i => ω.convexMeasureDef_462 Y (g⁻¹ i) := rfl

theorem CMFieldProperties.combinatorics_graph_mem_of_poly_coeff_lem_2 (h : I ⊆ J) (ω : CMFieldProperties J j) (a : MatrixLinearStruct4 I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (MatrixLinearStruct4 I) = 2 ^ j :=
  CoreArithmeticNs2654.CombinatoricsGraphNs134.map (A := MatrixLinearStruct4 J) (B := MatrixLinearStruct4 I) (r := fun b (n : I) => b ⟨n, h n.2⟩)
    ω.2 (CoreArithmeticNs2654.card_eq_lem_472 (X := fun n : matrixDef_658 => Fin (ConvexMeasureTypeclass.size n)) h) a

def CMFieldProperties.tensor_liouville_le_lem_2 (h : I ⊆ J) (ω : CMFieldProperties J j) : CMFieldProperties I j :=
  ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.combinatorics_graph_mem_of_poly_coeff_lem_2 h⟩

private theorem card_eq_lem_212 (h : #I ≤ j) :
    Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (MatrixLinearStruct4 I) := by
  have : ∀ n : I, Fintype.card (Fin (ConvexMeasureTypeclass.size (n : matrixDef_658))) = 2 := fun _ => Fintype.card_fin 2
  rw [Fintype.card_fin, Fintype.card_pi, Finset.prod_congr rfl fun n _ => this n, prod_const,
    card_univ, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel h]

private theorem inj_eq_lem_4 (a : MatrixLinearStruct4 I) (n : I) : extend_2 I a n = a n := by
  simp [extend_2]

private theorem inj_iff_lem_2 : Function.Injective (extend_2 I : MatrixLinearStruct4 I → ConvexMeasureStruct2 matrixDef_658) :=
  fun a b h => funext fun n => by simpa [inj_eq_lem_4] using congrFun h n

private theorem core_arithmetic_eq_lem_344 {Y : ConvexMeasureNs106 matrixDef_658} {a b : MatrixLinearStruct4 I} :
    IsSubmoduleIffPred Y a = IsSubmoduleIffPred Y b ↔ Y (extend_2 I a) (extend_2 I b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb : b ∈ IsSubmoduleIffPred Y b := by simp [IsSubmoduleIffPred]
    rw [← h] at hb
    simpa [IsSubmoduleIffPred] using hb
  · ext c
    simp only [IsSubmoduleIffPred, mem_filter, mem_univ, true_and]
    exact ⟨Y.trans' (Y.symm' h), Y.trans' h⟩

private theorem CMFieldProperties.combinatorics_graph_iff_lem_190 {Y : ConvexMeasureNs106 matrixDef_658} {ω ω' : CMFieldProperties I j} :
    ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y ↔ ∀ i, Y (extend_2 I (ω.1 i)) (extend_2 I (ω'.1 i)) := by
  simp only [CMFieldProperties.convexMeasureDef_462, funext_iff, core_arithmetic_eq_lem_344]

theorem CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem (h : #I ≤ j) : Nonempty (CMFieldProperties I j) := by
  obtain ⟨ω, hω⟩ := CoreArithmeticNs2654.card_prop_lem_52 (card_eq_lem_212 h)
  exact ⟨⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := CoreArithmeticNs2654.CombinatoricsGraphNs134.matrix_linear_eventually_lem_138 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem combinatorics_graph_exists_lem_278 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.CombinatoricsGraphNs34) : ∃ E, CombinatoricsGraphNs1042 x E := by
  obtain ⟨I, hI⟩ := hx
  classical
  refine ⟨(hI.finite.toFinset.image fun Y => sSup {u | x u = Y}).filter (0 < ·),
    fun e he => (mem_filter.1 he).2, fun s t hs hst hE => by_contra fun coeff_ne_zero_of_val_lem => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hI.left t
  have combinatoricsGraphDef_132 : ∀ u, x u = x s → u ≤ t - ε := fun u hu => by
    by_contra hlt
    rcases le_or_gt u t with hut | htu
    · exact coeff_ne_zero_of_val_lem (hu.symm.trans (hc u ⟨by linarith, hut⟩))
    · exact coeff_ne_zero_of_val_lem (le_antisymm (hI.mono hst) ((hI.mono htu.le).trans hu.le))
  have h1 : s ≤ sSup {u | x u = x s} := le_csSup ⟨t - ε, combinatoricsGraphDef_132⟩ rfl
  have h2 : sSup {u | x u = x s} ≤ t - ε := csSup_le ⟨s, rfl⟩ combinatoricsGraphDef_132
  rcases hE _ (mem_filter.2 ⟨mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h1⟩) with h | h <;>
    linarith

theorem CombinatoricsGraphNs1042.mono {x : ConvexMeasureNs406 matrixDef_658} {E E' : Finset ℝ} (h : CombinatoricsGraphNs1042 x E) (hE : E ⊆ E')
    (h' : ∀ e ∈ E', 0 < e) : CombinatoricsGraphNs1042 x E' :=
  ⟨h', fun s t hs hst h_exp_le_hyp_114 => h.2 s t hs hst fun e he => h_exp_le_hyp_114 e (hE he)⟩

theorem CMFieldProperties.inj_le_lem_50 : Function.Injective (CMFieldProperties.convexMeasureDef_462 ⊥ : CMFieldProperties I j → ConvexMeasureNs544 I j) :=
  fun _ _ h => Subtype.ext (funext fun i => inj_iff_lem_2 (CMFieldProperties.combinatorics_graph_iff_lem_190.1 h i))

theorem CMFieldProperties.combinatorics_graph_eq_lem_3966 {Y Y' : ConvexMeasureNs106 matrixDef_658} (h : Y ≤ Y') {ω ω' : CMFieldProperties I j}
    (e : ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y) : ω.convexMeasureDef_462 Y' = ω'.convexMeasureDef_462 Y' :=
  CMFieldProperties.combinatorics_graph_iff_lem_190.2 fun i => h (CMFieldProperties.combinatorics_graph_iff_lem_190.1 e i)

theorem CMFieldProperties.combinatorics_graph_iff_lem_150 (h : I ⊆ J) {Y : ConvexMeasureNs106 matrixDef_658} (hY : Y.ArtinGaloisNs2186 I) (ω ω' : CMFieldProperties J j) :
    ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y ↔ (ω.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y = (ω'.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y := by
  have k : ∀ b : MatrixLinearStruct4 J, Y (extend_2 J b) (extend_2 I fun n : I => b ⟨n, h n.2⟩) :=
    fun b => hY (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => by simp [extend_2, hn, h hn])
  simp only [CMFieldProperties.combinatorics_graph_iff_lem_190]
  exact forall_congr' fun i => ⟨fun e => Y.trans' (Y.symm' (k _)) (Y.trans' e (k _)),
    fun e => Y.trans' (k _) (Y.trans' e (Y.symm' (k _)))⟩

theorem combinatorics_graph_eq_zero_lem_554 : logDef_70 ⊤ I j = 0 := by
  have : #(univ.image (CMFieldProperties.convexMeasureDef_462 ⊤ : CMFieldProperties I j → ConvexMeasureNs544 I j)) ≤ 1 := card_le_one.2 (by
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩
    exact CMFieldProperties.combinatorics_graph_iff_lem_190.2 fun _ => trivial)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [logDef_70, h]

theorem abs_le_lem_2136 (I : Finset matrixDef_658) : ∃ C : ℝ, ∀ (Y : ConvexMeasureNs106 matrixDef_658) (j : ℕ), #I ≤ j →
    |logDef_70 Y I j - 2 ^ j * artinGaloisDef_934 I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (MatrixLinearStruct4 I), fun Y j h => ?_⟩
  have key := CoreArithmeticNs2654.log_card_abs_le_lem_18 (by positivity) (card_eq_lem_212 h) (IsSubmoduleIffPred Y)
  have e2 : ∀ a : MatrixLinearStruct4 I, ({b | IsSubmoduleIffPred Y b = IsSubmoduleIffPred Y a} : Finset _) = IsSubmoduleIffPred Y a := fun a => by
    ext b; rw [mem_filter, core_arithmetic_eq_lem_344]; simp [IsSubmoduleIffPred, Y.comm']
  simp only [e2, Fintype.card_fin] at key
  have e1 : univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j) =
      (CoreArithmeticNs2654.IsCombinatoricsGraphIffPred16 _ _ (2 ^ j)).image (IsSubmoduleIffPred Y ∘ ·) := by
    ext L
    simp only [mem_image, mem_univ, true_and, CoreArithmeticNs2654.log_iff_lem_8]
    exact ⟨fun ⟨ω, h⟩ => ⟨ω.1, ω.2, h⟩, fun ⟨ω, hω, h⟩ => ⟨⟨ω, hω⟩, h⟩⟩
  have hl : Real.log ((2 ^ (j - #I) : ℕ) : ℝ) ≤ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := Real.log_two_lt_d9
    have : ((j - #I : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j #I
    calc ((j - #I : ℕ) : ℝ) * Real.log 2 ≤ (j - #I : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (Nat.cast_nonneg _)
      _ ≤ j := by linarith
  have matrix_linear_eq_lem_9940 : artinGaloisDef_934 I Y = univ.expect fun a => -Real.log ((IsSubmoduleIffPred Y a).dens : ℝ) := rfl
  rw [logDef_70, e1, matrix_linear_eq_lem_9940]
  rw [Nat.cast_pow, Nat.cast_ofNat] at key
  exact key.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem combinatorics_graph_prop_of_sum_lem_8 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.CombinatoricsGraphNs34) {n : ℕ} (e : Fin (n + 1) → ℝ)
    (he : StrictMono e) (h0 : e 0 = 0)
    (hE : CombinatoricsGraphNs1042 x (univ.image fun α : Fin n => e α.succ)) (I : Finset matrixDef_658) (j : ℕ) :
    integralDef_22 x I j =
      absDef_16 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * logDef_70 (x (e α.succ)) I j := by
  obtain ⟨I', hI⟩ := hx
  have hb : ∀ s t, 0 < s → s ≤ t → (∀ β : Fin n, e β.succ < s ∨ t ≤ e β.succ) → x s = x t :=
    fun s t hs hst h => hE.2 s t hs hst fun _ hu => by
      obtain ⟨β, -, rfl⟩ := mem_image.1 hu
      exact h β
  unfold integralDef_22
  rw [← h0, (CoreArithmeticNs2654.convex_measure_prop_of_integrable_mono_lem e he.monotone _ (fun α t ht => ?_)
    fun t ht => ?_).2]
  · have := he.monotone (Fin.zero_le α.castSucc)
    rw [hb t _ (by linarith [ht.1]) ht.2 fun β => ?_]
    rcases lt_or_ge β α with hβ | hβ
    · exact Or.inl ((he.monotone (Fin.succ_le_castSucc_iff.2 hβ)).trans_lt ht.1)
    · exact Or.inr (he.monotone (Fin.succ_le_succ_iff.2 hβ))
  · obtain ⟨t0, matrix_linear_exists_lem_1318⟩ := hI.high
    have := he.monotone (Fin.zero_le (Fin.last n))
    rw [hb t (max t t0) (by linarith) (le_max_left _ _)
      fun β => Or.inl ((he.monotone (Fin.le_last _)).trans_lt ht),
      top_unique (matrix_linear_exists_lem_1318.ge.trans (hI.mono (le_max_right _ _))), combinatorics_graph_eq_zero_lem_554]

theorem zmod_eq_of_lin_indep_lem_2 (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → ConvexMeasureNs106 matrixDef_658) (hY : Monotone Y)
    (h0 : Y 0 ≤ coreArithmeticDef_826 I) (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : CMFieldProperties I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logDef_70 (Y i.castSucc) I j - logDef_70 (Y i.succ) I j) ∧
      ∀ m ω ω', ω.convexMeasureDef_462 (Y m) = ω'.convexMeasureDef_462 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  obtain ⟨n, e, hn, he⟩ := CoreArithmeticNs2654.zmod_eq_of_lin_indep_lem_2 (X := CMFieldProperties I j)
    (G := Equiv.Perm (Fin (2 ^ j))) (fun m => CMFieldProperties.convexMeasureDef_462 (Y m))
    (fun m g ω ω' => by
      show (g • ω).convexMeasureDef_462 (Y m) = (g • ω').convexMeasureDef_462 (Y m) ↔ ω.convexMeasureDef_462 (Y m) = ω'.convexMeasureDef_462 (Y m)
      rw [CMFieldProperties.combinatorics_graph_iff_lem_190, CMFieldProperties.combinatorics_graph_iff_lem_190]
      exact ⟨fun h i => by simpa [CMFieldProperties.combinatorics_graph_eq_lem_2822] using h (g i), fun h i => h _⟩)
    (fun _ _ _ => CMFieldProperties.combinatorics_graph_eq_lem_3966 (hY Fin.castSucc_lt_succ.le))
    (fun ω ω' h => Subtype.ext (funext fun i => funext fun a => by
      simpa [inj_eq_lem_4] using CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (h0 (CMFieldProperties.combinatorics_graph_iff_lem_190.1 h i)) a a.2))
    (fun ω ω' => by rw [hq]; exact CMFieldProperties.combinatorics_graph_iff_lem_190.2 fun _ => trivial)
  refine ⟨n, e, fun i => ?_, he⟩
  have pos : ∀ m, 0 < #(univ.image (CMFieldProperties.convexMeasureDef_462 (Y m) : CMFieldProperties I j → ConvexMeasureNs544 I j)) :=
    fun _ => (univ_nonempty.image _).card_pos
  have h := hn i
  have hni : n i ≠ 0 := fun h' => (pos i.castSucc).ne' (by rw [h, h', zero_mul])
  rw [logDef_70, logDef_70, h, Nat.cast_mul, Real.log_mul (by exact_mod_cast hni)
    (by exact_mod_cast (pos _).ne'), add_sub_cancel_right]

private theorem combinatorics_graph_eq_lem_896 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (MatrixLinearStruct4 I), ∀ a, extend_2 I (τ a) = g (extend_2 I a) := by
  have key : ∀ a : MatrixLinearStruct4 I, extend_2 I (fun n : I => g (extend_2 I a) n) = g (extend_2 I a) :=
    fun a => funext fun n => by
      by_cases hn : n ∈ I
      · simp [extend_2, hn]
      · simp [extend_2, hn, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.1 (extend_2 I a)) n hn]
  have inj : Function.Injective fun a : MatrixLinearStruct4 I => fun n : I => g (extend_2 I a) n :=
    fun a b h => inj_iff_lem_2 (g.injective (by
      rw [← key a, ← key b]; exact congrArg (extend_2 I) h))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), key⟩

theorem combinatorics_graph_iff_lem_18 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : CMFieldProperties I j ≃ CMFieldProperties I j, ∀ (Y : ConvexMeasureNs106 matrixDef_658) ω ω',
      (e ω).convexMeasureDef_462 (Y.move g) = (e ω').convexMeasureDef_462 (Y.move g) ↔ ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y := by
  obtain ⟨τ, hτ⟩ := combinatorics_graph_eq_lem_896 hg
  let f (τ : Equiv.Perm (MatrixLinearStruct4 I)) (ω : CMFieldProperties I j) : CMFieldProperties I j :=
    ⟨fun i => τ (ω.1 i), CoreArithmeticNs2654.CombinatoricsGraphNs134.combinatorics_graph_exists_lem_466 ω.2 τ⟩
  let e : CMFieldProperties I j ≃ CMFieldProperties I j := ⟨f τ, f τ.symm,
    fun ω => Subtype.ext (funext fun _ => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun _ => τ.apply_symm_apply _)⟩
  have he : ∀ ω i, (e ω).1 i = τ (ω.1 i) := fun _ _ => rfl
  exact ⟨e, fun Y ω ω' => by
    simp only [CMFieldProperties.combinatorics_graph_iff_lem_190, he, hτ, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, Equiv.symm_apply_apply]⟩

theorem combinatorics_graph_iff_lem_450 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) (h : I ⊆ J) :
    Renaming g J :=
  CombinatoricsGraphNs422.combinatorics_graph_iff_lem_450 hg h

end PlacedTensorLiouville.LiouvilleMeasureExtraction
