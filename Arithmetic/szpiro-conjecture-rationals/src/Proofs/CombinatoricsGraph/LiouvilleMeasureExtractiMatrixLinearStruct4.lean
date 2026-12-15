module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff
import Proofs.CombinatoricsGraph.CoreArithmeticNs2654CombinatoricsGraphIff
import Proofs.CoreArithmetic.CoreArithmeticNs2654CoreArithmeticEq
import Proofs.ConvexMeasure.CoreArithmeticNs2654ConvexMeasureIntegrable

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

abbrev MatrixLinearStruct4 (I : Finset matrixDef_658) : Type := (n : I) → Fin (ConvexMeasureTypeclass.size (n : matrixDef_658))

def CMFieldProperties (I : Finset matrixDef_658) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → MatrixLinearStruct4 I // ∀ a, #{i | ω i = a} * Fintype.card (MatrixLinearStruct4 I) = 2 ^ j}

instance (I : Finset matrixDef_658) (j : ℕ) : Fintype (CMFieldProperties I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset matrixDef_658) (j : ℕ) : DecidableEq (CMFieldProperties I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev ConvexMeasureNs544 (I : Finset matrixDef_658) (j : ℕ) : Type := Fin (2 ^ j) → Finset (MatrixLinearStruct4 I)

variable {I J : Finset matrixDef_658} {j : ℕ}

open Classical in
def IsSubmoduleIffPred (Y : ConvexMeasureNs106 matrixDef_658) (a : MatrixLinearStruct4 I) : Finset (MatrixLinearStruct4 I) := univ.filter fun b => Y (extend_2 I a) (extend_2 I b)

def CMFieldProperties.convexMeasureDef_462 (Y : ConvexMeasureNs106 matrixDef_658) (ω : CMFieldProperties I j) : ConvexMeasureNs544 I j := fun i => IsSubmoduleIffPred Y (ω.1 i)

def logDef_70 (Y : ConvexMeasureNs106 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) : ℝ :=
  Real.log #(univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j))

def MatrixLinearNs596 (I : Finset matrixDef_658) (j : ℕ) : ℝ := Real.log (Fintype.card (CMFieldProperties I j))

def absDef_16 (j : ℕ) : ℝ := √(2 / 2 ^ j)

def integralDef_22 (x : ConvexMeasureNs406 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) : ℝ := absDef_16 j / 2 * ∫ t in Set.Ioi (0 : ℝ), logDef_70 (x t) I j

def CombinatoricsGraphNs1042 (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem CMFieldProperties.artin_galois_mem_lem_26 (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) (a : MatrixLinearStruct4 I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (MatrixLinearStruct4 I) = 2 ^ j := CoreArithmeticNs2654.CombinatoricsGraphNs134.combinatorics_graph_eq_lem_4176 ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.artin_galois_mem_lem_26 g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem CMFieldProperties.combinatorics_graph_eq_lem_2822 (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem CMFieldProperties.combinatorics_graph_eq_lem_5206 (Y : ConvexMeasureNs106 matrixDef_658) (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) :
    (g • ω).convexMeasureDef_462 Y = fun i => ω.convexMeasureDef_462 Y (g⁻¹ i) := rfl

theorem CMFieldProperties.combinatorics_graph_mem_of_poly_coeff_lem_2 (h : I ⊆ J) (ω : CMFieldProperties J j) (a : MatrixLinearStruct4 I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (MatrixLinearStruct4 I) = 2 ^ j :=
  CoreArithmeticNs2654.CombinatoricsGraphNs134.map ω.2 (CoreArithmeticNs2654.card_eq_lem_472 h fun n : matrixDef_658 => Fin (ConvexMeasureTypeclass.size n)) a

def CMFieldProperties.tensor_liouville_le_lem_2 (h : I ⊆ J) (ω : CMFieldProperties J j) : CMFieldProperties I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.combinatorics_graph_mem_of_poly_coeff_lem_2 h⟩

private theorem card_le_lem_32 : Fintype.card (MatrixLinearStruct4 I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem card_eq_lem_212 (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (MatrixLinearStruct4 I) := by
  rw [Fintype.card_fin, card_le_lem_32, ← pow_add, Nat.sub_add_cancel h]

private theorem inj_eq_lem_4 (a : MatrixLinearStruct4 I) (n : I) : extend_2 I a n = a n := dite_eq_left n.2

private theorem inj_iff_lem_2 : Function.Injective (extend_2 I : MatrixLinearStruct4 I → ConvexMeasureStruct2 matrixDef_658) := fun a b e =>
  funext fun n => by rw [← inj_eq_lem_4 a, e, inj_eq_lem_4]

private theorem core_arithmetic_eq_lem_344 {Y : ConvexMeasureNs106 matrixDef_658} {a b : MatrixLinearStruct4 I} : IsSubmoduleIffPred Y a = IsSubmoduleIffPred Y b ↔ Y (extend_2 I a) (extend_2 I b) := by
  simp only [IsSubmoduleIffPred, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem CMFieldProperties.combinatorics_graph_iff_lem_190 {Y : ConvexMeasureNs106 matrixDef_658} {ω ω' : CMFieldProperties I j} :
    ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y ↔ ∀ i, Y (extend_2 I (ω.1 i)) (extend_2 I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties.convexMeasureDef_462, core_arithmetic_eq_lem_344]

theorem CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem (h : #I ≤ j) : Nonempty (CMFieldProperties I j) := by
  obtain ⟨ω, hω⟩ := CoreArithmeticNs2654.card_prop_lem_52 (card_eq_lem_212 h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := CoreArithmeticNs2654.CombinatoricsGraphNs134.matrix_linear_eventually_lem_138 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem combinatorics_graph_exists_lem_278 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.CombinatoricsGraphNs34) : ∃ E, CombinatoricsGraphNs1042 x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : ConvexMeasureNs106 matrixDef_658) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have combinatoricsGraphDef_132 : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => coeff_ne_zero_of_val_lem <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, combinatoricsGraphDef_132⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ combinatoricsGraphDef_132
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem CombinatoricsGraphNs1042.mono {x : ConvexMeasureNs406 matrixDef_658} {E E' : Finset ℝ} (h : CombinatoricsGraphNs1042 x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    CombinatoricsGraphNs1042 x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem CMFieldProperties.inj_le_lem_50 : Function.Injective (CMFieldProperties.convexMeasureDef_462 ⊥ : CMFieldProperties I j → ConvexMeasureNs544 I j) :=
  fun _ _ e => Subtype.ext (funext fun i => inj_iff_lem_2 (CMFieldProperties.combinatorics_graph_iff_lem_190.1 e i))

theorem CMFieldProperties.combinatorics_graph_eq_lem_3966 {Y Y' : ConvexMeasureNs106 matrixDef_658} (h : Y ≤ Y') {ω ω' : CMFieldProperties I j} (e : ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y) :
    ω.convexMeasureDef_462 Y' = ω'.convexMeasureDef_462 Y' :=
  CMFieldProperties.combinatorics_graph_iff_lem_190.2 fun i => h (CMFieldProperties.combinatorics_graph_iff_lem_190.1 e i)

theorem CMFieldProperties.combinatorics_graph_iff_lem_150 (h : I ⊆ J) {Y : ConvexMeasureNs106 matrixDef_658} (hY : Y.ArtinGaloisNs2186 I) (ω ω' : CMFieldProperties J j) :
    ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y ↔ (ω.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y = (ω'.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y := by
  have hres (η : CMFieldProperties J j) (i) : Y (extend_2 J (η.1 i)) (extend_2 I ((η.tensor_liouville_le_lem_2 h).1 i)) :=
    hY (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => (inj_eq_lem_4 _ ⟨n, h hn⟩).trans (inj_eq_lem_4 ((η.tensor_liouville_le_lem_2 h).1 i) ⟨n, hn⟩).symm)
  simp only [CMFieldProperties.combinatorics_graph_iff_lem_190]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem combinatorics_graph_eq_zero_lem_554 : logDef_70 ⊤ I j = 0 := by
  have h : #(univ.image (CMFieldProperties.convexMeasureDef_462 ⊤ : CMFieldProperties I j → ConvexMeasureNs544 I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact CMFieldProperties.combinatorics_graph_iff_lem_190.2 fun _ => trivial
  rw [logDef_70]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem abs_le_lem_2136 (I : Finset matrixDef_658) : ∃ C : ℝ, ∀ (Y : ConvexMeasureNs106 matrixDef_658) (j : ℕ), #I ≤ j →
    |logDef_70 Y I j - 2 ^ j * artinGaloisDef_934 I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (MatrixLinearStruct4 I), fun Y j hj => ?_⟩
  have h := CoreArithmeticNs2654.log_card_abs_le_lem_18 (by positivity) (card_eq_lem_212 hj) (IsSubmoduleIffPred Y : MatrixLinearStruct4 I → Finset (MatrixLinearStruct4 I))
  have val_fld_5684 : (CoreArithmeticNs2654.IsCombinatoricsGraphIffPred16 (Fin (2 ^ j)) (MatrixLinearStruct4 I) (2 ^ j)).image (IsSubmoduleIffPred Y ∘ ·) =
      univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j) := by
    ext z
    simp only [mem_image, CoreArithmeticNs2654.log_iff_lem_8, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have h_mem_hyp_1784 (a : MatrixLinearStruct4 I) : ({b | IsSubmoduleIffPred Y b = IsSubmoduleIffPred Y a} : Finset (MatrixLinearStruct4 I)) = IsSubmoduleIffPred Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, core_arithmetic_eq_lem_344]
    simp only [IsSubmoduleIffPred, mem_filter, mem_univ, true_and]
  have diff_on_diff_exists_lem_8 : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, val_fld_5684] at h
  simp only [h_mem_hyp_1784, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem combinatorics_graph_prop_of_sum_lem_8 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.CombinatoricsGraphNs34) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : CombinatoricsGraphNs1042 x (univ.image fun α : Fin n => e α.succ)) (I : Finset matrixDef_658) (j : ℕ) :
    integralDef_22 x I j = absDef_16 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * logDef_70 (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have core_arithmetic_exists_lem_630 (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [integralDef_22, ← h0, (CoreArithmeticNs2654.convex_measure_prop_of_integrable_mono_lem e he.monotone (fun α => logDef_70 (x (e α.succ)) I j)
    (fun α t ht => by rw [core_arithmetic_exists_lem_630 α t ht]) fun t ht => by rw [htop t ht, combinatorics_graph_eq_zero_lem_554]).2]

theorem zmod_eq_of_lin_indep_lem_2 (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → ConvexMeasureNs106 matrixDef_658) (hY : Monotone Y) (h0 : Y 0 ≤ coreArithmeticDef_826 I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : CMFieldProperties I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logDef_70 (Y i.castSucc) I j - logDef_70 (Y i.succ) I j) ∧
      ∀ m ω ω', ω.convexMeasureDef_462 (Y m) = ω'.convexMeasureDef_462 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  have hinv (m) : CoreArithmeticNs2654.ArtinGaloisNs10 (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties.convexMeasureDef_462 (Y m) : CMFieldProperties I j → ConvexMeasureNs544 I j) :=
    fun g ω ω' => by
      simp only [CMFieldProperties.combinatorics_graph_iff_lem_190, CMFieldProperties.combinatorics_graph_eq_lem_2822]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (CMFieldProperties.convexMeasureDef_462 (Y 0) : CMFieldProperties I j → ConvexMeasureNs544 I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (inj_eq_lem_4 _ n).symm.trans <|
      (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (h0 (CMFieldProperties.combinatorics_graph_iff_lem_190.1 e i)) n n.2).trans (inj_eq_lem_4 _ n)
  obtain ⟨n, e, hn, he⟩ := CoreArithmeticNs2654.zmod_eq_of_lin_indep_lem_2 (fun m => (CMFieldProperties.convexMeasureDef_462 (Y m) : CMFieldProperties I j → ConvexMeasureNs544 I j)) hinv
    (fun i _ _ => CMFieldProperties.combinatorics_graph_eq_lem_3966 (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => CMFieldProperties.combinatorics_graph_iff_lem_190.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (CMFieldProperties.convexMeasureDef_462 (Y m) : CMFieldProperties I j → ConvexMeasureNs544 I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have core_arithmetic_le_lem_1142 : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [logDef_70, logDef_70, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 core_arithmetic_le_lem_1142) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem combinatorics_graph_eq_lem_896 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (MatrixLinearStruct4 I), ∀ a, extend_2 I (τ a) = g (extend_2 I a) := by
  let f (a : MatrixLinearStruct4 I) : MatrixLinearStruct4 I := fun n => g (extend_2 I a) n
  have hf (a) : extend_2 I (f a) = g (extend_2 I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact inj_eq_lem_4 (f a) ⟨n, hn⟩
    · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.1 _) n hn, extend_2, extend_2, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => inj_iff_lem_2 (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem combinatorics_graph_iff_lem_18 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : CMFieldProperties I j ≃ CMFieldProperties I j, ∀ (Y : ConvexMeasureNs106 matrixDef_658) ω ω',
      (e ω).convexMeasureDef_462 (Y.move g) = (e ω').convexMeasureDef_462 (Y.move g) ↔ ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y := by
  obtain ⟨τ, hτ⟩ := combinatorics_graph_eq_lem_896 hg
  let act (σ : Equiv.Perm (MatrixLinearStruct4 I)) (ω : CMFieldProperties I j) : CMFieldProperties I j := ⟨fun i => σ (ω.1 i), CoreArithmeticNs2654.CombinatoricsGraphNs134.combinatorics_graph_exists_lem_466 ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [CMFieldProperties.combinatorics_graph_iff_lem_190, CMFieldProperties.combinatorics_graph_iff_lem_190]
  refine forall_congr' fun i => ?_
  change (Y.move g) (extend_2 I (τ (ω.1 i))) (extend_2 I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, g.symm_apply_apply, g.symm_apply_apply]

theorem combinatorics_graph_iff_lem_450 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  CombinatoricsGraphNs422.combinatorics_graph_iff_lem_450 hg h

end PlacedTensorLiouville.LiouvilleMeasureExtraction
