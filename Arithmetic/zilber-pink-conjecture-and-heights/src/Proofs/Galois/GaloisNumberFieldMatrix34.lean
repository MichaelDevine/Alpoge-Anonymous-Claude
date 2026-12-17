module
public import Proofs.Measure.MeasureIntegrableIntegralEqZero11
public import Proofs.Measure.MeasureIntegralGalois19
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.NumberField.NumberFieldMatrixNormLe
public import Proofs.Galois.GaloisNumberFieldNnreal20
public import Proofs.Galois.GaloisNumberFieldNnreal17
public import Proofs.Measure.MeasureIntegralGaloisEq5
public import Proofs.Measure.MeasureIntegrableIntegralLe87
public import Proofs.Finset.FinsetEq12
public import Proofs.Measure.MeasureFilterDist24
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureIntegrableEventuallyDefs
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureFilterEnnrealEq10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace GaloisNumberFieldNs47
open aux_sym_4249

theorem aux_lem_10155 {R : Type} [CommRing R] {M : AuxStruct26 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 U ι S) : AuxStruct26.AuxNs457 V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem aux_lem_2783 {R : Type} [CommRing R] {M N : AuxStruct26 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : AuxStruct26.AuxNs457 U ι S) : AuxStruct26.AuxNs457 V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.aux_sym_2216]; exact .map t ha
  | comap t _ hb => rw [φ.matrix_fld_24]; exact .comap t hb

theorem aux_lem_10226 (I : Finset aux_sym_247) : ∀ (k : ℕ) (I₀ : Finset aux_sym_247),
    ∃ (g : Fin k → aux_sym_4202 aux_sym_247) (J : Fin k → Finset aux_sym_247),
      (∀ j, ∃ I', I ⊆ I' ∧ (aux_sym_3124 I').move (g j).1 = aux_sym_3124 (J j) ∧ (aux_sym_90 I').move (g j).1 = aux_sym_90 (J j)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ j, Disjoint (J j) I₀
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, I₀ => by
    obtain ⟨g, J, hm, hd, h0⟩ := aux_lem_10226 I k I₀
    obtain ⟨I', g', hdisj, -, hf, ho⟩ :=
      aux_sym_4249.FinsetNs4.finset_eq_lem_107 (I ∪ I₀ ∪ Finset.univ.biUnion J)
    have aux_sym_5952 : ∀ j, Disjoint (J j) I' := fun j =>
      Finset.disjoint_of_subset_left
        ((Finset.subset_biUnion_of_mem J (Finset.mem_univ j)).trans Finset.subset_union_right) hdisj
    refine ⟨Fin.snoc (α := fun _ => aux_sym_4202 aux_sym_247) g g', Fin.snoc (α := fun _ => Finset aux_sym_247) J I', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ⟨_, Finset.subset_union_left.trans Finset.subset_union_left, by simpa using hf,
          by simpa using ho⟩
      · simpa using hm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (aux_sym_5952 j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using aux_sym_5952 i
        | cast j =>
          simpa using hd i j (fun e => hij (by rw [e]))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using (Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_left) hdisj).symm
      · simpa using h0 j

theorem sum_eq_of_finset_lem_167 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (f : X → ℝ) (h0 : f 0 = 0)
    (aux_sym_1264 : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (aux_sym_4518 s u) = ∑ i ∈ s, f (u i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList s (fun i => f (u i))]
  generalize s.toList = l
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, aux_sym_1264, ih]

theorem aux_mem_lem_1732 {L' : Type} [aux_sym_7861 L'] {D : Set L'} (hD : AuxNs3635 D) {S : L'} (hS : S ∈ D) (t : ℝ) :
    (aux_sym_6440.aux_sym_294 S).step t ∈ D := by
  rw [aux_sym_6440.aux_sym_4019]
  split_ifs
  exacts [hD.top, hS, hD.bot]

theorem finset_mem_of_galois_number_field_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)
    {D : Set (h.W.M.Sub Unit)} (hD : AuxNs3635 D) {k : ℕ} (u : Fin k → h.W.M.F)
    (hu : ∀ j t, (u j).step t ∈ D) (t : ℝ) : (aux_sym_4518 Finset.univ u).step t ∈ D := by
  have hc : AuxNs5943 {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨fun t => hD.aux_sym_8603 t, fun c y hy => hD.aux_sym_10291 c hy, fun x hx y hy => hD.aux_lem_27740 hx hy⟩
  exact (hc.aux_sym_4518 (fun j _ => hu j)) t

end GaloisNumberFieldNs47

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem finset_card_le_lem_58 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct4 k A) :
    ∃ aux_sym_9065 : ℝ, ∀ I₀ : Finset aux_sym_247, ∃ (T : Fin k → h.W.M.Sub Unit) (J : Fin k → Finset aux_sym_247),
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (∀ j, Disjoint (J j) I₀) ∧
      ∀ j, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F (J j)) Unit (T j) ∧
        AuxStruct315.aux_decl_247 (T j) (A j) ≤ 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) ∧ -h.auxDef_6549 (T j) ≤ aux_sym_9065 := by
  have hε : (0 : ℝ) < 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    positivity
  choose aux_sym_8380 h_step_58 h_step_43698 using fun j => h.dense Unit (A j) _ hε
  choose I hI using fun j => aux_exists_lem_524 (W := h.W) (h_step_58 j)
  refine ⟨∑ j, |h.auxDef_6549 (aux_sym_8380 j)|, fun I₀ => ?_⟩
  obtain ⟨g, J, hm, hdisj, h0⟩ := GaloisNumberFieldNs47.aux_lem_10226 (Finset.univ.biUnion I) k I₀
  refine ⟨fun j => (h.W.act.hom (g j)).app Unit (aux_sym_8380 j), J, hdisj, h0, fun j => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨I', h_step_336, hf, ho⟩ := hm j
    refine GaloisNumberFieldNs47.aux_lem_2783 _ (fun S hS => mem_of_finset_lem_21 hf ho hS) ?_
    exact GaloisNumberFieldNs47.aux_lem_10155
      (subset_of_finset_lem_5 ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans h_step_336)) (hI j)
  · have hfix := hA.fixed j (g j)
    calc AuxStruct315.aux_decl_247 ((h.W.act.hom (g j)).app Unit (aux_sym_8380 j)) (A j)
        = AuxStruct315.aux_decl_247 ((h.W.act.hom (g j)).app Unit (aux_sym_8380 j)) ((h.W.act.hom (g j)).app Unit (A j)) := by
          rw [hfix]
      _ ≤ AuxStruct315.aux_decl_247 (aux_sym_8380 j) (A j) :=
          AuxStruct315.aux_le_lem_4863 (OrderHomClass.mono _)
            (fun a => by rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]; exact h.W.fld_1840 _ _ _) _ _
      _ = AuxStruct315.aux_decl_247 (A j) (aux_sym_8380 j) := AuxStruct315.aux_eq_lem_10867 _ _
      _ ≤ _ := (h_step_43698 j).le
  · have aux_sym_8921 : h.auxDef_6549 ((h.W.act.hom (g j)).app Unit (aux_sym_8380 j)) = h.auxDef_6549 (aux_sym_8380 j) := by
      simp only [Ext.auxDef_6549]
      rw [h.aux_sym_10225, h.deg.act _ _ (h.aux_sym_10175 _ (h_step_58 j))]
    rw [aux_sym_8921]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |h.auxDef_6549 (aux_sym_8380 i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

theorem finset_card_eq_zero_lem : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset aux_sym_247), x.aux_sym_181 = 0 →
    ∃ (φ : h.W.M.F) (J : Finset aux_sym_247), h.AuxNs1526 φ ∧ φ.aux_sym_181 = 0 ∧ AuxNs6681 J φ ∧ Disjoint J I₀ ∧
      aux_sym_740 φ (8 * (Fintype.card h.D : ℝ) ^ 2 * aux_sym_2804 (aux_sym_10645 x)) ∧ AuxNs3846 (x ⊞₂ φ) ∧
      h.aux_decl_136 φ ≤ c * aux_sym_2804 (aux_sym_10645 x) := by
  classical
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    exact_mod_cast this
  generalize hd : (Fintype.card h.D : ℝ) = d at aux_sym_1538 ⊢
  have aux_sym_6653 : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.card_le_lem_26
  have aux_sym_5302 : (k : ℝ) ≤ d := by rw [← hd]; exact_mod_cast hk
  obtain ⟨aux_sym_9065, hT⟩ := h.finset_card_le_lem_58 hA
  obtain ⟨T, J, -, -, h_step_1243⟩ := hT ∅
  rw [hd] at h_step_1243
  set h_step_32604 := Finset.univ.biUnion J with h_step_18984
  have h_step_835 : finsetDef_67 aux_sym_1917.AuxNs392 h.W.F h_step_32604 ⊆ h.W.aux_decl_72 := by
    rintro U ⟨y, a, hy, -, rfl⟩
    exact ⟨y, a, hy, rfl⟩
  have h_step_39332 : ∀ j, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F h_step_32604) Unit (T j) := fun j =>
    GaloisNumberFieldNs47.aux_lem_10155 (subset_of_finset_lem_5 (Finset.subset_biUnion_of_mem J (Finset.mem_univ j))) (h_step_1243 j).1
  have h_step_33833 : ∀ j, h.W.AuxNs457 (T j) := fun j => GaloisNumberFieldNs47.aux_lem_10155 h_step_835 (h_step_39332 j)
  obtain ⟨F, h_step_9403, hF⟩ := GaloisNumberFieldNs25.finset_lem_2 h T h_step_33833
  set c' : ℝ := ∑ U ∈ F, |h.auxDef_6549 U| with hc'
  have h_step_51377 : 0 ≤ c' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_step_33338 : ∀ U ∈ F, -h.auxDef_6549 U ≤ c' := fun U hU =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun U => |h.auxDef_6549 U|) (fun _ _ => abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx => ?_⟩
  set θ := aux_sym_2804 (aux_sym_10645 x) with hθ
  have h_step_54337 : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i => by
    rw [aux_sym_3844.aux_eq_lem_4150, ← hd]; exact h.card_le_lem_98 _ (hA.fixed i) (hA.ne_bot i)
  have h_step_18960 : ∀ i, 0 < val (A i) := fun i => lt_of_lt_of_le (by positivity) (hlg i)
  have h_step_3712 : ∀ i, 1 ≤ val (A i) * d := fun i => (div_le_iff₀ aux_sym_6653).1 (hlg i)
  have h_step_54988 : ∀ i, |aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A i))| ≤ θ := fun i => (h.aux_iff_lem_667 hA x x).2.2 i
  have hb : ∀ i, |aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A i)) / val (A i)| ≤ d * θ := by
    intro i
    rw [abs_div, abs_of_pos (h_step_18960 i), div_le_iff₀ (h_step_18960 i)]
    calc |aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A i))| ≤ θ * 1 := by rw [mul_one]; exact h_step_54988 i
      _ ≤ θ * (val (A i) * d) := mul_le_mul_of_nonneg_left  (h_step_3712 i) h_step_54337
      _ = d * θ * val (A i) := by ring
  have aux_sym_10077 : ∀ i j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
      AuxStruct315.aux_decl_247 (T j) (A j) / val (A i) := by
    intro i j
    have hl := h_step_18960 i
    rw [Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hmono : val (T i ⊓ A i) ≤ val (A i) := AuxStruct315.strict.monotone inf_le_right
      have hrel : val (A i) - val (T i ⊓ A i) ≤ AuxStruct315.aux_decl_247 (T i) (A i) := by
        have : val (A i) ≤ val (T i ⊔ A i) := AuxStruct315.strict.monotone le_sup_right
        unfold AuxStruct315.aux_decl_247; linarith
      rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hl]; exact hmono),
        one_sub_div hl.ne']
      exact div_le_div_of_nonneg_right hrel hl.le
    · rw [sub_zero, abs_of_nonneg (div_nonneg (aux_sym_7861.aux_sym_10201 _) hl.le)]
      apply div_le_div_of_nonneg_right _ hl.le
      have hbot : T j ⊓ A i ⊓ A j = ⊥ := by rw [inf_assoc, hA.aux_sym_9193 i j hij, inf_bot_eq]
      have aux_sym_3024 := AuxStruct315.aux_sym_4634 (T j ⊓ A i) (A j)
      rw [hbot, aux_sym_7861.val_bot] at aux_sym_3024
      have h1 : val (T j ⊓ A i ⊔ A j) ≤ val (T j ⊔ A j) :=
        AuxStruct315.strict.monotone (sup_le_sup_right inf_le_left _)
      have h2 : val (T j ⊓ A j) ≤ val (A j) := AuxStruct315.strict.monotone inf_le_right
      unfold AuxStruct315.aux_decl_247; linarith
  have h_step_5363 : ∀ i, ∑ j, |(fun i j => val (T j ⊓ A i) / val (A i) : Matrix (Fin k) (Fin k) ℝ) i j -
      (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    intro i
    have h_step_12338 : ∀ j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
        d * (1 / (10 * d ^ 2)) := by
      intro j
      refine (aux_sym_10077 i j).trans ?_
      rw [div_le_iff₀ (h_step_18960 i)]
      calc AuxStruct315.aux_decl_247 (T j) (A j) ≤ 1 / (10 * d ^ 2) * 1 := by rw [mul_one]; exact (h_step_1243 j).2.1
        _ ≤ 1 / (10 * d ^ 2) * (val (A i) * d) := mul_le_mul_of_nonneg_left (h_step_3712 i) (by positivity)
        _ = d * (1 / (10 * d ^ 2)) * val (A i) := by ring
    calc _ ≤ ∑ _j : Fin k, d * (1 / (10 * d ^ 2)) := Finset.sum_le_sum fun j _ => h_step_12338 j
      _ = k * (d * (1 / (10 * d ^ 2))) := by simp
      _ ≤ d * (d * (1 / (10 * d ^ 2))) := mul_le_mul_of_nonneg_right aux_sym_5302 (by positivity)
      _ = 1 / 10 := by
          have := aux_sym_6653.ne'
          first | (field_simp; done) | (field_simp; ring)
  obtain ⟨c, h_step_16341, hc⟩ := NumberFieldMatrixNs7.aux_lem_3257 _ h_step_5363
    (fun i => aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A i)) / val (A i)) (mul_nonneg aux_sym_6653.le h_step_54337) hb
  set cc : Fin k → ℝ≥0 := fun j => ⟨c j, (hc j).1⟩ with hcc
  have h_step_4545 : ∀ j, (cc j : ℝ) = c j := fun j => rfl
  set aux_sym_1453 : h.W.M.F := aux_sym_4518 Finset.univ fun j => cc j • aux_sym_6440.aux_sym_294 (T j) with h_step_16293
  have h_step_43524 : ∀ z : h.W.M.F, aux_sym_6129 (0 : h.W.M.F) z = 0 := fun z => by
    simp [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_2804, dist_comm]
  have h_step_5502 : ∀ i, aux_sym_6129 aux_sym_1453 (aux_sym_6440.aux_sym_294 (A i)) = -aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [h_step_16293, GaloisNumberFieldNs47.sum_eq_of_finset_lem_167 (fun y => aux_sym_6129 y (aux_sym_6440.aux_sym_294 (A i))) (h_step_43524 _)
      (fun y z => (h.aux_iff_lem_667 hA y z).2.1 i)]
    have hi := h_step_16341 i
    beta_reduce at hi
    simp only [aux_sym_1725, aux_sym_6440.aux_eq_lem_4130, h_step_4545]
    have hl := (h_step_18960 i).ne'
    have : ∑ j, c j * val (T j ⊓ A i) =
        val (A i) * ∑ j, val (T j ⊓ A i) / val (A i) * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    rw [this, hi]
    first | (field_simp; done) | (field_simp; ring)
  have h_step_54013 : ∑ i, val (A i) = 1 := by
    have := hA.sum ⊤
    simp only [top_inf_eq] at this
    have hm1 : aux_sym_3844.aux_sym_6360 (⊤ : h.W.M.Sub Unit) = 1 := h.W.mass
    simp only [aux_sym_3844.aux_eq_lem_4150]
    rw [this, hm1]
  have hμ : aux_sym_1453.aux_sym_181 = 2 * (d * θ) := by
    rw [← MeasureIntegralNs20.sum_eq_lem_216 h hA aux_sym_1453]
    simp only [h_step_5502, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, h_step_54013,
      MeasureIntegralNs20.sum_eq_lem_216 h hA x, hx]
    ring
  have h_step_38792 : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ := by
    calc ∑ j, (cc j : ℝ) ≤ ∑ _j : Fin k, 4 * (d * θ) := Finset.sum_le_sum fun j _ => (hc j).2
      _ = k * (4 * (d * θ)) := by simp
      _ ≤ d * (4 * (d * θ)) := mul_le_mul_of_nonneg_right aux_sym_5302 (by positivity)
      _ = 4 * d ^ 2 * θ := by ring
  obtain ⟨hr0, hr1⟩ := GaloisNumberFieldNs97.finset_sum_le_of_nnreal_lem_4 h T cc
  have h_step_27078 : h.AuxNs1526 aux_sym_1453 := by
    unfold Ext.AuxNs1526
    exact ⟨F.finite_toSet.subset (by rintro _ ⟨a, rfl⟩; exact hF cc a), fun a => h_step_9403 _ (hF cc a)⟩
  have h_step_46732 : aux_sym_1453.aux_sym_2728 = ((1 : ℝ≥0) • aux_sym_1453).aux_sym_366 (-aux_sym_1453.aux_sym_181) := by rw [one_smul]; rfl
  have h_step_27840 : h.AuxNs1526 aux_sym_1453.aux_sym_2728 := by rw [h_step_46732]; exact h.aux_lem_6378 1 _ h_step_27078
  have h_step_42243 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  have h_step_55995 : ∀ t, aux_sym_1453.aux_sym_2728.step t = aux_sym_1453.step (t + 2 * (d * θ)) := fun t => by
    rw [h_step_46732, one_smul, aux_sym_6440.aux_sym_3903, hμ, sub_neg_eq_add]
  have hD := aux_lem_27251 (W := h.W) (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F h_step_32604)
  have h_step_9375 : AuxNs6681 h_step_32604 aux_sym_1453.aux_sym_2728 := by
    apply of_finset_lem_191
    intro t
    rw [h_step_55995]
    rw [h_step_16293]
    exact GaloisNumberFieldNs47.finset_mem_of_galois_number_field_lem h hD _ (fun j t => hD.aux_sym_10291 (cc j)
      (GaloisNumberFieldNs47.aux_mem_lem_1732 hD
        (aux_sym_3844.aux_mem_lem_811 (M := h.W.M) (𝒰 := finsetDef_67 aux_sym_1917.AuxNs392 h.W.F h_step_32604) (h_step_39332 j))) t) _
  obtain ⟨g, I', h_step_42495, h_step_55464⟩ := finset_exists_lem_3 h_step_32604 I₀
  refine ⟨g • aux_sym_1453.aux_sym_2728, I', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AuxStruct53.aux_eq_lem_22]; exact h.aux_lem_31271 g h_step_27840
  · rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_14757]; exact aux_sym_6440.aux_eq_zero_lem_991 h_step_42243 aux_sym_1453
  · have := AuxNs6681.aux_sym_8974 (I := ∅) (by simpa using h_step_9375) h_step_55464 (Finset.disjoint_empty_left _)
    simpa using this
  · exact Finset.disjoint_of_subset_right Finset.subset_union_right h_step_42495
  · unfold aux_sym_740
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 : (0 : ℝ) ≤ 4 * d - 1 := by linarith
      have hle : -(8 * d ^ 2 * θ) + 2 * (d * θ) ≤ 0 := by
        nlinarith [mul_nonneg aux_sym_6653.le h_step_54337, mul_nonneg (mul_nonneg aux_sym_6653.le h_step_54337) h4]
      rw [aux_eq_lem_12783, h_step_55995, hr0 _ hle, map_top]
    · have hlt : ∑ j, (cc j : ℝ) < a + 2 * (d * θ) := by
        nlinarith [h_step_38792, ha, mul_nonneg (sq_nonneg d) h_step_54337, mul_nonneg aux_sym_6653.le h_step_54337]
      rw [aux_eq_lem_12783, h_step_55995, hr1 _ hlt, map_bot]
  · refine (h.aux_iff_lem_667 hA (x ⊞₂ g • aux_sym_1453.aux_sym_2728) x).1.2 fun i => ?_
    have hfix : g • aux_sym_6440.aux_sym_294 (A i) = aux_sym_6440.aux_sym_294 (A i) := by
      refine aux_sym_6440.ext (funext fun t => ?_)
      rw [aux_eq_lem_12783, aux_sym_6440.aux_sym_4019]
      split_ifs
      · exact map_top ((h.W.act.hom g).app Unit)
      · exact hA.fixed i g
      · exact map_bot ((h.W.act.hom g).app Unit)
    have aux_sym_6613 : aux_sym_6129 (g • aux_sym_1453.aux_sym_2728) (aux_sym_6440.aux_sym_294 (A i)) = aux_sym_6129 aux_sym_1453.aux_sym_2728 (aux_sym_6440.aux_sym_294 (A i)) := by
      conv_lhs => rw [← hfix]
      rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_13580]
    rw [(h.aux_iff_lem_667 hA x (g • aux_sym_1453.aux_sym_2728)).2.1 i, aux_sym_6613, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_8348, h_step_5502, hμ]
    ring
  · rw [AuxStruct53.aux_eq_lem_22, h.aux_eq_lem_13898 g h_step_27840, h_step_46732, h.eq_of_nnreal_lem_178, NNReal.coe_one, one_mul]
    have h_step_12408 : 0 ≤ ∑ j, (cc j : ℝ) := Finset.sum_nonneg fun j _ => (cc j).2
    have hR : aux_sym_740 aux_sym_1453 (∑ j, (cc j : ℝ)) := by
      unfold aux_sym_740
      exact ⟨hr0 _ (neg_nonpos.2 h_step_12408), fun a ha => hr1 a ha⟩
    refine (MeasureIntegrableNs48.aux_le_lem_7530 h aux_sym_1453 h_step_27078 h_step_12408 h_step_51377 hR fun a => h_step_33338 _ (hF cc a)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h_step_38792 h_step_51377, mul_nonneg (mul_nonneg (sq_nonneg d) h_step_54337) h_step_51377]

end Ext

end aux_sym_9833.Field
