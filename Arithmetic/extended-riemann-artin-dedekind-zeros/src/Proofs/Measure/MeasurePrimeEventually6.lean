module
public import Proofs.Measure.MeasurePolyTendstoIff2
public import Proofs.Measure.MeasurePrimeFilterLe7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3785
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem aux_lem_19408 [DecidableEq (OnePoint K)] {M : aux_sym_3844.{0} K} (w : OnePoint K → aux_sym_6424 M) (e : ℕ) :
    aux_sym_10283 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • aux_sym_10283 p (N.image (aux_sym_196 p e)) (fun v => w ((AuxNs1460.aux_decl_111 K p).up e v)) (aux_sym_196 p e s) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h := nnreal_lem_19 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hq, one_smul] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

omit [Infinite K] in
theorem dist_le_lem_155 {M : aux_sym_3844.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • aux_decl_664 R (Q • x.aux_decl_133 A)) ≤ dist x (x.aux_decl_133 A) + (Q⁻¹ : ℝ≥0) * √M.aux_sym_127 := by
  have hz : (Q • x.aux_decl_133 A).AuxNs381 ((R : ℝ≥0) : ℝ) :=
    ((aux_sym_6440.of_nnreal_lem_371 x A).smul Q).mono (by exact_mod_cast hR)
  have hr : dist (Q • x.aux_decl_133 A) (aux_decl_664 R (Q • x.aux_decl_133 A)) ≤ √M.aux_sym_127 := by
    simpa [aux_decl_664, hz.aux_eq_lem_10710, aux_sym_3844.aux_sym_10508] using aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (Q • x.aux_decl_133 A)
  have hd : dist (x.aux_decl_133 A) (Q⁻¹ • aux_decl_664 R (Q • x.aux_decl_133 A)) =
      ((Q⁻¹ : ℝ≥0) : ℝ) * dist (Q • x.aux_decl_133 A) (aux_decl_664 R (Q • x.aux_decl_133 A)) := by
    rw [← aux_sym_10020.dist_eq_of_nnreal_lem, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  calc _ ≤ dist x (x.aux_decl_133 A) + dist (x.aux_decl_133 A) (Q⁻¹ • aux_decl_664 R (Q • x.aux_decl_133 A)) := dist_triangle _ _ _
    _ ≤ _ := by rw [hd]; gcongr

omit [Infinite K] in
theorem aux_lem_3694 {M : aux_sym_3844.{0} K} {x : M.F} {R : ℕ} (h : AuxNs2652 x R) : x.AuxNs381 (R : ℝ≥0) := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← hlo]
    exact x.anti (by simpa using ha)
  · have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [hc a, ← hhi]
    exact x.anti (by exact_mod_cast (show (R : ℤ) + 1 ≤ ⌈a⌉ by omega))

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{0} K} {M' : aux_sym_3844.{0} K} {U : aux_sym_3844.AuxNs398 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → aux_sym_6424 M'} {R : ℕ}

theorem aux_lem_23612 (hw : ∀ v ∈ N, ∀ i, AuxNs2652 (w v i) R) (hy : ∀ v ∈ N, AuxNs2594 U (w v) (y v)) :
    AuxNs2594 U (fun i => aux_sym_10283 p N (fun v => w v i) s) (aux_sym_10283 p N y s) := by
  have hyR : ∀ v ∈ N, AuxNs2652 (y v) R := fun v aux_sym_6589 => (hy v aux_sym_6589).aux_lem_5670 (hw v aux_sym_6589)
  have e1 : ∀ i, aux_sym_10283 p N (fun v => w v i) s = aux_sym_7634 N (fun v => w v i) R s :=
    fun i => aux_eq_lem_4451 p N _ s fun v aux_sym_6589 => hw v aux_sym_6589 i
  refine aux_lem_3224 fun a => ?_
  simp only [e1, aux_eq_lem_4451 p N y s hyR]
  refine aux_eq_lem_8127 (D := fun i => detFinsetCardDef N (fun v => w v i) R) (D' := detFinsetCardDef N y R) (fun _ => rfl) (fun _ => rfl)
    (fun v b => ?_) (aux_ne_zero_lem_515 s) a
  have aux_sym_6589 := (N.equivFin.symm v).2
  have e2 : ∀ i, aux_decl_664 R (w (N.equivFin.symm v).1 i) = w _ i := fun i => (hw _ aux_sym_6589 i).aux_decl_664
  show (U.aux_sym_205 fun i => (aux_decl_664 R (w (N.equivFin.symm v).1 i)).step b) = (aux_decl_664 R (y (N.equivFin.symm v).1)).step b
  simp only [e2, (hyR _ aux_sym_6589).aux_decl_664]
  exact (hy _ aux_sym_6589).aux_eq_lem_13347 (hw _ aux_sym_6589) b

theorem nnreal_lem_52 (hw : ∀ v ∈ N, ∀ i, AuxNs2652 (w v i) R) (hy : ∀ v ∈ N, AuxNs2594 U (w v) (y v)) (e : ℕ) :
    AuxNs2594 U (fun i => aux_sym_10283 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (aux_sym_10283 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  simp only [aux_lem_19408]
  refine AuxNs2594.smul ?_ (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))
  refine aux_lem_23612 p _ _ (w := fun v => w ((AuxNs1460.aux_decl_111 K p).up e v)) (R := R)
    (Finset.forall_mem_image.2 fun u hu => by simpa [AuxNs1460.aux_eq_lem_7907] using hw u hu)
    (Finset.forall_mem_image.2 fun u hu => by simpa [AuxNs1460.aux_eq_lem_7907] using hy u hu)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem aux_lem_14989 {C : ℝ} (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, AuxNs2532 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, AuxNs2652 (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := eventually_filter_le_of_finset_lem_3 N hx (half_pos hε)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hQ : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have key : (((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0)) : ℝ) * √C ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at he
    rw [NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => aux_decl_664 _ (((p : ℝ≥0) ^ e) • (x v i).aux_decl_133 A),
    fun v i => aux_lem_6400 _ _, ?_⟩
  filter_upwards [hA] with i hi v aux_sym_6589
  refine (dist_le_lem_155 _ hQ (Nat.le_ceil _)).trans ?_
  linarith [hi v aux_sym_6589, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) (NNReal.coe_nonneg _)).trans key]

end aux_sym_4249.aux_sym_1256.AuxNs3785
