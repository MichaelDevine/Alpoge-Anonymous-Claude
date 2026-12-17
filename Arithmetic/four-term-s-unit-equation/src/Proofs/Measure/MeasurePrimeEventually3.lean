module

public import Proofs.Measure.MeasurePolyTendstoIff
public import Proofs.Measure.MeasurePrimeFilterLe2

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
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := nnreal_lem_19 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem dist_le_lem_155 {M : aux_sym_3844.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • aux_decl_664 R (Q • x.aux_decl_133 A)) ≤ dist x (x.aux_decl_133 A) + (Q⁻¹ : ℝ≥0) * √M.aux_sym_127 := by
  refine (dist_triangle _ (x.aux_decl_133 A) _).trans (add_le_add le_rfl ?_)
  have aux_sym_7862 : (Q • x.aux_decl_133 A).AuxNs381 (R : ℝ≥0) := ((aux_sym_6440.of_nnreal_lem_371 x A).smul Q).mono (by exact_mod_cast hR)
  have e : x.aux_decl_133 A = Q⁻¹ • Q • x.aux_decl_133 A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [aux_decl_664, aux_sym_7862.aux_eq_lem_10710]
  nth_rw 1 [e]
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left ((aux_sym_6440.dist_le_lem_299 one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem aux_lem_3694 {M : aux_sym_3844.{0} K} {x : M.F} {R : ℕ} (h : AuxNs2652 x R) : x.AuxNs381 (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{0} K} {M' : aux_sym_3844.{0} K} {U : aux_sym_3844.AuxNs398 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → aux_sym_6424 M'} {R : ℕ}

theorem aux_lem_23612 (hw : ∀ v ∈ N, ∀ i, AuxNs2652 (w v i) R) (hy : ∀ v ∈ N, AuxNs2594 U (w v) (y v)) :
    AuxNs2594 U (fun i => aux_sym_10283 p N (fun v => w v i) s) (aux_sym_10283 p N y s) := by
  have int : ∀ v ∈ N, AuxNs2652 (y v) R := fun v aux_sym_6589 => (hy v aux_sym_6589).aux_lem_5670 (hw v aux_sym_6589)
  rw [aux_eq_lem_4451 p N y s int, funext fun i => aux_eq_lem_4451 p N (fun v => w v i) s fun v aux_sym_6589 => hw v aux_sym_6589 i]
  refine aux_lem_3224 (aux_eq_lem_8127 (D := fun i => detFinsetCardDef N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (aux_ne_zero_lem_515 s))
  have aux_sym_6589 := (N.equivFin.symm v).2
  simp only [detFinsetCardDef, fun i => (hw _ aux_sym_6589 i).aux_decl_664, (int _ aux_sym_6589).aux_decl_664]
  exact (hy _ aux_sym_6589).aux_eq_lem_13347 (hw _ aux_sym_6589) a

theorem nnreal_lem_52 (hw : ∀ v ∈ N, ∀ i, AuxNs2652 (w v i) R) (hy : ∀ v ∈ N, AuxNs2594 U (w v) (y v)) (e : ℕ) :
    AuxNs2594 U (fun i => aux_sym_10283 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (aux_sym_10283 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (aux_sym_196 p e), (AuxNs1460.aux_decl_111 K p).up e v ∈ N := fun v aux_sym_6589 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 aux_sym_6589
    rwa [AuxNs1460.aux_eq_lem_7907]
  simp only [aux_lem_19408]
  exact (aux_lem_23612 p _ _ (fun v aux_sym_6589 => hw _ (mem v aux_sym_6589)) fun v aux_sym_6589 => hy _ (mem v aux_sym_6589)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem aux_lem_14989 {C : ℝ} (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, AuxNs2532 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, AuxNs2652 (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := eventually_filter_le_of_finset_lem_3 N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => aux_decl_664 _ ((p : ℝ≥0) ^ e • (x v i).aux_decl_133 A),
    fun v i => aux_lem_6400 _ _, hA.mono fun i hi v aux_sym_6589 => (dist_le_lem_155 _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).aux_sym_127 ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v aux_sym_6589]

end aux_sym_4249.aux_sym_1256.AuxNs3785
