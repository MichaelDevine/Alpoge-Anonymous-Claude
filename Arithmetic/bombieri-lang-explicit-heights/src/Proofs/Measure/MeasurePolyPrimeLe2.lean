module

public import Proofs.Measure.MeasurePolyMatrixDefs4
public import Proofs.Measure.MeasurePolyPrimeLe
import Proofs.Measure.MeasurePrimeEventually3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → aux_sym_6424 M) (s : OnePoint K)
theorem sum_le_lem_277 {V : aux_sym_6424 M} (h : aux_sym_6129 V (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 V (z v)) (a : ℝ) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 (V.step a)) (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 (V.step a)) (z v) :=
  aux_sym_6440.sum_le_of_finset_lem_68 N (fun _ => AuxNs3785.sum_le_lem_50 p N z s _) (sum_eq_lem_879 p N z s) h a
theorem eq_of_sum_lem_12 (C : M.AuxNs3039)
    (h : ∀ j, aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.c j)) (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.c j)) (z v)) :
    C.aux_decl_612 (aux_sym_10283 p N z s) = aux_sym_10283 p N (fun v => C.aux_decl_612 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := aux_iff_lem_1713 C
  refine aux_sym_6440.aux_eq_lem_2248 (AuxNs3785.le_of_sum_lem_34 p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.aux_decl_612 x).aux_sym_181 = x.aux_sym_181 := fun x => aux_sym_6440.aux_eq_lem_4859 _ _ _ x
  simp only [sum_eq_lem_879, mean, le_refl]
theorem dist_le_lem_289 {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : AuxNs420 M, aux_sym_3844.aux_sym_6360 O ≤ δ →
    dist (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top (z v)) s) (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := AuxNs3785.aux_lem_29105 N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → aux_sym_6424 M, w = fun v => (z v).aux_decl_133 A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, aux_sym_2804 (w v)) := ⟨_, rfl⟩
  have aux_sym_9577 : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => aux_sym_6881 _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (dist_sum_le_lem_6 p N (fun v => aux_decl_647 ⊤ O le_top (z v)) (fun v => aux_decl_647 ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => dist_le_lem_251 _ _ _ _ _)
  have h₂ := (dist_le_lem_251 ⊤ O le_top _ _).trans (dist_sum_le_lem_6 p N z w s)
  have h₃ : dist (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N w s)) (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((AuxNs3785.dist_card_le_lem_2 p N w s A.coe_nonneg (fun v _ => hw ▸ aux_sym_6440.of_nnreal_lem_371 _ _) O).trans ?_)
    have root : √(aux_sym_3844.aux_sym_6360 O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (aux_sym_3844.aux_sym_6360 O)]
  have h₄ := dist_triangle4 (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top (z v)) s)
    (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top (w v)) s) (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N w s)) (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem dist_card_le_of_nnreal_lem_3 (A : ℝ≥0) : dist (aux_sym_10283 p N z s) ((aux_sym_10283 p N z s).aux_decl_133 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).aux_decl_133 A) := by
  have aux_sym_7862 : (aux_sym_10283 p N (fun v => (z v).aux_decl_133 A) s).AuxNs381 (N.card * A : ℝ≥0) := by
    simpa using AuxNs3785.card_lem_114 p N (fun v => (z v).aux_decl_133 A) s fun v _ => aux_sym_6440.of_nnreal_lem_371 (z v) A
  exact (aux_sym_6440.dist_le_of_nnreal_lem_60 aux_sym_7862).trans (mul_le_mul_of_nonneg_left (dist_sum_le_lem_6 p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{0} K} {M' : aux_sym_3844.{0} K} (U : aux_sym_3844.AuxNs398 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).aux_sym_127 ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem aux_lem_633 (hx : ∀ v ∈ N, AuxNs2532 𝒰 (x v)) : AuxNs2532 𝒰 fun i => aux_sym_10283 p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_filter_le_of_finset_lem_3 N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (dist_card_le_of_nnreal_lem_3 p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem aux_lem_20426 (hx : ∀ v ∈ N, AuxNs2532 𝒰 (x v)) (y : OnePoint K → aux_sym_6424 M') (hy : ∀ v ∈ N, AuxNs2594 U (x v) (y v)) :
    AuxNs2594 U (fun i => aux_sym_10283 p N (fun v => x v i) s) (aux_sym_10283 p N y s) := by
  obtain ⟨H, hH⟩ := (aux_lem_633 p N s hC x hx).aux_exists_lem_240 U hC
  suffices h : ∀ ε > 0, dist H (aux_sym_10283 p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, aux_sym_3679⟩ := AuxNs3785.aux_lem_14989 p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have aux_sym_9284 : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (of_nnreal_lem_67 fun i => AuxNs3785.aux_lem_3694 (hw v i)).aux_exists_lem_240 U hC
  have lim := AuxNs3785.nnreal_lem_52 p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at aux_sym_3679 lim
  have aux_sym_6996 : ∀ v, AuxNs2532 𝒰 fun i => Q • w v i := fun v =>
    of_nnreal_lem_67 (R := Q * R) fun i => (AuxNs3785.aux_lem_3694 (hw v i)).smul Q
  have h₁ : dist H (aux_sym_10283 p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.aux_le_lem_87 hC (aux_lem_633 p N s hC x hx) (aux_lem_633 p N s hC _ fun v _ => aux_sym_6996 v) lim <| aux_sym_3679.mono fun i hi =>
      (dist_sum_le_lem_6 p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (aux_sym_10283 p N y s) (aux_sym_10283 p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (dist_sum_le_lem_6 p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v aux_sym_6589 =>
      (hy v aux_sym_6589).aux_le_lem_87 hC (hx v aux_sym_6589) (aux_sym_6996 v) ((hW v).smul aux_sym_9284) (aux_sym_3679.mono fun i hi => hi v aux_sym_6589)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (aux_sym_10283 p N y s) (aux_sym_10283 p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.aux_sym_4249.aux_sym_10033.aux_iff_lem_2037 {x : ∀ i, (M i).F} (hx : aux_sym_6440.AuxNs2532 𝒰 x) (y : M'.F) : AuxNs2594 U x y ↔ y = U.aux_decl_25 x := by
  have key : ∀ A : ℝ → (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.aux_sym_205 fun i => (x i).step b := fun A hA b => by
    rw [show A b = AuxStruct26.submoduleLinearMapComapDef_3 fun i => (x i).step b from AuxStruct26.Sub.ext fun w => (hA b w).trans AuxStruct26.aux_iff_lem_864.symm]; rfl
  constructor
  · intro h
    refine aux_sym_6440.ext (funext fun a => ?_)
    rw [h (fun b => AuxStruct26.submoduleLinearMapComapDef_3 fun i => (x i).step b) (fun _ _ => AuxStruct26.aux_iff_lem_864) a, (U.auxDef_7650 Unit).aux_sym_3316 hx]
    rfl
  · rintro rfl A hA a
    rw [(U.auxDef_7650 Unit).aux_sym_3316 hx]
    simp only [key A hA, aux_sym_3844.AuxNs398.aux_eq_lem_15061]
theorem aux_eq_lem_14147 (hx : ∀ v ∈ N, aux_sym_6440.AuxNs2532 𝒰 (x v)) :
    aux_sym_10283 p N (fun v => U.aux_decl_25 (x v)) s = U.aux_decl_25 fun i => aux_sym_10283 p N (fun v => x v i) s :=
  (aux_iff_lem_2037 U (aux_lem_633 p N s hC x hx) _).1
    (aux_lem_20426 p N s U hC x hx _ fun v aux_sym_6589 => (aux_iff_lem_2037 U (hx v aux_sym_6589) _).2 rfl)
end Ultra
theorem of_sum_lem_30 {I : Type} {𝒰 : Ultrafilter I} (C : I → M.AuxNs3039) {M' : aux_sym_3844.{0} K}
    (U : aux_sym_3844.AuxNs398 𝒰 (fun i => (C i).aux_sym_8744) M') {V : aux_sym_6424 M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : aux_sym_6129 V (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 V (z v)) :
    (U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 (aux_sym_10283 p N z s) =
      aux_sym_10283 p N (fun v => (U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 (z v)) s := by
  simp only [U.aux_eq_lem_12887]
  rw [aux_eq_lem_14147 p N s U (fun i => (C i).aux_sym_10573.aux_sym_127.le) (fun v i => (C i).aux_sym_10573.aux_sym_4638 (z v))
    fun v _ => aux_sym_3844.AuxNs398.aux_lem_33129 _ _]
  congr 1
  funext i
  refine eq_of_sum_lem_12 p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul, sum_eq_lem_879, le_refl]
  · simp only [aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, Finset.sum_const_zero, le_refl]
  · exact sum_le_lem_277 p N z s h t
end aux_sym_4249.aux_sym_1256
