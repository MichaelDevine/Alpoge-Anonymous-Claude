module

public import Proofs.Matrix.MatrixDetSubmoduleIff2
public import Proofs.Measure.MeasurePolyFilterEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I : Type} [Fintype I]

theorem AuxStruct177.card_le_of_finset_lem_37 (F : AuxStruct177 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit} (hY : F.aux_sym_5188 h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    AuxStruct315.aux_decl_247 (F.aux_sym_8744 (-x) (F.aux_sym_8744 w' Y)) (F.aux_sym_8744 c' (F.aux_sym_8744 (-x) (F.aux_sym_8744 w Y))) ≤ 4 * val (F.E B) +
      2 * (aux_sym_5571 (fun n => F.E {k | n ≤ (-x) k}) s (F.aux_sym_8744 (-x) (F.aux_sym_8744 w' Y)) -
        aux_sym_5571 (fun n => F.E {k | n ≤ (-x) k}) s (F.aux_sym_8744 (-x) (F.aux_sym_8744 w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have aux_sym_3679 := AuxStruct177.aux_le_lem_5936 hY H
  have aux_sym_8290 := AuxStruct177.aux_le_lem_5936 hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.aux_le_lem_3641 (-x) _ _).trans aux_sym_3679
  have h₂ := F.aux_le_lem_9592 (-x) w' (F.aux_sym_8744 w Y) s hs
  have h₃ := (card_le_of_finset_lem_78 (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left aux_sym_3679 card)
  have h₄ := (card_le_of_finset_lem_78 (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left aux_sym_8290 card)
  have h₅ := F.aux_le_lem_4954 w (F.aux_sym_8744 w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [AuxStruct177.aux_eq_lem_13990 (F.aux_lem_10730 x _) hc', F.aux_le_lem_147, F.aux_le_lem_147]
  rw [AuxStruct315.aux_eq_lem_10867] at h₁
  linarith [AuxStruct315.aux_le_lem_7107 (F.aux_sym_8744 (-x) (F.aux_sym_8744 w' Y)) (F.aux_sym_8744 (-x) (F.aux_sym_8744 w' (F.aux_sym_8744 w Y)))
    (F.aux_sym_8744 w' (F.aux_sym_8744 (-x) (F.aux_sym_8744 w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def polyPrimeDef_7 (i : ℕ) : AuxNs1460 K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem aux_eq_lem_11640 (f i : ℕ) (s : OnePoint K) :
    (polyPrimeDef_7 K p i).up 1 ((AuxNs1460.aux_decl_111 K p).aux_sym_196 (f + i) s) = (AuxNs1460.aux_decl_111 K p).aux_sym_196 f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem aux_eq_lem_11011 (f : ℕ) : (AuxNs1460.aux_decl_111 K p).aux_sym_196 f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem aux_eq_lem_2127 (i : ℕ) : (polyPrimeDef_7 K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem aux_lem_19887 (f i : ℕ) {X : AuxNs4727 M} (hX : X.AuxNs586) (c : aux_sym_10033.AuxNs66 M) :
    aux_sym_8690.aux_decl_811 (f + i) (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) = (X.pull (polyPrimeDef_7 K p i)).auxDef_6872 (aux_sym_439 (0 : K)) c := by
  have det : (aux_sym_439 ((0 : K) : OnePoint K)).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have hX' : (X.pull (polyPrimeDef_7 K p i)).AuxNs586 := (X.aux_lem_3952 _).2.1.2 hX
  have e : aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX = aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) (f + i + 0) _ hX' := aux_sym_8690.ext fun s => by
    change X.aux_sym_347 _ = (X.pull (polyPrimeDef_7 K p i)).aux_sym_347 _
    rw [AuxNs4727.aux_eq_lem_13029 _ _ _ (aux_ne_zero_lem_515 _), ← AuxNs1460.aux_eq_lem_15365, add_zero, aux_eq_lem_11640]
  rw [e, aux_sym_8690.aux_eq_lem_4979, aux_eq_lem_11011]
  exact AuxNs4727.aux_eq_lem_9110 det _ c det (one_smul K _).symm _ 0 (by simp [AuxNs66.smul]) (by simp [AuxNs66.smul])
theorem AuxStruct177.aux_lem_10395 {F : AuxStruct177 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : AuxNs4727 M}
    (hX : X.AuxNs586) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : aux_sym_10033.AuxNs66 M}
    (hc : F.aux_sym_96 c fun k => (p ^ i : ℕ) * x k + w k) : aux_sym_8690.aux_decl_811 (f + i) (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) =
      F.aux_sym_8744 (-x) (F.aux_sym_8744 w (F.auxDef_5009 x R (X.aux_sym_3864 (aux_sym_439 (0 : K)) _))) := by
  rw [aux_lem_19887, AuxStruct177.aux_lem_19983 hx X (polyPrimeDef_7 K p i) _ hw hc, aux_eq_lem_2127]
end aux_sym_4249.aux_sym_1256.AuxNs304
