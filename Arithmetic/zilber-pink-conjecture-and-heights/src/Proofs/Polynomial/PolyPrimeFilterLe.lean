module

public import Proofs.Matrix.MatrixDetSubmoduleIff5
public import Proofs.Measure.MeasurePolyFilterEq4

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I : Type} [Fintype I]

theorem AuxStruct177.card_le_of_finset_lem_37 (F : AuxStruct177 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit}
    (hY : F.aux_sym_5188 h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l))
    {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    AuxStruct315.aux_decl_247 (F.aux_sym_8744 (-x) (F.aux_sym_8744 w' Y)) (F.aux_sym_8744 c' (F.aux_sym_8744 (-x) (F.aux_sym_8744 w Y))) ≤ 4 * val (F.E B) +
      2 * (aux_sym_5571 (fun n => F.E {k | n ≤ (-x) k}) s (F.aux_sym_8744 (-x) (F.aux_sym_8744 w' Y)) -
        aux_sym_5571 (fun n => F.E {k | n ≤ (-x) k}) s (F.aux_sym_8744 (-x) (F.aux_sym_8744 w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  rw [AuxStruct177.aux_eq_lem_13990 (F.aux_lem_10730 x _) hc']
  rw [F.aux_le_lem_147, F.aux_le_lem_147]
  refine (AuxStruct315.aux_le_lem_7107 _ (F.aux_sym_8744 (-x) (F.aux_sym_8744 w' (F.aux_sym_8744 w Y))) _).trans ?_
  have aux_sym_3679 := AuxStruct177.aux_le_lem_5936 hY H
  have r := card_le_of_finset_lem_78 (fun n => F.E {k | n ≤ (-x) k}) s
  linarith [(F.aux_le_lem_3641 (-x) _ _).trans ((AuxStruct315.aux_eq_lem_10867 _ _).trans_le aux_sym_3679),
    F.aux_le_lem_9592 _ w' (F.aux_sym_8744 w Y) _ hs,
    r (F.aux_sym_8744 w' (F.aux_sym_8744 w Y)) (F.aux_sym_8744 w' Y), r (F.aux_sym_8744 w (F.aux_sym_8744 w₀ Y)) (F.aux_sym_8744 w Y),
    mul_le_mul_of_nonneg_left aux_sym_3679 s.card.cast_nonneg,
    mul_le_mul_of_nonneg_left (AuxStruct177.aux_le_lem_5936 hY H₀) s.card.cast_nonneg,
    F.aux_le_lem_4954 w (F.aux_sym_8744 w₀ Y) s fun n => {k | n ≤ (-x) k}]
variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def polyPrimeDef_7 (i : ℕ) : AuxNs1460 K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem aux_eq_lem_11640 (f i : ℕ) (s : OnePoint K) :
    (polyPrimeDef_7 K p i).up 1 ((AuxNs1460.aux_decl_111 K p).aux_sym_196 (f + i) s) = (AuxNs1460.aux_decl_111 K p).aux_sym_196 f s := by
  cases s with
  | infty => rfl
  | coe a =>
    exact congrArg _ (show iterateFrobeniusEquiv K p i ((frobeniusEquiv K p).symm^[f + i] a) =
      (frobeniusEquiv K p).symm^[f] a by
        rw [add_comm f i, Function.iterate_add_apply, iterateFrobeniusEquiv_def,
          iterate_frobeniusEquiv_symm_pow_p_pow])
theorem aux_eq_lem_11011 (f : ℕ) : (AuxNs1460.aux_decl_111 K p).aux_sym_196 f (0 : K) = (0 : K) :=
  congrArg _ (show (frobeniusEquiv K p).symm^[f] 0 = 0 from Function.iterate_fixed (map_zero _) f)
theorem aux_eq_lem_2127 (i : ℕ) : (polyPrimeDef_7 K p i).up 1 (0 : K) = (0 : K) :=
  by simpa only [aux_eq_lem_11011] using aux_eq_lem_11640 p 0 i ((0 : K) : OnePoint K)
variable [Infinite K]
theorem aux_lem_19887 (f i : ℕ) {X : AuxNs4727 M} (hX : X.AuxNs586) (c : aux_sym_10033.AuxNs66 M) :
    aux_sym_8690.aux_decl_811 (f + i) (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) =
      (X.pull (polyPrimeDef_7 K p i)).auxDef_6872 (aux_sym_439 (0 : K)) c := by
  have hY := (X.aux_lem_3952 (polyPrimeDef_7 K p i)).2.1.2 hX
  have e : aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX = aux_sym_8690.gen _ (f + i) _ hY :=
    aux_sym_8690.ext fun s => by
      show X.aux_sym_347 (aux_sym_283 _) = (X.pull _).aux_sym_347 (aux_sym_283 _)
      rw [AuxNs4727.aux_eq_lem_13029 _ _ _ (aux_ne_zero_lem_515 _), ← AuxNs1460.aux_eq_lem_15365, aux_eq_lem_11640]
  have hc : c.smul ((AuxNs1460.aux_decl_111 K p).q ^ 0) = c := by
    cases c
    simp [aux_sym_10033.AuxNs66.smul]
  have g := aux_sym_8690.aux_eq_lem_4979 (Λ := AuxNs1460.aux_decl_111 K p) (f + i) (0 : K) c 0 _ hY
  rw [Nat.add_zero, aux_eq_lem_11011, hc] at g
  exact e ▸ g
theorem AuxStruct177.aux_lem_10395 {F : AuxStruct177 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ)
    {X : AuxNs4727 M} (hX : X.AuxNs586) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : aux_sym_10033.AuxNs66 M}
    (hc : F.aux_sym_96 c fun k => (p ^ i : ℕ) * x k + w k) :
    aux_sym_8690.aux_decl_811 (f + i) (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) =
      F.aux_sym_8744 (-x) (F.aux_sym_8744 w (F.auxDef_5009 x R (X.aux_sym_3864 (aux_sym_439 (0 : K)) _))) := by
  rw [aux_lem_19887, AuxStruct177.aux_lem_19983 hx X (polyPrimeDef_7 K p i) (0 : K) hw hc, aux_eq_lem_2127]
end aux_sym_4249.aux_sym_1256.AuxNs304
