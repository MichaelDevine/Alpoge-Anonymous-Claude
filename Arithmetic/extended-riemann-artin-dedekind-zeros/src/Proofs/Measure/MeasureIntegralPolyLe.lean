module

public import Proofs.Polynomial.PolyMatrixDet54
public import Proofs.Polynomial.PolyMatrixSubmoduleEq5
public import Proofs.Polynomial.PolyMatrixSubmoduleEq4
public import Proofs.Polynomial.PolyMatrixDetIff8

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 MeasureTheory

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

namespace MeasureIntegralNs29

theorem aux_le_lem_8890 {L : Type*} [aux_sym_7861 L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ AuxStruct315.aux_decl_247 Z Y := by
  have m := AuxStruct315.aux_sym_4634 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := AuxStruct315.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := AuxStruct315.strict.monotone inf_le_left
  unfold AuxStruct315.aux_decl_247
  linarith

theorem aux_eq_lem_5856 {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end MeasureIntegralNs29

open MeasureIntegralNs29 AuxNs1675 in
theorem dist_le_of_matrix_det_lem_2 (hM : M.aux_sym_127 = 1) (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b)
    (htop : ∀ x ≤ -κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊤)
    (hbot : ∀ x > κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊥) {z : M.F} (hz : AuxNs2652 z aux_sym_7579) {q : ℕ} (hq : 2 * aux_sym_7579 ≤ q) :
    ((q : ℝ) - (2 * aux_sym_7579 : ℕ)) * matrixDef_188 g aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) z ≤
      √(q : ℝ) * dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (aux_sym_158 c g hg hκ b aux_sym_7579 θ q) := by
  classical
  have h_step_21305 : ∀ n : ℕ, 2 * aux_sym_7579 ≤ n → n ≤ q →
      matrixDef_188 g aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) z ≤
        AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := aux_le_lem_8890 (Z := (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ))
      (le_of_matrix_det_lem_35 c hg hκ hb h_step_25814 hθ h_step_28844 htop hn hnq)
    rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150] at h
    have hc := aux_lem_13778 (M := M) (k := n - 2 * aux_sym_7579) (q := q) (by omega)
      (polyMatrixISupDef g aux_sym_7579 b fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) (aux_sym_640 z aux_sym_7579)
    rw [← aux_eq_lem_381 hz hn hnq] at hc
    unfold matrixDef_188
    linarith
  have hint := aux_sym_6440.integral_le_lem_29 (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (aux_sym_158 c g hg hκ b aux_sym_7579 θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step a) =
        AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [aux_eq_lem_10061 hz q a, eq_of_matrix_det_lem_4 c hg hκ b aux_sym_7579 θ q a, hc, Int.cast_natCast]
  have h_step_19583 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step a) =
        AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step a) :=
    fun a => sub_nonneg.2 (AuxStruct315.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * aux_sym_7579) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (aux_eq_lem_5856 ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * aux_sym_7579) q,
      AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) ≤
        ∫ a, AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => h_step_19583 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * aux_sym_7579) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * aux_sym_7579 : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have aux_sym_8976 : ((q : ℝ) - (2 * aux_sym_7579 : ℕ)) * matrixDef_188 g aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * aux_sym_7579) q,
        AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact h_step_21305 n (by omega) hn.2
  have h_step_42243 : aux_sym_4249.aux_sym_127 (M.Sub (Fin q)) = q := by
    rw [aux_sym_3844.aux_eq_lem_7075, hM]
    simp
  calc _ ≤ _ := aux_sym_8976
    _ ≤ _ := hsum
    _ ≤ √(aux_sym_4249.aux_sym_127 (M.Sub (Fin q))) * dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (aux_sym_158 c g hg hκ b aux_sym_7579 θ q) := hint.2
    _ = _ := by rw [h_step_42243]

end aux_sym_10207.aux_sym_4778.AuxNs359
