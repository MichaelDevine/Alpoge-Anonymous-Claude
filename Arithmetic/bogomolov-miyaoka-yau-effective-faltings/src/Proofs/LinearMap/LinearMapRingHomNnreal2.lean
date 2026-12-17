import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module AuxNs253
open scoped NNReal Classical

theorem aux_lem_23950 : auxDef_10146 := by
  intro cl al aux_sym_10448 bu co aux_sym_3864 aux_sym_1959 aux_sym_5243 L Ω F _ _ _ _ _ _ t ht hg C x
  choose S M hM hB _ using aux_sym_10448 L Ω F t ht hg C
  set μ : aux_sym_3292 L t → ℝ≥0 := fun b => aux_decl_387 (M b) C.X b.1 x
  have aux_sym_10764 : ∀ b : aux_sym_3292 L t, ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ C.X.R n 0, x.aux_decl_218 (j - n * C.X.K x) q →
      b.1 (aux_decl_138 C.X n x.aux_sym_350 x j q) * μ b ^ (n + j) ≤ aux_sym_5384 C.X n b.1 q := fun b =>
    aux_sym_3864 L Ω F t ht hg C.X b (S b) (M b) (hM b) x
  have hunit : ∀ b : aux_sym_3292 L t, ∃ s ∈ C.X.R 3 0, aux_sym_5384 C.X 3 b.1 s ≤ 1 ∧
      b.1 (aux_decl_138 C.X 3 x.aux_sym_350 x 0 s) * μ b ^ 3 = 1 := fun b =>
    aux_sym_1959 L Ω F t ht hg C.X b (S b) (M b) (hM b) (hB b) x
  refine ⟨aux_sym_181 fun b => aux_sym_6360 (μ b), μ, fun b => ⟨aux_sym_10764 b, hunit b⟩, ?_, rfl⟩
  by_cases aux_sym_8036 : Nonempty (aux_sym_3292 L t)
  swap
  · exact ⟨⟨⟨⊥, inferInstance⟩, fun b => (aux_sym_8036 ⟨b⟩).elim⟩,
      ⟨1, one_ne_zero, fun b => (aux_sym_8036 ⟨b⟩).elim⟩⟩
  obtain ⟨b₀⟩ := aux_sym_8036
  have aux_sym_5649 : x.aux_sym_61 x.aux_sym_350 = 1 := x.aux_eq_lem_12895 cl.fld_1474
  obtain ⟨aux_sym_1264, aux_sym_2955, -⟩ := co Ω F C.X x x.aux_sym_350 aux_sym_5649
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => aux_decl_138 C.X 3 x.aux_sym_350 x 0 q
      map_add' := fun q q' => by simp only [aux_decl_138, add_div]; exact aux_sym_1264 0 _ _
      map_smul' := fun c q => by simp only [aux_decl_138, smul_div_assoc, RingHom.id_apply, smul_eq_mul]; exact aux_sym_2955 0 c _ }
  have h_step_10306 : ∀ b : aux_sym_3292 L t, ∀ s, b.1 (aux_decl_138 C.X 3 x.aux_sym_350 x 0 s) * μ b ^ 3 = 1 →
      aux_decl_138 C.X 3 x.aux_sym_350 x 0 s ≠ 0 ∧ μ b ^ 3 ≠ 0 := fun b s he =>
    ⟨fun h0 => by rw [h0, map_zero, zero_mul] at he; exact zero_ne_one he,
      fun h0 => by rw [h0, mul_zero] at he; exact zero_ne_one he⟩
  have h_step_49074 : AuxNs46 fun b => aux_sym_6360 (μ b ^ 3) := by
    refine (aux_sym_5243 L Ω t ht F (C.ν 3) (C.X.R 3 0) l (fun b => μ b ^ 3) (bu L Ω F t ht hg C 3 (by norm_num)).1
      ?_ ?_).1 fun b => ⟨fun v aux_sym_6589 => ?_, ?_⟩
    · obtain ⟨s, hs, -, he⟩ := hunit b₀
      exact ⟨s, hs, (h_step_10306 b₀ s he).1⟩
    · intro b
      obtain ⟨s, -, -, he⟩ := hunit b
      exact (h_step_10306 b s he).2
    · have aux_sym_1561 : x.aux_decl_218 (((0 : ℕ) : ℤ) - 3 * C.X.K x) v := by
        have := (cl.aux_sym_3971 Ω F (3 • C.X.K + 0) v).1 aux_sym_6589 x
        simpa using this
      have h := aux_sym_10764 b 3 (by norm_num) 0 v aux_sym_6589 aux_sym_1561
      simp only [Nat.cast_zero, add_zero, zpow_ofNat] at h
      exact h
    · obtain ⟨s, hs, hn, he⟩ := hunit b
      refine ⟨s, hs, (h_step_10306 b s he).1, ?_⟩
      show aux_sym_5384 C.X 3 b.1 s ≤ b.1 (aux_decl_138 C.X 3 x.aux_sym_350 x 0 s) * μ b ^ 3
      rw [he]
      exact hn
  have h := (al.mean L Ω t ht).map₂ (fun u _ => u / 3) _ _ (zero_div 3) h_step_49074 h_step_49074
  convert h using 2 with b
  rw [aux_lem_27474]
  push_cast
  ring

end aux_sym_5167.AuxNs6291.Height
