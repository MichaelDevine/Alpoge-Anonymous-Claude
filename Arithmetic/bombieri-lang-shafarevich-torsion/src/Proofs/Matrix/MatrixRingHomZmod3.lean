import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.Matrix.MatrixFinsetCard
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe2
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetRingHom14

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs4090
open Matrix aux_sym_6671.aux_sym_4958
variable {a b c : Type}
theorem aux_lem_13051 {N : ℕ+} {A B : Matrix a b ℤ} (k : aux_sym_364 (ZMod N) A = aux_sym_364 (ZMod N) B) (i : a) (j : b) : ((N : ℕ) : ℤ) ∣ (A - B) i j :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun k i) j).symm
def aux_sym_297 (N : ℕ+) : aux_sym_6885 →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp aux_sym_6885.subtype
theorem aux_eq_lem_5339 [Fintype b] (N : ℕ+) (A : Matrix a b aux_sym_6885) (B : Matrix b c aux_sym_6885) : aux_sym_3555 N (A * B) = aux_sym_3555 N A * aux_sym_3555 N B := Matrix.map_mul (f := aux_sym_297 N)
theorem zmod_eq_of_matrix_lem_7 (N : ℕ+) (A : Matrix a b ℤ) : aux_sym_3555 N (aux_sym_364 aux_sym_6885 A) = aux_sym_364 (ZMod N) A := by ext i j; exact map_intCast (aux_sym_297 N) _
theorem aux_sym_7063 (N : ℕ+) (A : Matrix a b aux_sym_6885) : ∃ r, aux_sym_364 (ZMod N) r = aux_sym_3555 N A := ⟨(aux_sym_3555 N A).map ZMod.cast, by ext i j; exact ZMod.intCast_zmod_cast _⟩
theorem eq_of_matrix_lem_569 (A : Matrix a b ℤ) : aux_sym_267 (aux_sym_7081 A) = aux_sym_364 ℝ A := by ext i j; exact Rat.cast_intCast _
end aux_sym_9716.P.AuxNs4090

open Matrix aux_sym_6671.aux_sym_4958 aux_sym_9716.P.AuxNs4090 in
theorem aux_sym_9716.P.aux_sym_4294 (_ : aux_sym_9716.aux_sym_655) (a1 : aux_sym_9078.auxDef_7294) : aux_sym_9716.auxDef_5343 := by
  rintro k ι _ _ L ⟨h, τ, E, φ, rfl, hτ, hE, aux_sym_5952, hj, hm⟩
  obtain ⟨α, sp, ⟨a, b, aux_sym_10261, f⟩, N₀, o, g⟩ := aux_sym_216 rfl hE aux_sym_5952
  obtain ⟨s1, s2⟩ := aux_sym_9078.AuxNs6879.aux_eq_lem_16387 aux_sym_9078.aux_lem_15994 sp hτ
  simp only [eq_of_matrix_lem_569] at f
  refine ⟨_, ⟨s1, fun σ fx => ?_⟩, a, b, aux_sym_10261, f _ _ _ hj (by rw [mul_neg, neg_mul]; exact congrArg Neg.neg s2)⟩
  obtain ⟨s, rfl⟩ : ∃ s : aux_sym_4831 k, s.1 = σ := ⟨⟨σ, (mem_fixingSubgroup_iff _).2 fx⟩, rfl⟩
  obtain ⟨u, ⟨u', mk, hu⟩, hφ⟩ := hm s
  refine aux_sym_6671.aux_sym_4958.aux_sym_369 aux_sym_9078.aux_lem_18853 aux_sym_9078.aux_lem_15994 a1 mk sp o fun N aux_sym_3759 aux_sym_3308 => ?_
  obtain ⟨N, rfl⟩ : ∃ N' : ℕ+, N' = N := ⟨⟨N, aux_sym_3759⟩, rfl⟩
  obtain ⟨r, hr⟩ := aux_sym_7063 N (L.ρ s)
  obtain ⟨r', hr'⟩ := aux_sym_7063 N (L.ρ s⁻¹)
  obtain ⟨c, -, hc⟩ := mk.mul N aux_sym_3759
  refine g N aux_sym_3308 (u' N) r r' c (fun i => aux_lem_13051 ?_) hc (aux_lem_13051 ?_)
  · rw [aux_sym_1428, aux_sym_1428, hr, ← hu, ← zmod_eq_of_matrix_lem_7, ← aux_eq_lem_5339, ← aux_eq_lem_5339, hφ]
  · rw [aux_sym_1428, hr, hr', ← aux_eq_lem_5339, ← map_mul, mul_inv_cancel, map_one, ← zmod_eq_of_matrix_lem_7]
    exact congrArg (aux_sym_3555 N) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
