import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_5368 : IsArtinGaloisEqPred2150 := by
  intro hP hG hK hD hB L Ω F _ _ _ _ _ _ b S V hb hV f a hf ha
  have k := hK L Ω F b S V hb hV
  have core_arithmetic_ne_zero_lem_632 := hP L Ω b hb
  have g : ∀ i, ArtinGaloisNs1820 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => (k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (g i)
  obtain ⟨d, e, e1, ind, co, matrix_linear_ne_zero_lem_490, h_exists_hyp_290⟩ := hB L Ω F b S V hb hV f hf
  have ne : ∀ q, mvpolyPolySuppDef_90 b q = 1 → q ≠ 0 := fun q h h0 => by simp [(core_arithmetic_ne_zero_lem_632.zero q).2 h0] at h
  obtain ⟨p, q, witt_subspace_eq_lem_336, h⟩ := co (Fin d) fun j => a * e j
  have p1 := fun j l => ((h j).2 l).trans (core_arithmetic_iff_lem_324.2 fun i => hV.core_arithmetic_le_lem_4136 (ha i) (e1 i j))
  choose p' hp using fun j l => core_arithmetic_ne_zero_lem_632.red _ (p1 j l)
  obtain ⟨q', hq⟩ := core_arithmetic_ne_zero_lem_632.red q witt_subspace_eq_lem_336.le
  have q0 : q' ≠ 0 := fun h0 => ((core_arithmetic_ne_zero_lem_632.size _ _ hq).2.1 h0).ne witt_subspace_eq_lem_336
  have tr := (gp S.pos.some).2.1
  obtain ⟨P₀, Q₀, u1, core_arithmetic_eq_lem_20322⟩ := hD Ω Unit (fun _ => F) (fun _ => f) (fun _ => a) d (fun j _ => e j)
    (Matrix.of fun l j => p j l) q (fun _ => tr) (fun p h => ind p (h ())) (fun u => by
      obtain ⟨p, q, witt_subspace_eq_lem_336, h⟩ := co Unit u
      exact ⟨p (), q, ne q witt_subspace_eq_lem_336, fun _ => (h ()).1⟩) (ne q witt_subspace_eq_lem_336) fun j _ => by rw [mul_assoc, (h j).1]; rfl
  obtain ⟨P, Q, d1, d2⟩ := hD L S.ι S.K (fun i => V.red i f) (fun i => V.red i a) d (fun j i => V.red i (e j))
    (Matrix.of fun l j => p' j l) q' (fun i => core_arithmetic_eq_lem_23400 (f1 i).2) matrix_linear_ne_zero_lem_490 h_exists_hyp_290 q0 fun j i => by
      have h1 : ∀ l, V.v i (aeval f (p j l)) ≤ 1 := fun l => ((gp i).1 _).trans_le (p1 j l)
      have := congrArg (V.red i) (h j).1
      rw [hV.zmod_le_lem_74 _ _ _ (((gp i).1 q).trans witt_subspace_eq_lem_336).le (hV.core_arithmetic_le_lem_4136 (ha i) (e1 i j)), hV.zmod_le_lem_74 _ _ _ (ha i) (e1 i j),
        k.poly i f _ _ (f1 i).1 hq, k.sum _ _ _ _ fun l _ => hV.core_arithmetic_le_lem_4136 (h1 l) (e1 i l), ← mul_assoc] at this
      exact this.trans (Finset.sum_congr rfl fun l _ => by
        rw [hV.zmod_le_lem_74 _ _ _ (h1 l) (e1 i l), k.poly i f _ _ (f1 i).1 (hp j l)]; rfl)
  have tensorPower : ∀ n : ℕ, IsPrimeExistsPred196 b (q ^ n) (q' ^ n) := fun n => by
    induction n with
    | zero => simpa using core_arithmetic_ne_zero_lem_632.lift 1
    | succ n ih => rw [pow_succ, pow_succ]; exact core_arithmetic_ne_zero_lem_632.zmod_le_lem_74 _ _ _ _ ih hq
  refine ⟨_, _, _, _, P, Q, core_arithmetic_ne_zero_lem_632.det_zmod_eq_lem d (Matrix.of fun l j => p j l) _ fun l j => hp j l, tensorPower d, pow_ne_zero _ q0, ?_,
    d1, d2⟩
  simp only [Finset.univ_unique, Finset.prod_singleton] at u1
  refine mul_right_cancel₀ (b := aeval f (Q₀ default)) (fun h0 => tr ⟨_, (core_arithmetic_eq_lem_20322 _).1, h0⟩) ?_
  rw [← map_mul, u1, map_mul, ← (core_arithmetic_eq_lem_20322 _).2]
  ring

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
