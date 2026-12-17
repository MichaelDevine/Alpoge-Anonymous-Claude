module

public import Proofs.Polynomial.PolyMatrixLinearMapIff
public import Proofs.Polynomial.PolyMatrixDet21
public import Proofs.Polynomial.PolyMatrixRingHomEq2
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
open aux_sym_10033 aux_sym_10020
variable {K : Type} [Field K] [IsAlgClosed K] {M : aux_sym_3844.{0} K} {m k : ℕ} {S : AuxNs2888 M} (hS : S.toAuxStruct56.AuxNs1071 m)
  {D D' : AuxStruct29 M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = aux_sym_439 (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.AuxNs99 ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.aux_sym_1808 (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : aux_sym_9908 b (fun v => auxDef_7944 (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, auxDef_6210 (s : OnePoint K) ((g * (auxDef_11672 t * auxDef_6312 β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (auxDef_11672 t * auxDef_6312 β)) i j))
include hS hg hg' hy hz hc h₀

theorem aux_mem_lem_614 {c : ℤ} {x : M.W} (hx : x ∈ aux_sym_241 ((D.aux_sym_228.aux_sym_347 (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ aux_sym_241 ((D'.aux_sym_228.aux_sym_347 (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := aux_lem_93 S hS
  obtain ⟨w, hw, aux_sym_6589⟩ := aux_lem_7490 hg hx
  have hv' := R.fld_1264 s _ g₀ h₀ _ _ (aux_lem_7682 (R.π i) aux_sym_6589)
  have hw' := R.aux_mem_lem_1146 (z' := aux_sym_5829 D') hc (fun v a => hR ▸ aux_lem_17461 S hS (hy v a))
    (fun v a j => hR ▸ aux_iff_lem_721.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := aux_mem_lem_2401 (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, aux_sym_5829, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact nnreal_mem_lem S (auxDef_7944 (l v)) (n v) (hy v a) j hu

theorem aux_lem_11 (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • aux_decl_795 (S.ρ g₀) S.toAuxStruct56.aux_decl_88).step a ⊓ (D.aux_sym_228.aux_sym_347 (s, 1)).step a' ≤
    (D'.aux_sym_228.aux_sym_347 (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine aux_le_lem_9455 fun x ⟨hx, hx'⟩ => ?_
  rw [← eq_of_nnreal_lem_425, aux_eq_lem_7525] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := aux_iff_lem_1848.1 hx
  have back : x₀ ∈ aux_sym_241 ((D.aux_sym_228.aux_sym_347 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := aux_iff_lem_721.1 ((aux_ne_zero_lem_566 D (S.ρ g₀⁻¹).1 fun v a => S.aux_lem_26669 (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.aux_lem_3719 hp).1]
  rw [← sum_eq_lem_884 hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine aux_lem_11169 ((D'.aux_sym_228.aux_sym_347 (s, 1)).anti ?_) (aux_mem_lem_614 hS hg hg' hy hz hc h₀ back i)
    have := le_of_nnreal_lem_18 hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem nnreal_eq_lem_6 : D'.aux_sym_228.aux_sym_347 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • aux_decl_795 (S.ρ g₀) S.toAuxStruct56.aux_decl_88 ⊞₂ D.aux_sym_228.aux_sym_347 (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (aux_sym_6440.aux_eq_lem_1030 (aux_lem_11 hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.sum_eq_lem_765 hp, D.sum_eq_lem_765 hp, hz, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, S.aux_eq_lem_5287, aux_eq_zero_lem_1038, mul_zero, zero_add]

omit hc h₀ in
theorem nnreal_eq_of_poly_finset_lem {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = polyProdDef_10 n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (aux_sym_5649 : f * y = f' * x) (s : K) :
    D'.aux_sym_228.aux_sym_347 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.aux_sym_1808 (polyCoeffEvalDef_11 f f' s) ⊞₂ D.aux_sym_228.aux_sym_347 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := aux_lem_24495 (aux_injective_lem_197 hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := aux_lem_6728 (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, aux_sym_5649]) s
  rw [nnreal_eq_lem_6 hS hg hg' hy hz hc h₀, S.aux_eq_lem_5287, v₀, v₁]
  rfl

end aux_sym_4249.aux_sym_1256.AuxNs5370
