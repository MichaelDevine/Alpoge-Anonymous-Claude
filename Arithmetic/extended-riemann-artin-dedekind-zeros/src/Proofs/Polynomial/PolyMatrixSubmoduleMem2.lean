module
public import Proofs.Polynomial.PolyMatrixSubmoduleIff2
public import Proofs.Polynomial.PolyMatrixSubmodule11
public import Proofs.Polynomial.PolyMatrixRingHomEq10
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasurableMeasureIntegrableEq41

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
  have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x => by rw [hR]; rfl
  have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x => by rw [hR]; rfl
  obtain ⟨w, hw, hwx⟩ := aux_lem_7490 hg hx
  have aux_sym_6589 := R.fld_1264 s _ g₀ h₀ _ _ (aux_lem_7682 (R.π i) hwx)
  rw [hρ, hπ] at aux_sym_6589
  refine aux_mem_lem_2401 (hg' ▸ hg) (R.aux_mem_lem_1146 hc (fun v a => ?_)
    (fun v a i x hx => ?_) (fun v a i x hx => ?_) t β i hw) aux_sym_6589
  · exact hR ▸ aux_lem_17461 S hS (hy v a)
  · exact (hπ i x).symm ▸ aux_lem_11169 ((hy v a).1 i) (aux_iff_lem_1848.2 ⟨x, hx, rfl⟩)
  · rw [hρ, hπ, aux_sym_5829, hz, AuxNs2888.aux_sym_1808]
    convert nnreal_mem_lem S (auxDef_7944 (l v)) (n v) (hy v a) i hx using 3
    push_cast
    ring

theorem aux_lem_11 (a a' : ℝ) :
    (((2 * G : ℕ) : ℝ≥0) • aux_decl_795 (S.ρ g₀) S.toAuxStruct56.aux_decl_88).step a ⊓ (D.aux_sym_228.aux_sym_347 (s, 1)).step a' ≤
      (D'.aux_sym_228.aux_sym_347 (s, 1)).step (a + a') := by
  have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u => by
    rw [map_inv]; exact congrArg (fun f : M.toAuxStruct26.subalgebraDef_25 => f.1 u) (Units.inv_mul (S.ρ g₀))
  refine aux_le_lem_9455 fun y hy' => ?_
  have h₁ := aux_lem_11169 inf_le_left hy'
  rw [← eq_of_nnreal_lem_425, aux_eq_lem_7525] at h₁
  obtain ⟨u, hu, rfl⟩ := aux_iff_lem_1848.1 h₁
  have hu' : u ∈ aux_sym_241 ((D.aux_sym_228.aux_sym_347 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have := aux_lem_11169 ((aux_ne_zero_lem_566 D (S.ρ g₀⁻¹).1 fun v a => S.aux_lem_26669 (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
      (aux_iff_lem_1848.2 ⟨_, aux_lem_11169 inf_le_right hy', rfl⟩)
    rw [inv] at this
    simpa only [D.aux_eq_lem_9634, aux_sym_10033.AuxStruct29.aux_sym_204, Int.ceil_intCast] using this
  rw [← sum_eq_lem_884 hS u, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : (S.π i).1 u = 0
  · simp [h0]
  refine aux_lem_11169 ((D'.aux_sym_228.aux_sym_347 (s, 1)).anti ?_) (aux_mem_lem_614 hS hg hg' hy hz hc h₀ hu' i)
  push_cast
  linarith [le_of_nnreal_lem_18 hu h0, Int.le_ceil a']

theorem nnreal_eq_lem_6 :
    D'.aux_sym_228.aux_sym_347 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • aux_decl_795 (S.ρ g₀) S.toAuxStruct56.aux_decl_88 ⊞₂ D.aux_sym_228.aux_sym_347 (s, 1) := by
  refine (aux_sym_6440.aux_eq_lem_1030 (aux_lem_11 hS hg hg' hy hz hc h₀) ?_).symm
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  simp [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, aux_eq_lem_12407, ← S.aux_eq_lem_3808, D.sum_eq_lem_765 hp, D'.sum_eq_lem_765 hp, hz, aux_eq_zero_lem_1038]

omit hc h₀ in
theorem nnreal_eq_of_poly_finset_lem {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = polyProdDef_10 n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (aux_sym_5649 : f * y = f' * x) (s : K) :
    D'.aux_sym_228.aux_sym_347 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.aux_sym_1808 (polyCoeffEvalDef_11 f f' s) ⊞₂ D.aux_sym_228.aux_sym_347 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := aux_lem_24495 (aux_injective_lem_197 hg) hG h h' hd
  have hcol : aux_sym_5331 f * g 1 0 = aux_sym_5331 f' * g 0 0 := by
    rw [e₀, e₁, mul_div_assoc', mul_div_assoc', ← map_mul, ← map_mul, aux_sym_5649]
  obtain ⟨t, β, g₀, f₀, f₁, h₀⟩ := aux_lem_6728 hf hcol s
  rw [nnreal_eq_lem_6 hS hg hg' hy hz hc h₀, S.aux_eq_lem_5287, f₀, f₁]; rfl

end aux_sym_4249.aux_sym_1256.AuxNs5370
