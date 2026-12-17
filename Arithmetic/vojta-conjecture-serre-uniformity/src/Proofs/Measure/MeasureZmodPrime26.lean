module

public import Proofs.Measure.MeasureAlgHomZmod2
import Proofs.Measure.MeasurePolyZmodEq3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
open AuxNs112
namespace AuxNs5423
variable (X : AuxNs112 a)

def zmodDef_180 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (aux_sym_2184 auxDef_5722 (zmodDef_275 i) + r • e p 0)
def zmodDef_123 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (zmodDef_180 X i)
def zmodDef_183 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (zmodDef_180 X OnePoint.infty r') fun s => zmodDef_180 X s (r + s * r')

section AuxNs1832
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem aux_eq_lem_14662 (i r) : aux_sym_2804 (zmodDef_180 X i r) = aux_sym_2804 (X.f 0) := by
  refine X.aux_sym_2657 fun h => ?_
  cases i with
  | infty => simpa [zmodDef_275] using congrArg (finsuppDef_53 p 2) h
  | coe s => simpa [zmodDef_275] using congrArg (finsuppDef_53 p 1) h
theorem zmod_eq_lem_67 : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, zmodDef_123 X (X.f 0) i = fun t => X.F (zmodDef_38 (zmodDef_275 i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := zmod_ne_zero_lem_21 (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, zmodDef_123, zmodDef_38]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, zmodDef_123, zmodDef_38, zmodDef_180]
    · rw [h₃ t ht, ← X.aux_sym_3689 t _ ht]
      simp [zmodDef_123, zmodDef_38, zmodDef_180, smul_inv_smul₀ ht, add_comm]
theorem eq_of_zmod_lem_356 (r r' : ZMod p) :
    zmodDef_183 X r r' = fun t => X.F (aux_sym_5631 (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [zmodDef_183, zmodDef_180, aux_sym_5631, zmodDef_275]
  | coe t =>
    simp only [zmodDef_183, zmodDef_180, aux_sym_5631, zmodDef_275, OnePoint.elim_some, map_add, _root_.map_smul, aux_eq_lem_5739, aux_sym_8517]
    congr 1
    module
theorem dist_sum_eq_lem_8 (y y' : M.F) (i) : ∑ t, dist (zmodDef_123 X y i t) (zmodDef_123 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end AuxNs1832

theorem aux_eq_lem_9395 (g : AuxNs6406 p) : aux_sym_10836 (fun s => X.F (aux_sym_5631 (g.1 (e p 0)) (g.1 (e p 1)) s)) = aux_sym_2804 X.auxDef_10489 := by
  rw [aux_eq_lem_3991, ← aux_eq_lem_5936 (fun s => X.F (zmodDef_275 s)) (a.hom g) (a.aux_sym_6360 g Unit)]
  refine congrArg aux_sym_10836 (funext fun s => ?_)
  rw [← aux_eq_lem_8237, ← aux_eq_lem_10915, ← X.fld_196 g _ (ne_zero_of_zmod_lem_21 s), AuxStruct247.aux_sym_4638]
theorem eq_of_zmod_lem_183 (r r' : ZMod p) : aux_sym_10836 (zmodDef_183 X r r') = aux_sym_2804 X.auxDef_10489 := by
  obtain ⟨g, h₁, h₂⟩ := aux_eq_lem_4676 (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [eq_of_zmod_lem_356, ← h₁, ← h₂, aux_eq_lem_9395]

namespace AuxNs3805
variable {X} {j : ℕ} {c : AuxNs66 M} {η : ℝ} (h : AuxNs3805 X j c η)
include h
theorem aux_eq_lem_2986 (i) : aux_sym_2804 (aux_decl_476 X j c (zmodDef_275 i)) = aux_sym_2804 X.auxDef_10489 := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_234 i
  rw [← hg, ← h.aux_eq_lem_1082 g (aux_ne_zero_lem_5 0), AuxStruct247.aux_sym_4638, aux_eq_lem_7493, aux_eq_lem_14719]
theorem aux_le_lem_7327 (i) : aux_sym_2804 X.auxDef_10489 - η ≤ aux_sym_10836 (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := zmod_eq_lem_67 X
  have aux_sym_10973 := dist_sum_le_lem_17 (zmodDef_123 X (X.f 0) i) (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i)
  rw [dist_sum_eq_lem_8, dist_comm, eq, of_zmod_lem_168 fun s => X.F (zmodDef_38 (zmodDef_275 i) s), ← aux_eq_lem_10187 _ j (0 : K) c,
    ← aux_decl_476, h.aux_eq_lem_2986] at aux_sym_10973
  linarith [h.aux_sym_3679]
theorem dist_le_lem_273 (i) : dist ((zmodFinsetDef_13 (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i)).auxDef_6872 j OnePoint.infty c)
    (aux_decl_476 X j c (zmodDef_275 i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := zmod_eq_lem_67 X
  have fib : aux_decl_476 X j c (zmodDef_275 i) = (zmodFinsetDef_13 (zmodDef_123 X (X.f 0) i)).auxDef_6872 j OnePoint.infty c := by
    rw [eq, ← aux_sym_2753 (p := p), eq_of_zmod_lem_49 fun s => X.F (zmodDef_38 (zmodDef_275 i) s), hγ, aux_sym_3539, aux_decl_476]
  rw [fib]
  exact (AuxNs4528.dist_le_lem_126 ..).trans ((dist_sum_le_lem_7 ..).trans ((dist_sum_eq_lem_8 ..).trans_le h.aux_sym_3679))
theorem aux_sym_1081 : aux_sym_2804 (aux_sym_6767 (fun i => (zmodFinsetDef_13 (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i)).auxDef_6872 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z') ≤
    aux_sym_10836 (fun s => aux_decl_476 X j c (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (zmodFinsetDef_13 (zmodDef_123 X (δ • c.z) i)).auxDef_6872 j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (δ • c.z') (δ • c.z) := aux_lem_20007 ((aux_sym_7494 _ _).trans c.aux_sym_2786) δ
  have aux_sym_10934 (i) : aux_sym_6440.AuxNs5301 (δ • c.z') (δ • c.z) (H i) :=
    (aux_sym_2786.aux_sym_6701 _).2 (aux_sym_5591.aux_lem_238 (aux_sym_5591.symm ((c.aux_sym_2786.aux_sym_6701 _).1 (AuxNs4528.aux_lem_4314 _ _ _ _))) δ)
  have aux_sym_3679 (i) : dist (H i ⊞₂ t • δ • c.z') (aux_decl_476 X j c (zmodDef_275 i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (dist_lem_19 ..).trans (add_le_add (h.dist_le_lem_273 i) ?_)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left h.aux_sym_827 t.2
  have keep := eq_of_nnreal_lem_111 H aux_sym_2786 aux_sym_10934 t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← aux_sym_10836]
  refine (dist_sum_le_lem_17 _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => aux_sym_3679 i).trans_eq ?_))
  rw [zmod_sum_eq_lem_13, mul_add, ← mul_assoc, ht']; ring
theorem aux_le_lem_4519 : aux_sym_10836 (fun s => aux_decl_476 X j c (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * aux_sym_2804 X.auxDef_10489 + p * aux_sym_2804 (X.f 0) := by
  have label (s) : aux_sym_2804 (aux_decl_476 X j c (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      aux_sym_2804 X.auxDef_10489 + p / (p + 1) * aux_sym_2804 (X.f 0) := by
    have := dist_lem_19 (aux_decl_476 X j c (zmodDef_275 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [aux_sym_4274, ← aux_sym_2804, ← aux_sym_2804, ← aux_sym_2804, h.aux_eq_lem_2986, aux_eq_lem_14871, X.aux_eq_lem_15784 (aux_lem_23404 0)] at this
    exact_mod_cast this
  refine (sum_le_lem_337 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [zmod_sum_eq_lem_13]; field_simp
theorem aux_sym_3472 : (p ^ 2 + p + 1) * (X.aux_sym_153 - p * aux_sym_2804 (X.f 0) ^ 2) ≤
    aux_sym_10836 (fun s => aux_decl_476 X j c (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * aux_sym_2804 X.auxDef_10489) + p * (2 * η * aux_sym_2804 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * aux_sym_2804 X.auxDef_10489 + p * aux_sym_2804 (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹
  have count : ∑ i, aux_sym_2804 (zmodFinsetDef_13 (zmodDef_123 X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', aux_sym_2804 (zmodFinsetDef_13 (zmodDef_183 X r r')) ^ 2 -
      p * (aux_sym_2804 (δ • c.z) ^ 2 + ∑ i, ∑ r, aux_sym_2804 (zmodDef_180 X i r) ^ 2) ≤
      aux_sym_2804 (aux_sym_6767 (fun i => (zmodFinsetDef_13 (zmodDef_123 X (δ • c.z) i)).auxDef_6872 j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := aux_sym_1256.aux_sym_3472 j c (zmodDef_180 X) OnePoint.infty
  have hη := h.aux_sym_189
  have hS := aux_sym_6881 X.auxDef_10489
  have hf := aux_sym_6881 (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : aux_sym_2804 X.auxDef_10489 ^ 2 - 2 * η * aux_sym_2804 X.auxDef_10489 ≤ aux_sym_2804 (zmodFinsetDef_13 (zmodDef_123 X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.aux_le_lem_7327 i
    rw [← aux_eq_lem_1857] at h₁
    nlinarith [aux_sym_6881 (zmodFinsetDef_13 (zmodDef_123 X (δ • c.z) i)), sq_nonneg (aux_sym_2804 X.auxDef_10489 - aux_sym_2804 (zmodFinsetDef_13 (zmodDef_123 X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : aux_sym_2804 (δ • c.z) ^ 2 ≤ (aux_sym_2804 (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (aux_sym_6881 _) ?_ 2
    unfold aux_sym_2804
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.aux_sym_3679]
  have upper := pow_le_pow_left₀ (aux_sym_6881 _) h.aux_sym_1081 2
  have bound := mul_le_mul_of_nonneg_left h.aux_le_lem_4519 (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [aux_eq_lem_1857 (zmodDef_183 X _ _), eq_of_zmod_lem_183, aux_eq_lem_14662, zmod_sum_eq_lem_13] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [aux_sym_153]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end AuxNs3805

end AuxNs5423
end aux_sym_4249.aux_sym_1256
