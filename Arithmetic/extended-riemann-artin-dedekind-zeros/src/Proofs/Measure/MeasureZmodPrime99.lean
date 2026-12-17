module

public import Proofs.Measure.MeasureAlgHomZmod4
import Proofs.Measure.MeasurePolyZmodEq6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
open AuxNs112
namespace AuxNs5423
variable (X : AuxNs112 a)
def zmodDef_180 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (aux_sym_2184 auxDef_5722 (zmodDef_275 i) + r • e p 0)
def zmodDef_123 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F :=
  t.elim y (zmodDef_180 X i)
def zmodDef_183 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (zmodDef_180 X OnePoint.infty r') fun s => zmodDef_180 X s (r + s * r')
section AuxNs1832
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem aux_eq_lem_14662 (i r) : aux_sym_2804 (zmodDef_180 X i r) = aux_sym_2804 (X.f 0) := by
  refine X.aux_sym_2657 fun h0 => ?_
  obtain rfl : r = 0 := by simpa [aux_eq_zero_lem_414] using congrArg (finsuppDef_53 p 0) h0
  rw [zero_smul, add_zero, ← map_zero (aux_sym_2184 (p := p) auxDef_5722)] at h0
  exact ne_zero_of_zmod_lem_21 i (aux_injective_lem_230 auxDef_5722 h0)
theorem zmod_eq_lem_67 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, zmodDef_123 X (X.f 0) i = fun t => X.F (zmodDef_38 (zmodDef_275 i) (γ • t)) := by
  obtain ⟨γ, hinf, h0, hs⟩ := zmod_ne_zero_lem_21 (p := p)
  refine ⟨γ, hinf, fun i => funext fun t => ?_⟩
  induction t using OnePoint.rec with
  | infty => simp [zmodDef_123, hinf, zmodDef_38]
  | coe s =>
    by_cases hs0 : s = 0
    · subst hs0; simp [zmodDef_123, zmodDef_180, h0, zmodDef_38]
    · rw [hs s hs0]
      simp only [zmodDef_123, zmodDef_180, OnePoint.elim_some, zmodDef_38]
      conv_rhs => rw [← X.aux_sym_3689 s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
theorem eq_of_zmod_lem_356 (r r' : ZMod p) :
    zmodDef_183 X r r' = fun t => X.F (aux_sym_5631 (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [zmodDef_183, zmodDef_180, aux_sym_5631, zmodDef_275]
  | coe s =>
    simp only [zmodDef_183, zmodDef_180, aux_sym_5631, zmodDef_275, OnePoint.elim_some, map_add, map_smul, aux_eq_lem_5739,
      aux_sym_8517]
    congr 1
    module
theorem dist_sum_eq_lem_8 (y y' : M.F) (i) :
    ∑ t, dist (zmodDef_123 X y i t) (zmodDef_123 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht => ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => exact absurd rfl ht
    | coe s => simp [zmodDef_123]
end AuxNs1832
private theorem aux_eq_lem_10406 (g : AuxNs6406 p) : aux_sym_10836 (fun s => a.aux_sym_4638 g (X.F (zmodDef_275 s))) = aux_sym_2804 X.auxDef_10489 :=
  aux_eq_lem_5936 (fun s => X.F (zmodDef_275 s)) (a.hom g) (a.aux_sym_6360 g Unit)
theorem aux_eq_lem_9395 (g : AuxNs6406 p) :
    aux_sym_10836 (fun s => X.F (aux_sym_5631 (g.1 (e p 0)) (g.1 (e p 1)) s)) = aux_sym_2804 X.auxDef_10489 := by
  rw [← aux_eq_lem_10406 X g]
  congr 1 with s
  rw [X.fld_196 g _ (ne_zero_of_zmod_lem_21 s), aux_eq_lem_10915, aux_eq_lem_8237]
theorem eq_of_zmod_lem_183 (r r' : ZMod p) : aux_sym_10836 (zmodDef_183 X r r') = aux_sym_2804 X.auxDef_10489 := by
  obtain ⟨g, hg0, hg1⟩ := aux_eq_lem_4676 (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0)
    (i := 1) (k := 2) (by simp) (by simp) (by simp) (by simp)
  rw [eq_of_zmod_lem_356, ← hg0, ← hg1]
  exact aux_eq_lem_9395 X g
private theorem eq_of_zmod_lem_177 (i : OnePoint (ZMod p)) :
    aux_sym_10836 (fun s => X.F (zmodDef_38 (zmodDef_275 i) s)) = aux_sym_2804 X.auxDef_10489 := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_234 (p := p) i
  rw [← aux_eq_lem_10406 X (aux_sym_1669 p auxDef_5722 g)]
  congr 1 with s
  rw [X.fld_196 _ _ (ne_zero_of_zmod_lem_21 s), ← hg, ← aux_eq_lem_9605, aux_eq_lem_748]
private theorem nnreal_sum_le_lem_3 (j : ℕ) (c : AuxNs66 M) :
    ∑ i, aux_sym_10836 (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i) ^ 2 + ∑ r, ∑ r', aux_sym_10836 (zmodDef_183 X r r') ^ 2 -
        p * (aux_sym_2804 (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) ^ 2 + ∑ i, ∑ r, aux_sym_2804 (zmodDef_180 X i r) ^ 2) ≤
      aux_sym_2804 (aux_sym_6767 (fun i => (zmodFinsetDef_13 (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i)).auxDef_6872 j
        OnePoint.infty c) OnePoint.infty ⊞₂ (p : ℝ≥0) • ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z') ^ 2 := by
  simp only [← aux_eq_lem_1857, aux_eq_lem_15136]
  exact _root_.aux_sym_4249.aux_sym_1256.aux_sym_3472 j c (zmodDef_180 X) OnePoint.infty
omit [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem aux_lem_21047 : (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p := by
  push_cast
  field_simp
namespace AuxNs3805
variable {X} {j : ℕ} {c : AuxNs66 M} {η : ℝ} (h : AuxNs3805 X j c η)
include h
theorem aux_eq_lem_2986 (i) : aux_sym_2804 (aux_decl_476 X j c (zmodDef_275 i)) = aux_sym_2804 X.auxDef_10489 := by
  rw [aux_decl_476, aux_eq_lem_10187, eq_of_zmod_lem_177]
theorem aux_le_lem_7327 (i) : aux_sym_2804 X.auxDef_10489 - η ≤ aux_sym_10836 (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, hγ⟩ := zmod_eq_lem_67 X
  have h1 := dist_sum_le_lem_17 (zmodDef_123 X (X.f 0) i) (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i)
  rw [dist_sum_eq_lem_8, dist_comm, hγ i, of_zmod_lem_168 (fun t => X.F (zmodDef_38 (zmodDef_275 i) t)) γ,
    eq_of_zmod_lem_177] at h1
  linarith [h.aux_sym_3679]
theorem dist_le_lem_273 (i) :
    dist ((zmodFinsetDef_13 (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i)).auxDef_6872 j OnePoint.infty c)
      (aux_decl_476 X j c (zmodDef_275 i)) ≤ η := by
  obtain ⟨γ, hinf, hγ⟩ := zmod_eq_lem_67 X
  have e := eq_of_zmod_lem_49 (K := K) (fun t => X.F (zmodDef_38 (zmodDef_275 i) t)) j c γ OnePoint.infty
  rw [aux_sym_2753, hinf, aux_sym_3539, ← hγ i] at e
  rw [aux_decl_476, ← e]
  refine (AuxNs4528.dist_le_lem_126 _ _ j _ c).trans ((dist_sum_le_lem_7 _ _).trans ?_)
  exact (dist_sum_eq_lem_8 X _ _ i).trans_le h.aux_sym_3679
theorem aux_sym_1081 :
    aux_sym_2804 (aux_sym_6767 (fun i => (zmodFinsetDef_13 (zmodDef_123 X (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) i)).auxDef_6872 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z') ≤
    aux_sym_10836 (fun s => aux_decl_476 X j c (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set q := ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  set G := fun i => (zmodFinsetDef_13 (zmodDef_123 X (q • c.z) i)).auxDef_6872 j OnePoint.infty c
  have aux_sym_6778 : (t : ℝ) * (p + 1) = p := aux_lem_21047
  have hk := eq_of_nnreal_lem_111 G (c.aux_sym_2786.symm.smul q)
    (fun s => aux_sym_6440.aux_sym_9799.of_nnreal_lem_149 c.aux_sym_2786.symm (AuxNs4528.aux_lem_4314 _ j _ c).symm q) t OnePoint.infty
  rw [show ((p : ℝ≥0) + 1) * t = p from mul_div_cancel₀ _ (by positivity)] at hk
  rw [← hk]
  have hd : ∀ s, dist (G s ⊞₂ t • (q • c.z')) (aux_decl_476 X j c (zmodDef_275 s) ⊞₂ t • X.h 0) ≤
      η + t * η := fun s => by
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add (dist_le_lem_273 h s) ?_)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left h.aux_sym_827 t.2
  have hsum := Finset.sum_le_sum (s := .univ) fun s _ => hd s
  rw [zmod_sum_eq_lem_13] at hsum
  have hle := dist_sum_le_lem_17 (fun s => G s ⊞₂ t • (q • c.z'))
    fun s => aux_decl_476 X j c (zmodDef_275 s) ⊞₂ t • X.h 0
  change aux_sym_10836 _ ≤ _
  nlinarith [h.aux_sym_189]
theorem aux_le_lem_4519 : aux_sym_10836 (fun s => aux_decl_476 X j c (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * aux_sym_2804 X.auxDef_10489 + p * aux_sym_2804 (X.f 0) := by
  have hs := Finset.sum_le_sum (s := .univ) fun s _ => by
    have hb := aux_sym_10020.dist_lem_19 (aux_decl_476 X j c (zmodDef_275 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [aux_sym_10020.aux_sym_4274] at hb
    change aux_sym_2804 _ ≤ aux_sym_2804 _ + aux_sym_2804 _ at hb
    rwa [aux_eq_lem_2986 h, aux_sym_10020.aux_eq_lem_14871, X.aux_eq_lem_15784 (aux_lem_23404 0)] at hb
  rw [zmod_sum_eq_lem_13] at hs
  refine (sum_le_lem_337 _).trans (hs.trans (le_of_eq ?_))
  linear_combination (aux_sym_2804 (X.f 0)) * aux_lem_21047 (p := p)
theorem aux_sym_3472 : (p ^ 2 + p + 1) * (X.aux_sym_153 - p * aux_sym_2804 (X.f 0) ^ 2) ≤
    aux_sym_10836 (fun s => aux_decl_476 X j c (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * aux_sym_2804 X.auxDef_10489) + p * (2 * η * aux_sym_2804 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * aux_sym_2804 X.auxDef_10489 + p * aux_sym_2804 (X.f 0)) +
        ((2 * p + 1) * η) ^ 2) := by
  set z₀ := ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z
  have h_step_40890 := nnreal_sum_le_lem_3 X j c
  have hs := Finset.sum_le_sum (s := .univ) fun i _ => (by
    nlinarith [sq_nonneg (aux_sym_10836 (zmodDef_123 X z₀ i) - aux_sym_2804 X.auxDef_10489),
      mul_nonneg (aux_sym_10020.aux_sym_6881 X.auxDef_10489) (sub_nonneg.2 (aux_le_lem_7327 h i))] :
    aux_sym_2804 X.auxDef_10489 ^ 2 - 2 * η * aux_sym_2804 X.auxDef_10489 ≤ aux_sym_10836 (zmodDef_123 X z₀ i) ^ 2)
  have hz : aux_sym_2804 z₀ ≤ aux_sym_2804 (X.f 0) + η := by unfold aux_sym_2804; linarith [dist_triangle z₀ (X.f 0) 0, h.aux_sym_3679]
  simp only [eq_of_zmod_lem_183, aux_eq_lem_14662, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    card_eq_lem_126] at h_step_40890 hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (aux_sym_10020.aux_sym_6881 _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_1081 h) 2
  have hE := mul_le_mul_of_nonneg_left (aux_le_lem_4519 h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.aux_sym_189)
  change _ * (aux_sym_2804 X.auxDef_10489 ^ 2 - _) ≤ _
  push_cast at h_step_40890 hs
  nlinarith
end AuxNs3805
end AuxNs5423
end aux_sym_4249.aux_sym_1256
