module
public import Proofs.Polynomial.PolyMatrixSubmoduleNeZero
public import Proofs.Polynomial.PolyEnnrealNnrealLe
import Proofs.Matrix.MatrixDetRingHomEq24
import Proofs.Polynomial.PolyRingHomEq3

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020

section AuxNs6255

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

abbrev algHomZmodDef_3 (f : (ZMod p)[X]) : (aux_sym_7932 p)[X] := f.map (algebraMap (ZMod p) (aux_sym_7932 p))

def aux_decl_216 (f g : (ZMod p)[X]) (s : OnePoint (aux_sym_7932 p)) : OnePoint (aux_sym_7932 p) := polyCoeffEvalDef_11 (algHomZmodDef_3 f) (algHomZmodDef_3 g) s

def zmodDef_205 (f g : (ZMod p)[X]) (s : OnePoint (aux_sym_7932 p)) : ℕ :=
  aux_sym_7900 s (aux_sym_6382 f g) (aux_sym_5435 (aux_decl_216 f g s) (algHomZmodDef_3 f) (algHomZmodDef_3 g))

namespace PolyRingHomNs3

theorem ring_hom_eq_lem_78 {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) :
    ∃ τ : K →+* K, ⇑τ = (⇑σ)^[n] := by
  induction n with
  | zero => exact ⟨RingHom.id K, rfl⟩
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨σ.toRingHom.comp τ, by rw [Function.iterate_succ', ← hτ]; rfl⟩

theorem eq_of_ring_hom_zmod_lem (τ : aux_sym_7932 p →+* aux_sym_7932 p) (f : (ZMod p)[X]) : (algHomZmodDef_3 f).map τ = algHomZmodDef_3 f := by
  simp only [algHomZmodDef_3, Polynomial.map_map]
  congr 1
  exact RingHom.ext_zmod _ _

theorem of_zmod_lem_52 {f g : (ZMod p)[X]} (hfg : IsCoprime f g) : IsCoprime (algHomZmodDef_3 f) (algHomZmodDef_3 g) :=
  hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (aux_sym_7932 p)))

theorem eq_of_zmod_lem_248 (f g : (ZMod p)[X]) : aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g) = aux_sym_6382 f g :=
  AuxNs4329.eq_of_poly_lem_147 _ f g

variable (Λ : AuxNs1460 (aux_sym_7932 p)) (f g : (ZMod p)[X])

theorem aux_eq_lem_12355 (n : ℕ) (s : OnePoint (aux_sym_7932 p)) :
    Λ.aux_sym_196 n (aux_decl_216 f g s) = polyCoeffEvalDef_11 (algHomZmodDef_3 f) (algHomZmodDef_3 g) (Λ.aux_sym_196 n s) := by
  obtain ⟨τ, hτ⟩ := ring_hom_eq_lem_78 Λ.φ.symm n
  have h := AuxNs4329.eq_of_poly_lem_172 τ (algHomZmodDef_3 f) (algHomZmodDef_3 g) s
  rw [eq_of_ring_hom_zmod_lem, eq_of_ring_hom_zmod_lem] at h
  show OnePoint.map _ (polyCoeffEvalDef_11 (algHomZmodDef_3 f) (algHomZmodDef_3 g) s) = _
  rw [AuxNs1460.aux_sym_196, ← hτ, h]

theorem aux_eq_lem_4973 (n : ℕ) (s : OnePoint (aux_sym_7932 p)) : zmodDef_205 f g (Λ.aux_sym_196 n s) = zmodDef_205 f g s := by
  obtain ⟨τ, hτ⟩ := ring_hom_eq_lem_78 Λ.φ.symm n
  have h := AuxNs4329.eq_of_poly_lem_44 τ (aux_decl_216 f g s) (algHomZmodDef_3 f) (algHomZmodDef_3 g)
  rw [eq_of_ring_hom_zmod_lem, eq_of_ring_hom_zmod_lem] at h
  have hr := aux_eq_lem_12355 Λ f g n s
  unfold zmodDef_205
  change aux_sym_7900 (Λ.aux_sym_196 n s) (aux_sym_6382 f g) (aux_sym_5435 (polyCoeffEvalDef_11 (algHomZmodDef_3 f) (algHomZmodDef_3 g) (Λ.aux_sym_196 n s)) (algHomZmodDef_3 f) (algHomZmodDef_3 g)) = _
  rw [← hr]
  rw [AuxNs1460.aux_sym_196, ← hτ, h, AuxNs4329.eq_of_poly_lem_43]

theorem aux_lem_20937 (t : OnePoint (aux_sym_7932 p)) :
    aux_sym_7900 t (aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g)) (aux_sym_5435 (polyCoeffEvalDef_11 (algHomZmodDef_3 f) (algHomZmodDef_3 g) t) (algHomZmodDef_3 f) (algHomZmodDef_3 g)) =
      zmodDef_205 f g t := by
  rw [eq_of_zmod_lem_248]
  rfl

theorem aux_eq_lem_12454 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) {𝔟 : AuxNs4727 M} (h_step_1602 : 𝔟.AuxNs586) (n : ℕ)
    (s : OnePoint (aux_sym_7932 p)) :
    (polyDef_86 (algHomZmodDef_3 f) (algHomZmodDef_3 g) (aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g)) 𝔟).at Λ n s = 𝔟.at Λ n (aux_decl_216 f g s) := by
  have aux_sym_5513 : 1 ≤ aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g) := by rw [eq_of_zmod_lem_248]; exact hδ
  unfold AuxNs4727.at
  rw [aux_eq_lem_2966 (of_zmod_lem_52 hfg) aux_sym_5513 h_step_1602, aux_eq_lem_12355]

theorem aux_lem_26394 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) {x : OnePoint (aux_sym_7932 p) → M.Sub Unit} {n : ℕ}
    {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_10033.aux_sym_7087 Λ x n 𝔟 ε) :
    aux_sym_10033.aux_sym_7087 Λ (fun s => x (aux_decl_216 f g s)) n (polyDef_86 (algHomZmodDef_3 f) (algHomZmodDef_3 g) (aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g)) 𝔟) ε := by
  have aux_sym_5513 : 1 ≤ aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g) := by rw [eq_of_zmod_lem_248]; exact hδ
  refine ⟨aux_lem_9317 (of_zmod_lem_52 hfg) aux_sym_5513 h.1, fun s => ?_⟩
  rw [aux_eq_lem_12454 Λ f g hfg hδ h.1]
  exact h.2 (aux_decl_216 f g s)

end PolyRingHomNs3

variable (f g : (ZMod p)[X])

theorem aux_lem_17052 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (x : aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M) :
    auxDef_10640 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) fun s => x.1 (aux_decl_216 f g s) := by
  intro ε hε
  obtain ⟨n, 𝔟, h⟩ := x.2 ε hε
  exact ⟨n, _, PolyRingHomNs3.aux_lem_26394 _ f g hfg hδ h⟩

def auxDef_1187 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (x : aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M) :
    aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M :=
  ⟨_, aux_lem_17052 f g hfg hδ x⟩

theorem aux_mono_lem_35 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) :
    Monotone (auxDef_1187 (M := M) f g hfg hδ) :=
  fun _ _ h s => h (aux_decl_216 f g s)

theorem aux_eq_lem_16281 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (x : aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M) :
    val (auxDef_1187 f g hfg hδ x) = val x := by
  rw [← aux_sym_8690.aux_sym_4922 OnePoint.infty (auxDef_1187 f g hfg hδ x), ← aux_sym_8690.aux_sym_4922 (aux_decl_216 f g OnePoint.infty) x]
  rfl

theorem aux_eq_lem_16327 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) :
    auxDef_1187 (M := M) f g hfg hδ ⊤ = ⊤ :=
  aux_sym_8690.ext fun s => (aux_sym_8690.aux_eq_lem_975 (aux_decl_216 f g s)).trans (aux_sym_8690.aux_eq_lem_975 s).symm

theorem ennreal_nnreal_le_lem_26 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (x : aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M) :
    (auxDef_1187 f g hfg hδ x).aux_sym_92 ≤ (aux_sym_6382 f g : ℝ≥0∞) * x.aux_sym_92 := by
  have aux_sym_5513 : 1 ≤ aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g) := by rw [PolyRingHomNs3.eq_of_zmod_lem_248]; exact hδ
  have h := MatrixDetNs23.aux_le_lem_10382 (x := x) (y := auxDef_1187 f g hfg hδ x) (a := 1) (b := aux_sym_6382 f g) one_ne_zero
    (by omega) (fun ε n 𝔟 hn => ⟨n, _, PolyRingHomNs3.aux_lem_26394 _ f g hfg hδ hn, by
      have hd := aux_le_lem_8562 (PolyRingHomNs3.of_zmod_lem_52 hfg) aux_sym_5513 hn.1
      rw [show ((aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g) : ℕ) : ℝ) = (aux_sym_6382 f g : ℝ) by rw [PolyRingHomNs3.eq_of_zmod_lem_248]] at hd
      rw [Nat.cast_one, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hd (NNReal.coe_nonneg _)⟩)
  simpa using h

theorem aux_lem_22254 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (n : ℕ) {𝔟 : AuxNs4727 M} (h_step_1602 : 𝔟.AuxNs586) :
    auxDef_1187 f g hfg hδ (aux_sym_8690.gen (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) n 𝔟 h_step_1602) =
      aux_sym_8690.gen (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) n (polyDef_86 (algHomZmodDef_3 f) (algHomZmodDef_3 g) (aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g)) 𝔟)
        (aux_lem_9317 (PolyRingHomNs3.of_zmod_lem_52 hfg) (by rw [PolyRingHomNs3.eq_of_zmod_lem_248]; exact hδ) h_step_1602) :=
  aux_sym_8690.ext fun s => (PolyRingHomNs3.aux_eq_lem_12454 _ f g hfg hδ h_step_1602 n s).symm

theorem aux_le_lem_7138 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (x y : aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M) :
    AuxStruct315.aux_decl_247 (auxDef_1187 f g hfg hδ x) (auxDef_1187 f g hfg hδ y) ≤ AuxStruct315.aux_decl_247 x y :=
  (aux_sym_8690.aux_iff_lem_1894 _ _ _).2 fun s => (aux_sym_8690.aux_iff_lem_1894 x y _).1 le_rfl (aux_decl_216 f g s)

theorem nnreal_le_lem_29 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (x : aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M)
    (s : OnePoint (aux_sym_7932 p)) (z : M.F) :
    (zmodDef_205 f g s : ℝ) * aux_sym_8690.aux_sym_281 (aux_decl_216 f g s) z x ≤ aux_sym_8690.aux_sym_281 s ((zmodDef_205 f g s : ℝ≥0) • z) (auxDef_1187 f g hfg hδ x) := by
  have aux_sym_5513 : 1 ≤ aux_sym_6382 (algHomZmodDef_3 f) (algHomZmodDef_3 g) := by rw [PolyRingHomNs3.eq_of_zmod_lem_248]; exact hδ
  refine MatrixDetNs23.aux_le_lem_9719 (c := fun x => (zmodDef_205 f g s : ℝ) * aux_sym_8690.aux_sym_281 (aux_decl_216 f g s) z x)
    (c' := fun x => aux_sym_8690.aux_sym_281 s ((zmodDef_205 f g s : ℝ≥0) • z) (auxDef_1187 f g hfg hδ x))
    (A := zmodDef_205 f g s * aux_sym_2804 z) (A' := aux_sym_2804 ((zmodDef_205 f g s : ℝ≥0) • z))
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg) dist_nonneg ?_ ?_ ?_ x
  · intro x y
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (aux_sym_8690.aux_le_lem_2807 _ _ _ _) (Nat.cast_nonneg _)
  · intro x y
    exact (aux_sym_8690.aux_le_lem_2807 _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (aux_le_lem_7138 f g hfg hδ x y)) dist_nonneg)
  · intro n 𝔟 h
    rw [aux_lem_22254 f g hfg hδ n h, aux_sym_8690.aux_eq_lem_3269, aux_sym_8690.aux_eq_lem_3269]
    simp only [AuxNs4727.auxDef_6051]
    have hc := nnreal_le_lem_5 (PolyRingHomNs3.of_zmod_lem_52 hfg) aux_sym_5513 h ((AuxNs1460.aux_decl_111 (aux_sym_7932 p) p).aux_sym_196 n s)
      ((AuxNs1460.aux_decl_111 (aux_sym_7932 p) p).Q n • z)
    rw [PolyRingHomNs3.aux_lem_20937, PolyRingHomNs3.aux_eq_lem_4973] at hc
    have hs : (zmodDef_205 f g s : ℝ≥0) • ((AuxNs1460.aux_decl_111 (aux_sym_7932 p) p).Q n • z) =
        (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p).Q n • ((zmodDef_205 f g s : ℝ≥0) • z) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hs] at hc
    rw [PolyRingHomNs3.aux_eq_lem_12355, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (NNReal.coe_nonneg _)

def auxDef_8607 (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (ξ : aux_sym_3096 p M) : aux_sym_3096 p M :=
  aux_sym_6440.aux_decl_211 ⟨auxDef_1187 f g hfg hδ, aux_mono_lem_35 f g hfg hδ⟩ (aux_eq_lem_16281 f g hfg hδ) (aux_eq_lem_16327 f g hfg hδ) ξ

end AuxNs6255

end aux_sym_10207.AuxNs1905
