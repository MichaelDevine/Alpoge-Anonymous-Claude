import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.General.AuxDefs62
import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixSubmoduleComplex21
import Proofs.Matrix.MatrixTraceComplexDefs

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace AuxNs5875.H.AuxNs3986
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902.aux_sym_463 aux_sym_4729 aux_sym_4729.K
open aux_sym_9078 (aux_sym_5591)
variable {D H : AuxStruct54} {U : aux_sym_5898 D.n} {R R' : ℕ}

theorem aux_lem_26632 (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, fun i => AuxNs924.aux_sym_8505 (h.2.2 i) l⟩
theorem eq_zero_of_matrix_linear_map_lem {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : aux_sym_3583 D.n ℝ} {W : Set (aux_sym_3583 D.n ℝ)} (aux_sym_6786 : D.Sub U) (w : W ⊆ D.X)
    (lie : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (aux_sym_5923 : LinearMap.range φ.mulVecLin = D.aux_sym_1508 U) (hz : z ∈ aux_sym_4713 (U ⊓ D.aux_sym_5619 U))
    (im : (fun x => aux_sym_4062 φ *ᵥ x + z) '' H.X = W) : ad D.L ℝ z * aux_sym_4062 φ = 0 ∧ ∀ (H' : AuxStruct54) β β', H'.Hom H β → H.Hom H' β' → β * β' = 1 →
      aux_sym_4729.aux_sym_3340 H' D (φ * β) z ∧ (fun x => aux_sym_4062 (φ * β) *ᵥ x + z) '' H'.X = W := by
  have c : ad D.L ℝ z * aux_sym_4062 φ = 0 := Matrix.ext_of_mulVec_single fun i => by
    have m : aux_sym_4062 φ *ᵥ Pi.single i 1 ∈ aux_sym_4713 ((⊤ : aux_sym_5898 H.n).map φ.mulVecLin) := (aux_lem_7492 φ).ge ⟨_, aux_lem_29828, rfl⟩
    rw [Submodule.map_top, aux_sym_5923] at m
    rw [← mulVec_mulVec, aux_eq_lem_10312, zero_mulVec, aux_iff_lem_1689.1 (aux_eq_lem_7561.le hz).2 _ (aux_sym_122.aux_sym_7129 (Submodule.span_le.2 (by
      rintro _ ⟨x, a, x', b, rfl⟩; exact aux_sym_6786 x a x' b)) m), neg_zero]
  have le : D.aux_decl_364 z ≤ U ⊓ D.aux_sym_5619 U := sInf_le ⟨fun x a x' b => by rw [aux_iff_lem_1823.1 b.2 x a.1]; exact zero_mem _, hz⟩
  refine ⟨c, fun H' β β' h h' e => ?_⟩
  have i : (fun x => aux_sym_4062 (φ * β) *ᵥ x + z) '' H'.X = W := by
    rw [← im]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨aux_sym_4062 β *ᵥ x, h.2 x m, by simp only [aux_eq_lem_15563, mulVec_mulVec]⟩
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨aux_sym_4062 β' *ᵥ x, h'.2 x m, by simp only [mulVec_mulVec, ← aux_eq_lem_15563, Matrix.mul_assoc, e, Matrix.mul_one]⟩
  refine ⟨⟨fun x => ?_, ⟨by rw [aux_eq_lem_15563, ← Matrix.mul_assoc, c, Matrix.zero_mul], Submodule.span_eq_bot.2 ?_⟩,
    fun x m => w (i.le ⟨x, m, rfl⟩)⟩, i⟩
  · rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, lie, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨x, a, x', b, rfl⟩
    exact aux_iff_lem_1823.1 (le b).2 x (le a).1

variable {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F)
include g
theorem aux_sym_4418 (nm : AuxNs3439 F S) {α z} (sh : aux_sym_2788 H R) (sd : aux_sym_2788 D R) (a : AuxNs4330 R α) (b : auxDef_6426 ℝ R z) (m : aux_sym_4729.aux_sym_3340 H D α z) :
    aux_sym_7604 (F^[9] R) fun p => ∃ x ∈ (fun x => aux_sym_4062 α *ᵥ x + z) '' H.X, aux_sym_5591 ((S.C D).θ 3 x) p := by
  have l : AuxNs34 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) ((S.C H).r 3) 1 := ⟨(nm.nm H 3 R sh l).r⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) ((S.C D).r 3) 1 := ⟨(nm.nm D 3 R sd l).r⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) (F R) 1 := ⟨le_rfl⟩
  have := aux_sym_1728.aux_sym_6872 AuxNs366.aux_lem_10622 g sd.1
  have d := nm.aux_sym_8744 H D α z 3 3 R sh sd l l a b m
  have e (p) : (∃ x ∈ (fun x => aux_sym_4062 α *ᵥ x + z) '' H.X, aux_sym_5591 ((S.C D).θ 3 x) p) ↔
      ∃ q, complexDef_366 H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (aux_sym_4062 α *ᵥ y + z)) (q, p) :=
    ⟨by rintro ⟨_, ⟨x, m, rfl⟩, t, n, rfl⟩; exact ⟨_, x, m, 1, t, one_ne_zero, n, rfl⟩,
      fun ⟨_, x, m, _, t, _, n, e⟩ => ⟨_, ⟨x, m, rfl⟩, t, n, congrArg Prod.snd e⟩⟩
  simp only [e]
  generalize complexDef_366 H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (aux_sym_4062 α *ᵥ y + z)) = G at d
  exact ((aux_sym_7622.ex (S := fun _ p q => G (q, p)) (h := (aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g sd.1) d).comp _ (fun p : _ × _ => (p.2, p.1)) _)).up
    (j := 9) (by decide)).h
theorem aux_sym_283 (aux_sym_3724 : aux_sym_3388.auxDef_11151 F) (sd : aux_sym_2788 D R) {y n v} (a : D.aux_sym_7570 U y) (p : D.AuxNs244 U n v) (hn : n ≤ R) (aux_sym_6589 : ∀ i j, |v i j| ≤ R) :
    ∃ y', D.aux_sym_7570 U y' ∧ auxDef_6426 ℝ (F^[10] R) y' := by
  have : aux_sym_4596 (aux_sym_6872 g sd.1) D 0 := ⟨sd⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) n 0 := ⟨hn⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) (F R) 1 := ⟨le_rfl⟩
  have hh (i j) : aux_sym_2733 (aux_sym_6872 g sd.1) (v i j).natAbs 0 := .aux_lem_90 (aux_sym_6589 i j)
  have : aux_sym_7622 auxDef_4665 (aux_sym_6872 g sd.1) (fun _ (p : aux_sym_3583 D.n ℝ × Unit) => p.1 ∈ D.X) 3 :=
    ((aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g sd.1) (aux_sym_3724 D R (F R) sd le_rfl).2.1).comp _ (fun p : _ × Unit => p.1) _).up (by decide)
  obtain ⟨y', ⟨m, e⟩, b⟩ := (aux_sym_3388.aux_le_lem_6270 ((aux_sym_6872 g sd.1).aux_sym_8675 9) (aux_sym_5 (aux_sym_6872 g sd.1) _ 9)
    (S := fun x => x ∈ D.X ∧ v.map (Int.cast : ℤ → ℝ) *ᵥ x = (n : ℝ) • x) (aux_lem_13881 (aux_sym_6872 g sd.1) 9) ⟨a.1, aux_sym_838 p (aux_lem_4423 a) a.2.2⟩).1
  exact ⟨y', ⟨m, a.2.1, ((aux_sym_4713 U).smul_mem_iff (aux_decl_421 p).ne').1 (e ▸ aux_decl_233 p y')⟩, fun i => AuxNs924.aux_sym_8505 (b i)
    ((aux_sym_4136 g (n := 1) (by decide) _).trans ((aux_sym_6872 g sd.1).aux_decl_289 9).ge)⟩
theorem aux_sym_216 (aux_sym_6682 : matrixLinearMapDef_13) (nm : AuxNs3439 F S) (sub : aux_sym_5021.matrixLinearMapDef_8 F) (aux_sym_3724 : aux_sym_3388.auxDef_11151 F) (sd : aux_sym_2788 D R) {y n v} (a : D.aux_sym_7570 U y) (p : D.AuxNs244 U n v)
    (hn : n ≤ R) (aux_sym_6589 : ∀ i j, |v i j| ≤ R) : aux_sym_7604 (F^[29] R) fun z => ∃ x ∈ D.aux_sym_179 U y, aux_sym_5591 ((S.C D).θ 3 x) z := by
  obtain ⟨y', a', b⟩ := aux_sym_283 g aux_sym_3724 sd a p hn aux_sym_6589
  rw [show D.aux_sym_179 U y = D.aux_sym_179 U y' from Set.ext fun x => and_congr_right fun _ =>
    ((aux_sym_4713 U).sub_mem_iff_left a.2.2).trans ((aux_sym_4713 U).sub_mem_iff_left a'.2.2).symm]
  obtain ⟨H, φ, rk, lie, aux_sym_5923, z, im⟩ := aux_sym_6682 D U y' a'
  obtain ⟨c, k⟩ := eq_zero_of_matrix_linear_map_lem (W := D.aux_sym_179 U y') a.2.1 (fun _ => And.left) lie aux_sym_5923 z im
  have aux_sym_9323 : aux_sym_5021.aux_sym_5784 R U := aux_sym_5684 p (aux_lem_4423 a) fun i => Submodule.subset_span ⟨(p.2 _).1, fun j => by
    rw [aux_sym_7755, show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact AuxNs924.aux_lem_17504 (aux_sym_6589 j i) (le_trans (by decide) sd.1)⟩
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (aux_sym_6872 g sd.1).up l
  have s1 := aux_lem_26632 sd (u (Nat.zero_le 10))
  obtain ⟨H', β, β', φ', aux_sym_7635, aux_sym_4725, e1, -, aux_sym_3129, sh, aux_sym_10448, e, -⟩ := sub D H (F^[10] R) φ y' ⟨s1.1, s1.2.1⟩ rk lie
    (aux_sym_5923 ▸ aux_sym_5021.aux_sym_5784.mono (u (i := 2) (by decide)) (aux_sym_5021.AuxNs3972.aux_lem_25039 g ⟨sd.1, sd.2.1⟩ aux_sym_9323)) (fun i => b (i, ())) c
  rw [← Function.iterate_succ_apply' F] at sh aux_sym_10448
  obtain ⟨m, w⟩ := k H' β β' aux_sym_7635.2.2 aux_sym_4725.2.2 e1
  have q : AuxNs4330 (F^[11] R) (φ * β) := e ▸ fun i j => P.aux_sym_2284 (Int.castRingHom ℚ) (aux_sym_10448 i j)
  rw [show aux_sym_4062 φ *ᵥ H.y₀ = aux_sym_4062 (φ * β) *ᵥ H'.y₀ by rw [aux_eq_lem_15563, ← mulVec_mulVec, ← aux_sym_3129]; rfl] at m w
  generalize φ * β = α at m w q
  have : aux_sym_4596 (aux_sym_6872 g sd.1) H' 11 := ⟨sh⟩
  have : aux_sym_8737 ℝ (aux_sym_6872 g sd.1) y' 10 := ⟨b⟩
  have := aux_sym_8737.aux_sym_273 (s := aux_sym_6872 g sd.1) (j := 11) q
  rw [← w, show 29 = 9 + 20 from rfl, Function.iterate_add_apply]
  exact aux_sym_4418 g nm (aux_lem_26632 sh (u (by decide))) (aux_lem_26632 sd (u (Nat.zero_le _))) (fun i j => AuxNs924.aux_sym_8505 (q i j) (u (by decide)))
    (K.aux_sym_13 (aux_sym_6872 g sd.1) 20) m
theorem aux_sym_9535 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_6682 : matrixLinearMapDef_13) (nm : AuxNs3439 F S) (re : aux_sym_4729.auxDef_12687 F) (sub : aux_sym_5021.matrixLinearMapDef_8 F) (aux_sym_3724 : aux_sym_3388.auxDef_11151 F) :
    auxDef_10502 F^[33] S := fun D R sd U y a ⟨n, hn, d⟩ => by
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (aux_sym_6872 g sd.1).up l
  obtain ⟨γ, hγ, q⟩ := (re D R sd).1 y a.1
  have t {γ} (m : γ ∈ D.aux_sym_5807 3) := (((lv D 3).1 γ).1 m).1
  obtain ⟨o, w, -⟩ := aux_sym_122.aux_sym_79 lv aux_sym_6849 (t hγ) (aux_lem_4423 a)
  obtain ⟨v, p⟩ := ((aux_sym_10256 D _ _ o).2.1 n).1 (aux_sym_122.aux_lem_17073 (t hγ) d)
  have : aux_sym_2733 (aux_sym_6872 g sd.1) n 0 := ⟨hn⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) (F (F R)) 2 := ⟨le_rfl⟩
  have k := aux_sym_216 g aux_sym_6682 nm sub aux_sym_3724 (aux_lem_26632 sd (u (Nat.zero_le 4))) (y := aux_sym_47 γ y) ⟨o.1, o.2.1, (aux_lem_7492 _).ge ⟨y, a.2.2,
    congrFun (aux_sym_122.aux_eq_lem_9447 γ) y⟩⟩ p (hn.trans (u (Nat.zero_le 4))) fun i j =>
      ((re D _ (aux_lem_26632 sd (u (Nat.zero_le 1)))).2.1 _ _ n v q o p i j).trans (by exact_mod_cast aux_sym_5 (aux_sym_6872 g sd.1) (F (F R) * n ^ 2) 4)
  rw [← Function.iterate_add_apply, ← w] at k
  suffices i : ∀ z, (∃ x ∈ aux_sym_47 γ '' D.aux_sym_179 U y, aux_sym_5591 ((S.C D).θ 3 x) z) ↔ ∃ x ∈ aux_sym_6671.aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y), aux_sym_5591 ((S.C D).θ 3 x) z from
    fun _ _ _ _ e h => (i _).1 (k _ _ _ _ e ((i _).2 h))
  refine fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, r⟩
    exact ⟨_, ⟨γ, hγ, x, m, rfl⟩, r⟩
  · rintro ⟨_, ⟨δ, hδ, x, m, rfl⟩, s, s0, rfl⟩
    obtain ⟨r, aux_sym_6612, e⟩ := (((S.C D).base 3 (by decide) dvd_rfl).1.sep _ ((t hγ).2.le ⟨x, m.1, rfl⟩) _ ((t hδ).2.le ⟨x, m.1, rfl⟩)).2
      ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel_right]⟩
    exact ⟨_, ⟨x, m, rfl⟩, s * r, mul_ne_zero s0 aux_sym_6612, by rw [e, smul_smul]⟩
omit g
theorem aux_lem_11872 (x : AuxNs1671.AuxStruct44) : auxDef_10669 := fun aux_sym_6682 _ _ g nm re sub aux_sym_3724 D R sd U y a d =>
  P.aux_lem_13039 (aux_sym_9535 g x.lv x.aux_sym_10256 x.aux_sym_6849 aux_sym_6682 nm re sub aux_sym_3724 D R sd U y a d) ((aux_sym_6872 g sd.1).up (i := 33) (j := 99))
end AuxNs5875.H.AuxNs3986
