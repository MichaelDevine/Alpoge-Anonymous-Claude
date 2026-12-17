module

public import Proofs.Measure.MeasurePolyMatrix8
public import Proofs.Measure.MeasurePolyFilterEq2
import Proofs.Measure.MeasurePolyFilterLe4
import Proofs.Measure.MeasurePolyFilter2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace aux_sym_8690
theorem aux_eq_lem_8192 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) : ∃ F : aux_sym_8690 Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.auxDef_6872 (aux_sym_439 (Λ.aux_sym_196 (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (AuxNs6303.aux_exists_lem_559 j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def aux_decl_811 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) : aux_sym_8690 Λ M →o M.Sub Unit := (aux_eq_lem_8192 j s c).choose
theorem aux_eq_lem_15186 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) (x : aux_sym_8690 Λ M) : val (aux_decl_811 j s c x) = val x :=
  (aux_eq_lem_8192 j s c).choose_spec.1 x
theorem aux_eq_lem_4429 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) : aux_decl_811 j s c (⊤ : aux_sym_8690 Λ M) = ⊤ :=
  (aux_eq_lem_8192 j s c).choose_spec.2.1
theorem aux_eq_lem_4979 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) (i : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) :
    aux_decl_811 j s c (gen Λ (j + i) 𝔟 h) = 𝔟.auxDef_6872 (aux_sym_439 (Λ.aux_sym_196 (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (aux_eq_lem_8192 j s c).choose_spec.2.2 i 𝔟 h
private theorem aux_lem_5113 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) : AuxNs6303.AuxNs5311 j s c (aux_decl_811 (Λ := Λ) j s c) :=
  ⟨aux_eq_lem_15186 j s c, aux_eq_lem_4979 j s c⟩
end aux_sym_8690

namespace AuxNs4528
def auxDef_6872 (ξ : AuxNs4528 Λ M) (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) : M.F :=
  aux_sym_6440.aux_decl_211 (aux_sym_8690.aux_decl_811 j s c) (aux_sym_8690.aux_eq_lem_15186 j s c) (aux_sym_8690.aux_eq_lem_4429 j s c) ξ
variable (ξ η : AuxNs4528 Λ M) (j : ℕ) (s : OnePoint K) (c : AuxNs66 M)
theorem aux_eq_lem_6749 : (ξ.auxDef_6872 j s c).aux_decl_3 = ξ.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ ξ
theorem aux_eq_lem_10673 : aux_sym_2804 (ξ.auxDef_6872 j s c) = aux_sym_2804 ξ := (aux_sym_6440.aux_le_lem_396 _ _ _ ξ ξ).2
theorem aux_le_lem_659 : aux_sym_6129 ξ η ≤ aux_sym_6129 (ξ.auxDef_6872 j s c) (η.auxDef_6872 j s c) := (aux_sym_6440.aux_le_lem_396 _ _ _ ξ η).1
theorem dist_le_lem_126 : dist (ξ.auxDef_6872 j s c) (η.auxDef_6872 j s c) ≤ dist ξ η := by
  simpa [auxDef_6872] using (aux_sym_6440.aux_lem_22837 _ (aux_sym_8690.aux_eq_lem_15186 j s c) (aux_sym_8690.aux_eq_lem_4429 j s c)).dist_le_mul ξ η
theorem eq_of_nnreal_lem_428 (a : ℝ≥0) : auxDef_6872 (a • ξ) j s c = a • ξ.auxDef_6872 j s c := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ a ξ
theorem aux_eq_lem_15809 (y : M.F) : (aux_sym_2745 Λ y).auxDef_6872 j s c = c.aux_sym_10573.aux_sym_4638 y :=
  aux_sym_6440.ext (funext fun _ => (aux_sym_8690.aux_lem_5113 j s c).aux_sym_2745 _)
theorem aux_lem_4314 : aux_sym_6440.AuxNs5301 c.z c.z' (ξ.auxDef_6872 j s c) := fun _ => (aux_sym_8690.aux_lem_5113 j s c).aux_sym_10934 _
theorem aux_lem_27911 (hz : c.z = 0) : ξ.auxDef_6872 j s c = ξ.aux_sym_347 s := aux_sym_6440.ext (funext fun _ => (aux_sym_8690.aux_lem_5113 j s c).aux_sym_256 hz _)
theorem aux_eq_lem_16104 : ξ.auxDef_6872 (j + 1) s (c.smul Λ.q) = ξ.auxDef_6872 j s c :=
  aux_sym_6440.ext (funext fun _ => (aux_sym_8690.aux_lem_5113 _ s _).aux_lem_392 (aux_sym_8690.aux_lem_5113 j s c).aux_decl_289 _)
theorem aux_eq_lem_9110 (c' : AuxNs66 M) (m : ℤ) (hz : c'.z = c.z.aux_sym_366 m) (hz' : c'.z' = c.z'.aux_sym_366 (-m)) :
    ξ.auxDef_6872 j s c' = ξ.auxDef_6872 j s c :=
  aux_sym_6440.ext (funext fun _ => (aux_sym_8690.aux_lem_5113 j s c').aux_lem_392 ((aux_sym_8690.aux_lem_5113 j s c).congr m hz hz') _)
theorem _root_.aux_sym_4249.aux_sym_10033.AuxStruct209.aux_lem_27681 (b : AuxStruct209 M) :
    (b.auxDef_782 Λ j).auxDef_6872 j s c = b.auxDef_6872 (aux_sym_439 (Λ.aux_sym_196 j s)) (by rw [det_eq_lem_43]; exact one_ne_zero) c :=
  aux_sym_6440.ext (funext fun a => (aux_sym_8690.aux_lem_5113 j s c).aux_eq_lem_16574 (b.step a) (b.deg a))
theorem aux_eq_lem_10616 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.aux_sym_1354 γ).auxDef_6872 j s c = ξ.auxDef_6872 j (γ • s) c :=
  aux_sym_6440.ext (funext fun _ => (aux_sym_8690.aux_lem_5113 j _ c).aux_sym_1354 γ (aux_sym_8690.aux_lem_5113 j s c) rfl _)
theorem aux_eq_lem_7584 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (c' : AuxNs66 N)
    (hz : c'.z = aux_sym_3844.aux_decl_926 φ hφ c.z) (hz' : c'.z' = aux_sym_3844.aux_decl_926 φ hφ c.z') :
    (ξ.hom φ hφ).auxDef_6872 j s c' = aux_sym_3844.aux_decl_926 φ hφ (ξ.auxDef_6872 j s c) :=
  aux_sym_6440.ext (funext fun _ => (aux_sym_8690.aux_lem_5113 j s c).hom φ hφ (aux_sym_8690.aux_lem_5113 j s c') hz hz' _)
theorem aux_le_lem_9143 (y : M.F) : aux_sym_281 s y ξ - aux_sym_281 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.auxDef_6872 j s c) := (aux_sym_8690.aux_lem_5113 j s c).aux_le_lem_2807 y ξ
theorem aux_le_lem_8911 (c' : AuxNs66 M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, AuxNs55 A B (c.z.step a) ∧ AuxNs55 A B (c.z'.step a) ∧ AuxNs55 A B (c'.z.step a) ∧
      AuxNs55 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    AuxStruct315.aux_decl_247 ((ξ.auxDef_6872 j s c).step a) ((ξ.auxDef_6872 j s c').step a) ≤ 4 * aux_sym_3844.aux_sym_6360 B :=
  (aux_sym_8690.aux_lem_5113 j s c).aux_lem_20987 (aux_sym_8690.aux_lem_5113 j s c') hAB hs he _
theorem aux_lem_29167 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hξ : ∀ t, aux_sym_6440.AuxNs5301 n n' (ξ.aux_sym_347 t))
    (hz : aux_sym_6440.AuxNs5301 n n' c.z) (hz' : aux_sym_6440.AuxNs5301 n n' c.z') : aux_sym_6440.AuxNs5301 n n' (ξ.auxDef_6872 j s c) :=
  fun a => (aux_sym_8690.aux_lem_5113 j s c).aux_lem_11535 hn hz hz' fun t => hξ t a
end AuxNs4528
end aux_sym_10033
end aux_sym_4249
